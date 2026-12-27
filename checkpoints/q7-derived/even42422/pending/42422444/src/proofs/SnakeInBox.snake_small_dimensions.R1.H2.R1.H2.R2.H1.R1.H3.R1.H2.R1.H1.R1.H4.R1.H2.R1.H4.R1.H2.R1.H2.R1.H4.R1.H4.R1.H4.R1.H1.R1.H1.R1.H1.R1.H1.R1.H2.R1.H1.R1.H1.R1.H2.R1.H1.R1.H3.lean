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
private def s32580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785690750451723) (lf 8191048000041778364428) (lf 90117)) (node (lf 59926672416781) (lf 136352327729216) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329734856) (lf 119853881704502) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007707) (lf 137998104789004) (lf 1007707) (lf 1007707))) (node (node (lf 112710479093893) (lf 139646433148939) (lf 7674755351953225105444) (lf 112710479093893)) (node (lf 34638576115739) (lf 1008900880973856812) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 1008911876090413120) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 1130494776270176282) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 1116976278525345816) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 1144026463994560588) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277119) (lf 1130525563401519142) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147913) (lf 1117015860944044084) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657384043480219696) (lf 9371972930014716657754) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 3457387) (lf 1130525565549002822) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106663500726404) (lf 139646432870411) (lf 8191264172823892541452) (lf 106663500726404)) (node (lf 8707709976289488486564) (lf 125358016593996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151127) (lf 7527136375461634375738) (lf 5839151127) (lf 5839151127)) (node (lf 2007261) (lf 134706147459084) (lf 2007261) (lf 2007261))) (node (node (lf 2214731785) (lf 8486204919017992585240) (lf 936849889374634032) (lf 2214731785)) (node (lf 12953559227) (lf 7084387488397454164012) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 1026926275271098432) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 138000118136864) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 105563585773596) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907571876035) (lf 900825483422728244) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 1144026463994724428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 101166881923120) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 1008908577555300406) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 1144040757645885542) (lf 2007267) (lf 2007267)) (node (lf 3408249) (lf 138004682899536) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 981886979388424203) (lf 101165136347158) (lf 10000375941)) (node (lf 1450156) (lf 15435874390) (lf 1450156) (lf 1450156)) (node (lf 8120885321) (lf 1116994970223034426) (lf 8120885321) (lf 8120885321)) (node (lf 9445881521099734106302) (lf 1103489670777962516) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161191059) (lf 774702704428941336) (lf 999907981276201030) (lf 14161191059)) (node (lf 69823216705583) (lf 8265060173910305767468) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589668560) (lf 109958277005384) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309861) (lf 1130496975964553252) (lf 3309861) (lf 3309861))) (node (node (lf 102265051635858) (lf 837755296490635292) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217821732469624815622) (lf 1144024264971190324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 123152416637012) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490133) (lf 130853695823920) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642914) (lf 12482723894) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 109956800512054) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 1103466580228128776) (lf 958549) (lf 958549)) (node (lf 3408255) (lf 999900281473581064) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10201669764) (lf 112155823800331) (lf 1071971070858887194) (lf 10201669764)) (node (lf 1387172460461588500) (lf 15301689444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905995) (lf 8043699256020504772672) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 1103478675795738646) (lf 3260675) (lf 3260675))) (node (node (lf 702645114753925252) (lf 1143997876691976216) (lf 1071971073811677254) (lf 702645114753925252)) (node (lf 141300197744825) (lf 1116987273641639980) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 9150611991234194735176) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 138004682539044) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 9371783744745506291740) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899528713) (lf 139646433132596) (lf 4899528713) (lf 4899528713)) (node (lf 7315693645) (lf 1026943867054456918) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 1044939575007182910) (lf 3514795) (lf 3514795))) (node (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827019) (lf 123151745450038) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 1103490769484300296) (lf 16712130791) (lf 16712130791)) (node (lf 1144000075715018763) (lf 828743704692031500) (lf 1144000075715018763) (lf 1144000075715018763))))) (node (node (node (node (lf 155659) (lf 981879282806915083) (lf 909804095509102604) (lf 155659)) (node (lf 11068532857727317475340) (lf 13422477384) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 123152416636982) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 1130496974353940492) (lf 2056379) (lf 2056379))) (node (node (lf 112160656171140) (lf 1144034160575987723) (lf 882806693175001126) (lf 112160656171140)) (node (lf 11585104751532957909018) (lf 1144008871808237612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 1144019866924793920) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 1130512368456482842) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 1026904284635775000) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 105557411676212) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 9371927886321861476428) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408193) (lf 1103478677137915946) (lf 3408193) (lf 3408193))) (node (node (lf 87045020344130017658339344) (lf 11543167020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035209) (lf 1117018059967332404) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 1144034160576118874) (lf 974947) (lf 974947)) (node (lf 3375473) (lf 138004682817606) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483101701) (lf 5637586955) (lf 828747003763834900) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 139651667968076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839052823) (lf 8265006138411358617658) (lf 5839052823) (lf 5839052823)) (node (lf 1810621) (lf 1130488178797658132) (lf 1810621) (lf 1810621))) (node (node (lf 5436088337) (lf 109961363914776) (lf 8560145030894435418160) (lf 5436088337)) (node (lf 12953559197) (lf 864785692092792876) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1144019866924957760) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 138001460477984) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1008911876090232884) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032805) (lf 125351037157460) (lf 8121032805) (lf 8121032805)) (node (lf 3162443) (lf 1103490772168654896) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 12885426228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1116994970222805046) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 134701986570288) (lf 2023651) (lf 2023651)) (node (lf 3539321) (lf 134706148212840) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 1116994970222804999) (lf 999900282413105174) (lf 13221666949)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 981886980462428218) (lf 8120967253) (lf 8120967253)) (node (lf 17249067257) (lf 1130514567077117972) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013756563) (lf 83568521281560) (lf 130855441203274) (lf 12013756563)) (node (lf 140200686117051) (lf 9371864818334892130348) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181475939) (lf 1008916274136924232) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 101166076616740) (lf 3260711) (lf 3260711))) (node (node (lf 119859250946194) (lf 85767544553500) (lf 119859250946194) (lf 119859250946194)) (node (lf 127007083520195) (lf 1008918473160097844) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355992207901063921738) (lf 1117018059967332436) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3277145) (lf 138001461477438) (lf 3277145) (lf 3277145))) (node (node (lf 1368103) (lf 688182) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1117002666804314166) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 1103472077786349576) (lf 2023543) (lf 2023543)) (node (lf 3539327) (lf 8560172030501967134728) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13423018121) (lf 112157300195339) (lf 122058139484192) (lf 13423018121)) (node (lf 11437512784544503578662) (lf 136354877866086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844702937114) (lf 918839884214009920) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 1130507970141470742) (lf 3449251) (lf 3449251))) (node (node (lf 85772108734596) (lf 900803493995544600) (lf 85772108734596) (lf 85772108734596)) (node (lf 9445602264933595545776) (lf 8486484153190006341676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076771388835266596) (lf 112155958083660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 1130500274633703462) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873420) (lf 8043699236229295472668) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047028805) (lf 126450683002932) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 125351439925334) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 1103490773510832196) (lf 3457381) (lf 3457381))) (node (node (lf 90068884532267569981440010) (lf 12483117114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958111) (lf 136347495596086) (lf 1958111) (lf 1958111)) (node (lf 1693419988264583272) (lf 1130517864806744072) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 12885426183) (lf 7453151215494289850380) (lf 12885426183) (lf 12885426183))))) (node (node (node (node (lf 548899) (lf 3624304651) (lf 1071950179198124044) (lf 548899)) (node (lf 95119232770189) (lf 126457259802696) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 125351439925302) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 1103490769752735756) (lf 2056429) (lf 2056429))) (node (node (lf 385035) (lf 1144037459110920203) (lf 999900283486847014) (lf 385035)) (node (lf 105015911276715) (lf 918828887084285996) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 981890278997311552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 1130517866014703642) (lf 3195157) (lf 3195157))) (node (node (lf 2214797333) (lf 8265123213309972791320) (lf 2214797333) (lf 2214797333)) (node (lf 46734412161093) (lf 123151745204276) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 8486529206778466173004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 1130514568553513002) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 136347495776308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007699) (lf 1117015860944126048) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 1103509465611436106) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 7113981963) (lf 828753600833699860) (lf 4630618117)) (node (lf 3154468903) (lf 15301640276) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 9371810782835944980538) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884832141406) (lf 1103473178103300116) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1812111379) (lf 119856968712216) (lf 130854635896894) (lf 1812111379)) (node (lf 35738356244535) (lf 864785693569187884) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 918844282260521032) (lf 6510223393) (lf 6510223393)) (node (lf 3490077) (lf 138002265882656) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 10469851164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026930679425286276) (lf 1144019866924613684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 139646433149012) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457357) (lf 1130514568956166192) (lf 3457357) (lf 3457357))) (node (node (lf 29140078338053) (lf 704564) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162629) (lf 105558888153142) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056403) (lf 138002668888144) (lf 2056403) (lf 2056403)) (node (lf 3391869) (lf 828744803935240200) (lf 3391869) (lf 3391869)))) (node (node (node (lf 319495) (lf 105558753935371) (lf 882790193923620890) (lf 319495)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (node (lf 8120868889) (lf 9371981919621785370682) (lf 8120868889) (lf 8120868889)) (node (lf 17249018049) (lf 1130531059751780372) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004497941) (lf 1026904284635496472) (lf 130857454469224) (lf 29139004497941)) (node (lf 17047224511) (lf 1035922479140995116) (lf 17047224511) (lf 17047224511)) (node (lf 7181459523) (lf 8265123239698251857992) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 1103492970386636836) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 1035913683047727132) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 1144026463994478644) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 136347495776340) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 138003608961118) (lf 3473755) (lf 3473755))) (node (node (lf 10847144912192639614982) (lf 15301640246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132620) (lf 1008918473160097846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1130496974085505032) (lf 8121147447) (lf 8121147447)) (node (lf 864776894657298443) (lf 8560226073697495678984) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 614411) (lf 119852807913483) (lf 936859778536783904) (lf 614411)) (node (lf 12886417560) (lf 139654620758136) (lf 12886417560) (lf 12886417560)) (node (lf 122610379350171) (lf 981890277923520576) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 1130512368188047382) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 918817892505059352) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 8486511174787770613804) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 112157300260940) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 1103489671985922086) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 1008892084881096732) (lf 2214846487) (lf 2214846487)) (node (lf 5436416009) (lf 1008926169741606964) (lf 5436416009) (lf 5436416009)) (node (lf 17047609574) (lf 136347495776342) (lf 17047609574) (lf 17047609574)) (node (lf 3408231) (lf 936856482887630916) (lf 3408231) (lf 3408231))) (node (node (lf 102266125508770) (lf 112163071557696) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510223437) (lf 125351037157430) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315284712) (lf 134706147426312) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 704523) (lf 1071938084570038284) (lf 704523) (lf 704523))))) (node (node (node (node (lf 1597573) (lf 5637570571) (lf 909828289194442764) (lf 1597573)) (node (lf 130304007577741) (lf 13690896460) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 1144040757645852726) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 1103496267310956556) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 139646433312779) (lf 8191210146121038413866) (lf 1140957193)) (node (lf 9224227824150620029082) (lf 1008900880973873196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1008911876761583680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 138004682457114) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926090784102505085681668) (lf 139646432886836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 1035940071595622476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 1103509463463952426) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 918836583665713206) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 9371981942711529554020) (lf 679987) (lf 679987)) (node (lf 3424627) (lf 1130525566220091472) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 900822184887795723) (lf 1044936278552674324) (lf 9463472261)) (node (lf 4362477615) (lf 17046683732) (lf 4362477615) (lf 4362477615)) (node (lf 5839167513) (lf 1116994970223018042) (lf 5839167513) (lf 5839167513)) (node (lf 141304358953151) (lf 1103478675661520916) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5570256915) (lf 10201415704) (lf 999906881764573252) (lf 5570256915)) (node (lf 69823350956087) (lf 900814489246040108) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564942032) (lf 981894675970031688) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277089) (lf 138003608223776) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 9150359765465805717532) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687899719) (lf 981894675969933364) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 119853881704532) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244369) (lf 1130517867491098672) (lf 3244369) (lf 3244369))) (node (node (lf 10773348923200854310916) (lf 15435874356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124496039062568972) (lf 1035933474257109046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 1103463281693196296) (lf 1728691) (lf 1728691)) (node (lf 3506557) (lf 855785093397463048) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760533807327459983364) (lf 1008911876090232843) (lf 855785094605422618) (lf 79791760533807327459983364)) (node (lf 29140480991253) (lf 15033253984) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120770585) (lf 900825484362317888) (lf 8120770585) (lf 8120770585)) (node (lf 3187075) (lf 137998775877654) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 83568655515672) (lf 8560181070686570725444) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 981879282807259180) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1008916274808094792) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 1103503965503078436) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305586188) (lf 7527109337371195686940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436416071) (lf 125351037141044) (lf 5436416071) (lf 5436416071)) (node (lf 7315742765) (lf 1026940568519524438) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 1884327) (lf 17046683702) (lf 1884327) (lf 1884327)) (node (lf 1712327) (lf 1117004865827602486) (lf 1712327) (lf 1712327)) (node (lf 7986798679) (lf 134702523547656) (lf 7986798679) (lf 7986798679)) (node (lf 981870486713761803) (lf 6051198665889813790732) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 80999653353768227677749252) (lf 7114227723) (lf 882806693040783396) (lf 80999653353768227677749252)) (node (lf 136352328261784) (lf 918828887084269612) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675162) (lf 105560230494272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 1130525562327777302) (lf 3326217) (lf 3326217))) (node (node (lf 10201784466) (lf 83568655761432) (lf 10201784466) (lf 10201784466)) (node (lf 5033746499) (lf 1026915280154820652) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 1008918473160179788) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 1103492970520854566) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 1144000075715477532) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147973) (lf 1117012562409111604) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317388120144) (lf 9150593986731289870426) (lf 202317388120144) (lf 202317388120144)) (node (lf 3309929) (lf 1130514570432561222) (lf 3309929) (lf 3309929))) (node (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432137) (lf 139646433148982) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410180968632) (lf 666609718919331852) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 16643981323) (lf 7231817308207136849932) (lf 16643981323) (lf 16643981323)))))) (node (node (node (node (node (lf 155653) (lf 94563637493767) (lf 1071941383104970764) (lf 155653)) (node (lf 59926403915789) (lf 139650862661696) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1117012562409111606) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 1103472078054785036) (lf 1007675) (lf 1007675))) (node (node (lf 112711552835717) (lf 1008926169741606923) (lf 828755801064947750) (lf 112711552835717)) (node (lf 34638576050203) (lf 1026915279751774252) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1026926274868330560) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 1130496975293464602) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 1143997876692221976) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 1144008871808679980) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238713586335814) (lf 8265123241897275113548) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3309887) (lf 1103509463195516966) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 1116978477548781596) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035269) (lf 1144037459110920244) (lf 128107132035269) (lf 128107132035269)) (node (lf 974965) (lf 1035947768177016922) (lf 974965) (lf 974965)) (node (lf 3506539) (lf 1103509465343000646) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1089541) (lf 102258474139659) (lf 1071967771384430604) (lf 1089541)) (node (lf 8707655931444491223180) (lf 126457528238156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376054855) (lf 864793388674187322) (lf 6376054855) (lf 6376054855)) (node (lf 2007229) (lf 138004682342412) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 9150287705672744402968) (lf 999900284157935664) (lf 3288473609)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 9371972915721065496640) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 134701985955872) (lf 3195163) (lf 3195163))) (node (node (lf 828746454143238280) (lf 109961632350236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311491) (lf 918839882200645684) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 9372062994310682837068) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260743) (lf 1130507971886301232) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 139649520484396) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1026922976333217846) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1144050653250650218) (lf 2007251) (lf 2007251)) (node (lf 3424633) (lf 1103509466953613406) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 1008908577555300359) (lf 828753600967917590) (lf 11074117765)) (node (lf 12886352044) (lf 868438) (lf 12886352044) (lf 12886352044)) (node (lf 5839069209) (lf 1144016568389910586) (lf 5839069209) (lf 5839069209)) (node (lf 9445881521099733975230) (lf 1103490770289606676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403111059) (lf 774702704563159064) (lf 1044943977549987910) (lf 10403111059)) (node (lf 69823216672815) (lf 8412634126500250615852) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589652176) (lf 1117002666804412488) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162407) (lf 1103478676735262756) (lf 3162407) (lf 3162407))) (node (node (lf 119857237680274) (lf 864776894657511452) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736550504451858438) (lf 112155823800372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136355080077512) (lf 1117015860944044116) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539285) (lf 134706147754032) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 12885426230) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 109956934729782) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 1130488177992351752) (lf 958517) (lf 958517)) (node (lf 3441023) (lf 130854232850440) (lf 3441023) (lf 3441023)))) (node (node (node (lf 109961364447364) (lf 112155958018059) (lf 101166210138144) (lf 109961364447364)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 8265060184905422045248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 1130500273559961622) (lf 3293443) (lf 3293443))) (node (node (lf 85772108734610) (lf 864774696976515096) (lf 8191291228506517274698) (lf 85772108734610)) (node (lf 141300197744817) (lf 1144008871808516140) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 9150620998433449492552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 1103475378334548006) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 8043645193033766928412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259986953) (lf 119852807929908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 123152416637014) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 1103509464806129726) (lf 3375461) (lf 3375461))) (node (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958091) (lf 125351037141046) (lf 1958091) (lf 1958091)) (node (lf 17114783975) (lf 1103492968507588616) (lf 17114783975) (lf 17114783975)) (node (lf 11543085067) (lf 7010429357724455305228) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 130851279208460) (lf 548875)) (node (lf 11068532859376786243596) (lf 119860189937736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107586627) (lf 1117015860944044086) (lf 6107586627) (lf 6107586627)) (node (lf 1007725) (lf 1103478675124649996) (lf 1007725) (lf 1007725))) (node (node (lf 112161729912964) (lf 123152416636939) (lf 891813892429758502) (lf 112161729912964)) (node (lf 11585104751532957843482) (lf 837764092583657516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832738461) (lf 8265123235300205346880) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 909811794976522266) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 83569997955096) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 112155286749236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1008918473831350348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 1130500274902138922) (lf 3440961) (lf 3440961))) (node (node (lf 87046200935750735069642768) (lf 102266124582956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044949476249747652) (lf 1144039658134208564) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974931) (lf 9372063002007264231514) (lf 974931) (lf 974931)) (node (lf 3408241) (lf 1103496271471706186) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 5771804683) (lf 7231817312605183361044) (lf 4630585349)) (node (lf 3288719403) (lf 704596) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 8412580091001303466042) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445858999802391134396) (lf 134700106776596) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5436219409) (lf 112160387203096) (lf 882809992917844030) (lf 5436219409)) (node (lf 12684992669) (lf 864785692227010604) (lf 12684992669) (lf 12684992669)) (node (lf 6510338129) (lf 9372062987713613070400) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 134703328296992) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 1026926274868150324) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 126450683002964) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 1130512369932877872) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 900825483422728246) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 16443179131) (lf 2023635) (lf 2023635)) (node (lf 3187075) (lf 138004683096168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 1144016568389681163) (lf 130854232965142) (lf 13221798021)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (node (lf 6510256153) (lf 9371927876426256826426) (lf 6510256153) (lf 6510256153)) (node (lf 17249067233) (lf 1103496267847827476) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 83568655499288) (lf 130855843856464) (lf 1220629)) (node (lf 12886466746) (lf 94563772039212) (lf 12886466746) (lf 12886466746)) (node (lf 6778806339) (lf 109958277021768) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 1130507971080994852) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 85767678771228) (lf 1286173) (lf 1286173)) (node (lf 15503794375) (lf 1026932871938015284) (lf 15503794375) (lf 15503794375)) (node (lf 13355992207901063921706) (lf 1144039658134208596) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3359067) (lf 134703329247300) (lf 3359067) (lf 3359067))) (node (node (lf 56628540203047) (lf 704566) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 112155823800374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 1130493675550572552) (lf 8523817079) (lf 8523817079)) (node (lf 10469212171) (lf 7674737322161552801800) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 1117004865827602439) (lf 127555697704992) (lf 106507)) (node (lf 11437512784544503578646) (lf 139653412798566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388194831515674) (lf 9150503900445091135552) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 1103489670912180246) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 900803494129762328) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151800) (lf 981879283881033772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304034852) (lf 981896874993287244) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506485) (lf 134702523793446) (lf 3506485) (lf 3506485))) (node (node (lf 8117414155484147122316) (lf 918820093004709916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899512329) (lf 7114244148) (lf 4899512329) (lf 4899512329)) (node (lf 15906480301) (lf 1117018059967332438) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 1130512371275055172) (lf 3506533) (lf 3506533))) (node (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978771065159878) (lf 139646433132598) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303956300009) (lf 1103503963624030216) (lf 141303956300009) (lf 141303956300009)) (node (lf 12885426187) (lf 7674512144379207122956) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474123275) (lf 828759097855049740) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 13422641224) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860928987282) (lf 1117018059967332406) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413))) (node (node (lf 385031) (lf 125351439925259) (lf 1044936279760633894) (lf 385031)) (node (lf 105015911211163) (lf 94563637575724) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 9150566950839874437184) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 1130525562596212762) (lf 3227925) (lf 3227925))) (node (node (lf 1677893641) (lf 9371927857734559154200) (lf 1677893641) (lf 1677893641)) (node (lf 55530505183301) (lf 125351036895284) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1026932872340865100) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 1130517867088445482) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 11543412780) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 139646433312820) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007667) (lf 1144037459111002208) (lf 1007667) (lf 1007667)) (node (lf 3506545) (lf 134706147967050) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483200005) (lf 136347495350279) (lf 828759098391920660) (lf 2483200005)) (node (lf 4228243499) (lf 15435874388) (lf 4228243499) (lf 4228243499)) (node (lf 6510272597) (lf 8043699252721969889338) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884832141374) (lf 1130494775867523092) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5570207763) (lf 123155503644696) (lf 891820490707484740) (lf 5570207763)) (node (lf 35738356244527) (lf 9150449846254446313516) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 9150503904843137646664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 134704133701664) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878448541828) (lf 918844280247222324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 1008926169741606996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490125) (lf 936845487368699952) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 14630469684) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 981890277923356726) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 16846274677) (lf 2056371) (lf 2056371)) (node (lf 3416479) (lf 101164196823048) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 105558888153099) (lf 909811792090497050) (lf 581639)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (node (lf 8120967241) (lf 9372062984415078187066) (lf 8120967241) (lf 8120967241)) (node (lf 17248821441) (lf 134706147524628) (lf 17248821441) (lf 17248821441))) (node (node (lf 46731190542357) (lf 83569997676568) (lf 8191291221909447508030) (lf 46731190542357)) (node (lf 17047216314) (lf 94565114216492) (lf 17047216314) (lf 17047216314)) (node (lf 7181459491) (lf 8412697192288196706376) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 1130514568150859812) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 1116978477548355612) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 5772050484) (lf 4899528773) (lf 4899528773)) (node (lf 893035) (lf 139646433312852) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 134705745166440) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 15435874358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1026932871938015286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 1103478674856214536) (lf 8523800679) (lf 8523800679)) (node (lf 918820090991050763) (lf 5534689831825006821388) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1155085) (lf 123151745449991) (lf 828753601907441700) (lf 1155085)) (node (lf 16644571321) (lf 94561624293420) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 1008911876090396736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1130514567211335702) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 8265060162915189489688) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 1008900881645305900) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1117004865827668044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 1130511269750145062) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 1026906483659014172) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 1026940568519524404) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726385) (lf 139646433312854) (lf 7315726385) (lf 7315726385)) (node (lf 3424615) (lf 1103509465208782916) (lf 3424615) (lf 3424615))) (node (node (lf 12483649698) (lf 12885590080) (lf 12483649698) (lf 12483649698)) (node (lf 5436448785) (lf 126450683002934) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812360888) (lf 138004682309640) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 15435874315) (lf 5682272791614206427148) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 1335443) (lf 5771788299) (lf 936849886958714892) (lf 1335443)) (node (lf 103915460010125) (lf 13690912844) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704818709) (lf 136347495776310) (lf 5704818709) (lf 5704818709)) (node (lf 2105565) (lf 1130517865075179532) (lf 2105565) (lf 2105565))) (node (node (lf 2214731789) (lf 7379400274593406222360) (lf 855785096081817648) (lf 2214731789)) (node (lf 9224227824150619963546) (lf 94565113970732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756520478) (lf 9150593972437638709312) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3227927) (lf 134701180551200) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462601) (lf 10469408796) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 864793387331960884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 9150621000632472748108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 138004682588202) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 102260219002934) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 1117018059967381604) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473779) (lf 1103509466014089296) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000343173) (lf 918836583665713163) (lf 130854232948756) (lf 10000343173)) (node (lf 4362477613) (lf 14630469718) (lf 4362477613) (lf 4362477613)) (node (lf 6510272585) (lf 1144016568389894202) (lf 6510272585) (lf 6510272585)) (node (lf 141304358887615) (lf 134702523645972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10134659219) (lf 136349643374616) (lf 1044942878038360132) (lf 10134659219)) (node (lf 69823350956079) (lf 900814490588217388) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709958095056) (lf 1008916274136907848) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326241) (lf 134705744511008) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 85767544537116) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687883331) (lf 1008916274136809524) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080093924) (lf 1117012562409111636) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260753) (lf 1103503966308384816) (lf 3260753) (lf 3260753))) (node (node (lf 125905692565667) (lf 868404) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531337228) (lf 105560230330422) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224480056518695862450) (lf 1130484879457419272) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3539325) (lf 882806691161735176) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205138888510980100) (lf 1026926274868150283) (lf 882806692369694746) (lf 9740205138888510980100)) (node (lf 1387172460461703204) (lf 136354475212896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691792315561036808216) (lf 8043681241621995257920) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195139) (lf 1130494776001740822) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 1008889885857595416) (lf 7674755369545411149892) (lf 83418980840614172431630340)) (node (lf 175926223028256) (lf 1008900880974135340) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 9150593976835685220424) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 1130525563267301412) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 126450682986548) (lf 57729796874311) (lf 57729796874311)) (node (lf 893029) (lf 119853881704534) (lf 893029) (lf 893029)) (node (lf 3342687) (lf 1130514569895690302) (lf 3342687) (lf 3342687))) (node (node (lf 15436406946) (lf 105565599039546) (lf 15436406946) (lf 15436406946)) (node (lf 1827025) (lf 1144026463994478646) (lf 1827025) (lf 1827025)) (node (lf 7986798647) (lf 138001058430984) (lf 7986798647) (lf 7986798647)) (node (lf 1008892084880637963) (lf 6124985642184786214924) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 81000833945388945089052676) (lf 139646433132555) (lf 891813892295540772) (lf 81000833945388945089052676)) (node (lf 136352328261784) (lf 94563637559340) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 1116998268757901376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 1103509462121775126) (lf 3178765) (lf 3178765))) (node (node (lf 10201784466) (lf 1008889885857841176) (lf 10201784466) (lf 10201784466)) (node (lf 6644359235) (lf 9150611975841031946284) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1026932871938097228) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1130514568285077542) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 1008892084881113116) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 1144034160575987764) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317388120112) (lf 9371954915616207143002) (lf 202317388120112) (lf 202317388120112)) (node (lf 3359083) (lf 1103496271203270726) (lf 3359083) (lf 3359083))) (node (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 1008926169741606966) (lf 15101206733) (lf 15101206733)) (node (lf 2056315) (lf 1130484879725854732) (lf 2056315) (lf 2056315)) (node (lf 17046683659) (lf 7305604284502109274124) (lf 17046683659) (lf 17046683659)))))) (node (node (node (node (node (lf 286725) (lf 94563637493771) (lf 101164465258508) (lf 286725)) (node (lf 11068532859376786292772) (lf 112163608428616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 1144034160575987766) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 1130493675819008012) (lf 2089211) (lf 2089211))) (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 828759099599880230) (lf 112711552966797)) (node (lf 32439015923739) (lf 94565113954348) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 105560230510656) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 1130500273828397082) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 981868287690981400) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 9372062976718496792620) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238713586335782) (lf 8486484170782192386124) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3350935) (lf 134706147672102) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 9372062967922403770396) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455598217) (lf 1035953265466703924) (lf 114912455598217) (lf 114912455598217)) (node (lf 958563) (lf 9371981937213971415130) (lf 958563) (lf 958563)) (node (lf 3539307) (lf 1130531063107223622) (lf 3539307) (lf 3539307)))) (node (node (node (lf 872488965) (lf 105557411676171) (lf 1071978766500872204) (lf 872488965)) (node (lf 8707709976289488486540) (lf 13691076684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986733143) (lf 864793388808405050) (lf 7986733143) (lf 7986733143)) (node (lf 1941725) (lf 675621316220600340) (lf 1941725) (lf 1941725))) (node (node (lf 5435957257) (lf 10200973336) (lf 1044936280431722544) (lf 5435957257)) (node (lf 12685107357) (lf 837764095804915756) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 9371981922920320254016) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 138000520839200) (lf 3244315) (lf 3244315))) (node (node (lf 101165338640520) (lf 10469670940) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907840344261) (lf 105558753935412) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032807) (lf 119852807929940) (lf 8121032807) (lf 8121032807)) (node (lf 3293511) (lf 1103489672657010736) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 442420) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1035930175722176566) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 137999045009434) (lf 2007219) (lf 2007219)) (node (lf 3449251) (lf 138004683014238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 1026922976333217803) (lf 828759098526138390) (lf 13221601413)) (node (lf 1573041) (lf 16643981398) (lf 1573041) (lf 1573041)) (node (lf 8120885273) (lf 8265123232001670463546) (lf 8120885273) (lf 8120885273)) (node (lf 9445881521099197104318) (lf 1130512368053829652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 130855172767814) (lf 12013723795)) (node (lf 69823216672799) (lf 918828889097732140) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 1144024264971288648) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 792723702625468452) (lf 3211559) (lf 3211559))) (node (node (lf 119859250954395) (lf 900805692213346332) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027736550504384708614) (lf 112155958018100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930564976683) (lf 1144037459110920276) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359063) (lf 138004682637360) (lf 3359063) (lf 3359063))) (node (node (lf 125355399856260) (lf 13422362678) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 1035937872303685686) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 134699301470216) (lf 2040053) (lf 2040053)) (node (lf 3473791) (lf 7305793433487435923464) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13422895236) (lf 981896874993221643) (lf 101166881308704) (lf 13422895236)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 8412634137495366893632) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 134702523662358) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 864774697110732824) (lf 1071978771064275024) (lf 83572884127876)) (node (lf 106115557171377) (lf 8265123224305089069100) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280644) (lf 9371981927318366765128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 1130496976098770982) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 9150449837458353291292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416069) (lf 123151745466420) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 1117015860944044118) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 1130531062570352702) (lf 3391845) (lf 3391845))) (node (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827015) (lf 126450682986550) (lf 1827015) (lf 1827015)) (node (lf 139654621749478) (lf 1130514566271811592) (lf 139654621749478) (lf 139654621749478)) (node (lf 425995) (lf 7231790286609372577804) (lf 425995) (lf 425995))))) (node (node (node (node (lf 286739) (lf 1116987273641295879) (lf 828753600296828940) (lf 286739)) (node (lf 97318390292645) (lf 123158724870216) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 1144037459110920246) (lf 6107586579) (lf 6107586579)) (node (lf 208915397509228) (lf 1130500272888872972) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 112161730035853) (lf 1117015860944044039) (lf 909828290939273254) (lf 112161730035853)) (node (lf 11585104749883086422042) (lf 864785690750533676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008927827197264028) (lf 8412697187890150195264) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293455) (lf 909811795379175450) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 1116976278525362200) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 5637586996) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 9150593979034708475980) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473729) (lf 1130507971483648042) (lf 3473729) (lf 3473729))) (node (node (lf 87046201075363972919787536) (lf 105564659515436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 936859236700815496) (lf 1117019159478976564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 9150612004428334268512) (lf 974899) (lf 974899)) (node (lf 3441009) (lf 1130517869235929162) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409392645) (lf 119852807667723) (lf 101165002129428) (lf 1409392645)) (node (lf 3288719399) (lf 14630469716) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 8486367067296275890234) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 137998641659924) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 10201235480) (lf 891817192172601406) (lf 1204243)) (node (lf 864795044787617948) (lf 8043645201829859950636) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510338081) (lf 8043699260418551283784) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 134703462531104) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026932878649893058) (lf 105560230330420) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500738633) (lf 7114244180) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 909823889604427824) (lf 3342667) (lf 3342667))) (node (node (lf 29140078338083) (lf 13690830900) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921869) (lf 918839882200645686) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 138001460928574) (lf 2023603) (lf 2023603)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 900825483422728203) (lf 7305766419586253045782) (lf 73735)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 8120868937) (lf 9371954898024021098554) (lf 8120868937) (lf 8120868937)) (node (lf 17249067201) (lf 1130517865612050452) (lf 17249067201) (lf 17249067201))) (node (node (lf 29139004465171) (lf 981868287690702872) (lf 1044957171689521246) (lf 29139004465171)) (node (lf 139650863194298) (lf 981879282807242796) (lf 139650863194298) (lf 139650863194298)) (node (lf 7181492323) (lf 1117002666804428872) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 1103489671851704356) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1008892084880850972) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457260597442) (lf 112157300195380) (lf 126457260597442) (lf 126457260597442)) (node (lf 13355992207901063725098) (lf 126450951569492) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3391835) (lf 134703463465030) (lf 3391835) (lf 3391835))) (node (node (lf 10846928735012479320070) (lf 14630469686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8117504253868195217548) (lf 112155958018102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 1103473177297993736) (lf 8121147495) (lf 8121147495)) (node (lf 85765396856843) (lf 8560181037701221892104) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 221195) (lf 1144026463994478603) (lf 936853181466918944) (lf 221195)) (node (lf 11437512780695877238806) (lf 16643981418) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825607806998102042) (lf 9371864829330008408128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 1130511268676403222) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 8265042148516679974936) (lf 47832447000599) (lf 47832447000599)) (node (lf 1153027620231151792) (lf 9150566939844758159404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 1008918473160163404) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522869) (lf 138001058676774) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651824268) (lf 9150503880653881835548) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259970569) (lf 136347495612468) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307430383788) (lf 1144039658134208598) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539301) (lf 1130514570298343492) (lf 3539301) (lf 3539301))) (node (node (lf 11544125602) (lf 139650460008506) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 119852807929910) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 1130525561388253192) (lf 136905775456441) (lf 136905775456441)) (node (lf 688139) (lf 8191020978444014092300) (lf 688139) (lf 688139))))) (node (node (node (node (lf 1204357) (lf 105557411659787) (lf 855785093665898508) (lf 1204357)) (node (lf 97318390243469) (lf 136352864600136) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933445) (lf 1144039658134208566) (lf 5704933445) (lf 5704933445)) (node (lf 2056381) (lf 1103492968776024076) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 1144039658134208519) (lf 130854233096230) (lf 385055)) (node (lf 102816351084699) (lf 94563771793452) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 9371927879724791709760) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 1103509462390210586) (lf 3277077) (lf 3277077))) (node (node (lf 2214797321) (lf 9150593950447406153752) (lf 2214797321) (lf 2214797321)) (node (lf 55531042054213) (lf 7113982004) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 9150611993433217990732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 1103503965905731626) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 1144050653250650164) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811091) (lf 9372063005305799114848) (lf 811091) (lf 811091)) (node (lf 3359091) (lf 138004682850378) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 136347495350283) (lf 855785094202769428) (lf 4630683653)) (node (lf 4228243495) (lf 868436) (lf 4228243495) (lf 4228243495)) (node (lf 5839167561) (lf 9371864826031473524794) (lf 5839167561) (lf 5839167561)) (node (lf 14093884496544902398014) (lf 1103475377126588436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812127763) (lf 125354526933016) (lf 909834889216999492) (lf 1812127763)) (node (lf 69823350956091) (lf 7527172396562072010796) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212113) (lf 9371864833728054919240) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 138002668584992) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 139648446742556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878649892996) (lf 109956800512052) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608659657) (lf 1026940568519524436) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178833) (lf 1103496269726875696) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275589) (lf 15033172020) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249124497688531386436) (lf 1008911876090232886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 1103458883646619656) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 828753600028393480) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 981890277923356679) (lf 828753601236353050) (lf 1122313)) (node (lf 12550824099) (lf 125359358771296) (lf 12550824099) (lf 12550824099)) (node (lf 6510157849) (lf 7527172407557188288576) (lf 6510157849) (lf 6510157849)) (node (lf 1157564758855778496) (lf 138004682407956) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 46732801155093) (lf 1116976278525083672) (lf 1071984267414536254) (lf 46732801155093)) (node (lf 1581121) (lf 1116987273641623596) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 981894677043822664) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 1103496268921569316) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635340) (lf 1144000075715231772) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259987013) (lf 119852807913524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 1144050653250650196) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 16443621560) (lf 3539291) (lf 3539291))) (node (node (lf 1368226) (lf 868406) (lf 1368226) (lf 1368226)) (node (lf 8707854109071898083468) (lf 1035940071326974006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 792708309462679560) (lf 8523800663) (lf 8523800663)) (node (lf 85767544340491) (lf 5682263784414951669772) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 42333143932933) (lf 123151745449995) (lf 828759099465662500) (lf 42333143932933)) (node (lf 136352328261784) (lf 864785690750517292) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 1026926274868314176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 1130517865746268182) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 8412634115505134338072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1144026463994544204) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 1103490771497566246) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1035913683047972892) (lf 6375612447) (lf 6375612447)) (node (lf 7047028745) (lf 1035947767908483124) (lf 7047028745) (lf 7047028745)) (node (lf 7315529777) (lf 1144050653250650198) (lf 7315529777) (lf 7315529777)) (node (lf 3457383) (lf 134706147917892) (lf 3457383) (lf 3457383))) (node (node (lf 1417261) (lf 12885606464) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 7114244150) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315284664) (lf 666609718516678668) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 868363) (lf 7453160222693544607756) (lf 868363) (lf 868363))))) (node (node (node (node (lf 1597587) (lf 119852807651339) (lf 7453340366678639755276) (lf 1597587)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 139646433312822) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 1130525561656688652) (lf 2105533) (lf 2105533))) (node (node (lf 3288473613) (lf 702645110390882328) (lf 882806693846089776) (lf 3288473613)) (node (lf 9224218816401005428890) (lf 1116987273641377836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932669026334) (lf 9371954901322555981888) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3277079) (lf 137999849668640) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 10469425180) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115941660810297348) (lf 1116994970222805044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 9371981929517390020684) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 101166881873968) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 12175256454401242972170) (lf 102260353220662) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2023669) (lf 1144039658134257764) (lf 2023669) (lf 2023669)) (node (lf 3252619) (lf 1130531063778312272) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 102260219002891) (lf 8560145015501272629268) (lf 11074084997)) (node (lf 3288702993) (lf 15033172054) (lf 3288702993) (lf 3288702993)) (node (lf 8120967255) (lf 981886979388653626) (lf 8120967255) (lf 8120967255)) (node (lf 140203773386943) (lf 138001058529300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403094675) (lf 139648178307096) (lf 130855038550084) (lf 10403094675)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668572) (lf 1026930672914825288) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 16846274592) (lf 3178789) (lf 3178789))) (node (node (lf 120409073885339) (lf 1026906483658752028) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027664485213765386246) (lf 1026930672914726964) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108541542600) (lf 1144034160575987796) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342673) (lf 1130525564072607792) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 16643981364) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 1116998268757737526) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 1103464381204840456) (lf 991349) (lf 991349)) (node (lf 3359103) (lf 891813890416492552) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143286557491204) (lf 105560230330379) (lf 7674701303260138422298) (lf 9740205143286557491204)) (node (lf 1387172460461703188) (lf 139653010145376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449786056728) (lf 900825485704495168) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3227907) (lf 1103475377260806166) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657363) (lf 1035911484024471576) (lf 8560226106682844512324) (lf 86321931657363)) (node (lf 175926222913568) (lf 1035922479141011500) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 9371954905720602493000) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 1103509463061299236) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186381) (lf 837755299711893532) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453641) (lf 7114227764) (lf 44535120453641) (lf 44535120453641)) (node (lf 893005) (lf 1117012562409111638) (lf 893005) (lf 893005)) (node (lf 3408225) (lf 1130517868430622782) (lf 3408225) (lf 3408225))) (node (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 1958097) (lf 5772050486) (lf 1958097) (lf 1958097)) (node (lf 7986667575) (lf 1130507969201946632) (lf 7986667575) (lf 7986667575)) (node (lf 85769020735499) (lf 6272559594774731063308) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 81000834017446539126980612) (lf 123151745466379) (lf 936849888569327652) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 94563771777068) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1144019866924777536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 138004682424342) (lf 3195149) (lf 3195149))) (node (node (lf 1245335) (lf 1026904284635758616) (lf 1245335) (lf 1245335)) (node (lf 13356277955) (lf 9371972904725949218860) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1035940071327055948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 1103496269055787046) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 1035913683047989276) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 1035951066443415604) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317387923504) (lf 1026940568922259546) (lf 202317387923504) (lf 202317387923504)) (node (lf 3391851) (lf 1130517868967493702) (lf 3391851) (lf 3391851))) (node (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1026940568519524406) (lf 15101206729) (lf 15101206729)) (node (lf 1040507) (lf 1130485979237498892) (lf 1040507) (lf 1040507)) (node (lf 94561624227851) (lf 7453178237092054122508) (lf 94561624227851) (lf 94561624227851)))))) (node (node (node (node (node (lf 548869) (lf 94563771711499) (lf 882782497342226444) (lf 548869)) (node (lf 11068532859376786292748) (lf 13422461000) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 1035951066443415606) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130494775330652172) (lf 2056411) (lf 2056411))) (node (node (lf 94568470126724) (lf 119853881704459) (lf 855785095410728998) (lf 94568470126724)) (node (lf 11585104751532957909034) (lf 1116987273641361452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1116998268757917760) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 1130507970409906202) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 1008889885857857560) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 102258474139700) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 981896876067078220) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375425) (lf 138004682555430) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293661) (lf 11543150636) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595131529) (lf 125351439925300) (lf 128106595131529) (lf 128106595131529)) (node (lf 958547) (lf 1117012562409242714) (lf 958547) (lf 958547)) (node (lf 3285391) (lf 134706147934278) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 112155286749195) (lf 828744804740546580) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376054807) (lf 8043645209526441345082) (lf 6376054807) (lf 6376054807)) (node (lf 1941693) (lf 1130485979774369812) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 10200989720) (lf 130854233178160) (lf 3288604689)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940122) (lf 1116998268758081600) (lf 139653010940122) (lf 139653010940122)) (node (lf 3277083) (lf 16443179040) (lf 3277083) (lf 3277083))) (node (node (lf 101165338624136) (lf 10469687324) (lf 101165338624136) (lf 101165338624136)) (node (lf 112713432342661) (lf 981890277923356724) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274569) (lf 123151745466452) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 882802292242808880) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 12482723892) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 102261695397942) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 134701315481638) (lf 2056439) (lf 2056439)) (node (lf 3473785) (lf 130857453920360) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 102261695397899) (lf 855785094336987158) (lf 11074183301)) (node (lf 12886352044) (lf 17046683734) (lf 12886352044) (lf 12886352044)) (node (lf 6510256201) (lf 8486484160886587736122) (lf 6510256201) (lf 6510256201)) (node (lf 9408965512754617893054) (lf 1103492969312894996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 936859785516154954) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 9150503889449974857772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 981894675970048072) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 134702523777060) (lf 3227943) (lf 3227943))) (node (node (lf 981886983818403986) (lf 918820090991263772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13490512067) (lf 981896874993221684) (lf 13490512067) (lf 13490512067)) (node (lf 58830516477995) (lf 1035953265466703956) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178841) (lf 104465953628222) (lf 3178841) (lf 3178841))) (node (node (lf 125355869642884) (lf 13690830902) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 109958276907062) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 137997836353544) (lf 2007269) (lf 2007269)) (node (lf 3506559) (lf 7674728314962298044424) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109961364447364) (lf 1008918473160097803) (lf 104465953177632) (lf 109961364447364)) (node (lf 65424633159703) (lf 15435907174) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002650) (lf 8486421113790339317824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 138001058545686) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 9150449835259330035736) (lf 1071984268622495824) (lf 85771907383428)) (node (lf 141300197695665) (lf 8412697176895033917484) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 1144024264971468872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 1103478676869480486) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 9371810766343270563868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120437257) (lf 125351037157428) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 1144037459110920278) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 138004682752062) (lf 3424613) (lf 3424613))) (node (node (lf 90068884532267570048622602) (lf 126456320278586) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958087) (lf 7114227766) (lf 1958087) (lf 1958087)) (node (lf 2039929) (lf 1103496267042521096) (lf 2039929) (lf 2039929)) (node (lf 12482723851) (lf 7305577262904345001996) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 548883) (lf 1144008871808172043) (lf 7453250294686092181516) (lf 548883)) (node (lf 97318390292621) (lf 125357748158536) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1035953265466703926) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 1130507969470382092) (lf 2105595) (lf 2105595))) (node (node (lf 918828892453707908) (lf 1117015860944044043) (lf 936849888703545382) (lf 918828892453707908)) (node (lf 105016045559979) (lf 900814488306368556) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 8486484164185122619456) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 1130514567479771162) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 1143997876692238360) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128323) (lf 5771804724) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 9371954907919625748556) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506497) (lf 1130512369530224682) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 1144040757645852724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1007715) (lf 1035951066711900256) (lf 1007715) (lf 1007715)) (node (lf 3457393) (lf 1130525565817438282) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 123151745204235) (lf 882786895388737556) (lf 2483134469)) (node (lf 4228259887) (lf 15033172052) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 9150449853951027707962) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975096895) (lf 1103472078591655956) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1543675923) (lf 10201251864) (lf 999903583229689918) (lf 1543675923)) (node (lf 1564735) (lf 8486367059599694495788) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8486421118188385828936) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473693) (lf 138001997414432) (lf 3473693) (lf 3473693))) (node (node (lf 50031738707987) (lf 126454307012636) (lf 50031738707987) (lf 50031738707987)) (node (lf 918844288368394372) (lf 1116998268757737524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032777) (lf 136347495612500) (lf 8121032777) (lf 8121032777)) (node (lf 3375437) (lf 1103492971191943216) (lf 3375437) (lf 3375437))) (node (node (lf 55528894275619) (lf 688180) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 105558753935414) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 138001997799494) (lf 2056419) (lf 2056419)) (node (lf 3375485) (lf 7453115184498247565320) (lf 3375485) (lf 3375485)))) (node (node (node (lf 188423) (lf 918839882200645643) (lf 101165404782618) (lf 188423)) (node (lf 3557187619) (lf 14630600794) (lf 3557187619) (lf 3557187619)) (node (lf 5704851481) (lf 9371972912422530613306) (lf 5704851481) (lf 5704851481)) (node (lf 17249018081) (lf 1103509461987557396) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122323) (lf 1008889885857579032) (lf 130856783380574) (lf 46732801122323)) (node (lf 139650863194298) (lf 1008900880974118956) (lf 139650863194298) (lf 139650863194298)) (node (lf 6913024067) (lf 1144024264971305032) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 1103490771363348516) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 1026906483658768412) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 1117004865827602484) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 1144040757645852756) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 138002266783818) (lf 3440987) (lf 3440987))) (node (node (lf 10847144907794593103878) (lf 15033172022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 981896874993221686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 1130494775062216712) (lf 8121147479) (lf 8121147479)) (node (lf 85765531074571) (lf 7674755336560062316552) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 352267) (lf 5772050443) (lf 999903577189629984) (lf 352267)) (node (lf 136902151184537) (lf 17046683754) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350219) (lf 105558888316992) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 1103490770423824406) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 9371846792941266337816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620096901296) (lf 9371927868729675431980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474179749) (lf 1035940071327039564) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 1130507971215212582) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 85767679016988) (lf 2214846491) (lf 2214846491)) (node (lf 7047094345) (lf 139646433148980) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 1144040757645852758) (lf 17114718439) (lf 17114718439)) (node (lf 3359079) (lf 1103496271069052996) (lf 3359079) (lf 3359079))) (node (node (lf 12483657899) (lf 109964048269376) (lf 12483657899) (lf 12483657899)) (node (lf 5436448841) (lf 123151745466422) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185273) (lf 1103509461182251016) (lf 141303956185273) (lf 141303956185273)) (node (lf 704519) (lf 8559955859918876213260) (lf 704519) (lf 704519))))) (node (node (node (node (lf 1335429) (lf 112155286732811) (lf 882806691430170636) (lf 1335429)) (node (lf 130304007577765) (lf 139651399532616) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933397) (lf 126450951569462) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 1130514566540247052) (lf 2105589) (lf 2105589))) (node (node (lf 9961448981879765155846) (lf 1144039658134208523) (lf 1071971071664193574) (lf 9961448981879765155846)) (node (lf 9224227824150620029098) (lf 981879282806997036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701855) (lf 8486511185782886891584) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326229) (lf 1130531060154433562) (lf 3326229) (lf 3326229))) (node (node (lf 84122774184073) (lf 9371954879332323426328) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042086981) (lf 136347495350324) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 9371972922318135263308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 1130525563669954602) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 864793387331960886) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059)) (node (lf 3391859) (lf 1103503968455868496) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 864793387331960843) (lf 891813891221798932) (lf 4630814725)) (node (lf 1450033) (lf 16643981396) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 102261695610938) (lf 8120885333) (lf 8120885333)) (node (lf 1720444884831944766) (lf 1130496974890811412) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 3422773267) (lf 126454038577176) (lf 936856486981271620) (lf 3422773267)) (node (lf 35738356211759) (lf 900814489111822380) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490641) (lf 109956934828104) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 134705073340448) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 774704901438930972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 109956934729780) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1035947767908483156) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211601) (lf 936845487771353136) (lf 3211601) (lf 3211601))) (node (node (lf 10773132750418740527108) (lf 15301640244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124497688531386380) (lf 1026926274868150326) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 1130480481410842632) (lf 1859763) (lf 1859763)) (node (lf 3473789) (lf 828759097586614280) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9739988966106397196292) (lf 981890277923356683) (lf 7453250302382673575962) (lf 9739988966106397196292)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 8120967193) (lf 900825484228100160) (lf 8120967193) (lf 8120967193)) (node (lf 3162371) (lf 1130488178931875862) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 83568521297944) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 35738356162593) (lf 1144008871808499756) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 9371927884122838220872) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 1130517866685792292) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 7084387479601361141788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 123151745450036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 1008926169741606998) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 1130511271360757822) (lf 3277151) (lf 3277151))) (node (node (lf 15436406946) (lf 16643981366) (lf 15436406946) (lf 15436406946)) (node (lf 1712331) (lf 112157300195382) (lf 1712331) (lf 1712331)) (node (lf 8523800631) (lf 1130500272620437512) (lf 8523800631) (lf 8523800631)) (node (lf 85767678558219) (lf 666609712812425228) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 42334217805837) (lf 125351037141003) (lf 8560081973902582349860) (lf 42334217805837)) (node (lf 16644513944) (lf 900814488306352172) (lf 16644513944) (lf 16644513944)) (node (lf 9224371956933029675210) (lf 1035933474257272896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 1103503964563554326) (lf 3293449) (lf 3293449))) (node (node (lf 10201784466) (lf 9150503878454858579992) (lf 10201784466) (lf 10201784466)) (node (lf 5570601027) (lf 9371954890327439704108) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 981896874993303628) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 1130512369261789222) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 1116978477548601372) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 119853881704500) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047094321) (lf 1008926170412744794) (lf 7047094321) (lf 7047094321)) (node (lf 3228009) (lf 138004682801220) (lf 3228009) (lf 3228009))) (node (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 136347495612470) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1121531563521933496) (lf 1103463281961631756) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 16643981319) (lf 828747003226963980) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 1597603) (lf 125351036878859) (lf 7674755338759085572108) (lf 1597603)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151175) (lf 1144050653250650166) (lf 5839151175) (lf 5839151175)) (node (lf 2007277) (lf 1103509461450686476) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 8412417942723020161048) (lf 891813893100847152) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 1144008871808253996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 8486529200181396406336) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 134701583253536) (lf 3293463) (lf 3293463))) (node (node (lf 84122707067016) (lf 102265050841116) (lf 84122707067016) (lf 84122707067016)) (node (lf 112713432342723) (lf 1144016568389681204) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047274597) (lf 1117004865827848268) (lf 7047274597) (lf 7047274597)) (node (lf 3211591) (lf 134702523875376) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519691862294538) (lf 981886979388424246) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056437) (lf 9372063007504822370404) (lf 2056437) (lf 2056437)) (node (lf 3375481) (lf 134706148016208) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 102260353220619) (lf 828747003898052630) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 15301640278) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510272537) (lf 1008908577555529786) (lf 6510272537) (lf 6510272537)) (node (lf 9445881521099734106334) (lf 1130507970007253012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013707411) (lf 7379472332187444281368) (lf 936857586492899398) (lf 12013707411)) (node (lf 69823216705591) (lf 918828887621337132) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 1035937872303784008) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 1103473179177041956) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736542807803314182) (lf 109958276907060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 1026943867054456916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 1103509463866605616) (lf 3424597) (lf 3424597))) (node (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 918844280247222326) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 1130485978969063432) (lf 958565) (lf 958565)) (node (lf 3383707) (lf 936849886690279432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 1144019866924613643) (lf 7674755346455666966554) (lf 9740205143287027277830)) (node (lf 11363716796102272647188) (lf 126459138850916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 918839882737614912) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 1130496975025029142) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657349) (lf 1116976278525100056) (lf 8560226107782356140102) (lf 86321931657349)) (node (lf 106115691389105) (lf 94565114232876) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 8486529204579442917448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244337) (lf 134706147655716) (lf 3244337) (lf 3244337))) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028807) (lf 136347495596084) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 1144034160575987798) (lf 892973) (lf 892973)) (node (lf 3490145) (lf 1130525565012131902) (lf 3490145) (lf 3490145))) (node (node (lf 58827831877675) (lf 12482936890) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663175) (lf 119852807913526) (lf 1663175) (lf 1663175)) (node (lf 17114800375) (lf 1103489669972656136) (lf 17114800375) (lf 17114800375)) (node (lf 1116978477548142599) (lf 6493920523659648335884) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 95118293049477) (lf 7114244107) (lf 130854233079844) (lf 95118293049477)) (node (lf 34638576115755) (lf 981879282806980652) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956382669815962) (lf 981890277923536960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 137999044313114) (lf 3244301) (lf 3244301))) (node (node (lf 1237138) (lf 83569997938712) (lf 1237138) (lf 1237138)) (node (lf 13624713411) (lf 1035922479409578028) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1117004865827684428) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244351) (lf 1130517866820010022) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 1116978477548617756) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 123152416636980) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317119488048) (lf 9150612001129799385178) (lf 202317119488048) (lf 202317119488048)) (node (lf 3441003) (lf 1103503967784779846) (lf 3441003) (lf 3441003))) (node (node (lf 59926672416805) (lf 12885770304) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556937) (lf 1035947767908483126) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 1130488178260787212) (lf 1007723) (lf 1007723)) (node (lf 837764092583575563) (lf 7674539165976971395084) (lf 837764092583575563) (lf 837764092583575563)))))))
set_option maxRecDepth 524288 in
private def p32580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x270292ec195050607d40f152478c0e1814304924705620ae4625525b8c0e18143048bb3192a0afc61352598932309292bc2fd065d4936026924ca4ab0a0c16352538c26181c302860f24a3130c253524f8142017e026805ea49b00a402b524b9e3607c477051f58c26183c03780711d423c448fa83d7085e12fc78984af10f9471e119822b1e45468627d81d68d970b54122469f809a1a7c3ac86cb039a003400291a08d3f013433b869f238d492630389cca48f181c3028609180a0ad45cf5245a3861a92369c7590da5490e9218e9883e306640f8524385063c6a38cc79d0e3149060cc82248e4f1c14393523f85be091291ec609041e07ba91dc0bb01c91c963928096a473010c1089237833206fa91ac687012d07c6304820d03e148ce8f68188a46316bc2d39206a45f19cc33f522d8506078a915c4090922119a914c06f03c548362de920ca44f459c05e816ca36b18248da52258f821ecc37b5223a3861ada910c3fd0985487e39e87050d05487602380e4a3b708548ed521b8952129a90cc5e90c1a1e843d987b0a42f0d748c2c097230a016290ac0150072484e0b68146a4231854307811d05d5483e05d80faa41b172c2f441458c0e18240a481450c2a184c00d8015017a06fc10a816ca4171f043a6c7b30e991e8e3d287a28d1b1a3404b51fd9d0e461c73446358c1227a43028a6f0c6a0afc4ea46358c1227a43038a4f0c0a29bc2fd8a430baa126431a87c10f661bdc8fe52098b86093412e52078a2e0f9c28c52058baa125431a5203849a096a900c6070c1200940138e0f1c7e02f40ad8146a3ff094c15f8288a3fb0a2412689baa2cb1efc3de91648d231a443d68670a3f7101c8835117a22e370a8fcc2f9002538b605e91669c5338b47148dfb029a37fa714c153029e38a2716ce2d1cfe054470051f78c120b4a760ceb102e239ca702cec11c0a38228facf1107be3c3a8f9c79d0d8d47c672f8e371ba247be08280ee9d8307f40fc8ec0a3db1adc339c79d0ce5478e02891e2a3d7029c74e51e9809e025c8e080f4a3cf02ac04b46f58f7e1bd28f2c0a70146371a702c1f71c09478e01380568cfb1eb433e51078b3618348838794a3c319b431a51df8b7a19b48b251dda1ea1d8a8cdc59b23361d8a8edc043010d07960378051032a47340f286c523b31eb436751d780a247328dec16f029e025c03d87258d0a1eac33d46c38072021a333c6150c2600e401d816a8ccb1c9c04b86670d1d196636186cb0cb2199433787252379475634480968cbf025c34286890cb2197c3378721237b46f402d51d38f3a1c828e8c21103dd473e02880531ded47360ca81cea3970be42178344a393006c0f951c780ae000c07751c5807a448236ec7ad0db9470e3ce869aa3831a6c3ce8688a37f0dfc28a46e18cca1b828dec007067d46ee036806f1d0546e63d58698a36f015c04b9185a30a19ba353c7870d4d46d60cf81f2a33b467436151b382ee03ba8d8c7ab0d8546be0808188a35b0ea41ef83c1077e3e247bb8fa105e60d448d683e11f491c763d5871ca35b014c0bd80970d0a1a2432c865f0e6a1c841fb8491067946ae32c91a98d6a062a8d3c6090c0e05128d2c6092347181416951a181de015c8cfc699233b1eac337519b8f7e1e528ccc0a91f41465e33286caa32b00e403051938f8246463d9877ca31f029c36d518d8d96025c332868ca30f18243039186a31718240f741c18382005c0e35189832a07328c3c0c3029146163d58684a30702ac36dc23f0db6460632c8685012d45fe0a5814d029e3954711917d8082021a8bdcf8907be3e528bcc19703a945de3e2878f8af619ae335878ea2eb18442d7859f007a00fc27b517385fa0d328b8c019003e06fa8b7c03f222945b62e9916b8c6619b63de866d22d31ebc30651678c12181c0a450f78b9643da8acd1590de9068e0d081a30b7545962e586e6a2c71e84372c7b30dc9457630684b322ba1ec28b0c70f05b5457e2eb86348ddf1efc377515d8f661d72373c5fd0c6919a637382db0cd21c2a8adc7bd22b31efc371515784ba44be306912f0dcd4556076826a8f331e642cd473f8f4a1cfa3a5c74b0f7e1aaa8a9c6050bbe19028a8c7bf0e95453e33486f304d51d163df8744a29b182414c829b04aa07b28a5c7a50dcd4526154862aa28f17f431885790f7a1efc3c4419b833606648a05145a282450e0cc81ec8bf3193c2fc4fcba2763f441af8fca853b1824151829ca283182414e513f8c0a193489ec2a70c5544ee1b783591f9944e639191378f0e1a7289ac55b226716fc27591318c1a1d9c897c7a50f6906760cd819d0b7544b624383d0a25719442fc51298bc217da893c01d01cd449624984b2a247121c1ea51218712019288fc5c50bf144762e285df0be9446e2a1853d0bc217d430785baa2330e1c03244b7896e12d431551179bca118c6f65115870a0192889c60d05b21ec43d98708a223122c155862aa21f122c315510d8c020e642ab910b88ca4426306874b220f1efc3d751058c02155c1cc854ca20716f42f484e722031e843b2c7b30ec943fe3008565040a43f630686d70f221eda87dc4870c5543e6300839908d543de2f486330f3e43d63df87bca1e7157c878c23b0b0143be301825305620a1a0edc19f03b543b6300849108121192875c55d076943a61f783f51a19) (ReplayFast.packedGroup 6 0xa0c6248c4b026e15142a3862f255702e405b9106a54705e4003808d00da01341f183dd07ce3e347cc8eff1efa08d404b86870d121eb43ce86a30e423ddc8e5927b1ce93dde302812e800f3ddc9518006a4bb1c7c8fcc7ad0e553dde00383e924ce3ddc1ae877c9eef0fa40368179009a025c34387ad0d461a143d5866f011a3ddc1418137015a000c05a805923f239f27bbc06d02f201340e680969da7013404b86850f5619bc02d80052319001e76980071eb20f9c7b340079da60234036804d02f2001c93380971ed71a1c3d686cf0d4605e4036917b039a49b434387ad0e561a8c0bc808d00da45ec0e6839d05060ea41d583ad026a3ddc7118e13829619ee0228088800f05e4036860907c60f9c7bc8ef7046a025c34286870f561eb433d86a30d9e1cac7b5839d000e49b4787923d03de384c0fa807c9ed708d403683a907560eb47b58e13247a0114787925d01154aa6772923d1c0d3b4e7698f5f1dde05ec7b3808d00da013430283e31eb60be4954812f02594aa638f87210f5a1e743958689073a025c1d682311c1f383c91e8f0c9da701b402681791da6499c04b86870f5a1a8c954928f011a49ea954c6890f3a1c8434387ad0d4605e41ae808d00da013419e800f026e0a0c0e64ed387c605e41f6808d00da013430986070c1e184425f92a9012e08cc11a8ed31e023b9474e923d095e0f4470383ad1a054aa61f186050d0e1a243d6879d0d461c84953812f252549ee07f813382f201b4304801b015a02ec0f9813702660a0c93d52a782f20234036800f05f204dc1418ed2a54b025c8e080f083cf1814304816f05a63aa2046c1e7011a4a8e1f48f66a5433a8491e8e00a53f386c91e8f12a4e73c6c91e8e2283cf079c052924d0119079e04683e103cd486e1b383f683cf079c046877d87ca0fa47c441e7811a1df40f391d187d23e523bed1d1046601b40bc804d012e1a243ce86c70d0e1eb43678283011a123c2fd86050c124a7c77d819503d2078c8e68559099a1524280877d0f661f0431889ec83cf4744119806d02f2013404b86890f3a1c8434387ad0d9e1a143d5873505060234926812d243613ec1d48399075a49cc0f381f507d2022c711529fa3a208cc0368179009a025c34387ad0d9e1a143d5873505060234926921b073207a40ca83e91e0d49361ed83e91f41486e303860506ba486c1fb51d1811a0fa478d91b5055e499c0bc806d009a025c34287ab0cde3b841f28f889dc30d84026860900b600940148e2323a23b820e6c6890f3a1b1c34287ab0cde3c6c8da8f07055e499c02686092496064492681f3039a040400d826501ee39f234fc2650d3d4a6e11782351dd1499602686091dee49947874ed387ba3b4a178d2752525023604682f11f4946b62ee910685e302347b3808d253646b40bd806d05060bc4052928c85e308cc02680970d0a1a243d5879d0e6a1c841ef8f89253e4a34026835d05e14a7e302860913d90bc6303849909260cf41fb82f107520e9a8d6c08d235a3d9e8d28f66a35b4a6c046929f24fe46b294fc0a30132029494583d71e7248f470d51ad811a0abc933929b02f601b402680970d0a1eac33d91aca53b009403e51ad80da181c3048f1b03de07cc0fa801f03320e9c77083a9235a00a403e8e22a537118c0468f94a5333e3430986050c1e182425f8eb1095e3132046c3e307ba023232fc0a30cbd04b602682f902594a4e026812d86ba0cfa046c08d1f1e3e6409691a51ebd04b604683e71f020d7417c80a500da01343028179025a3c5c11991a1812e1a243ce8721067e04be27d8570825b013430491b503e63c040cc823525223b6a046c08d08c6181430483e3253102361ee83e3025e08cc949846302f604b4036804d250a3e3405a80a5012e1a1434386890f561eb43ce87350d461b3c39081311f1a02941f38f7906ba468404681e2a5270f74949529583f22a82949c12d025e08cc1f1806d08c63e34052817b009a025c344879d0e421a1c3d686cf0d461a143d587350cde0f9c7bc835d2342078c0468131015a000c02c91f9820203e28d0c04d031e00440ca833f23423bea046c14b0c2618440fa91f9010e023402283caa3f33e3430986050c2218241e88e1700ee30d424983f6825f118c0bd806d07c63b4c94a412d825a04bc94986050c1247e41698f5ea5270f8c94984630c0a182494cc2d31eb547e6036860905063c5c8da83e303e63c047c7818f033208d476d802923f24a5e1ee8f98a3f3013405280970d0e1eb41f3865b23f23e02949c46325260f8c94ac3e71ef14a4e141812d07ba118c03683e31da701343048eb11e223e3405091b503e60d7477d8199046a3b4c948c09700521a24339805aa51f3e942178e7ca51b0f5c7d0528b9e2e3c4c23183d71e214a2673e8f67016a0a0c09b52879d7a3d9c8bf828303ea04dc00681e28d1f1a3c04b52859cf2118c73952838f3a1972940d2711ecd49fe8da8f1aa4fb3e94231917aa4f73a840a68e36a4f3041407852778176039a93ac4fb03b149ce00b81d6a4e308cc78d526f8ce61ce2936c2330506003c0088137073607a232fc363009a197a935c42f23d12a8616b8283154149a68e3822f1e19499e78382351ecd10b6216842b220d49960f9818f039d498e0508ebca31b46340e747978f661e5c2cd52618c0a18244ec925f856a)) (q (ReplayFast.packedGroup 6 0x1a742179278a39719948da800707d2312c1ee8e1b1d0608cc6244665800e0fa462583e307ba386c30386090cca3bec6d88e8f1f1e08d403791ca8ccb001c1f48c4b0c0e18243328149003607cc7698233239308d47724ed387ba386c6244665800e0fa462583dd1c36181474082350cc90e6e1ee8e1b07363d7400391fd1d0e181c3048149017a38fc08292010c6a01341f183e907ce3d6c7af91c91eb10e6e1ee839b1c3702840528eb48737001c1f48c4b07ce0f8c70d823300de0f7402686070c12025c344879d0d360e6c9218ed31d2202dc8c381491cea02b405e842f24f23932921c0070c0e182474491f78292473600d81d49da7001c02686070c1231247478f8f230e052473980ad017a10bc93c8e488737386c0378233000e0fa4625804d012e1a1c3d6865b07ce0f8c1ee839b239a3b4c7c6439b80de001c31a804d0c0e18247448ef71ef205240ca839b015a02f400980271c89473600383e918960f8c303860918923a3c7c78efb2397461c0a48e73015a3b5e132926a9c370f7476b8e1b236a3c4c0038e83230e397c3038609029202f471b8105004e18d402683e307d20f9c6d88f171d9647261cd8f2b86ba10bc02c833d1dc31c743374e1b9dae001c1f183e907ce386c7658db1189608d47694ed78132029494f4ed380e2001c02680970d121e743908c491d2202dc7bb9187239639d2765c0070c0e18247448daf1e1d386e00386070c123a046d78ee49b63001c30386091d1e3c446d7d1c90291312e0be81811cf2461c7494c498c0a1996097808d809a01c4332812c800f46946258f670c12181c0468c49000e028c0508ea5000e026405092a098970f7400380a50132028c04686070c123ce47ae8c49253d1cae16b8c268db7491c92d41cd85ae496a003c60523ee07347b38007011a0bc630a860f248e0bb492d41cd839a1cac036804d05e2001c36d91b524d2025c34387ad0d9e1a8c6258daf07ba3d726d7c1cd011a01b41418137026a0034058814b03c607d40fc81f707ba393470d8ed7008e021a625d1b507ba3c4a36dc72b00da013436d9267012e1a1434387ab0f5a19bc3518c4b1ece1cac036808d050604dc00180ad009a015c08080f72511312e36d8f670db61cac93382f10c1236c478d472b82f205bc75446db8db60f740e6808d0c0e18246248f5c8db70f7417881cd0c123bfc7898f5d046a07bc0bc86da85e3001c7a28007039a0f7479c41e7850609945cf41cda34a079c0e691b525023d9c0bc806d009a025c34387ad0e561b3c35186850f5619bc8da82f0839b079c0e68f8907ca4ab40f38c4b24ce3d9c3048daf1b6307bc36dc1f500da013404692470db536be036804d012e1a1c3d6872b0d9e1a8c34287ab0cde0bc60f381cd011a04a48bd8f1b248649b417883ef0739312e0038f4503cf181430482d3039a001c046806d009a181c2fd86050c12079c62591b524d20fa41f183e7255a36bc7bc8f811eb24aac7874c4b839a01b4026860507d20f9c9568ef71eb208d404b86890f3a1b1c0978ef7009a473493241e7800e0f9c79541cd83ce36cc0e691b503ce46949408eca85e30234036804d026e000c02d41e78c0a18241f48c4b0c0a182416983e3000e01b4026860505e20f8c0e691b5000e01b402686051e1a3c2c11781e6839b07346d88db382f23d9a6d8c1cd1b6636c40ee8ecb86ba01b402680970d0e1eb435186850f5619bc046812900b6000c7b39243026d36ce8d292669b63073478d806d009a025c34287ab0cde3b820e6c6050c120fa40e68c4b85a64ab20e6c6050c120b4c0e64c49850627820e6c3e306ba001c036804d0c1231240e681f30332312c7778f231d9608b49484c4b800e01b402686052536079a624c3e3000e01b4026860505e3471c0f3d2a3012d0736003806d0c0a3c2c7868ee5045e04bc769400783ce001a05cd2af07ba0f9c7be40078c0a1824169800705e202dc9268fa4816f0fa494b400785e2001c8da808d009a36c49408f6700da013404b86870f5a1b3c35182f1011a181c2fd86050c1207341418c49189604dc317800d017202dc6d98fa107ae078c7ca85590a8e441a6d8c06d0c0e17ec302860907c60f747c68f5d1b624acc78952ab85064aaa0f3c17903cd0bc6302860905a60bc2953d22303193dae30386050c12312c622849518790bc61788f6b02f24ab41f28f589ed74a9c7b38007236a4a9c940806d009a025c7b582f1800e0bc40bc8177256e39a2178d2a71ece001c8da92a7250201b402680970d121e7439086870f5a1a8c04681cd050604dc00782f0a56f075495ac01b01fd4a9e00391b5011a01b402686070bf6181430483e907c60f9c95692a71eb236bc7878f811ef24ace14182332557312462580970a8a151c31786870f5a1a8c9558136a55b05e40bd8f5e83c30fb4309860f095e12fc0f052a787c60fa400391b500da013495692a7012e4ac675482331d414ab61f68007236a0234036804d0c26183c25f92a7012e07842578f5f04663c5a0f0c6070c0a18246228d7b1aee07841608f0ca54f1814951c12f0d121e7439086870f5a1a8c0969293254e3d6a003d1a5000e4a8c7ae83dd1ecd4a8e951800724994a8e00392a324ce4ab2957cf8907b23e82956c17900da013404b86870f5a1a8c04686070bf618143048fa51b663e840e683d71f2a) (ReplayFast.packedGroup 6 0x7d40f881dd0c2a181c2d7860503ce02d413f84630db615c403080650a321c94908838704ca05ac7198ef325523bfc0a883b312d11c96303842717d909fe7cc8f811db638740f4c2f9005e0eb404f807d00264a0c33f41e78c22184c1e886070c0a18249428e751bfa0eb46198d09057e2f3a099c0071bca001c6e78de91b9636dc11a802f075a027c392807c8007000c05b8db31d3102de05b8e8707d2312a05bc3e92559000e00180b71d3204cc0f38f671f2a0cdc13f81e88efb0994783469588c64a141328f0083d30a0c3038609173e118c3be8fa483cf02dc7b380b71f2a04cc05b8e990006079c1ed81e888c3250415c895683d30a0c303860903d209fc5cf41e985060e6c0f4827f9e0e099473e41e98b4e16bc28d86130c2218245d38ba507323c1c7c48b9909fa0f441e58fab007244620f3c1e903cd04ce78d80b7800602dc7438e8f1d060f9c7408e5704ca18d42a385451b4a181c2fd86050c120fa47448e93085e2fe45ce8bed0c5e09fc23040b7800604cc1f382c12376181c1f480b71eb63d647af8e69085e118c51d40b787d20f7414191cf0c26183c25f8185250a02dc05a8efb1ef23e3c7268ed6830b181c3048b9f1ed63c041328e78816f182423192851e023ae405b80b504ca02a45d080970d0e1a243d6879d0d461a6c098818501dd079e00386070c12373c6df8ddd222e079a099cf0d1e223b9472f826507ce397c30383e91e1e3c5c217846317d9000e09980031d3119967af8ea90c26181c30784bf1eba12bc6bb40b99f4a184c30780b883d3169c2d7851b0c26183c7c48fa508c6311c72280b9897e19947d0400382663e5409991bb0d2a0e6c05c83e507b60b047b391cf05063e840018ebd0152025c34387ad0d461b3c943813480070a0c8e78f071d7a065405480970d0e1eb435186cf03c607a40fa839922fe04c400180b1237a39547118041187902e6738833707b23e543078613097e3e9423180b91ece19963038609050619946224e718b5e169c28d83eb07da39147ca8fa50b4e16bc28d846301723d9c623c6070c120a0c6238f0709fa3eaa722c3890a7a45d4032439b800e37ca099c3dd058204cc748839b1cfd04ce1ee869505820fa40998e1b1c9a391475c80a9016d39367c680a91d613916141860f0c2612fc71bc4631ed5386e7ae80a91d5131260038dc7015237a234ac6951e3530f608b80608d2b0f7478982c11d420e6e054813285830b0411982311ddd0b068e48f0c82670f9c8e783e92376025c34387ad0d460b0412283dd0c1e184c1f484bf000e185417581330d2a370a099c00707363d7c6f6811b02650e6e003839b1bba1a5608d8061002a03da1cdc007050604cc08d91171ed504ce00380f7002a04cc030911685831a1c3d686a31e1a3c447418f1708c649ea046c7870d29001e30491a3011a001c7ad83e31ecd001e003808d1d0e181c304814900360b040ea8eee8583001c04691fd058205c475442c185820234791800723fa3a1c3038609029202f471f81051892478c33787ab0d0a08b4038804d012d02361608007011a30f48da865f07c6386c1cb917b0c0e182471b839b0292312405e83d7009a3c6c73e8e551f4201bc0138105242d38de00391871d31386e1f08c4a987b02341f18c3d1c6e4a3261ec3e3073502360469185187936c616b8188987b0234003839b187a312c71b924c987b0b0404692670736181c3048149017a02b400d9187189218240f98c3c88c311848834c498142028c752408d8582001c02686070c120f741f483e71c36312c62491870292006c05e81f30cbe02347bc8e711c8a01c408280970d0a1eac33791e303aa3bda046c2c10c12181c6248149003607cc32f80bd230e001c1f48c4b07ba36c40eb84fb0a1a023232fd1c724d23c2a046c08d1f3a3c4c79c806f0cbd36c63048607058231240a4801b03e602f40569187000e0fa462583dd1c36013494d8db100de025c34287ab0cde39347698efb1ce63cac7244e4d9c363bfc73a8e4d1e5704148f14ed385824a6c00383e918963b4a624c00707d2312c1ee8e1b07ce3a147478e911d1208bc62442c185823d9c79582c1230b3b2c1cd4f2b9e5649341608f2b251a001c62582c124ce181c304839b230e052400d80ad017a07cc9318c3d809a30f46d8c04d00aa36c47728e5f00e2099404b91c123e102361ae80a5009a02346d88e731c9201bc013810523093cae160839b1c6e3b2e303860923ed38de30486070292006c0f980bd015a461c71b817d1cf938de93880a5009a3c6c61ec06f012e1a243ce869b1e0e013473e8e5504ca47ba332c4af1d790e6e0038e9885830f7470d82c11eba001c8fe8e870c0e18240a480bd1c7e0414900804d07c60fa41f38f5b1ebe3d6417c8f2a85830e6c1ee8e1b000e181c302860907c60fa46258ecb0cca3a4405b8f8d230e05240388e75015a10bc6af8c3d058238da765c00707d2312c1f383dd1c36013430386091d963a240378233230e052404b8e71015a02f43448e450f3a041434d80ef2486099477b4665800e0fa462583e307360f7470d86070c0a18243328db11d1e3e3c0378233230e052473980ad085e357c61e8e37857e47a2332c665236a001c1f48c4b07ba386c02686070c12472c8c38149003602b405e81d709f604b4046872304661e1c78b8e5f1c6e))) (q (q (ReplayFast.packedGroup 6 0x1a243d6879d0d461b3c390926d0ae246d41f381e309f614340c2834f00c9061619f8f7d0aee3e12097d1b504fe0fa41cd40b7825e02dc001839b24a646d430a8611048245e40c2822683c3466475e412f87d202de00191b523764ab405b8f5b1ebe118c7b38f5f1d5246d41ee83e71eba386c7ac81e1095e014c04b868b0f0e1d5c211849a816f000c8da80b71e220a0c7ca8f8f1d62184c303860f0c120f7425f8f8d253212bc6228499187d02de00180b7073646d430a861122f204bc0c28281844e09020c2c5af0b4e00e4032838906fe14540ec412f9f4a02e478d40b7800646d41ee812f048a46d41ee828107ce078c05b8184850308cc9588f171e26118c0f040b78c1e184c25f91b505023e6405b8f12850346d40548ea1016e3ae20f1c60f0c2612fc30480531e1e3e047be8eaf050612bc4214185a55a46d48dd80970d0e1eb436786850f561cd430a917907ba46d48dd86130c2209040fa822700e600e48ca806524220d3c0b381d50112063c1d4922d253e3a8478b84af07ed04be0038dd105060612001c12f00060fa474c4003800604bc743860f0c2a0bb4740929b1d0a39fc0538e8f00e205cc02880970d0a1eac35a82d703c60f7474c41e39d2639fc05380071b863a3c31a86130c0e183c3088e91097e12bc645818d07320404631919507a104be09780031eb6078c7b341f18bae441a0f1ceef07d2078a0f3c03d00c9078e1ee8ea902de01b479180a700a208b47af80970d161e1c3ab84630c1e36b430986070bf618143048f5d097e19942578c451af6126c2ea86330f7a1f043df87b30f5e1bdc0f18287049a2dc20f1c5450c1904ce3028133056a2f6a0e6c283026a3af416b8c32826b181c30481f1184d04be0978f95000604bc09a8f45039a3af494d8f0705ae05e403680510c1249340f781f523050736001812f039a183c30a82ed15463ae20e6c60f0c2a0bb47d28463039904d6001812f253605e40368f45026a0e6c0f383db07ca473c78d82831f42479c34387ad0d9e078c0ca8f0683c700e4309861103c607d404583cb223215dc7d541e7800604bc307861505da3d143088609044a3c6c34a813507b6000c0978f451e360654028929b02f201b40f387ad0d0e25a47d041e7850601b436781e303f2388a09ac003025e183c30a82ed18620bc4395827f253604d405c8f00825f079c30481ef03ea000c94d817900da04bc77d8f311d62014416b918e825f000c0f3860903e6063c1f4860f0c2a0bb43098607187a0f741f384bf239e04bc77f8e9d05023c02097c06d02f24a6c5cf86890f3a1b1c302812f039d30f630986070c0a183c3048ea51e7a118c1ee84bf1e7212bc6458c45056a35ea34ace9d252a381a178c6951e02118c1784c318c1e185400182ed1dca1a541f541e78006079c78882831e62185430782ed1d620b5c1f489638c0e18246138605186249647c741e787ba079a380c68b012d1a56028860f0c2a000c176929b02f201b413f872b0072258c61982f108c63ae416b80a7012e1a2c3c3870124aa1a544ab8f5098673cf4551c4630db5258e307861505da0fb47858ea1251607324abc11b00c11cae30a86130c22182411281690e560a0c4ab896308c63ae494a8e1c92c7181c3048c2715460b5c0fc8e0092af181c3048ea51c1a3cf40a7846312b51cae3038f0b1c123a8478b814f05ae118c4b1427f800e181c3048dd11bae371c88b82830e55079e0f38ee50506000c77486150c0e183c30482ed1d3a0b5c613846307d23c020f3c00304fe4a6c30a860f05da079c1f4813580a205e403683eb050606545cf86870f5a1a8c36781e303ea1b0c4ab814b026a04c405a9284973f25a479c8eb5014e025a4b4c097015602a475249578c2a184c36181670e4b02ec08b80f887d7183c30984bf0c0e3c2c7508f171e260a0616b8463095e322a0f3c60f0c2a000c17686130c220f440b483e90c2a184411286130c0e183c30484bf05020a0c0f3846312b630cc6228c27154601dc0c38e008503183c30984bf1e1638247508f171e260eb416b84af18c509fe0038dd105060fa40c241e985d6091205cc4630171079e3048e1d1d723e640a783ad12b106163078613097e001c3038609222e37b46f48dc7095e3112099c6070c122e9c5cf8399173102de1418e36800702dc74c80b71ece02dc001923d03ba061419b83e507b204cc7ca86110c260f440f38f0704ca181c7d0927324fa0eb45e74185816e000c099818507b63e5430481ef03ea07cc8e7818f03ba01b473e8fa124e6492c7c480b503d1061605b8f950c12000c0f980b70736169c2d7851b07d6391409980170b3e181c2fd86050c1e09fc34a806507fa0fe40c285f105020afc6c48d851abe34246c58d3d0b9a13342ab85bd080a441a13fc60703e22fb49478f8883e3118c7d241338c12000c95a81f2816f182400181f3247a184c30883dd07a20fa41f380b71d263a247438e8f1d023a446ff92b5075a395c132842f179902de00183e707d21844309923d07ba0f4430481f303ba181c05b8f5b1eba383c7af8f59256a0eb42318e69085e33da05bc06d016e0f74001860903de07d40f9923d03e2473c1f48133256a09fc77d8e731ef23e3470b8f8f046a099405a842f013e47a213fc3e90b4e473c03686110c2648f41ee83d10c1207cc0c7801703de) (ReplayFast.packedGroup 6 0x1ace38986b28e071d843af46ff8ec21d4a37bc7610e811b763b087328d631d8435846db8f221e0236bc7910ee91b3e3c887308d931e443b446618f7e1982363c7bf0ef51b063df876e8d7f1c143ad46b98e0a1cf2351c7050e351a763ac87788d371d6436046998f0e1d5a34ac7870e911a2e3c386b88cb71eb432d46898f5a1c5a343c7ad0d7d18363dd860c8d0b1ee430646678f621832332c7b70c19198e3da860c8b371e6c2cd46618f2a166a009c6630025197e33080128cbb1974009465b8cb6004a32bc6570025071e050804d038d191e05a804f236519162e192028c87180491546418bfa48122fcc5c50bf118fe2e291288c6b171489544f38b8e13ca2fdc6050c8d17de30286448beb181432042998c120a622f9c6050c7d17c630286428b3f17142f844798c0e11e223dc60708f511f6303847c88ef181c23b44f18b8e13c227cc5c709f113d62e384f489ef171c27b447f8b8a17ca216c5c50bed10862e285f4853f182414f429b8c120a6a14bc609052d0fae303847e825f0e5c0974007800e3792178c0071bad0b060038dd08503001c6e7427f800e371a133c0071b7d098e0038dc283d3001c6ee41e38c9618aa0f0c5670c55074e08a818a839b040490741c7a466015a0b2c7910dad058e0b2862902c5062601c8956830b1b7436741478ad60f2a0a2d1c30dfd04d63ac8702825f469400140ef892a2b6205cc7050e59025e01e80608007000c04b812f230e181c3048149017a048409a40b780d602740fe802f00f1025e0c280b70006461c0948007012e47f46ee8f5b1e46051471691a71d5238fc0818eef045a001c6ee8171017216bc2d3814b00ca03bc7ae911507120dfc7ab8f651eb2146420d84fd085234aa077c0a700e2479c25891ab0d09025e00191870172183c30a80b705da001c04b8de51df63cc47608eb11ce605147168265014e0b5c09a8e49038e040434c87ab175e1ad420d818d1eda12c488a8f8c812f000c05b85a70c1e18541768147026a04040a2859f00ca025c1c485f104e5025e8c380b9253601c404b817d0312461c05c86070c12469c0a4814b015a03ba0c4c071173d03be0be86850d121eac3ce86b50d3603bc1328ee91d3a47ac6d84097a30e39647318173014e0b5c04b86850f561ad40c4814b234d051e038929b230e02e400386070c12373c6eb91e51b7e371c132817d05ae025c34286890f561e7435a869b038e36ec05e814704e2052c8d741c7815e040c07740b7816e0616765800282f3006c8b34133803a0cca097c0071bb502de00180b71eb6001c6ee81450c2a184c303860900c204bc91e81f30036051c0b6811d1e9104be0038ddd028a01840388ea9025247f40b88eef230e02e431a82c11e1a15142a38f6707ba386c04b86890f3a1a6c7a4810102e2001c6ee8dad0bf6047471f80af01de03c413182670842441a05bc003016e051430a86130c0e1824030812f247a07cc00d814702da4844122412f800604bc93386150c1e04cc0f441458076185430986070c124852099c0b7026a16bc2d9813302f206a408091870b62051401c8065222a0dfc1858021015a02e473e877d02fa03bc34e87870d923c1c8c48f1a82f302dc09a811d0b3e16bc308803d238a445427886150c26181c30481c5038e006c10a9212826702dc09a8101023a461c7ca8e7d02fa39540f080af017201c473e80970d121e7434d877d01dd04be1ee8003230e02dc09486350c2a184c30386110c1204bc91e81f307a2005c00d8061028e05b4908811d0db63d3c1cc8e67030a04ca097c0030c2a183c097817903d106161328eec826704cc5d64179848a02dc09a811d02020f748c380b905aa05e477d8ec11d6239347398f8d1c92099405784b1254e03ba0bcc0b7028a090401c8065026a04741ee81290c6a461c30285712462469c1c3808502f206141cc924904ca3bfc1d58ef2830b183c30984c3138e099477f8e331de6106c67684b11d3905e63078613098639d472c8e271cda12c420d83ab19d9051630a8611050104d630a86130c0e18240309195002a00ec909412f828a000a05cc04f00a2396a05bd187000e373c6f28dc71b7e08d40b982651be601c402880070c120f7462480970d121e743638f7703a6063c0ca81f31ba1000e05b8e8f000646d474c83e71d120be47438e83046646ec1ee80b91d223a5c1ad8e7f00a618140b980a9234102e6302850d0ae102de00191b5237602dc05c8f5b1ece0f74754816f1e46029c8da865f07ce3d6402980970d161e1c3ab8f0d1b5a183c30986070bf618247ae83e9097e3d7c23184af0cca311424d85450a8e0a1421640b98c1e185405b82ed000646d405c8f311d623c4416b828323a2258a05cc003016e183c30a82ed025e05e405c927f0506061409a812f050606148da86150b3e181c2d786050c224454032838909e207340e1822101160ffc25341c3832e071209ac615236a1844112859f0b5e4454032838909e204d430a8611044a18247a28ebd1c0a2a8209ac197038502e600180b702f246d4307861505da02e430986070c0a494205cc3eb01720a0c79e8eb905ae04d20bcc3dd02f1061630986070c22182401d80390cce00fc71483d312b625741cc895882f3000c1f380b70c1e1854176812f02f246d432f91bb0c0a0fa439583eb03c630f401c8b9f0d0e)) (q (ReplayFast.packedGroup 6 0x1daa724c4f309e2012c72451158aca01dc880c6650d9e0eea72ac55b099239542a450f789261192394c76f0e5143ae2668548a0530aac2b5808504493f2e1908329004104ce00a81329f4b0ae416d4fa185d208dc2bd4f5b8b863d6a3c6c7170f1911fe328847e9f3b198c8a5825a9f33123c2594f958a6a13c27c7c5db099a441a7c6c253057e0a1a7c4c4c70b7e441a7c2c3ff09853e0687a86329efb032c20e4f7989160f427bbd02d2052053c7f04f6d89ce3dae36486e89ecb092c068825c9ebf092c12e4f5d819605aa72bce570c193d6e89786449eb313242734f57873211927a8c5dd22a91d0e37687428a0f141c2dd4f4f8cca19ac2bc428d8ab2077c146854b1e931b6c37c478f8f1e19927a2c6650d92139279ec6db0a953ce66f9854a9e631994335857c9e57180c33342878c060a1a791d14f0f853c6e2ae86848f531bb43d44f13849a455a787c49308cd3c3639087c29e1719ac3324f078c520bba780c7650cce163c27347a98f5217a277fca3114320c4c50342038b861b94333820304c13bee2fe855922d90a1e2ac81df22d21bd414341a5834a069c2dd468d80de08ac3464ef7832e075a779c08b05560222777c235030247520dbc191036d3ba6107808a9dcb174c3194edb8ab639d276bd1650f3d3b4e20384669d9744042f44ec1899213a275ec3ad07563f9275cc23b22253ad62bd8eb18cd61e9a1a1d20b08cd0b1e1ae82c706853abe01283ad00f53aa6203910c9d4b48bc03c47b5806a1ed2348c36b0836016434880d8819303240a44ea1809e4a9274ec177026249140784e97832607ec9144185845608fc0c29228811f13dc2b38569011d3a4e06180fe9d230a4c1654e898a963a1e15781dd052d3a1637f87c70ea21b6c2a48e838b1218c2385d14b0e153a06245808502d939fe4de8529136d39f61fa91469cf30f6c2614e75898e139a739c6c10ec539c63b284e69cdb122425e40e98ca218aa071c0e9002a038a734c55b22d1399e15782ea9cc717043324e5b8ca2396613784209caf1acc0ab4e5589ca1c5c3bf43358b861992196c32d00320cd2726c6650cd61602724c2ff065d39162cf85a909e538fe12586ed04b538de37b86849bb715546ed446d893211b2719c2b5051538b62fe855d0cc5375e2ae8dd69c5315648b486c70a9909ae12582b904d5389e33286db0a9d0c062da84f309e2012c180832e9c3b121470e4e238d8e1cba70ec13d08f1386e26c80209c2f124c2344e0f87e238362ae83b69c13136426b80209c0f01c40378e058aa61532700c2a30c5537fe11d82069bfb035c0ab4df38db619926f6c6f50d5537a68b4824d0dea0a326f2c6cf0ea13776126828c9baf01c40358dd69bb701c40378dca9baf0fc41db4dd1846e0bb26e7c06d00d6061c0aa4dcb8992153a6e3c40708d5370e14982d29b7f1b3c3574dbb8c4e18a41e54db7890611f26d9c047038936c633e871e9b5b0be41b18da5867e0b1e770805a845f08bc16b82c69b0b171c0e24d2b8056028c1b6805a826b08bc16b868d026a0b1a625c09d075e00c403e4c47891205b2622c039011130fe0618140898315ac1e944bb8982186c25d4c3d807e4462619c09f00620ecc03e4c3180820392181c02900b5088e181832e843308641114c27880e11925cfc1f503811e6601280568e63011c3cc873085cb0b943154aa380b22a86917807a92d312c41fb496385e60cf24aec0bb01fd256e126828692b319148ac828692af0ecc03d4843803e07123dfc25b0dca1c2416c47a58962062a10ec4ef0f49086e10e821b0c551ef637a91688f771a241d4831a8f7312b4213818b244603c207ac42f01e91ede8c091a88f6b106c06c47b3833606fa046c08d0cbd1ec6339805a8f5f198437147ad85e60cfa111c3c70115087e1118627043d1eae2ad86668f4b0bf41bc83308f3b18f4168479ba26213a23ccc01b01cd1e56339805e8f2313bc0e04787878a022a3c0c2fd06611df6306877b8e0a0b6a181c303060216ea3bcc63b05a11dde324911c8eeb19b43184773807601823b7c6dd0d091da600c91268ecf01448c647618bfa47823afc09b2379196602986588eb701bc9164759814a486a3abc48f23e91d4e2fe91de8e9317f487b47418a3a3f2a39ec06b2539079611881e48e67180c8ff4731808e06fa396c5fd22bd1cae1b8913a80b7013402d4057809a015a02ec04d00b9016602680588a9b17fc2a6454f8bfe153a2a5c5ff0a9515262ff854888db180423644698c0211a2232c60108c913a62df84e8826301b4098407d80d601f209bc06d026d0d060298340867f014c19f407980d601e219ec05306790d1602983448687014c1a141d180a207420e7c051039d03d602780f481e3013c07840f3809e03ca1cec071073901ee035807a8e530fc4875425f8b86097a12ec5c304b909862e18260883b170420e425b8b86096a1cfc071073d17a62de85e88c6317f431842878c060a1a235c60108d5119e3008466851b180c146428b8c060a2a144c603051118ce2fe86328c6f17f431b44eb8b7e13aa272c5bf09c9139e2df84e68e431e943cc471b8f4a1dca379c7a50de51c5e3d287668ccf1ecc33346d58f661b5232ec79d0cb91c4e3ce87768d271e7434946578f56195a388c7ab0e511c1638987108dfb1c4c37e46ed8e261bb236cc7130db1) (q (ReplayFast.packedGroup 6 0x4c562198d6aa627032c74053118bae4c3e15c8632a61b1bfc3e38630a61719342f952fb8bfe13342e6879725f53c4e30185c31e251dae20e86f70ed54a2694485850b0e153c49e846aa51345a4713915125114c268848dc6834f069c0cc84f2a5cb2d549728b5c999710dc2268ccaa60f1124982c4371ac54c0e1928f94a6030c3427852ff8186050a97ec6691ebd17de16485f6a5f71e842f452e5a5ca2d828f7c6670cc61e848a591ef0bd14be62ca8e26a5ef12646b152f5830e0562979c4c70a3e156c7a242e78a660b9a978ce3708394bbe09482af0e4209248c752eda3224bae3c58578a5d30fd42bc52e78ba618c2972d12b16ad35ce6a984331ae54b8e24984951a494aa622592a8a1cb124c1fa90e4a5c310f42298cb6a5bf101c87b470b81ae1c2a96ec49923751d06958843516c91cae3a0872a8e17061c7af870b05b94b6e87a8e98a5b300640e246598cb204922fbc64d0bed03a62e280e8a5af092c7c752d58672140a969c19909ed4b461fa8ce6a59f0ffc25c52cd888e10cc66552cb864e0f52964c6ed1ebd4b1e5c9864116d54b1670292c38db61f1431952c1865606f427b4df38bfa37ca95fc5bd0b822d7a95ed14b1ebd4aee0d58260a57314a433387a124194ade2198d709c4f17fc7134df39c0a154c6f952b58b7e4a7a65ecd29087632f2959ccc1087634b262cc44708663162958c44708662cda2fbc3e30bed4abe1be851b0a754ab62ef85f0a55702f40734ccd888e11242198ccca553111c21988eaa54f041448092a5887a23e2951c19903894a8675d8fa3095e3e6a75bc4ab09623ada94fc5ff0aaa4a7a6f4c6031bd14a7e2648e269caf170406b8e56a53b156c6cd529b88924a662198b6ca52f10147c752958ab6154c5c351bd8a3e46f23d8c0a50f611ee60ba87b8a4c7174c2814eef80a23bba0e9c0a103a50b1e05282c680fb1554931402f805e01f2900c361240104de0bd81369d0b154c74241b7805206da4abc09f12ad3a7605a8e9c88db10242365291823a09c23adc2330eb51d262de8748a50f121494351df8916477a760c5551d814a3e2a990ea9db7147c76d4e9985721cb239ec0990e793a3e03680711d1e0f8c74c51f58c9247d2946c03900c9454e3249152a517022c00b81eca51316542355287827a11ea942c13d250711e42dc91409bbb01b40378ddca503055c06b8878a4ff17f4332527d8bfa1804444527b80e221fc8768886a4db49b43f252798b86180c332526da4da1fd2939c6250c3212f2936c55100e201bc936854ca4e314cc2cf526d8aa217fc2e18df2a1fb43f41034e298bfe38a2935c5d50c6149a616485f4a4cf006c00a81c48023028c008465981fa2574093401180221962932c04701cd498e18b8ec0a4b3154c2ae855b1a253ec62af8ad29137227444d844d114504160828fb1020a042c7d951eb8a5649626cbc52b0a4e14bc6cb4741a3d61d02106d141041a4512395d1eb0e563f428f5c36123d5496e50792598a5e298a92ac317062a2812671c51f0a5614a46714cdf99c2149466f40e1807602ec08b80e0a4a71374010439d85ea0eac1ce525185a60b441509140a49b067c0f6524b8a1a076248cc919125a06cc48d4c9ba49631cc21b8c9aa49710cc21e8c7aa49318cc3e186f30e3609a42cb8504a48f10e421f84451a8549162b084e4a487092c883523d891605b28d0c1912341465e8cb81ce88eb11d40a15233837e13da346d2290da61a32918c20f048148b634d81b8a45705fc21780f08d3f08ec16e436d86da3da20bec17d0d3d488e2ad860ca4370a940b35217875e01ea03ec1fd00f90b9e26a84f085cb0b9c172521583be43ba909c2b91dc948463768260a40b48147de836b216548161b083531f75458e2f4916304b93f161af83691f89480e1b08371217d48061b5837521b1475e11891d6a3ff172c906879f23fb43d43184ed79dae48328fbcfbd06b23efa7e6cfcd06a63f228fac5df0b3d47c60858171031904be3d48f5e800f04bc00351ef8b1a09728f5c37106ea437a8f3c72323a644dc8ea800901e14796264855509cd478e26a84f28ebf01b43af469f846a1a7a8f0c5cb0c61477e2b5808507a9474617c839ca3971b9412d4da58366158c2754011802200146d251af854a46ba344c31b0d1219c28e4c339206d36c66d8807aa38f15a431547bf84961efa8e0c7af04b546f676d902d9ed6096a813c10b1f6104160828109021e409a082d02d020a41028ddc2b90e5a46d616c91b38e0a1f22740c2ab1d0146be242813d02cd46ae242862aa353135428c51a3802e0752117c173045d468611687668cb319640e751998b6a16e40d4518f85460a628c6c2f306a60cf23d8c3f70f621ce28c4c03900c5068e0d181d4a21f0a94887413788c604da8c2c3090b7545fe0248332818f031c07f517b872e11ea4b9c6650db6152249ec6db0ea10a36095828c913f24f48bd889f01aa25ca8bdc0d101ae23f249ec8d1127a034c5ac51758e9605528b3c609054218aa8b2c5e30be544f6329913c872b0e441ec8394a2bf00ec03351598b2e097a8aac4c909c912fe24484bea257154c249912b0b2a162c8a7c5492277464c318512b8926154c74290f6a253165420c84e8a24f16fc88091330cce07f43c58580a23b189c31281692233059c020808a9f2b13547ca51178dba) (ReplayFast.packedGroup 6 0x350a07dc2a501f604f4091848b0ace0e841f283e9199a36dc1918325065616ac2da85b9082200848a0924d034e146c2a04ccd87b60e841e541238ace4d8494340fb81f60c94082c123199a4b840824639834e434a229d425052d0b860918ccd08a624049238d2e8247048c9ae82e08247349c6a18441197503ee07d856702450b8666d84351ac9048e91993f10ace0a9409185ad0c724b4c14b40fb8ace03ec91993030bca048e2458567264a50e4040940b21a50416697843b198503ee07d8567246503ee082812327e219542458567054a4c94040918925a6434ca12801b052e039407d82e1199a4a9a082c5672466048c9f886550916159c15293250102462496990d3284a006c14b80fb01ca41bc1708105122950e615285b50b72104c27b81392289048e2b381232467007c00c84d72465048e9f886550ace122c992808127e20a94869942500364b4c07f829722820b840ad928d024550de5c9849316ed50d62ef82c928220fa48a9543387c20f8c9ac54318c0217fc5bb542f8ba2173c587542d89222db2a15d42b16f612445b7542b892a124c5b1542996e22d945a48b7f17064f9e1cc93e6a84f15945a6541da84a0a62475d41f0b8650748ab445388ae10f422988eaa83b1664125941ca1a70a94a12802102724e9a837d06f088a1164664506f91da1104483506da0da434c258906ea0db12b4255906ca84b095412b8020a84717442e78bb0a2af170c8ab542184762c02a0fc6010bfe361aa0ecc0317ee2f6460d941b89224432a0cc6010bfe3242992d32507a5505e5628af31aee326411d860122255056164914ca827173c2e88beea823193416485f0a81f45a48a890f8a81b0e6487b540b8b8e182412a84d90b7550261cc912aa7ab154c9ea5407892a49aaa02c4cd1d123b92a01c5530abe2baa9ebc55327ad5006a0085570ab22b1aa00cb010aca347a9ffc58b055e152c23393fd83ba4dda9fdc53308592b162a98ac4a7f3125463f53f782520a628dad1b50c654fd624c926aa7e70e648828f5d0a9207741578595053604a487c4c6398c64c445e8535f89e24d7c27c52bb81964aea9b1d0f525cd2f7e5ef823b26664d8a981c56726054fc62e38567221d4fbe98882b923694fb60d5935317f14fae28e857aa1ef17fc8b491510cca1b6c2498e1721ee04a42ca858b0a9e1d849f4c1dd27414f9e20484991d0a1192994c40926513d762a485890c6536262fe86011b1108262e186630cca452c0b2825f041201cc7ae53e584ba4f8e0658166a7c3111c67350e58abe111c55d4c5d995232448728c5ca7771c2416e4159830e4eec0ac53df8d860e3a9eec23b0af94f6e065812902cd4f6624292852516159c9b053d78abe2c029eac55f1605353669c93c91a994f4e1528c0927a34e7c0b35133836644ca9e7c1fd04c14f3615787bf18114f2e17f83a6958b15742af8ac4a793124c97353598c924d629e3c55f0ab62be29e2c5cb0ba230729e1c23b278306cc3df520da41a472e88187a10b2e472a9dfc58d20594ef62b08684a69706cc9a553bb8b861ab4359914b0c1a164c12e532389264c8a9dcc2b90c814ede0d98998a76b2bb49aa8c02a2b3452c8ac53b39806324c15c8d8aa763124c74c53af83664e6a9d6c1b313414eae24c84931ac94ea62ff8662a74f07b48a053a58b5a0a629d1c12927430abc14d50d786de0da41af90d6a73f032c7af539d9eda09828b0c6b122c1468605391a0a737170c9a553998572444a6a3c5c31a8e4dcc5685397a1d6464c77252d3a5a607b29cac5c30ccd4e4e0d98a30a72343b4697538f83660ae43df538da1da34c2765c5551d9645529c5c4091a5d4e268768b52a70f43ac8c992e6a70b10146ae5383836626329c0d13122a94dfe5ed92d71a394df626485ff0b82490c54c52d389b24b4a887c609221d4dee2e09108a6df4544363936ea6f315643425129a252441a97ec18725f94dde094829aa6eb14749b9c1b3265d4dc62ce85a10a294dbe8758b7525be2df29a8c5ff26a14db612585db0cc1386e27c84f30656386a9b5d35317cd4da698b8d3ea6cf3dac13047138e2647529b2c43d16a54d8e8da9310a6c30a94241813d08f216d42dc914509ee0f040b4535f8b6e45129aec437089a33229add2b71b214d662ef85f289d340b42745357886e2fc2290c5cd0a4107c612581f0a6ab06cc9a9c24b04b54d4618b85570b821a14331929f0dba1c5c1dc81fb00f94a1624282a5250946161839184a4234844306534f886e11246b04ac38aaa2b0a53cc5590aae29e2945d28b054a4d3609e8168a69738fc3064d139a26158c2b08ac49a272be42b28d12958715642ab8ac2a693010c0445347887a25ba9a2c1870ef933a621e8ce8a687326c6405341886e2d9299fc43319fd4bf615c92fca67b0c5c06b86850b22097437b933b8b32107299cc5570aaa345226fc30909bd4cde0d5825a8a4314842f445918dd61bb437b860d0b22107298ad3151b191dee3bd87c8a66b092c2049106a6672f7c15c8d3ca66310dc4bd532f8bfe13242aa932da262139a4b9c5ff099215544b94e018c123802995c5e10a354ca624c8464a64f175424c8760a64b0f5c1ea5323892a3562990c77f0e2e455298fc64925594c7600e801901c94c6e2028720a57317f495c53198b8a193c3155317887a34a26e5c5551b95))))) (q (q (q (ReplayFast.packedGroup 6 0x478411d93eaa56f2bcc6c98c99047647842fe855f0a3a1e3a8f0c567054a4d7c195935c9ccf266411d89f8881704d41528129027a502c8f0865127e22b0420592b70ca204a42e186670d0a1f0437f93d919f22fec12585d725f2399c31952f984de455c06a891099f3170c34286ff19f14ade2e186850dfe4be2205d40b0b86102a8f0c13d281604a42e191e115821a1437f92b725f24e449ec4cf9880e43e4233849919f14f66687943b1af54e462e186670f824f4c2e186850dfe199c3e0840721f2318a97ccd3319da43e42048d26a56f170ca058ac108171a1437f8d411aee364c203840aa3c304f4a0585c3026a4fc451792b70aa6199c30686850f161f0436c86ff23c24be49c893d399164c445fd53918b8604f4a0582a50ace154c34286ff0c1a1b6433387c10f164a9c0948dc7072e4e445da85d726c218cc27982af24914e46245931127222a62744c23b1d114be62e1940b0d0a1bfc331873f0cce1e2c0948d45080e371c1cb92f8a3c304f4953848b0252327457b8d7b04764d848f08dc6a7a3122c9c8c23b26c23a2297cc48b0ace147429c85ef0af20fb41e583d1061a056c946841d024e035445952b7891604f4953940b0252170c6bb8af31932101c9b0823b0abe199c30686850f161b6437f846b23c30e5c744c55f0ace15f42bd83ed0a3a0f4427980730356082a6a2cae5191608ec29985ef048e223e2b890a6911b1e2c3c4919121ea18c431b85891d1104d607d8135106b2d7c94d8b80826b03ec09a856588924d9209ac88d01f703ec098813d054a4adca0a8e49091e15946a293e50b862b1413e888f0cce1f0409a8833086635d2419c5d70c6104d633387c10f162f6460f8833153a20d41f8915d0c6e15f40b9823d0269223e9f28be9111e35526a2d3e50b862b146058d95111f175c3ba456582624adc724848f01f61594152813d282a2b1424284490b86223c2ff86670cc61f048a591e127a22faa447cd5317ce17f497c456582620a9409e92b7282a0a940988485027a03ec562888f0b8641bc724848f1a8a17fc33386630f421f048a591e1181a092c2e885650bd2096c226825504ae14740d58cdd1f9613d26a2c5c31b2617f4331914b27a5223e098813d256e170c07d8ac5054a3504a0a85ff1c923514247888ea56f03ec1528131027a4e44a0093e3090a4f6495b85ff08664be45fb52b781f60a94098813d27224f8c24292b727b350046a893d917d150b6168914ca7cb17f42ff8da2a7c74e4407d94010b8604c409e8485054a36442ff866322964f446055391826203ec9c88449158a04f424282a5087a34b49ec8bdca72303ec1528131090a2b1409e9391086e358c5f793d98bfe4be612592f8a7230a94098813d159e31cc5f0823b0496453409e8485054a0abc16c87090dca4f929c4c2af22994be69f191569c9304f424293d908f52d8e247928686033924180847c91d70a6c0ee854a826304c44758b6316f11e9e3d386d70a092d8e5aa843716c523ae09888eb16be03ec5a78b81257e101c5c8942d221923ae07d8131257e2234a1888eb08924bdea138b4307321a1437f938891d711245ae488fa2d243d48f0488da6822d5a389cb7f1692509ca1884d38d0a45a437f90f50d8e4fca0fdd14526be095412b8fca826303ec0fd813114a1109638985308263507ca0085c30d0a1b74269840726b604c45138399221a12ac1da841b11d506b612591568263507c269935b080e170ca00866322961a1437f814b04fa3434447888d15ea44346059353049606c40d691571aca109409844d3a83e170ca0086850dfe350c6a88cf307324e420fdc1fb09a63a762248a2c9c4f186427c44d39a6610dc6ab41fb81f604140fd844909a521d60d584f490e7135427a44d3a60a2b0450f843728262b6c2e18601086e1a1437f840721f201b4331914b22d21bbc0a5827d08a23a745f7824b220e096c8ab826d09a606c402881309007123c2f84657875a15f22b2c2a50b86198c3d185e922ae1474065943f2289134621b8cf8881b3bec2668e8888174bdc23341fb829615940fd8a19146a0e6422b85c30c02198c8a5827d09a220144018a93049617449a991570066195c2ca840b081a389c06c81930119195e2e186010cc6452c9a9803304961a1437f924309a604c2268c3990b86180433187a3229645a436386850dfe1b74268824b0ba2096c2f481ab25f2147418684f5098a1522268c3990b86180434286ff21da2f720fdc5650c02170c1a7814b09c209f443a8873159e350467683990d0a198c36e86ff22962f8412585d104ba096c0d881ad02621654205840d1c4e195c0fd8715063a0ee2098c601221a1c8487c817b09a202c409852f987320ed41dc84ab03f64be4232413182621a9c32f4565a88615942ab8ad2a88733c42ac8abea8834424769543f8c4a059aa13ca79284e2a12a1ecb4316aa4b965ae839925c950ee20390f8a873005c00f832ea81718042ff8d76a28b41bc8a284f29b1317fc6c44f0f880e3c3a560d40b0aae1564560540b9a161594579536189b2135c869535d854a41bc2b384f109e60c8c0cd90d2a5c33ec45ab92e916693ec62a98fb0a5a718042ff8d38a54f122c2b3808106564c92924d237037e095414b52338bae49226a6cd4d1aa541be2db84d9274d3336152829904aa434a0d3cd79080e) (ReplayFast.packedGroup 6 0x315c21d8c6e847b081c09a81230c924fc429c851d158a170c31c85ff0cce1e2c11e885507e2111c21990f11571215656286670f160fc42c087798476264a31cd2cd2565125e11d899682d701140b544259a5a10fc47f423d860226420fdc3990b8617fc8b486c721d5048e1528123047a121409e91e1223a07ea11ec123040e04d4475863909f613542f08779047a294c27d84d50bc208f42e18d89158a1a1437f860d0dda0a9421283990e5243b418693ed09e910965ed8c630252333211ecd890b862b148b486c70cce1f043c585e709c22b045ea8e0717be0d3c5e78aad1766318442a85d710660fc431984970af215f4161823d08492f7e33387c10f162f3c2238c5a979f4c4454b8c77179d2f565668bdf18e12b062e18ac50d0a1bfc33387c1054a325c62a463991d6362409182070b8618e4562866722d21e2c3638bd50f66342c2e18ac50d0a1bfc30686ed054a101c5ff8d1d18322b04a1d4bff8b8645a43638c5f04962ffa62fd1690d8e3e3c5ffc47f17b52f562e18d89158a45a436386670f820a945ea8bff0ba61334319854b055e077414d812918bd319e7e584f097ff2ffc9888c8e97ab43dc249839925ce319c74c8bd49a1734245778c771929340e87b84931e1e0e649738cee8c73048c9538cd9064650942b392a70c720a9467cc2d1052d3366953856718b933363218d01287634c262fc5c30d0a1bfc33387c118aa317c666824b2622323c94b8c7e999b2ffc5f68c91892a4b9a62fcacd1a6e31c49998efa98ab43dc78784930732317c74c8bca91d7362409182070b8604d44758779158a199c3c58c910b861a1437f86670f82178426a8c55192f04a4639c5c30c1a1bb41528c730c32167a639d14509e6092499b4779826a178426a82a50ace4fc495384f309e20c8c8699249032e1de428b48eb9b12170c4758ac50cce1834342878b0f821bb437f8d4d18e632466548b0318ee3482639c2a519222bc4560c12920de318a475c567254e47840948ac118e623aa560cac11f6132465628f0f1a0e32445758c7787e24f72639c32518bb4d8427848eb9b12199c342878b0f821bfc6a68c5d1e1e339c6d0852711d531766c18c9119aa2bac293830098ab31547878c9118024ee46ad4c559a7231e49d88be6982f1034603c5b908170f8423e4123826a102c09185390a3a081c2ff85c3158a199c3c5857907e20fd462a830115691ece67a8d3d1a9e11fe1cc928e88170a942b3840b027a41bc23f87b309ee0c8ca12840c88ff122c0408168881b0b4414c440b88164a9c2b382a520de1ecc27b832305a23332205c207254e04d42b381230a6614741528129081616dc12a81bf09ee0c8ca12440b8aa617fc2e1840b0d0a1bfc20689a31e1e265a206c5ff0b86199c3c5840d0602280a206c5ff22d21b1c34286ff081a3c3c526440b8b86264c2ff86670f16102c1808c7c881717fc8b486c70cce1e2c2068c77060308ec2bd4123826a091c29985390a3a081c2e18123158a10041808e49091e305c2fe92d119522c0c11d8f36860304d429c812308022b14299851d040e170c6c486670f1623ac3e0840b0ae2301c578848f05723172091c1350a6614e410385c327e217bc180847f0246123c64b8c730abe267a64bc5fd27c131ce29985390a3a305e333878b0f8223ac603c83325ce305a23fc207026a14cc9f885ef0602159c29c851d0b860a946c492a708fe04a483787b309ee0c8c66682af08164394333440b8f82102c5758ab116064ec454d440b8f821e2c2058af10bae18ca578cc012792305a23fc5c308fe2b069ea94031e1e124c37f87c70abe4b9c57f447f9b12199c342878b0dfe11fc475c40b160511fe7878a4e88174b448798ca8860315c41238c7915a608ec8534207826a081ca1a8135040e47d432493f11582170c28e8a591cce17fc3c7420794ba0a9409a840b040e19449f88af114b217f456085c30cce1a148b487c10dfe1b1c60393f311d617f42e191690d8e1a1437f86670f820c045fd824b0bae4be4319847f055e4e92603c2a5026a102c103865127e229642fe85c31582199c3e08ced17a2175c4198633091e0abc724829b1a06077467c84631be52bc609a85390a3a17f4103865127e22b042e186670f1615e450f83ef1419081e152840b20de170c09a8af11582081c64e8d0f1b262bdc2ff86670c1a1e2c3768c07181a318e125935304ba06ac065943f09e5301e28e853921e60fbc66e420795e22b0420585c3054a17f410386670d0a45a43e086ff0d8e301c475ce49091e18c431b8589055e23aa603c2a51582318c9f993d2860333b49f98d3283f741bc0fd8300840f17f45788ac10816170c09a8af31a163264333860d0cc61f0436c873f0476301c1038e49091e3a64604420795e6326411d8d411a162b04152906f0b8635dc2038c7303ba43fc10381ab00e613cc27a8625061a3df40b54c738b860a6c1579416980f147429c8e4d07de3362578c40b0b864adc2ff85530cce1e2c5788c9d26ba2bda578c1350b86102c95b85ff0aa6199c3e08af10246123c97391e10a6618c42eb8c0695e3102c8f092a7026a102c2e192b70bfe0a9424585670aa6199c3c58c730cc61cfc30686d90f824fc483785330f6613dc6a2830d0646101c20e8ccd01960abc0b58ee50782325c7448af098e7154c5678c7326bb)) (q (ReplayFast.packedGroup 6 0x171432482a50c1223e44748741149d29fe15286090e822dda474c4470bfe1704331914b0e2e23a418b8a79919a45523a0c4850e8123e62e0860111f2111c5e38abb26962cfa47cc447080e18042e086850cc61b748a588e9062e0e6488684ab076923a655a8bbf26aa2cca469c0d50359090ea1a85c50c9203a4152860923ea147429b856d0c5612144698a4f11d22d5456682431a6923b612591bc91d3170409a89b311da292c2ff88e891a747d428e88d3146a180409a84ed11f2170c6a381fb11d923e65a18b5914f60fc42df885491a718048fa851d026a170446988f90cc61c5c51283f11c9a29e457c823b194129e618b8da509ca131c57f48f9826a2d345c38a85062e0fc489348d3880e1704300864923ea147409a88d311da0e6447c8667221a1c2424792ad055e12b416d48f98b8223e45db92d7193d23e62e0831726e6455455787630d8e4a3a476c99126e62882469c5c10c0226b44d488e911a62a0a474c5c1062e4e023a0c56d0c551c36204941a89db31d45928aa9048716fc9b941359586344a091c609274e450400d801f0826069207dc167186205a2074c0fb04862d5c1218123027a03ec09a84ed1c9203a45b0848f23c21474299853925c22d6c9b1878889db2d4c21d888d166908f611e8cb7087e23a2121c123027a03ec2e08243026a2dfc54084ed01d22e0c9f891e10ca214cc5888b2916fa0ae477d44ed911a1d0459d44d389a6332421c88ec848703ec121843316d5090e091813d01f617fc09a824327e219448f0851d0a7213b2121c135024603ec074888d256103a6152813d090a392460b8135090a182415280e9027a4472098c5ff26f1048e091824327e2192409846d98cd61c32121c12301f62b1409a943104862dfc5b88b4916ae101c2e0943515021924594823b0db1090ea1a9431158a090c5a68a8516ba2cb41f8823b0b823934466c51d23e9090ea199431119a2d545928a7b168608ec1cc92f704863cb2469c3f110a92336a188ac5135a17041f88447119a21544468a76919b2c84446c53923e91b66333910d0e12123c16c82af2559081e11d89f2824703ec1038b7f02461b641038131024614e407d8ac5286e2d7444687b30896234a446c0fb16ba17045c98d89165a199c3e08e991629081e07d820716e2048c36c820702622b140918d8901f614e45aa8b470b820fc444687b308962332446ca7f10aa2c9a389c23b13ed081e09186d9040e03ec1528b571706170438942078246081c36cc325254e159c098853918b9081e10380fb16c203ec2e0840716a250ac886420781f650f46c485c1080e29e42499169221a43d44198b0a824704c407d82070a3a14cc36c865127e22b14a1e812316922dfc5b88b8316760e641f7936f0f1215e2091c88d1366048c223940916651b6610385330a3a362407d86d916fe2ca45ab8a810aa6170421246d9848e15c46c486d9164a3ec453d8b3507ea08ec7a08e4c8db31b64446c447167d1b666c484ed888e170453b8b210ab210967858300840f362407d8425040e4a9c2768b7f16522d5c5408b710aa617048f091690cce183409491510f161b646e3839727a113b62128207254e0a9466c832301f613b453d8b5d166a2d845aa8b251f620fd411d8493284a22342be44ed884a081c6c480fb0b8213b453f8b39164e500c475c3f510ab08ec79844ed888e170407d8a7716822cfc8f08559092604a4a204207840e03ec5a4820701f62d0c10380fb168e170410384251b1203eca138b511646124c8b490f51d322c2a103c0fb054a081a269c435089e241a11ec43b08aa23e2103c3a91b12509c1038b8316fe2d5c5b885c109a5081e11e92e50752509c2238207167d109607d865127e2109459d874116ad10962128b33088e2d0a212c23d084a111c97244259682502459f423d96aa111c59c42078732170487b8123888e2d0207dc2a501f6048c11e8207027a12147248425274e486c00b801b0f660392212c485027a301a103c0fb024650d407d81230ca24fc411e820709da2b1442a87b3084921566c485c322d243d432888eb0b3e17242f08d7310aa092c57848eb8866356a276cd8909da081c2e182a50aae45a487a91510d8e23ac516839927e64e32475c8eb073243b496f8a4691d728eca038a5289db03ec091823d040e50d432893f11b1213b46908cf117ae341c2eb824b158a215624984070b860a94883876122d2131415791511e1e04a49d28c728f6709bc31a44ed8ca24fc45628d890b860a948b490f50d8e2154276812911d61ecc5e592e3106523ae56285c31b1245a487a88eb158233dc6488d0495830a9483785c322d243d42498c730b9218c2475c5c317b6342468e824b080e317a42ac6510bc2167a276cd89158a170c34286ff0cce1f042768a1d0b861a1437f86670f82101c681937e89db33d46818cea847b04d4091865127e2081c2e182a50c12147429c8533080208f4242813d01d250542768e49091e23ac152813d282a2b1456085ff10a92b0656283f11e9e17f47b88ce70622354a475c5c3158a23ac2ff86670f823d3c1fa8cb525ce32ba475cd2119622f5c2eb8e7c847b19449f885390a3a50d456285c31b12199c3c587c1047a170c6c488558cce1e2c31cc3f10af108f69748cad196a2efc2498832824704d409191f5040e04d429c823d18b2) (q (ReplayFast.packedGroup 6 0x2a6a468cb67087e234207dc0ef0ca2102c2d584111cb20a9409e848501f52a6e7868832912b19043968bf48e1b09bc175454790662b3218fc4c70f2d0ade55391930c6d03be18f80e9056e03bc09a81231b12151c386889526462a6c55885c328122e1a558c2a50cce50343e08e9918212a6e09a8cfb169617542e1876105722f4a44acd171b3a35b45c584090922170c886470d9b02356499185d516e6170c3b082b917f9151e6508ca318ca5024646430b84920a62077c0e9056e04d4091831f1b120c2c2a380ee8b17124c14b9141055e04a43b0858b08cd151e2df82a50a8e124c3868aab15be17543b082b915351c362a384930b7e0a9411d8aab0cce45a43e091511d322f5c58a81b321fe07745fa8643274619022a3c5bf0a8e2b24581870d15c5151e2df860d0dda151c44a8b9303664d4c60e48958b7e45a48a8839921da4d44698454796a206cc9a98bda81df03a4091831f056e0c2c09a8d890a8e16fc44a80ef15b122562df86670f82215498883f1159a125467b4547912a2bba185c135054a16fc6c48ab1156a0c2c2df8aab0a8e3212558cc6d191232543868ca8856f03a453d82b691d7124c2e0866711d61f047414aab8b7e199c8b487c122a21b1c546c493099218dc9ff863091d7124c33391690f82454436386371e1e152c15793fc912b16fc6c48b7b0366183471f8c04856f2a34074831f0246362415b812915562ac4074932302463624475889516cd2ac60749323024636246ac8b730baa170c3ba4aab9ada360432186ff0d0a170c5c54a8d856e04a4091831f1b122aac55885bf0246362456080ef15fa23ac3368a8c95fb03bc2df8ad98a8e2b62560c5bf0246362456084930cce45a43e0915108ce162c3184ac1824616fc2458d890cce1f045608e99159b49ac5f64ac18b7e362433281650d9208ec24a942b1ab606cc1058ec112e6215424bc073061a0e5c24b4ab18b7e2ad4185916922a2190c7878c6e861719b41854aab8b7e0adc0948123063e36245558ae3068e2bba555c5bf1b12198c8b4914b22a22aac5bd864316dd2aae0d99353180a190c5fc4a8d9d322a52475c5d5261a190a185d26b18fd0ade0748a7b01d20c7c0918d8911d60adc991830b112b170c99187750ef317542eb8bf08a8f17543ba430b96ce175431887c10ef2199a15bc3a91b12328c5c58d9d15fa22546b68d810b861244204916922a2119c2328c150b86199c3848663229608ec2ee924326a63ae416e854703620adc3af830a91d703a44758123063e2b3458585bf054a122c6c48ac1055e0a6414d824903ba2a3415c86650db62be45538a9a951b16fc55a8af9151a2aac5568ab10bae2c3a560c123063e2b342df8ac1063e03bc3b08b338baa175c54a40ef892603ba560cac116152c9e74c8b21a2b64d4a560c1b3054a122c6c4816701962b02585c2a527122c2a587c4c9106610247864b0b95fe50ac2df876095ff17542eb8b0e959b048c18f8acd157d2be60d98208959b0a942458d8902ce032c5664af1841601cc0b44acd958206cc0d68a9e958316fc9084abf96de10cc5b04905892612544824ab589264fe2557d2c3154f13242a54a7f847646ea18fc31f14fb04f4152840b0b724504242928a8817121409e840b1c3929ee2a993c69487133452f48eb8aaa4f1a276c5ff27010c7e09182a5027a090c2dc840c861708ec87e4243827a0e846db4123a86a03a42e282430c92443c09188f90616154418f89fb09da266c32485c5221e15442e188eb0b86334c30088cd08490c7e18f8a43131e10ec4ca4a43847606cc2e18a4307ea14ac2c08a7d1c99290e53c81b30b861834376935313890c7e18f941914850c2ea18855106162cac59e8a8307ea21543bcc5c116b10c2e1858a7f0ef229ea53fca7f0b7e50c42124a7f8a5626aa47cc13d11f129f63c5858f1ce129e630085ff19a929de12581b3205a3d6218fc31f1551290e2e181b30cc6452c38b825b0b2e092c273852b17551de62238a7689db18042ff8d7c892f0fb41e6431f888e2a9a185cb21088e2c92098c66509923cf2091c2430c921714887855101d204c4091813d025247d428e85c3064e0abc185831f149e180434286ff0c86290a18fc5c30bfe0c7c88986850c1a1bfc382849705b612b4769431f863e26342ff85c326e61a1464186ff0c850c7e2e18aad26e63232185c5c325a60c2c63c8eb915a50c2e27685c30ef2444a091c5df0b8a048a098c9bb048619242e2910f0aa203a41858129027a17fc19382af026217044d989a9063e0d1e884864282632d645aa8b5314f616fc32186ff02610c9e324915307d24ab218fceb914f90c2e2e282430bbe048e47c812304ae0954a19830b063e0c9c010430b87f216dc2dc848b079a0204a1283470615048e152812291f3122c25283a108f523a66e3893d0a9113a60d98f9c848713a4474824301d232f23a0c25b0a3a3db2274c8e9048603a409a88f919822abc53f8a790b1e164c678831309d203a430486490b8a0a943a044e995d606cc2744a798b7e29e253fc6490b8a03a453f4aaf8b7e18045ae8a798cc6452c56981b326d523e647480e9026a2abc47c83130bfe16fc331871714f12abe12188e90b7e2cd48fa9375156d23e62ff85bf0cc6452c5a18bcb26aa2afa1dac399076923a612180e911d2111c50748e9826a) (ReplayFast.packedGroup 6 0x1124518468d80fa03a40778a628adb487c1fb44978a52158c2df866722d24cbc3c586c70af607dc5534347a6422a9a0d3c19504561a3203ec497054a01f4a0a813d068e502c2df81a7282615b46b18b6517de355c2aa84c90e87092c8fd456d80fa0d1c1529415027a125c21b81a7a81616fc07780e91b2235945c081a7181629ec2648894892f0a9403e9415027a0d1ca0585bf01de35046a18acf1a4e34cc5f084c92826102424b8b56868f15b4224856d00fa0a94a0a813d025216fc07780e9283e4a6c53d834715c24d2c5fb4347880a507c2df874309920d1c6c347438cc61a1456486ff0c86300a2b6c07d054a505409e85bf0e8215b49b292d30e8210f42df8acb26962f722b6c2a5282a04f496980ef0e8634ba03ec07d01de15b43c487bf260a17fc2aa85bf0cc610dc8a58adb26aa2fba3dfc07d01de15b49a0878981de296a2b6cd411a862b3c5ab8d270e82234203ec0e914f615b4224856d0b7e03bc03e941f2532198c8a58717086635c457081b3040b3b0420d826080fb1e242b680ef054a04f494d807d18362c04a10824b03661efc102825a80fb03bc2b6929b0b7e17fc264866322961c5c03e81b315c22afc54e407d81de15b403e935311f22f623c4c56d089215b42df80ef190e329c59784050bfe1554264866315922ef23a0c5630aaa2b4a2b6c0ef0ada1e243a048d18366132429485cf22051e262df843d16a634b4565852926e51d062df82a51a5e2b546a88b5f0ac617fc0d9874304761d023a1c129027a0d1c69d474197d21efc9a98205855e1ba414d816503ba08122b6cc9b18dd0e862288437120d0c7e3a1841c84171d048fa40ef841603bc0748a5484873e043c4420b81de16fc1058af30ac62dfc0d988d11812092c121831f28163e7218fc6510b8a03a4242856d22cd090e077820b16fe302457981b30ac6090ca05824b0b7e3e72121c0ef0416350410580ef11a23024152813d282a364c2eb85fd16fe092c2df8d63048610142da85b905324504157924d07424a1c24783e907ca1cb499587c1063e363a468c0ef04162bcc5bf8c9911a229f46c98d770366358c24c8b27181129f6077820b19322bcc11d8b7f036630243df82af064d234653e80ef041604f464c8af316fe06cc152823b048616e49e682988dab0abc185449783660ade12591c0841703bc51e80ef056e082c2ff84c9286a125c36a85bf0baa102424c88d10c621f0c56489ce91a303bc4da46d5899215542ff8b711aae2fec2ea824b0b7e441c2028d32892f16fc6bd88d115ed0c2e2ea840909320d0c373420b81de0c2c15b84c90aaa17fc2df8aab092e082c5728adb15320ae4993420b81de0adc18585bf0bfe1554264820b155650a40d9823b150615542ff85bf273625cc1cc8bd0892f35ec5588af6841703bc18582b7091613242ff85bf1536082c5408af715ca2b6c54c840926222b243e1420b84762a0c5588ab50366082c98893f517dd082e26485550f821f143b286d5232219ac760820b0a92125c2be4ab596224b745b24ab1899217fc2df88d1981a359c4688b8295072dc45fd8a8327812a6e2ff8c9d191632045948bb50baa102424c8a9a955732746458c8116522ed42ea933495072fec15c8d7a91a306cc12584090f5f17743d793528f6719843b18f58861703bc2df85ff0aaa132415b830b0f662a045728a9915b6101c44acac90cc51ece07785550bfe16fc8fa851d26e61094594430b8b7e34cc5ab8d2717c20c2c20487798bba092c3d7470d810248f2185cacf26aa2f8215bc485027a13242aa85ff0b7e03bc2e280e9054a0c2c328941522ce102c2b684030b720a648a082af03ba0e84943848f056e2a9c6068d6717062b243bf430b827a0a94185942c8a8f1c5c76d430b890a171407482a50c12192431588f90ad9048e33387c10bae1cb488382af061503ee0d989a281df03bc32881230b8a03a4152854701f61c343d985c30ef235f46b4889515991de615280e901de151c07d81230e1a1ecc3bc8d890b8a194446885c326461dd2468c551221e2b0a3d9c779264619445418b8711a2156413782eb16b20abc2e087608e1b35b42198d4a8a8f03bc0748ab10f662ad432885c50a8e1c3444ac551221e344a386c5470bfa16fc32882a50cce198c3e0914b1556124c44a82af159a34b4225870d12152b362fe86670f82124c44a82af22d24544321812922992aae600935515d5151e2df85fd0aaa199c3e082a5155628ec24a8546956b04f4152840b0b7245040ee8299055e03bc2e28651090a459c2a887b30bfa2ac42df86670f82190455a8adf17ea2b060d9824b04112ad6152813d0b7e17f42e28651090a459c2a891690d8e45040ee8aa68f672ac4077812301d203ec1528d8914f635cc2df866502ca45a48a886630ca213243d98ac1156a09bc1778237159a101c769910d025210cc5718d010366122c5784acd9a622fac2048ac8956b2ad4203844b121e2384564c24b0bba1c8255acd31087e240a3d9c4c90b7e198c55a8ac109222b8c9b9851d0f652b066af8c051a7a2afe12585dd26352ad655a8491121e112c6984ab59abe10cc69e4ab1824603a45588ab528562bfc2fe85bf14f61dd255ac0ef15622bfc07482a5027a102c2dc8299055e1714328848522ce15442df856d07424a1c24787609563048c55f4a9b8496)))) (q (q (ReplayFast.packedGroup 6 0xafc5d748e785720ad45d448e58de61f0a471c489263102fe05f80c10b7523462e588d09187122c26048c196424c4245fc2b51dc91ece7998e4c8f13104423c4753856a269a3a4c9b1086e26ba3a1c9f3086e27d22c5c9cb086e2722296cb09057e2c6a24bc52d092e113c21a890e8a5b34c44818443198903be0778c7a84f309e421b827908a2239224bcccf087223ba074c0e900fa122432987b288b306cc9ce44158f1210dc228890a84f331bc22288e283e30f8489640ef990e10e447340e981d229ec07785bf00fa09e422c81f125722c0a0f8c5bf0bfe1324296858b092e14a42e5844d099217fc2df87531d96123c20a84bb07fe07c224bca75092e29ca2c5ca89153e2bbc2e887428a5b2b5c5548a93092f14a4296445981de2a3a13cc0e914f603bc03e8a8f092e24f4226827908b2162c59f848f07fe12ea22cd3c514f611622c5ca7f165909e66c48278892f17fc24b452d85721d22274c273024111662948aaa8883110455c8459118511062208445117d03be03e864b09123e1425e82b70b1612842ff80ef09d2113421b8bc3275e2cda274c4e90a5a11045a98a7717b913a62748b348f7f1efc21b845111851efe565844511811e26696844511fd162e2c5844d086e2ae22c5cacb08822ada15bcccb1982110469640ef81de113421b8cc681df34942208cb881d329ec07787bf151e2a6c26493e50b7e0a94546858b0f120adc124824b183e03a45fb4a8da7ca16fc5b68b79151a2e5412480e8951f0a9409e942c83e307c45474ab5862a13b23dfc7bf00f92ac656a8ae10872231a555c1b324192a6e60d8ca71b460ae45808b9118364f0c6534a99873233fa542c405147529fe5c98a8514fe2c5253ec5fd0bfe354a201c31708051e266498aed18064ecc9e142b78b7e0adc0918663220e452c4688a7d1609162e9f28ad51aa22fa463d858b1aaa13243c442b79aba101415b458ba83e34bc56a8d5117d234ec204858a951b507c2df8b7917222db458b8123099246b2541c1b3132524f663c8d5315a62d745f3823b271d13a626485ff196e2f0420484e891f31d9497548eb8bae0ae411d91b491a317542eb8bf68e6f47e439b47798bc21de23dfc64f09121ece1fd84c28f5f13242df81b304961eca3bcc64f0c6314dc2cf43438baa126420483430c611d3e3278f848e830ae48b6458b899213a62df858a88070c5465942b78b7e300c3bc93b481df03bc03e425f8912130a091c407271503be32583fb094612fa074c499056d01f603e80e9024603bc3df8d8c840b24f487c412381d201f4091934f262d01f603e8a5904be048c03e87af0aaa08145678a9915ca1744203937c840b15542ff8205275e2f8212fc9b500fb097c03e812308922d743a08be71aa62b4c2fe93ae84bf100c091825f04921d3c2aa85ff0b7e13a23d7c8f904bd1a362a4893d08d1136e2ff940e88cf4efc273440b89b6494a15bc4090d0a4c9c37f82af27ee119a102c5550bfe16fc0d9866322961c5c102425f84be048c51784371479097e1528123056e100c21e868d04be124c56f85cb0c0216fc2b1840a8d1b048c20182b7054a097c249868d0e9d1d4e29491fe8d1b172c2aa86010b7e102e0d987610cc61a14157914b0dfe0a6412d81290b32119a201c12301de1d4a15bc1231d3a048c12f85cb0bfa16fc152813d08160a648a084030d1a10f4224874f17ba34b40d984c9056d1a3609e80e914f607743464753887a4a6c5a9468d855e1214346474f887a1124565468d8c5a17f42df86670cca1d4c3e086db091e4b1c8bd8dca8b1706cc12587ae84f330749d78b9284bf048c224807d147108260808278824701f407780e9054a4f940918d9f1b1a2bec6a48d9b0ab2170410485b90cce1f0412f8c131c3a123c4194209824603bc074807d27ca367c6c68d490b82366c57d8559054a199c3e0820904bf23ac6bf4209854a04f414c82af0c8235aa091c0ef00fa4f94468812315ea2e040d9939b1815048e07788d10d1a16fc03e93e5054a08245828a871602132409185b9153a102c57684071502162a091c0ef160a4f94152812315da101c249825f02523c3c3a78a9d1503092c2eb872084bf0a6454e82af0496175c786872c824703bc58293e5054a04f454e840b15c2100c24a812284131a3403e8209049216e407788d10b7e4f9412f84e901de23442df93e5054a2e4458b84c90bae102c5bc84070e42162e3a7877f0f862a3212fc2490b7e4f942748b9484131a3407788d10b7e01f49f282a504122a0412f8d870926199c8b487c122a23c3c094829918360abc396425f899203bc4688a810b7e4f941528a83036618348b486650dda4544364813103ba162c601824b0bae44a412f41318b7e04c2541c0ef25352a062df93e5172a06cc30686ed26a6307a104c8d10b7e4f94152813d090a0a648a082af03ba2a045418b91183606cc1044a83854a04f48a081dd05320abc24288d10b7e4a643338af9253e1f042c6839716c61b9a540cb951582307a53ecb9526aa307a47cc5b9081523462b1855516010826242813d0bae092c15282090ec207742479282912b20cc8c9854a8d1b03bc03e93e50d1a2d7a3c4c1b30b7e4d5412585d7164e1b8c330848f08063872346cad503661d049cd8be880fb01f407487890d1a1efe69f84371ac11e2634680e900fa) (ReplayFast.packedGroup 6 0x33ee21484231ced33de2138916921739bc721890b122d32262e282731ea51e06022878098fb3a8457e800f06792e8615a82b9174130ee5f58c3b056231f2621cc4317f20ac46444cf593524e0c4fd4ceb807e0192673c0492475336606b933b22ad136e2ab84da99ab0ddc2784cd38aa6333606b9156999712240f140ab81562e9a5facbf51d3125ce2df8972998b15ac8884cc18abe3ae265ed0670212411a65cc2bf0ec132de0a7818a996b159c70d4cb18ace13c262ac4d518a932b62ff85570ccd078e30281e299530f541e8830d072e3952128c2a304a207ac2294251804204fca0e40cd84a2033412e4ca7862e027264bcdef192e3e6a652d22f0e79317e62f8b5e99170d741b38c8a993f035c48e4c8b99163e0a64bc35d1f052e1629485251709317e18b8b4e980302940518f3483a306440e847a98ba21ea49a94917922e26c2421c04b10860cc248bcc5f0196245c08f8c971d26300264dd3b714a9325e5158c9581ae249a275c5610776445c2754c918b2e096a631c9930b8e4e4a48bcc5f0202318c31086171456106c6488c951ea63dcc08d916f1cf6130c7cd8afb02e212c48e186b7122e1e9264acc6318be28ac20d8c910202188430b8c93070e0e247a58f6f0986046c2588e6b15f605c45b291c301ae1adc3d24c938b8e17142a14c918c42185c2e28ebb1d560e1c8b784c302091d1e38e874688cf156c2334c8f9dc22d1a618c563186132368cd84e499173dcc0258780990f08b47a14c858322320e11681ce99033adc6408eb28e2b1c7438a4c81895a12c47cb4c7b87820cca63cc391072631de1e2867a98eb0ddc1be8f7298e7027c5a383ad1b6131c62638f4495f3029457c44ed8aaa13b2637c98101ae350a3c0c5c70f0131964bb80d5127d318e2e385c5148a31862948a3e921311444844c5f8b8a22bc51584511489317620d8a2a922f2d9406b8d26921710a42138f7e920b241448589168d1b155c1cc868c98b718cc8ee91e496df2dbc9474c598bfe13245844c578562180c8894b1b846e2c6a4acc24d12b131565bd851a986306cc2334c2f87320e9c86d4c2d83d60a72611c6010cc530762b484f29837149c96a424f849e097260bc04d014608ac3804c098c4a189c0b44c07803e005c152845297ff065c6d94bed8072022a5f3cbff17ce2fb227cc56709f1301628f85d3228d3006311862102cd2ffe0a98bec9773329461682bf17711a2601582f5075e1a245fec09900b52fee2b883e90be119b62ff855317f61b6c2a48f5d0b0a19b25fdc7c50cca160c3194bf5a3663e920a8cbf502a205348034bf59ff2054c8284bf1a056053c8174beda00a05347fb4be782a2413a5efcbdf14c6147c5344be194c64eb44de4b29965216025efc5290a4a297a5eac02900b12f4608a902680f3009403c4bcf816a03c25e3c2a902d12f0e0cf850d03ad2efe8d3826297670be419f4baf804a01625d5c5d10b9e2f0a5d3c19303ee06125cec1031fc12e4e8b784c29723422c13290ac97171a8c3414b87807a07140df8b818ad213c25bfc64f09851e9605487a496fb135429984f296f7067c0ea4b77807603924b4c35912d12ac6027805104d9119e558858908cd2ac68e585e88f7f1efc5584b73855e1e2c7d04b6f875615e25b5c1810586460a5b3cee523ba3b6a5b1c513072106c60d886449637132436486db1636139a5aed2ed0a912d5e327859e96ab50740618020802308b40084b518aa615745124b4d8bae3c8c3964b4b8ac2347a32fc2f5006e197a555c17f084e2aaa5a4c42923192d1e17c833c95470dac1d78aa2968712b40ba81d29683030c23a4691804e1a4207ac17f01e92cfe20d8318967b0fc48ae4803855e200a59dc0a300b52ce62ea8f230c811ca62ae8728966f0a9414c4b3581ae3d7a2fbc5f708ed0a261268288965b44c49224b299d6217a2593c603049a1982590c253056209a258dcaa7035607741104b15890e4b3a57dc10315f5230e04288c28e9f121c3a74aa78aaa2a9a588c653097d2c3e2b592c0813b15548aa402f813a00ba585c64f1cd904ee242813a95b715a456d4b098b86490a581c5ff1f1d2bf602791e6879f178493843cd879e18941e64afb82e22aaa57cc36700560162002c057000a073a101caf90403182c100820327752be633386630e12452c9e782dc95ef16fc7804af381ae4822578c049065d2bbe2a9855d1a3d2bae249872c95cb00fc0334ae3891e12f256fc3a700052b6e26c81bb09e52a6e54d8caa95b3008409c941c959b09345664ad383ba256a567c61d02d92b3615a828895970f6c23d478985622c6209dc13b0f112b0e55f862a92af00c44ab4ac1818603e254ccd5d153235c255fd22702d12ae617f8020956f0e9c26b82ff09ed2aae05780f094ff29fc5434aa9a756357424a8d788cd319a412d4a9f8b864afa135c5d704d52a6e62982b1183d2a4e15a82da94e7048c9c28d3a91cf239c5394a8f856a2e9a501c02700b127b64ec89ed0562280a546ca7524be270a544c24d050d29fe58e81df17211e1e022878694ef16f497d4a7585720afc4ed4a73985e0afc5de4907a5c6241a13cc2b50dce489414540ef84f203ba49ec0851ef1244e2e18de892230ad415c8b9c920f349c24c8d32920b24144888499120d08f6954823c9217244c248890e91ff012407248ef9846)) (q (ReplayFast.packedGroup 6 0x2e66cb80b8828316742d3814080cf00f403341318aaa04c2354c5c322251a9618b92448a8b0aac0b34457a48e151422884571a4d151692385451ac91a6e1ff91228a8b491c2258d2e8a0318a417543a187422454480843312190e8628083a111f5140622492a4893b23c4479844911ed11a61cc8e8508d10e7e2ad851f098e15e43c684e486cf2f4454d435b8ad213da147c2ab027245041088162850b1bb42af860c84cb0c341cb88c2846715ac03e42178c021704a2041ed8ad624f20ebc3c12795068615482ec81eb186c56740b999c6337a027c04f0171018601583671a41013e7f881ed066e018402780f51aa23faa07ac061046e03d46928fee81eb0a146a68fe700c203d40eb40619fbe353403041418ad644f2030cfe7042e09140a080611f5a08cc7ed8fd701423fc41f483e304ca3fb47f491d300e23bbc0d08fe284cb01847d683dd07c60a3c7f54233848218a4312823196f645e4113421782823f9c0308fad1bf637dc6a88feb1fe2090412283e31fd204b43938679046200a47ec821705ca3f82118c35d1a4105061228241017208cc93a8fdb1aa213ec5e18ff1028208c46a541419fd60cdc1a781f502823fbc0308fad09c208bc7ec84ef071908ce0a084fb1fde15045e18ff10463068498f8570845f06440148d2103721a6c33b4141828213ec6a2814109fa02e20e8c1d102e700a462841419fe201847d683dd1fd60f8c7f483e71fce04b4393867906e6350c6278061828213ec0b980611fbd05ce7f881ed02e62b020a0cd4d1fce05cc7f781411fb613f47f880611fbe15dc0f640619a9a3f9c7f881731fde3f5c1ee83e3048a3fac7f482d51a860d6c1f482f91fda0cfc0ba84af0e46474c3458739031a0fdc0808ebd007e01820a0cd4d1fce3fc40b98fef03ae0f747f581410aee34d20a2c17102160d642148145001631f20a2c10b06b205120b9cff11aa23fac7eb83e707c63f9c4b48fe8828b05c42148afc81270d443d6404f9fce3f6c11680531a86013c7f883e307d23fa47f6807105f20d6404940f59fe20f8c7f483e91fda0d6417c807100a6350c027819f1fba08ac049c23323aa474c0b9833c812310a4504404f9fae3fc40a2804f1fda08bc11880931fa60244056817101e908c61188fe70126345a117cd4307b63faa106ce911b8619348b2404f809e47347ed404f9fe205140278fd6828b01c41f18fe8809f013c7ef820d01263f4c0bf82311fce10bc04880ad1d4247a45ce8265247e3f8a027c0931fa605fc1188fe7085e02440568d371fae013c07ac10b1d41013e00d806f1fba07cc0278fd504623f9c0498fd3015a09f41498fe304ca03d40a2822e809f3fc41068ff101263f4c0bb806d04623f9c02780910d1e1c9c1f183e907ba3fa47f68feb05f210bc1ac833c851f04b47f442858a1a3fc2118c0931fa6024405683e507be0f647f68fe91fd605fc0388d43050a3a841188fd2850b024c7e983e51a7908c60858fd68127024c05ccd4d1fcd024e6a88feb239a3f6c11880931fba065402880c31faa01b404880ad1bea37e47f883e907c63fb47f4817b08c60d6417c870123aa1a3c3b386a723a602e427f8501026e2d1c1cf8285085615148834231841a3fc2049cca3239a3f6c02880c31faa01b404887010d4e3fc4056801b07d20f8c7f68fe9012604da106cd4303db0f747f5409583e6463c0f6409384fa07ca048c01b03aa3f6c11a8fe3012a0b4c7f883e31fd20f9c7f382f907d23fb46a88feb04623f741168fdf046a3f8c0498091015a007400a827d284a0a4c1478fd508c604dc35286a923a602e41ce8fe5041a3f640c8865d00523eb461e83590eb502567f883e31fd20fa47f68d511fd608c47ee82351fc60254056801b0c5a07cc13e82931faa118c09b86a90d7e12742578fd69aa30f747f84d4d87ce3fc26a5c53b17be3fba6a3c0a1022a01626a2c1d91fb52bf657e833c9a8702a47eb4d3f86a2258a69ec4271fd934ee8cf805e9a6f029c7eb4d3584823f7a68bc4291fa531468ce805a82e710bc0b94c4f9fae3eb408a805e958315dc7f7496992d22b047ef4bc387d23fc24b4cd171786040461e8ebd015212c44b4873b0d161b2e365818c978730f475e8fe50152018400a89690e72474c5a480f91fa52b065e1817102de3f4c7ea8c4f15812f0e5e1805300e202a48c08735015225a461e8ebc978708ac1168fdd1fb62f0c7f8475b867e13f47f7423382fe05ec6284141833e065c10f8feb00a607d47eb80a91a6a0a9c113862502da05040d0c2df1fc105ce07f8fd28283067c7ee806f0342063c00d8fe3052e05cc1198141246a1d6c7ea4d35833e065c122821e9a670e240344d258aee3f7a690c0a500b505ce0b98fd69a3f468c0324d1d86f633aa68bc17102de31466288fd299473f5c0b78c519d263f52627c11b1fc1142610a87868a0f14242834be797ce3dda615c2b513bd2ee65dc8c510562306260acc1519460ac46274c2998522edc15f8c2a98530ae415a8ba2974b2ee415c82b517492a6e7d9810d2081239e4738a9a976b2ed415f8c289a27377c63d8de28387171c0e1475ba3b21d6a687c429122d342e02583329a1301040734c7b808a171c63d4d078092039a63dc2ff18f534162e2827b1c75340e2e28d03145e10dc52d4d038b8a10cc21e8a369a0328c45318437147d) (q (ReplayFast.packedGroup 6 0x45226becd7d08ed34662a9855d1a31259e2b489669e6314944dc4f2d8a4a28ca780c5ff14dd134622484d0940328047804eef86f645e48d44971a66225c2694d3490449242677789091a513c8e0908d8d02493c36022816c9e1711dc31085ba9e0328ac21e8a2e9dff08846bb82249207282421b8a069197232c464844516a5232e21b84511195134e2698437088a240a77dc64b24413bbe222843711f93b5e15781dd17f13af62fe916a9bf3154c53045cb8bfe29820d0c4890ca6172c6fc84c3055e0fb40d0823716513ae657187609d6f121c2614cc9996e124c24c8cc89d6b0aac759c085091605a20d0c6530341313e6278bfc9bf337e476b419d844a06746bb4eb1915210fc5044eab8b7e3d12750d17508d52fee5fd85f48817178c20585ba9d3b3a7475083ad0756405a750d0b50766406274ed01b218e0ebc85b4e77855639da50ac245044117de5038a15086e2822250c4a10bed3a262e78ab49d0b23347a74e83940e283c2ad8a09138a284c4d584050bba316273ec39912e539e69898f5e85b30b640ee8237205139de2b58085044d2c6e335855b163615ea738c8cd1cdf0c5c72ac3991ca939b603981629cb3156c4894e4d862e367a663c463198d29e653c85fd142d39262418bb094f329e47138e3f941a281c670c4331411330e18b839e8807330c2018ce09c4f120471346d9890212f2180c69f0db20c022fbd4110b5612042fb4e27894235e270ed2851c3a07ac6be4e1b8ace448a6fdc6012215306e2668c1a9bf3123c5fe4df781a2458a633c24b18cd37d615580850ad608a26f4c2ab0ad2238a6e5c559160536de8cf8176965b15842638b2c9b6305d40c54da58bc210825c8cb912099368e2ad8529178717445e147a7898e1e9a6d0c5530af11396263851f09c905ae024816a9b3f16fc9794d9d8b9a17444e945b78b6e16b42d985b9034614626cbc325196116462c8825d0b2616649784d938a72389c29c8d918b3e16a427a473d875a1cf26c6c03b00c9362e64d89b496e318740b34b65a8562d945b84d899ea6361e6c3852924b5361e8f58a149b070dec8b94d8185964c2c1694715876600c41a882f301261c5418d4d7f80d601c47fe4bf985460a5a22bc5cf17f10e8622b83a09afb10442078020940310dc2248a3c8e871d0c5004d7b934208ec50040c1818249926bcc64b09790f261e4867a9aef010c0e24d738bfa180c6294d6d8ac2244a69dc10d1a7603c26b4c05b1556009c0274b838b86035c9084961884e05da46ac35d0021118623088d512c12d965c1849916c9333e2498491199d0ec61d883ab0a91358e1648d5f85420a5a07dc0fb137d357606e816291bf35746af88df086e23626afc43908a22fda6aec8d717ba11145f44d5ba27205da6acc9cf13ae11244e44d578c4a18642614d53a3a249745a3477b8ef63b926a8c5ad0b6e145a6a5c2ab126533562ae916889db16fc2764c678ba2458a632c5bd23dd2e6e29a91e296bf13541ad4afba3722bea58fc55313752c1e2a98f4e92cf2b6c633495586fa33524a0cb071282035c5cd494392aa035c5f5421d80960872230c46111ab352c4b382bf12851e6604c87989147228c63280d301a22d7a451c9011146035c46a47898f122c7a6a6c1870c060ac43be4d4b856a0ac44aa4b258b82170c5924d458b82170c4d74d438aa633c2614d2bd0d592a4e0a68a92982b30a460a4d3d818a03fa69bc2bf0e592fe62e885cb17f134d646885dd183d34c65548d8a8e6f05bc39b43018abe0c02479c02b11e5051605481449a5f154c2a54c058ab6301260bc06f182d349e051805e81d313840744a818bfa2a025fec6531cd905062438140975f02645d74aab804a2ff2083c10715553496211918c962b193c58a45f38c9617ca690d2af0a851ebe2b187ae9a2f18049444ad9854a2b62557c555155d22562a9889490ab157c42a45918b82164255fc615157d2a062e18a809593170c5644cd7814636b2668c4871f090d1e2aa8346996f331c66b849519a12f3e1ef83d907a11cde04d8cb682ef05dc5e741f9875612bc1ce87370eb101e60fc80788f73042c3dc4ce3890e159c1ff83250795337e1c4838723bd32ee65d807c997b1bcc1344bf5892a2fd265dc56b221d32e6270853a994716f43334c7d892a32e2628c5e1235245e48f14bf5830e2fd231cc55d0c71313e32984891cf12f4624381e297873ad42f44bb18ad63802487c55f0cc523ee2e391c691f314dc31f4345898645bc08f41cb836646f20bfccbd1f7103ce241856707460c8c1e940578132009402b866f23721c74035804d02fe48ac21791b7001e03cc0e5834489a734c4228890e813b156c47c809c8487090c2bc423d847a134c65d88fb0886349a5cec04906612e2e9b38eda95fb418c82181091f6908161cc82050a912b3e26386a49583174455ac5bd24312a6e4c9843313291d062fe8740863300c418c8b8b00f525a62e186650c1a1b243768c9109cd190615a8640927b45dc31b491582e2062a486c555156917ce2f184a30ade17ca27cc32509f11d1e3a3890d1441006e00d801f287232d4198490d9dfe1d1c1888a0e8e8f495477f445b895a108c19e874708b523de2f185f091e70dac5a191ed1a8d23c60b4804102cd1eb6331858f09c91e3605e81428ecf0104044475b92222ec2380caa91b29) (ReplayFast.packedGroup 6 0x3096266839916b90816266812b0409290e2648a42950b101c5424c21a67e3432606d3151a912cb618b8b2c97e32b8403b8cfe9797280452d8a45086628da4c0c98112ee10cc4bf425384a63e22212c55f08492ed62a9929c9743154c64545478a8e198a548c3391795100e54884028f3716fc3cd415182a22fc40274505898e14125a9cb5317422ed25a5d33916951dae2df8c70815702ac2bd46a5862e1dac3524bfba28633e25ebcaa90eb610dc4734bcd886a25da5d6cbad057e0ae46104bad97320ad45d64bcb898e140c73984e69637147c58d4bab8c0e46aa5a9cc4d193a0ac4606475b8eb6310a488c5d70c6632f43e1475b8eb60afc4888c248eeb17f43ba4a93a1ae2a4c86e835921b12a4e1b2835321bd2a465488a931a912aa661d88ef985623ba549c311062a3452548c313062a33ca46fd0e911bd1d062ad874094ef15742ad8d1492df16fc99647018ba6090a133caa90e0234c42488d7484c705bc0b88263230e099a3cfc79f09851efe3df837506d20dbc7e3489ba4023f1444d47bf8f7e0dac1b28fd08f7f3f241b890dc888311043df4331803a0cc2486c3f507de287a47ac3e72615237e65983f119b5231e4638fb4919f19446d248cba12a13f486248c980320d32463d08b06ba423a450c44714650016051822d047e1b7c33991f3000922766648cb7199e337244dd2011f991efe463844315c11e7e1ed84bc8e2f480c8fb450f885e4312269ca2707322942076c9c901da28aa20ac5bf12190bde2ae8bd681672b345499208811b02cc4ea808d0f7e02cc20a85cf1b3a2f74981844d175502363df87170bfe02cc04684f505ee1e7c0598557179a10dc5e542f78bfe143c54885bd05ee199c55a878b09a6508a287c5c70bfe15a41558ccb0aa62fea269c5cf1756134c5e641a995b606ec0f5850f03511efe27a80b30bfe1efc3cf85551aa11efe27a808d01661c5c6a885ff0aaa2ad417b87be8f3f2ad42e7858d1efa50bc6668bdc85ef2ad42f382f70f3e50ba3dfc5cf0b7a2eac4868bdc8f3f032c632471781663562361c2bf1dc902ce79689bb049602cc2e884f522c61a6e49880d714690ade946822881671a6c2e884f50bd21e840468f2d0dca02cc2f382f7056d1a6e34d8f2d260d1a6e7968a348a5f4a347da44e98e2e329a24ec2490a5d11466748cec888b159c1928ce307fe1a6c1ef86c30719105627a8414882f154c33344158bfe154c55a42f7891213a4749816702c618746688ef3035f005407f40b3a73e26ea046c4150bce237c27a808d0bfe179c3df85591581023604684f50166232c2e885e90f421b9412587a91ebe06ac077889f0ad206bc59a88ac835f179c44d889d1736105c53b88a081df17fc2aa8ac08167023427a844508a217445a9896f049637da046c8cb09ea3ce42e885e90f421b947af8e790296092c9a9879f0dde2ac404680b30b8e1274155856901dd02ce2ff8f5b11e9023601985e90f4246442ff85bd0992376c76581af0f2e02cc17b808d0f69127624e88c90892233a24ec5d10bd21e8437285ff0bce39e424e8f5b8aae2b02077cccb21ea03ba79cc451088a28aa798c55b14c13cb62a985ff09ea2b0271bd18922be05b26fcd1df157207b2548c5590aae2a4204ac095053d2a8e04c8aa2995b170c6564b278b862c9a69ac5cf1a6901e604c807898c30d3c6304cb5996232d26bfc65304bd13962ad84e49aaf12245bf4cd98bfe26ea55fc613157d32c626b8cb099a701b46bf42038b86080a645c5ff1e711eb62df87ac98b301348db4c2f88be30ba628c55518b12d762a98b5c954700c455147af8bfe1eba147c53318a108162ab820484af095c14741318bfe04c200dc017003531861b98c8a9837170c9b6465f80e2197a348c1130d2130463018f5a952b176460d49718ab6154c60844d3952a0fbc879445792e211249a340ef88ae179c26988df261e03ba1d0c4c307412fee22b8ab48e9319342c5c2c917f514be0ee829c89eb13d42c545258bfe275227ac4f50a5228c421b8c6109eb14bc292874909ea28023a4c55314ce4c0c5a844f589ea1d242f98f008e9313d4669851d0b7a1d24897824b09aa09749a980cb035621cc8f18c1d188d13d6669852514ce17fc7968f310496174428e85bd0c1a06b437680cb082e4d4c88381ab098a30742798c4709e9264e30c861d0441081e103899299a71d2466c8f2d0a4a24bc53389d3049617fc6694cd99bf214bc9818a011eee16f45a88cd91c6e183437693530356355c5cd4e378c0217fc7808e27149d33662978df926062d442de851d123a27244ea85ff1c6e33627c7c653098537e62948a3114c224b44e88df901ae3e162ff81ac9e8b194c6684cd997063d1466c45658aca26d26acc5e71ab13df64a4843712953dde29783fd140136061ed83dd1b0135469ab8be297733b845d941a38b7216b40d18d50974b2e945dc45b78b4a16da7b8c6030bfe27a27b6d34f26d1238606a88e09eaf101c7ab4c6d87be4f7a61acc6d056230d24f6ca8d13d93c062fe8f009d3345a43e086c7280934a669482209207092c666477da2d243d474c82b9095a1df2297c52f12053d762e3856717a1311e3138d570f0e311a7acc48f07da12ea7a2c1ab061a21ca55dc5530abe2aea7a0c2ab11f532c61918cb09a8715746a14f3d89aa481a799c4890ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c1ef9179239e052407982f082931814304928d260614e4046857111ce3d9a079cbbf058207a462482810506069a06fc26304fd03261ea808187ba47141cd40578b8e0aac0428ac301be0b9402b860f1d020aac75980bd010a171c0408981064603cc4619185052a0322040cdf501be091202bc60f1d020aac75980bd01be02142e385ab0b5a16a458784a1010232d41ad85eb187a0c94191802103d6067c0a483fb07c20f7c2a0840b0a0e083404680ff11ce09cc4eb817f215e2e4480a90471f72015c84343fb891607b41ed8476829312841558eb31d0202f42d48b0f01020d6c191802103d60522040ce8105563acc05e8085130203cc0a48e8105563acc05e8981196217ac0dd84a10b522c3c2d685ab01be171c1fd80810caa102c2a044a181be0b96122902881bf037c6a084ef23be0f5c46140df9a82122c2e38085055615a46fa8e811d6602f425080df1c1213dc61e8abf05ca1962250ce8105563acc05e8085091615a42504d4199620aac6a08e81017a3aca7e3c0cb0b213f161cc866c9f67170c354860d046e1bb474092bb1be90a262e186030aba335430686f50511316e15785f1091e457416b857c85b33a0406592090dc61b9437a870905b2256a2c8c5c10b210a263768288810315ac1fc80811bf1090e2a985d70926451a055c6330f8a19ac557855b18b602ac1214fb182523c3a7d6c5c30bfe322c2cb91569f4b17f49cc4fa194aa28fc2198a308a1f433c287904a8c23171c27b86110b75376e2868ef69b13376c4a947a788461e9a5c6c5431b111e9e1a98d250e461a5422e45cd971a2e22290c5cd0f4e148213ac5e7034209d27cec45f094d346e68d92e71a453e5e2688a869efb07045f08edc9eef11c42534f5b80323ce603280038c0a18241cd82d307c6000a6f6cded1bf9078615485c70c0a19340f04f379aa23e3a798c64f08413cb62f093fa87f707ac95383fb1bf123962eb826911ca1cb2795c4d50a661784786d179240d3c2e2e18f2a9a9335244fd47058baa272a059c7050dda1bf40594981837a06ec010445788ae2602783d425053d30866108cf299730ecc18dc3510cfe1c648e982f301260c6c27d8cb896ef05b40b480bd16ed3bce12282289ddf0e1c5724cad995a3e52765c533183939e603e81ee91371efc1ec889a8a8f156c2a34c3198624b9a739c5c30c06154c3368f2b22d21f0437a863708c62b320a3c5530af2051c2a44df7835630426bec5c71af9376e06b8be89ba3170c9084dc3966a281a6d2cccd140d36761d587589aff10e421f8a2e932b265411d89f49a6734cc5bf4331802a0cc25acc5bf16b135f62b390fa9ab30f749ac4d518c363c1a544c5c31511352611d899a9a8750e426c4d4195b600840de8cb489b315a426c81bb09ed34c62e286050c9233121ddc6cf0cd60eec0fe857e98db0ffc6718567064a31b48914d15899a322a3d9cf370f6533c6247914e9587122c2b38ac283c3122c0f0499f8abe154c4cf4b598b82170c5ac43d195720f425aec0d7146d134656a80d7127109962b184d0813b02741328b5c888f10cc2238a0899db174c674c5d5148133764dd81b3133d336e45583171159333e30c862705dd2a460d98a90828f0fb41cb8146965b16fc5964cc98baa12643ba4a918a462a425fec5bf0ab62ff25c6c51f1719037e15480de996f17f47a74bfd8bb22ff2618d1dd09c92ff624a87748a03186c28044d18bfa1a6a228c4d108a11a6e0d985bf0d352d862b19132962307ac60343cd87b20f3256bc7710f8232da4b7c1a101190206245808125951c369178aaa834314a40d0469b8cc645644b745bd827203740b344a191fe4c920f8c1991b65037e06f870c8343280422481a101de128c1fd8b10834303bc22481a1010a15ac5fe83fb03e1068622480ef09c235fc1ff8e83089a12846188ad70ab60682250c55b03422d8200fc01f25b10a2690493db051104be2638c1a81df14a409785bd0d3603bc2aa85ff0942272234dc12f01de24722dec12f0aaa17fc2de412f937627542e8869b025d1eae2df87aa997b17f43314cb7a5ce108c9314cb3849617f48ab431389c20c4a5a5c4e116951df62fe877c96df15745b74c8d8b7e323263ec5d518f930be1d48c2e995b0e1c7774ca78c0e3c2a652c6031b3d32762ad896889d3198c4ea89c709d22722638c24b049a2702632c2c9054219341764c378ac24e52604cdc3181130ae294899a86270c4c7414b29957235f2593c0df1e192b662028b26956f13dc1c384f2956b2adc0014a7d86520c8456c444994021124627808c92d70e0c25c47a3a2323022224c4f508920bdc29287a3156a173c5ee47a38a4a0bdc48e84f5094216f6a178ab48943035c63242f78aa60bda224c08d09ea16f42e885e90f421e8c224896b1a86198c79585ff25a629f42508c3692d713d42e885e90f421b9464e8b3512d6327427a85d10bd21e843728b350f4616f49d48930889313d42e885e90f4202342de84491a863cac55a85ff14fa30ac61b864d05922ca41508dd092d7154c2ae896a889313d42e885e90f4211246384c9d9376154c27a85d119b22ad218fc0d7063e2cd2638c9b5143e32b452c4799994a1e62626c62904511c4e38989969887154c7984b638a1a2d8a03bc933144e01dc4d0440b8c0a102a61dc1df191530ae6a083f119e1) (ReplayFast.packedGroup 6 0x5bc1d685e682df040c1b88baf0cf21ae404c805d09520fda0a1c031020631dc847816f1f6a02941b8814302c105be024837b00c905860188c77211e1d9c02e84a9014a0dc4158405982060d3c1bd8fb5014a15b2020c03100ba12a4081831915f249bc3ac403180ba00c4806810303d24224020908f20c6056c82a816f0952052c054818b0d6e19cc57c8fb50d761ae48e9836500b2422c1cd8d3e80b30f7c1fb83ab211901060f4908900624034831815b20aa05bc02e814b0952040c0208fb5005602840c586b70ce60dac02c404187b207a48448031201a056c82a816100ba12247758eed21160d4c02083bf07fe0f1c84684b7212211ec2118cc6808307a484482f300a600c4806906302b641540b7806d02c201040a5805d1dd63bb4045849b0432085477484b720e6420c84880370326349438f865b0e4a098a24dc4a902064214053818b0d6e474c692849a83d300c4806906302b641540b7814b00ba07a41ec85090acb45bc7da4509a11612a408180a103161adc34586730a1241cc1b08bd48a131e1c2848211210a305c84141e980624034831815b20aa05bc0a5805d0952040c84780a903161adc33981e90aca3ed4463924e8acb423c0f4908b20c601742548103029602a42b241e983d234747da41e980624034831815b20aa05bc02e84a90206052c84780a903161adc33981e9249d0ac61d483f683d30dc4847403180ba12240a584a900e600c484482b11f6a418c309908f03d20d3c12f88c70c320bf45e78af083d302640818baf03d219d4848868b1b61184e83182b11f6a052c08183d921160d845d786750d162d0c24d461187c64252158d063034e423c02e82b1029612a408184bb07ca422c2b2c35905061c94821428382e2245421485db0d69069e1ee909480630ac40189043034e0a0c26cd05500ba12a4081836b175e19d4345873720c5069e0d380318aca10a4845805d0062052c25481030c2201ec26c86808acb00c40a585650e461a048c6807b211618461d785e787be42322b2c14b00ba12a408184d98d162454831432387c24242158c09b20c507365d78099154102d62b2883480bb02d41eb805c820b02ec684405d839a017439282b1020a0e441ec80b4839b01743928fb5211a02d4082834f02060df48458323201a0734211849a864702d4158908900ba1c947da83230296418c479849a8647010493b805da11a0ac484480b5020a0d3c821832306fa0e248458fb5085200ac5a387270cf20172191d08d05624224082834f21260c8c020803b008e40347da907309c61a22191d043016a0c8c213849b87b64242191d043211a0ac484480b5020a0d3c081832306fe422c5a3871f0e4619f489b817720aa126c0a5815b20c64034018809b242d126e0818105069e02d41bf908b168e1c8c89b817720aa0ac4844849b07520ebc622900c893704141a78d5308be1e32191d043211a0ac48448105069e040c7da802b0646126c33791b902ee136224dcfb500bb040c02e4323856242240158105069e040c0a58aa3201a056c83190551b6e351a158c0b5020a0d3c081838506ee3ed48458323208610a41eb908d039a2d1c806872318ee44dc0ad82b08647041405a83850cb2339a05ad08f064602d20fcc3ad201902d605a9089211e04141a7810320c602a424d837b070e1c948459093208610a40b885db0d6a47c42bb82d503f1176e38e91b9067a003c07845af8152040c3b3856d8752050c1fb449b820625742d741e98152040c5d786710cfa3abc0f4427f895628f20a1c7950e7102d68478105069e040c28390910956418c05a90430e4a3ed457c88f30cf2052c35c83190eb102d60ba80a90956040c213856d0936117c0a19055016a25843dc86a102961ae418c83f6828702f40a1814b02b609fc806456d8152040c34c86bf0e761aec1fb856d122916be09288b28adb052c18c439d9ab634fa18cc3a907661d9c806423d847207e61229084820b041418c90890eee07e41ed908f1b1a129c22f81031f6a2be43378711073a07a20fcd0910eee179c83183192112040c25687a721160f7c846823d1f6a0dac44e845f03f215061ec908e847b08f418c9089022e0f64821908f084e0d9450443198092128484585072122108c18c450787d2425226cd2ab20a90c665048361063112861f390948817109c1f2909087f70d941b890891f6a0124032439b88520e6c08b9042873710a49079042864712c4831431980ca3ed2178c36103990ac60bb9054839b323c5d74103a0c604040e68fb50562410c081877320610b061d9831885630ac4088903085630734141c7251f69073602a810f2062073457e4281a45e30ca13fc3b30ada255a131c0b52085089e0a7845f041b1e3482a41e987c242320ebc3e72115069e7499042833f16fc734417f9ca2393c315409d8992021465483ed013905262e286491975051e2ed82b9236903ce15882d881bf136456d85392871034649289af01a222b2064c2b51ce5023e2438146810313345d0400786e21ec2001c5af161e15a400184f1064a3ce2001c609000e000c0dd81f2800716cc2d785a70b62184461e8002800f16bc58786150c0e015c2b48081044e023c0eb8c3d000d0206309856909de032402b91db0c2a469417680810292037a040c61500ae476c2b481f501024694176861309de)) (q (ReplayFast.packedGroup 6 0x26ac1258651124629e44548f6522963ac45068215131e0a9c5038ccd0ab615745078a05000635f210ac9ab0b860852107ca07041e3384506420f9356389c5058a090812248c4e28dc31d0617dc1078a11138a29e43718c1b099a284a10cc923135606ac5038a791706154c509421594f2243a107c5330bc23cac5be8567140a135460e898f0c4e1894439830d1576271453c89ab0b862d5c50683f1035a440488a80cb00e605b449140038c1e000a106c5c30cc616448a5830d10ea0982105c2551dfd07e64dd8cd9163619920f4c9731e9e0eac75541d78ca20baa095c3990aae04ac90486e90dc61b6c8a890f90b2a15220e9c4e50eca1e2c3b190f50ab63b941cf92e724262dac2bd41cd8c9219445a941a797e225fa0c9cdef1f060d5c7b9418d81323a946b440ef914603bc44f418b835a302a0b7c7a9114905861f288f4829f0c5c263851f09ca1d9456b41458c02199a0a1c4871761045e5bd91790441042e4a08260820f035c2c8410591964342081c9a5131206cc4e840fb81f6299204ec48b0ad60272070c5c10b862c3206cc33b099e140a061cb850b9902c607f81208153154c3c740a589ea3a2204fce750eda1bb412d859312d1026e1bc9172810f08ec4d4407b80f625bc04382731a92091c83240879a92091c043827b116a044408a810b20663edc3929044810f026c2a1834f0a763524043807b048e027c052827309f6070483a8fb701420744007850d214d029613981270196319c4db409f8136150c1a7853b09f635240e08247070e0e241c0827320ea4274850909f006e1c5404982f320261c7c3dd8bec81373524043824704e64292043c4f500f7091c6bd81c117c209cc83a40638b26082a02ccc7104b901363269268808309341464035a12e13f48704031852607ca007d063034e003c80680350062013429740318082069c84784af01521844846817500e200c4818810300c6475491a87b7238647640a5814d20aa026c02c9089008200c481882fd00f6041c821407b834e003c80680592112011404381f501864bfc61f802104a209f4149818f2452420a031c063208601ec250809b834e423c84583590c22423417c809e80f7069c007900d00b242240228041211e12bc0548175091e1844018903102061adc0c5818d0296053411c808707924154842820f042a030c97f8b29233211da031c1a70082423c25780a902ea040c0319085212a01ec8e186b70d9501ee0189031015e0104081807a80c7018c84a407ba456075a031c031206202bc02081a7211e12bc0548175020608e40c683e70d6e422c8e1922a80b300d40d3800f201a010484784af0c22423408180630a5d00d602081a7211e12bc0548611211a00c4818834f00b2422401a82f507560fdc39c8719167d016603d908b069e069c007900d0082423c2578175006240c41bd8fb501360164709407b869e069c007900d0082423c25780a902ea1844846810305f202948448423067a1c8c8e9868b0e7201ec3d240a58c22423417c8041034e423c25780a907560fdc39c809f813e474c19e409f8846010204dc0271a8e47b40e940918d461a5a03dc14b056219ea020c5072121003e018903102a6003a016c351245610bc350872712c5003e0189031001e02bc82180b10081003e308800f211e027c0189031005a040c84683ad00f619fc34980d901223ed404d834f19d5026e0078103006240c4016908f211a0eb40488fb5013e01ec34186b907ee10cc6398d1d211502461b881cc801f423c8448365211e422408180312062255c33f8693013e106c3da800f0581018e57c926f1b3901761f284ba80833a4c82a403180621284845403180620104806805d020a410a02ec09b00620104806917d0ad60174243806321120d4c081842914120ffc84783cb073a415405e84750975010604d806321120d4c02e8041211e0ffc048809b00ba010484783ff00c601cc243908906a602941e985671d05026e031908906a600c40818767201a045c84683af0136410c0708fb515462ebc337871123a2089c831411780621d9c80680a50136410a052c06321120d4c018810301c23ed45d7866f0e3a34948488b4109b1026e031908906a6017425481030852258c391869508921172020c06321120d4c018805d09520c6404f804107ee3ed439c872523a62d24821406380ba018c84580a5013642341eb83e109750296031908b06b20d842b2908e813700c405283c9201a017424084a90206045c7da87252086418c04d8283029e083208bc031014a0f24806805d02062ebc178867908461ae48488143096a423a048c09120850296052908f00c6422c8b78fb506c20294847916f1f6a00c463b900d00c6422c0248103175e19bc8dc80e7017602f48219055085205da052c063211600c40818359014a1ce439a8673022e42340a2900d175e3ed4392904320c610a40b885da828b0f043b340a580c6422c1ac805d0952040c0a28fb5014a05840a183f7201a42341d48baf0cea1a54224845d08460c8a0a2c06321160d641f6805d0952040c39290431f1e418c214814502e202a42ed86b5047a47c20a1c05d095202940b081f907ed045e1ac803100ba12a408191d30ce62d1c1cd8fb5175e418c2d7900c80c701240a18fb506f6018c08b904308160f6484783fb1411050e2a08143201a) (ReplayFast.packedGroup 6 0x10842e484c70ab6139461887630eca43d4360878b1dca498c2bd82af085608dc64682e9054231c20a8c015015602c40a788cf22e605444e28c4f01c647244e541518ca2053c06880ab223e075c0a889c483af282446c845517dd054621a842e829f053c05840fb89ca4b243b640d18162053c0558651223e054429c877701a202c418681d7189e03ec52e41d7867624d45328f651ed613920a8c0b10eee125c0a7c651044e447a068c77713b102c63bb80d113b2194488f814f0a7202c20a7c0d113a203442e180ab002a156c0a782a702062e2a0a7c651223e147421085c90bfa3af43338b7281a3194488f88cf01a202c429e40d18ca2447c29c80d1095200543bb8fa10ab606b42fe80fb948e10cc51c40d181560054328911f0a3a10843bb80d10a7203ec52e814f14a903ee627824b01f617f40a7892d1462333453d814124b1053e2fe855b035903ee5238a3914ca101426386a5039628a40a089a281a3194421085a90b5a16ac88f85c5223602c632884210b52034405881e706b60902058c65101a210842d481e701610346107920507b20f9c85e8365219502c666784f68157233c0688a57029e194488f88cf015614e45048433197d02ae32880b1002a233c88f8777015607d40e081d71832366407d824b0ac605420ebc51d04ca297a055c0d10162170c467877714ae29ac52089d314be02ac2ad8c7c8157194488f84210b92233c0688a570eee29ac4ce8a41092a274c28e85ad05aa279c5338a4301563b5c44a41519d92455a0a7c8cf1141034e1fa820e815729ac53380ab14bd03464678651223e1084068855d0abe156c069814f1a2233f429c8435195d053e46786510842050456e814f08722312069ccef02822b42068cc4f01620054328911f119e1ddc068853902a217f406981510bfa075c5f9890312f9075e6598435178905466b78d4f086a3392068c8cf0eee0344535414f890e06ba068c5fd0162005446780d101a706b45f240d181620054328911f0a3a108446780d3189e24bc068869b144605044ce40d38162005446781ad181d03462e1933c816302c44678b5a8163233c5b483b50ca2233c3bb8b8f01a2034c0d78777119e2e3c328911f0a3a14046a88487055e08dc05841278ca210842d488cf223e49cc25d8659071230f48e283d281a7123c24c84bd09022dd2068c439114902c668c893c802b034c51580d30eee28e432880b105d602c406980cb002a052c06881270ca210842d6812105de3a4c5f392312281049e3bb82d2816302c406980cb002a052c4d7824b01a218a415089df057e04840d780eb167228ba00ac01501a6249200ac0d30196313c00a8a2f087e22b2069c12701aa035c06980cb0eee22f400a8934824f034c3bb89be81a7053c0eb8c4f0ca2032c88f891b01a60cec0938121035e3a4c2438c45187a106c0a841d783ae053c06b80d5189e194488f851d067606bc24384810a02354449482af046e12645a8893c83af053c6278c951361053e0a789b101aa035c0a789270196075a20bc5fd16c21fbc3f881d2829f053c1dac4331369053e06580d701aa053c0ebc0150675053e219892a8163269422089c901ae252c0588433129902c60588441134a272406b86511296075c210911f029e105c29c84351389053e2e4814f128e1d3c0a08945076a24da217ca2f17fa10bc5f144418196313c00a844117ba28bc21f88d68883313c0658015134a035446c843311b5075e4d280cb119e2f9406b80d512a2005446e40b18eee2c644a1877701962c6400a88e117d500561548651084216b43bb81d705de04840588e93002a35741208eb51dd24942217c53908762f0220bcb1301ae253a052c449082e10dc51a84170aa617fc052441789ea105c69685ff0aa62b045ee4417940211345048f450119102e90489e287f724b448f8ca5125d0fde4ff8931030e2962191c323139d0f4e27b853c8793264411d89f0878f18343cd86ed19210f0632289e2877f2d643ba43b58ac62a421d7c5e10c610e7627a85e8873717fc20b437b8b861aa4608860d046e06ac37e8ad304410d9e06880d301aa246a1abc367067722b419d88bb086e22ba19dc37b06ae22d466d833b09da22e219dc357116a0dec45585610b7e14748fa88bd0bfa199c3e088ad1cc61b5c8b4839d07360cea1d6c5fd073f199c3e09310873b17f44528357116a178445b88af114e131c60d851f25ce10ac931437b86ae22d41bd896f11750e6e28e8b5686f312247a04357915e0d5c45d843711590d5e1ab88bd111a0de21abc35711560dee19d874f06f3083c457843511590d5e19d85fd0c9e22bc2ae88ad0b8210d410786670ef21f0445b92e7091e126436c88b0867b10d4107433b916622b421988ae8647270c0c3891c863327f40c3892e839b193c0e640d98bb20362178c26f1e6d0b066568b9a84ab0a942de41a984aa06a2158c4d51d950a3632992208507155c1da42638abe37fa11ec34f088106a626e81a8835f17e45bf8659071244840d78f2283ff07f40ff8158841f083c2fb8e3f1aae0f6c58541d784de075a10ac6071eb62b7a107c20f142e08544f78923138a26ac5038b350dc6086687a9310842b17dc10a826f1cb616ac2d685c50c6a16a488d89ab138a092c10c892314f208f44c7855f1b4908f61ad8227987a196210ac5f7138a))) (q (q (ReplayFast.packedGroup 6 0x7cc1f1803100d6037c1ad40319b5e037c036806b200500b60168eb5005a05241688b110272037c01685c5197600c48ef8df9009203d2018c3d7046601c40358f7907ba408a016c0df00d601c4016806f201e07ac669803103e603e419384a681f300b4038806b01be01bc80781eb19a600c498f901d03e611742278859057220ba016c0f9020207cc06f800900da01ac1ef83e107ae4f2c1d3801d01fe0b3c7fd90011ff23ffc0168ff2859f07cca1982ce81f30bbca1980df03e60bbc1f0806b01f2013c1f1849b204a241448380d516c90d6e037901085df037c03580f903e60aac038806f201e334c149832702da40241778f7720410bbe036807100d601bc81183dd203e12bc433888308aa222a07cc2ef01be334c038806b03e601bc807829302720c9c038806b201203e42538ff52042241408487731f5d0bbe0f9931d074d0b3e221844c83e7037c1558485269a07cc698805716b20b3c0f9805705de01b40378893108e39644dd42ef80e201bc6f942cf80e201bc44b92b5113107ce15585c503e6192417741f3890a037c1558169092e112c036806f10ce22444f18a2f0aba17f471985c10f7905e64298881056a20fa06fc2ab0b8a0b3c32482ef06b6021406f806d00de07cc0bc8865108235b440e417980da01c430081791b8d07ce036806f10c220f46b6881882f316fc37f8179277a205a0bcc7550dfa1bfc2df8ddd277a20ea06fc35b00da01c406f8845110a207c6ee86fb0dfe371c43b40df86b60b3c0bc808501be01b4038806f286607cc82b435b859e05e4042806d00e201bca1990571d163a3410884a105621fcc040886911160d6c6eb44a182f20b3c25b808500da01c403792590942221468b8892896f01fc2528e1c894302142df806d00e201bc92c94331d1a45a495a915110f2371c443449ba4fa01b4038888910da21ec2e08dc722a245a42ab889888eb37744104469906e377440a42cf810a0b3c234845d912211744364469859e0214227888308d2126443e444f80e2113c432912b10d10b3e0bc8485089a126c03f808500da11d424b84a1096e0b3c82e44b780da01bc1f8886d107638cc37e87c90c82218a250c08509420fc443682b510751286036807120be0f8c830449b87ae2b2a24bc06d00de213c41b855d1226205223ace1d091e11d442782f110b911d623a886d0aba22644108dd70bfe170c3b7447580e201bc23a8869104e175c15c92c488eb375c178872f25b620c2234c06d10ce222c44884691105110e227844288bb01b4038806b111222047078de50c8505e60bc8649010a1134221844b089d11562ae8d16889f01c40358e0f05e21cbc8a8927a8897110c09e844a889b01c403788591116224470286db0f8a4c44417444b80da01c4035806f1c1e1cbc37a82f1108e21747198898888701b4038806f109e21b44348e0522561e1443286fd027a38cc41d417982be0aac2e28179088349b43154417888205e4155841682f33a3c0bc860903e63a3c8c3807100de397c788875707c23c5a220c64f00e201bc220918b1e220f5c1f084be88830d9c22083fd1aad11063f28417054a2c2c2478441088620f441c8435107d110e2218853109a10d4428444380d601bc21c444180da01c40378801100a201c3ff87fd1bba177437d82790dfe203c6e38e27101110fe3fe85d704f110e66ee84318df210be0b282628857469c7474417a4da238a205d37b1b8d0f4e6e3874b1bf90ed603680711b8e43b44374367802a1fe21adc6dd1e350bc6038806b00de383c7118e0485df49b45d541e5a1de079459042eb881626d20c5c18b136906760ce822085d34904114428d80425094616426fa2ae09344f5426d976a2bbc02b93d684cb38ec71e862a844f234469a8d74843f32e461940fb832e35da076c15101c5005600a826f067603ec6bf801504de0cec10f836701c6351407d84430872083c07689c9135e1de47af85dd049628cc371914b21ea1bbc1368f51055e089c51c877914664b9c2478b151c5a2862113c9c9067603b4713931f145a10243a285dd091e03f42188e2509fe306a10fc01504de0cec07d8443041e35fc244828c83af17642ee89d282a346545bb40fb802a09bc19d8a2b044e03ec515874f03ad03ee00a89b104de0cec51589cb1436087c51f855d01f6291c4468150844f112c51e421f802a286c51589b104de0cec4e58651043e29042f0859f0a6e054210fc31701aa147c26384170d4a112c5238a851c4e28f20ebc01504de0cec0a8c44f041d049e2ae8cb681f717f446940d18e5645cc3df40ab8452302410f4015802a1ddc4df8651223e03ec29c801501a222944d889b70156049c97387c50cd60054328911f0a3a156c602857b07da08dc178814f936a10cc4d74127802a123c24a8127136903ee07d8015136103ee1078015086a26ba068c0151362005421c89ae8163499c90e401581560054058830d02a203ec0eb848f01a202c4328911f029e14e451f8495093229541138a4a829f194488f88cf016245cc0a78eef02a2034405580150a3a3d7c37486e30cd643d477286c3055e0994169c3ed0e2e083a132c5790afe36842af823705d20a841538aa483af02ac06892e70f821b940a880151ebd0546328911f02a214e40eb89d0844f12044b541d78ca202ac068911f139602c42fe830d0a3a) (ReplayFast.packedGroup 6 0x263d087f50bfe154c651800180020d9c3f5400180021f8c035806f001210bc357400982aa01b403587ed1bfa1f92000c001001200b41b3806d00e201ac005881d102a1f344da8819080e061c750400b801600040048367006221c45178851076a1d2c6e7403180da01ac6fe80310d5a20b48a58b34806301b4038806b07a5002e000802d0fb603e43ea400180da01c400086ad0d56452c8a8800b001200b43ec881d10e2035c7af882c80030024016806d00d600c400087d9103a37f44384031805a0d9c036806b0fa2024440a4001805a1f2c03680710002002e6e3846b081221ba000c7ed0eaa1bf48a88601000249b43fc85c500da01ac03785c11bfa2044877881305462f4466a881680030024016806d00e201ac00088890fc221ec6e387550d66055a000c00b000200c40048a2f110601b4038806b1b8e1d543598dfd13690006004927d00da01c403780490f061bfc041800101be0024038806f256a2212000c00900621fe4327927d00921e0c37f80830dba1e1437e86b30db600b4215836700da01bc06d88571c6600044208865054635f206dc00924fa01243c186ff01061b1c036807108d6161c2a9916880930024038806f00923814041c06d00e2221c236887e809301c40379151009238140cf889280931d5437e91510ff2193c016842b06ce01b40378e0710ba38cc42382a31afa21a40248878806300b4038806f00621d4436d8e050fb900c6004802d0fb201b4038846d0fad002e004802d06ce002c3e887e10fb200c43e7400b86ce0024036807100d6002c444885f030e3a8420488808017002403680710016373c35591511c2e207443880d725fa20b2005c00906ce01b4038806b102a215c70b87550d660242004c009001620840058e27027226d2005c36700da01ac0aa815d001621446fe80d71851002e0aa808324da1fe4005864902ba036c2e2806d00e2373c0c386ad0d62452c3878b3505b60abc98f883d1c0211c423790528107002c713815d02aa01b4035815f0dd61ac4041415f9c4e2cd4517400b82ba0554004836710be057c005889082bf373c356914b166a21ea0aec00902ba002c448887b08662202005c0db0012212c15187f9005a10ac005415d9c4e20bc41484331055055601687ca81b7002401680db0fc2389c3ed87d5005a03e621987d681b7036c036806b02aa389c4da80f9145d0556004806d00d621ec0aa86fb0d62055e6fe882082ab002423a40db81b6373c35586f51bba04e640c84331035036e016836700da01ac06d87d081f337b46ee40f58b7e488a06dc8151bba1bec35880919bfa2142041cdfd145d0026004808300e201bc70287850dfa02441b38468812301c40378e050db61f143c286fd00da38cc988882281070d9c004802d00da01ac03787dd108e217471986fb0d624a044dd40098ff200b421582a3010603d407c80091116002e240926d263100262fe802d00e201bc70287850f061b6c35986dd0f8a4c4441387cb0003154c0058009000201b4038806b00de0ee47318e0d066a4ad40ab815507de060c18e809101b503e62fe81390aa60bc407c87d282731f744348dcf1b7e375a07cc07100de373c35786b30db6057207ac08305460d9c42e884f06ce00b42ab87f9085601c4035806f1c0a0bc43c188590dba193c2408e0d11f6214c1f6885b0baa12e42648cf0810717f41b3807100de020c42e85531c0a1b6c19a881481071fe4241802d08560a8c2b59319010616d420780f9111621fc24a85d501e903e6038806f1c0a1b1c2a985fd0cda4ad48b482af0b8209445878876810703e4041848f0ff2120c016842b054615ac98c802d01eb01c4037813922763812041c7f9090600b421582a30ad64c6423b80f501f2020c09cc7dd1116373c8fe86aa81f301bc2c185890bae2e8441840f5890600b421582a30ff215ac98c807101ea18bc33687dd1116061c8b08dce81eb120c23b87f9005a10ac151856b2632020c445849510fd020e1d1848300e201bc2a98e05258a464436382af0f1609442b580830bfa01ac07a83d506562d648b440f587da0f742be82d72015037e2a98d168093170466a402d8ff20d9c20b802c80630ae403680711c2e482c575402d806200b403e403180da0124247803101be20dc4128733244a34da06fc02d0092123c01880df02be1f9a06fc06d00de10fc3ff4031805a00c407c4049806200b407c806f01ea037c0188049106e0b3441182b921310126016803101be01bc09c806d02f2175413c804882f3214c018802d01be04e40afc2b503dd04e6036806f10021ffc21f880e81bf00c401680df0272057c4058495100d057e016803101be04e40af89e3092a20fa0afc02d0062037c09c806d00de0a2c37c86db02ca1bf42fe815f02f107be036806f05161be40b2806b04c505e6035806f04c621720afc07100de15640aec54f0b0a183209cc06d00d601bc42f880f0272212a06fc031005a037a09cc431051503e6035806f10be203c4258439104103d60168e7881bf037c0bc84950ff5037e036807100de216444889e31016222c71985591e921532018d4330061012640a855f122500c6016806d00e201bc01881ef20ad00c601680310c9218142e2815d02be1102018c07100d601bc0f7900e805b01c4035806f01be07cc0168031201e36bc6694031805a)) (q (ReplayFast.packedGroup 6 0xb540808005022e38c207bc5c50b8e0044933815f04f603dc2e385c51cd6106c0898901034223f20afc11f02a3171c93380fe81df02e41a785c70b8a37846ef8def05e6499c29d84fb01de03fc6de40ef8b8e499c0e080190c46187c2148917068236e439180b11b66499489b810105d205dc0ad8dc08173083c64983d90325015602580190b8e188c30f81c1003e361419983c505d100460d580190b8e171478f8dd900aa3d4c2a1853b06fa0d3c27d8f4d0172004400740b99bb63d5202ac0191e3e15cc2e285c71cfe36ac2e284f500374e6c4eb401982a203bc2e385c50a8603bc00c80551a3e37ba00cc5a10b3a00640af92068033006402a80ef0b8e17141f3853f1f0637bc94681e707ba006a00cc05501de083c2e385c504ca14fc05c8def19d601947b98019069a0d4c7c1426582be015407785c70b4216742e285171a3e361c6f74055857e0f6407782bf07be188430f805504ca2f3a02ac15f01de015410785c7065a1efa16fc5431f350afe0778c9301de083c15f83611f050afe0778375041d099e01580291d99064e0c9826706da3782133c35506c6377a132c7810795057e0778c9282a303bc01fc5c70b8a361a00dc20f0c42171c30f8f9b1bde0d447b9832d0662006c01f83d081df057c0a8924b16f6072412280ef0c42171413283891f1e2f2a132c59d0b4a185c2e282df0bea357c05289bd13ae29c44f5824b057e24420a8c15f048a18842e385a10b3a185c2e283a31f1e12f41f48d2082133db460640ef8c42188c07781510b8a09dc084833a81df038c31086230c2e171430f80ef04ee0992077c5c70b8a03ba084cea7021237620b0c51917bd057e1228161014a057c31085c50b460d2c0ec937107ba15bc1f183e91f1e11dc1338fa2869702940af86210b42167430b85c50a320d9c1778efb0b163ea431e8a5b1b024a820b0c24502be18842e385c517be4dc41ee8f8f074505360a68e9482bf09142e3859d0b8a0d2c0b0815e874717145e5415f97be0d9a087c72702bd042631086230c2e187c087810904ca483c732439d8b8e17147be43678ae23ea21adc5c517bd0d665f08e2e8657083c1f38c9684671224119431f873626ea11ac5d3197a3af43d58f4f0eea1c6c3c581810a0a15ec11a81788467182411940b3917e02cc3e441e9899207a218ec5c307590a860ee8d1484a728d41298279814a29b2129c8cd0ab602949ad86490b8a16fc12986e90dda452c364860d0f5a18042c78603062e03e42738cdd13d2392451242539376094c06b893084a726ec7af89d4818726d44ad89e280db131c13c405da45a004a02ccb83129501062ef80a50082178c29d805900da0ff4061805d00d9030e03680590bbe02940618e2714e60d6432583fd0716097c1868933063e275a0a0c4a30975016606180590bbe02942f1804100da389c53983590b923a0c05c8253028210d45fb8d711ad61ebc5704253814a010474180c30bbe178c534832b00da389ca0f8a7306b21724577840304a6148c646824b086a2fda129c4351ad5030e2ef808f814a26f202cc0a5008201b471385df283e29cc2f18a690c962a7c2e4859d176a016458b8b8916f226ec59780c3084a2a1c04784870ad63804129408f98be39545a74059814a2ed4534832b1c4e507c02c8b09182501660528bb514d20cac713941f00b2092c7c440598a3e389c052941f13aa300c5de842506ce367c0cf87ab153a2f6418686c70f16023a020c06d1c4e177ca0f804105420c744de855300da3d742ef8e2714e6178c534864b0c0a016454e8379054636247898ba880b3133454f85c90496306c3cb859b0dc61dc436d928f072e338c02c8ae1152a2af202ccd4b0546012402c431d8bbe29b2150c04100da389c2ef941f06b2192c3028aef054227544dd8b0104960de466689828543177c0368e2714e6178c5348a9f0b9226f42668e27283e0c747138c0306ce2f62020c5df137a01b471385df283e178c5348a9f0b520d6c4ea8c0306ce2f647ae8041177a109428e85271b2e2f22020c5df0bc629a426681e10542254c0208ba886cf11fc3638cd486b7092c2ef85e314d201b47138a73153e372c53643598bbe0cd60528a368657131c2668d9a84a7094c58e431d84961c843bf84d3251d0c262288c20860b243410742f18aba2cf201ac03521cd0b7e16f865885df17c41f485f4859f4d4c3228b98851710cc4d842798bb22b62128c2d116a902062e1808084670a9498c41f38a6617845ab41ef89de3cf20e9c06715ca13da000c0010f6d072e00091a08307000462c41798002460a0afc0010d1d004e000801282bb000432e4157936a25644f14155a4161192001c56900062ad207cc62d01f104e60488a3b086a28b207cca2d012214ac20a8a4e80c7182c03140df8ab230ea048c0a50121036e2ae8a1c8123294c52889b3041e19248fa888d075e14745168a4b139a29342ad824b0396265c0488b2d199a28746988928812317fc5274083860a0c2428d406f86b2083a034c06900ca33ac01d90bb2072020c866806f21860bcc080841b06a6116c835408381060f94861408399d642ec038c353041d01be1f390d080db177c5e5406b878226d2024cb5d137900c686684fd218100b600081d2801717043064009a1fa398c714866b0cad00060008009073a00042e885cf1055) (q (ReplayFast.packedGroup 6 0x30041168fa906560d3c00883e31f2200ac76e83030cee322437082d5047e07d41ce84491e8a2802015c5c7038248e40fa8e1f155648bc39e40118b8a171c5ef853b1f3600646008f190022065401581ab014a29a45318edb0eda1bb42e289bd00323cfc64482d50c8a0612015c0110032171c31185c50c3e3b74110822f17c2068403d400d8032171c31185c50c3e0724006853b17be076c008802b1dba08845f0899d0a42266a015c0190b8e188c30f819701ed00462e381f50382006479f8edd03ee3c62006c00d0056003403c80ad0022001404c40ad800a171c2e2834f0a86325a04cc5c7038213ec04c850d1f363e0c1ce8edd089200a41d482c7087a1ec204cc5c50b8e070427d8f9f1dbe00a45f080991f0e10dc163409998c626ba03cc00d0a22144c7d44011801a0044015c0b91bdd004600680111f0614347c340118022003427d80050032188c30f802b0a1a3e6c64b820f071e01e41148edd18f600a459d80991f2100ae00884fb000a171c2d0859d0b8a14542a1834f015a3e7c7ba802b01261c9c33c8b3a815b0064311861f00f208a463d80ad1daa3e2c0148bb9167502b676f8f9300522cec04ccee10259004600c8005001a3cfc2888f291e6a02b470580111d86001400c8f351ba63ca41ae820f071a31ec79782f9013102b600c8f3f1e6a004476185c70c46171430f8073045202860528be0802300642e385c500f2070c07d81c11e4a008c70581f5043d003600c800d1ba6001479a8373041e14747a185130725003628e84fb000a00342bb8f9f0a263dec1b1820f071e004403cc04b0385004600c8c010b8e188c2e2861f1daa00a46d68f8b18f6386411481fd18562f82006c0050aee379a002c00500f2004400680eb007d003603c8011000a00640068ec31e4a0156271803f8b8e1714680400d80f200fc0088005001a0d3c2e385c50146016c33791b100aa2f7c27d8bcb07fe11245318a37144e0c5c7668c851de1015601f834f000a004400680a300f2016c33b869d016213ec5b18edf1eea138c27a8530804b106c7894011807e0ddc00c80bd00aa004408480a11d450046002801100f2147401f837718f2052c2e380ef0266015405e834f004a00a459d80ad0cea1a2c7568b4307b63dfa012c14b06ee0d3c76780ad004e38bc47f81011d36349c33a868b07b62d0c76c401181de015405e800500f200fc1bb8011021202dc7678e03004a02b205bc61f0032188c11485c702660d3c2e28029167619c433e80ad1c2207f405b814b1a0e11247cb8e42815b171c2e280ad19ad042600280790032171c2e28f291d8600a40568dac81df0fe401f40778a3e042202ac0bd007e0d3c002801900ee0ea41de83c51da23cbc02a8e1480ef01dc63d83dd1f2501de05e8005007e0d3c07780050892187c00c86230452171c2e2807717c2380a03bc4490b8a01da077c0110032052c0778ed11e5e3854181922f016d03be31085c70c460bfc8bf816c817b00fc1bb80bc807f00fc03c40eb9b92138c6ef40b1816201e603c83fd074500be76e80191e7e171c31185c50c3e08a470f8be108920ea401740bd9bc216842ce85a50b8a168c1eb83db07f20ff46f18deb194e28042118a9880f300142e385c50a8637bc76e83d900f102ee0c0810f1a4902e62868df0813300a41a784fb013219bc38e833e81330d3c00c8d471d4501e610780190b8e188c2e2861f06d60d847b48f29065a0f141d482291c2207f43cc810104790156386802e8023006405180991c1500361338ddf006e3722002c05502a20014065811f00f1001600285c70b8a2f7c03c80050a3a004400c86210b8e16842ce86170b8a02ec05e851701d604640068e611d460fa425e80b91e75003603c8011000a02ec05e80eb023216842ce851d0a2e18842e386170b8a00346de8dc507d212f46f580b9821212b421385291ac9003603c801101720d3c00280bb017a03ac08c85a10b3a147428b84fb020206ac2e38d270cde46c407781f101463b8c72e8e9f190605c40068d3b07d2109c78a40ef8c42185c2e291d71b4e15cc1f484bd1ba202d2075c5a10b3a147428b84fb003236e471c8e411c6234ac3378671236219f48eb8e352286006471c81f50422013c62583e31c8d02f62e3851317fe394a05dc51d01d502c62e3835a815b13ec5ef4079802201e405680b11b7204446e240b18b8e02c2056c5c7016201e408a81131c5501e62e385c5117609d4484400581720d3c00881ab0032188431186170b8a187c002837d18ea37bc79f802b01de05fc59d866f0ce219dc8dc867d0dc201e490e80bb017a39ec74a810d0c8e05bc45d407980323cfc2e38bff1e0608b4051807905aa2e7c11f4079a372006479f81191cf6171c5ff8f031d76028c080817d1ec605c408b80f102ee02b474a926502b63a440a58e1f00f23c6208bc4271f461e747d440ef81de02e4002801906fa31d40658def1e7e028c08b8691023e3a4c0a68eba822f02bc0a88e7a81df02e4002837d1bde044c63a841b0356171c2e288fd1176119c4524005817203bc002839081ef3bfc0e040eb8b4216748bc8518800b00442e385c50a76001413b80f701d6047a07bc5c70b42167407b40058b8a171c29d85a10b3a001407bcbff07ba146a002c5c50b8e004429d84fb038207d400c86230c3e03dc71c827304ee) (ReplayFast.packedGroup 6 0x2b600282228143001405f409d800a380204cc0052279025e0029166812700140d24091800a086a046c005227d01e6002862a80ef00142dd406796a6055a030c483002d00668cb8012802f005c00a89f71366273400c80f914a6017e2ad831c8033273409c8a4b057217f42e1801700320c746608551118215740d58b7d00be015c50e405f85aa2ba4389814680b7149c107405584960ae43344049858a0b0c0bc403f8ba63af2015c3ef041d00664e6803f027226cc18e80550032156c2af8ae6803300ac02a80490c9e00641e787130abe2a5c5568ae9028e04e2024c0490abe2bb202ac049005601543278a5080ab00ac02a802301b5015600c89f7002e01542ad8a4a80ab0f3c4d98a4d13c224a40598138809f0c5410740498032023201fc01913ed00ae5248019005627cc2198c7e805724a44e680171366061c01586e5166a170c1cd8d38805f16fc3a0402b8e121d7416d82af0572294c048931f07ea3e62011c0050285006600a8017814a2942008cf810dc5001e04e80e8800b001400886210c4603b400386170b8a0e82008c0050022188430b811d0046001e00380170032001431085c70c46185c2e2861f07120dfc9b88bdf1f0639ec687817e800f005c00286210c2e001c1c4802389860e8a003c0fd0032005c00285c70b4216742e2811b1ea60e8c5ef91bf000d006600880050c3e188c01185c7038200f46c28097023a0064174818907d2005c015838112160e2430b8621097a02942e28c8119f63592015c02b07d20014008861f0c46008c2e381c1007a361404b811d00320ba40c486210c2e05fc73d8cf71f4500ae00280230b8e005c2ce83e90c2e188425e9179014a16842e2851d00560dfc28c807714d1008e01189170c42185c3cf8d028047005c0028023071200ae00383a2804700143108623004603b430f80190c4600ac11480a50b8e17141ac402b804646540024023814a004400286210b8e188c30b85c50c3e0474717817f14c6138c7208b930745005e00280190c46187c01182b7002d008e0f38004802f001494680050022005c08e820f014a188431185c502da008c01580791d36380c0a98bcd122d00ae00c8e2f1c7207f40274023841e171456a843515c1005e0528011000a006431085c70c46171430f8067231238dc11488a306b2001408e80e280230e8c00380050b8e16842ce85c500220e241bf8f5302c2001400883891ea60e147a5917900aa3b1a008c5c70b8a2e32006c365041d001e31086170985001600680050032171c2e2801109f6001c00b8dd31e123b9c60091d7236219bc011834f23d6150c79f40238032171c181805b00be3b0c01180270202499c0728e38802f1714003801109f6003400280190b8e188c30f802f0382499c0fa8eff002e063c01f8c0100563bf41168c8323e646c436f866f047e0b54024834f23d60b7a015c0191802187c31185c703823bfc0c7801703ea499c27d86210c2e15dc030802b05aa024c02d805f004e04040728e3102fe394c46a850b1c85024e337867723621b84641823f04563b8a015c061041e17142bb861f0032188c2e381c11dfe063c00b8225003e499c27d80490cde46c4641800f041200aa030c5c70b8a0d3c2a18c608093016c02f802702020394682403f800e187c00c86230b8e00bc0e08eff031e08942e2801109f600340028de71b9a15dc6418def1be21b342a1850b0e4e0d3c050402b869e3c0c27d802b1de22be4337871d01263bd42858f048057171c10e8c7b1a163bd477c8085025a039c3938e310cf2280a003c007247200140cc8d850096011c01185c7038207d4008800d0b8a00ac01f8de71b6a377c2bb8c33076637bc6f8831b0a16378201fc61f0c420f542e385c5007e38647b78e4b0e8e0d3c0c68045814a012201fc4fb0aee00fc7b98ef11eea23542858f68807f13ec030866f0ce21c7433e80931866387c710850b1c2100ae00c8f351ba6382c792828100c1001e008800d000a00642e385a10b3a188c2e2861f005e3cd46e98ec31dce00a401f851900563cfc0fa82291b0e47ac11783490a52138c51b8a451e4a011419983a90866001a01fc019005e3b0c0068ee70322374c0148005180236a479a85c5002213ec2e3851d0a8600fc1a781f506060744117866f0ce2156c38e91b10d0e073c0db8c871b46092c2858a371e520b1c04992930bba101417d8c8c805f1714006801109f6001400c85c70c46187c04c802f1bce37342bb8c851bde37c43668543007e142c393834f045202866f08bb30126344a017c0110b8a003404c84fb000a00642e386230c3e30040178efd0aee3c0c7828543007e142c1a782291dea0c0c337871d025a024c77c8c7b1de100be00885c5013200a427d80050b8e321436291b10cfa19bc59d834f23d602b42a18f9b005e01843c08f72813313ec00680051b923afc76a88d50aee3b3c76e850b1dbd00fe00884fb0b8e17142a1834f007e14740068005003229ec04c8dd31d863b9c60081d117862f8204cc4fb00f2372475f8edf11aa142c76740798b8e1714050403f801a001400c8de71dfa01e479a402b802213ec00680050032171c2e2802b23d600fc2bb8de71dfa01e676a8c0102e6321201fc5c50b8e00647618be10a5200fa015c0a50739004600680050032171c2e2853b17be37bc79f8f9b1e06))))) (q (q (q (ReplayFast.packedGroup 6 0x96c0d58a1481070a94168829a8103006c01482a50c120cfc0b588fb069e1952014c01b054a1824014813d067e05ac47d83e106aa16e41a483410532260414682e300fe02aa014c01b189e3e7462780570036023c13c8139005217240408083061a02340d4812303de0c2453e818f07320abc13281550dcd02362e182790bfe0b1c26681bb0b86080410e821f032e092c20384930f2e1f04162408380ae006c62780810ad23e542f240818b5209e41408081170214740f7808d022607ea040c281048609e2014c0570522350c02b8c4f05220a0420082ed058e020416a801b04f215a4152814b0c120b84080825501062c9c55c80ad23c6019428e808d0732420487190711f9e05d401481c681070a0420084d504f22e0428e808d03f6044c0ea8082815b02b492b84ef0b6d0a4617682c70ad20a445cd408181020bb600d8c4f011e170c13c80570272057c0ddc1c3025b0e64198812d270d020630d8c4f0036015c163808103760a44140418f87e2063a148c53509aa3c320ddcc4f00ae09e42b481bb1f2a090e18681ef8612048c1cc82830e5e45441b08464837706ec26a8c4f04f2015c20081d503de2e0428e81fb011a044c04141fb831228bc12181ce81070e6461790db07c6020a040c2c7189e006c13c80570ad204e4152860916be2e6c8f1830d050214740468081046e088411482ed00fe0a44056408d8402087412181968103147414186dd0f26160200dc5690036023419f804103f6504200dc01b054a15a40478279048a088411481dd00fe0bbc04082c685df015c2b485e316be15bc5cd925718a9006e0d582790bfe023c09c801a83f70a942b481fb061a123c072808f0b8609e402b83090bfe0e647548729145d07ee0fd864d05920ade02082ee83f709e41c6839900ae0a942b480e50bfe023c09c82b700e607ec14083b70d9e0be20fdcf9503f60b1a15bc38d07c209cc1ed8e9c82d70cfc09e82a5056e04cc00b85b5060e05aa1c6c05702bd0dfe5538d010272152c2a68397098a0a9409e833f06fe0d541a48341071a05ae2b4828d130205ac27b438d869e01f21bfc2b7072e04e42a642b7827a0cfc1ac42a7827a3ad211ac12906fd06de202841c817f065c10f8333041102660db853b17be08d41538099017e15c47d54235858e34041be808f056e2e2a0dbcd0104ee2f7c1c682c7098e0df40af81b701d60cd420386a4836f06dc0fa85bf058e0b540e185fd04690e361be8d01058e131c13b8bdf1a02054c22c808e871709d40ce8bd719810e16062807686ff50ec09e437d989e00541bbc04503f90dd6244879e86e716fc1e3437193a6147c4e8436f80b6274a1b6d03f08c641221b0c265031e12440c9420f86c2083a1b5c36b041d0da61b7820e86bf0d7c107436786d2083a1b2c371041d0ce619c820e86c710ec107435d88be12321adc45f0825005e23c801686b311ec00b435588fa005a1a9c3eb002d0d461d28016869f127c00b434d894a005a1a5c473002d04fe09f8016827b04f400b4349881e005a1a0c411002d0cfe24280168177120400b405380a602ea001c6070005052607b8148867716fc2a343338b823322071c5b301c50bc60c382f0866313342e985fd08fe0e64203877f11d24bbc9cb41458bfa051474c418b831602944da432b9a5e3a1c319431b835a087218ad407032d0c46295820e860733b475e42ff939210cc4e742fb8572272a17cca9f0cc90bce1c58a93041d0346068820e830b0934125818482330e5408c40df81be054a05fc56b017d0b7e51789f3268a04ea105c2a3041504460c38110814b0294637401b814a006a113c0a5044d09be052826e831702940c541a7814a069a16ec0a51b110b1e0528a68858b029468d42c3814a29fa15fc0a509a10ade05293ac8503029446f427b814a2d2a13bc0a514ed09d60528d7284db02946bd4123814a048a133c0a527c9099605293aa847f02945da423d814a1f7a117c0a5101908ae0528bf6844b02946204223814a2db210fc0a519e508760528bd8843702945634211814a2d3a104c0a519fd080e0528c6a8403029468641ff814a21aa0fec0a5126507c6052896c83c7029449c41db814a2cba0e8c0a51779073e0528be88393029452d41c3814a29c20dbc0a50fed06960528af48347029455941a1814a2c120cec0a51955065e0528d22832b02946294193814a35d20c7c0a51b2906360528c1e831302946aa4185814a2ea20c0c0a5187105fe052884882fb02945ca4179814a2a720bbc0a512c905ce052895e82df02944f54161814a26120afc0a5144d05760528ae082b302945224157814a2a1a0a9c0a513410546052893e829b02944eb4143814a25fa0a0c0a512a504ee052897681d3029407493f114c504e6052826c826704ec00b412d892628ba085d3530c8a042a08dd3530c8a2a2a08cc89b041d045e0ae86d0822b2eb461a41138622083a088c11104060562088c20125ea1ab4358914b0e1e09840ff82dc821f46bc00b410d8b8645a204cc56b090e0262084d0b9216a118c82d40f999ea270c4fd89a911da27f207bc0f7028212d46ac40f7894635e2077ca41147e286c5968a2a81db189462640eb9c4e005a002c005033903960028cca81c700140d140db800a3cca05fc00517a102f60028cba817300145d840b7800a078a058c0051989) (ReplayFast.packedGroup 6 0x22e099864b0045020606b811080d70294175404d8082121c32580970be6159c04c4041808212a45e5404586ee455a020c041039209e40228d0102be39f407540458c96006c035860506f2011410881391e250116302864b06f203ac00d827900d601141638a9f011e13542b486030cca37dc36784f717360c340158282808b03ac1cc801b0c0601ac94786db24f219940a885870409010602281c9003609e4035804d0102086c93c8f130d9e032c07583990b86048c15f84db0252058c03980408103013407582790036077c2e1860300d649e47858913151218340b286db0e121bb488281ff04060acc131869f03621d7a026c0eb04f208441cc801b04fa0b0c0ab8a9f1c5101160e48279008a09e4047801b03be0df407592090dd21b6c882815e808b0df4075801b00d6055c10d920907321ba4371812b0db645440f18549055212242ca846b0252022a020cdfb1eb2383200dc01b02de057c020824118c90106020806b008a01fc040861904f203ac1cc85ff011e1d0c0ac85c3021a444c204910d0d8e0abc247928f11ee0b1a022c247008201ac1398f211e3a1834376808f017e0532020c23718ca09b200dc16f04f201ac04785c30036010416387490b5a0a846b140418bc615bc026401b80d609e402085ff003603ac0c5808f0b861834376808d008a006c22b408d811e02342198f5f045502367af81ce8083023c00d82790bfe02340208399016d010600d808f0b8601ac2ff86650db60d74151860512e6340447d80b7008218ec2a491050b2a07749bb84da808317fc00d818b011e170c061848f0cca1b6c02082a30bf60abc16f840b0252111c882847f03ba0b1c8a0853501c5030e2ff86850dfe309c0c589f305e204ea046c01b011e09e42ff808d0ad2340473e80b780d604e418d408d854609e403580b70186023c151808c8187030c10e4133811e09e40b58133031f154c13c413384ce0a8c099416b93e606240e78553063904ce00d85c122d21b1c33387c1011e050406b9157026609e20b3c1ad0319055609e8016828305840a0831d02ed030e24380c28273087c06b81f08267165c124858d04960cac0c640e9891e0d62072c3651f79036e1528279046a059a061c08f017601ac3008025153e183437680bf86ee3d7a012c025091601ae2ae815e804b0cd419f80bf011e030c54f806b0c4a01fc10b81290c0205bc7898025019639b488040c389120cfc3008a9f22d2454403580bf01863d5c13c40c387e228ba05fc48b02bd01ae05f8489067e122c035820109220822035c55d0c36123c02085f1055e2a7c244833f0c02189403f862900d6030c248934313c60dec4da40c3867e1804312807f0c52088c112837b13e901ae300860d0dda45a437a80db09224d0c061806b034a07dc88940db844627d40ae823b0d5102fe2448361067d02f6152801b00fe02b431287a300fe2a7c13c80ad0aa204a409e815f073217fc984833480ff182403f80db179501fe3a180ab0abe053400d826d066a17047d2807f0385022e478848901162f1a056c619003603a2055c01b02a5029e18b83728103006c03e407f80360a94072807c803701fc04082c90036029c14982e4814f3ad400dc07f0156006c13c80a7069902ae13c801b054a029c09e833f002e04cc1a488f10519029e6808e7d02bd0206040807f0c9a0ada040c01b1a0209e42aa84c9010207742df8c8a8103006c68082790992155403f82a505360a5c094813d0b5a091481480810c32082a040c5f1091e1a3410b821e80ff09e404780ad014e0abc03f813d0252020462780ab06160672055c07f027a02b42048129003634042df84db0156029c00d8d010aaa01fc157813d0c023eca056c01b1a02155405382af00fe04f43008081189e064c4fa8fc51f660822055c2090686065a053c0a717f2077400d8d01026209e2053c07f027a0204627801b1a02023c0538407031227cc02f81ce814f006c03f813d1a02029c13c85bf0aaa308a053c01b011e01fc14a8249027a04a468085bf229609e4264825b09b606ac73b81971502087203fc081189e006c68085bf054a01fc053829b053207741248279047e13242a5877f0db61f1430082270e4210240c989f5262208aa053ceb5010212242a280cb055e01fc09182270c02006c68085bf04f2132405382490cc2023c371825c814f006c6808279099201fc091822704ee180414e81dd011e152c557877f03262b240c6407f8102122415281690102122403f834f0266005c1a4828c8103029c153801b1a0209e4053833f027a070c46880ab055e02041aa85b9053a0774557408181560abc053813d0036340413d827903860e5c1ef83e3272e0b1c1a883e1010204cc2d585b5051a468c28d40ab814e04f415282990b720202053c0a71d6a070c053801b1a0209e40558e7d040102ae13c801b1a0213242df9409041250242fe84090baa0c543e091910f2e127469740a7839204a40e180ab017a195416a81c3025202ac24980a710660532053c01b1a0209e4264823f092609f43e087c50f8e1d943a6866b0e06385c7698397118607b418683ed1d82073c892857d112a029c5d340ab84f250241a1820881030cfc014c35507c2005a00dc081003600a413c805702720a940478569017e02361cc85c30bfe308c8b4914b0d8e1524882859703ba)) (q (ReplayFast.packedGroup 6 0x7de796800083e734cc00041f19b2200020f7c015164907b600a875a83c700545d641e19ce200020efcd570001076e6f4800083af364c00041d5802a2a320e8c01508c1073e14780008393005460a41c7802a2e920e1c01519e906ee00a8aa8836f2df400041b18eee00020d4c01514e9069e00a88ee834b1de400041a3864e00020d0c015081906761738000832f47d400041959c8a00020c9c5f90001063e31f8000831b0054156418ba23e00020c4c59f000106162f780008303193c000417f8bda00020bec5eb000105e62f0800082ef00544e14173802a32820b7c015177505ae00a89fa82cf00543f44165802a27ca0b0c01513e1057e00a8b2282bb00544904159802a0b320abc0150595055600a8b2a82a700545984151802a32620a6c01513fd05162998000828714dc0004141802a2eda09fc015048d04ee00a89f8827300544fe41378a720002099c42d000104ae2108000824700544c64117802a2e5a088c01513b5043600a929081e7005413840eb802a0912074c015009a230402240e3802a15742a98c6881bf025c49240db812e252206ac01505a1033600a89f481930a9409e829a818f00043278eb68187269415c80bf802a26a205ec0150ea614b205bc0971275019605d84b8804b0004012877711f215c486540258002005403285e10842186430e80b7251a079c7798001002a019479680b70bc2079c83e8f31048e362c01290a0816f3efc10790bf07ce432a032c0bd00ca02dc7df4065817a232403240bda17e083c7df807119d642da05bc36b22e642da05ac0150546509467c40ad9472291c056843314b902b67808001015a28a405a8a65016e1de45358e4d147102de51c833d148d02d600080ad1452193c1e78a6b0aba28e452389d903ae10147808a6f099a2c244df40b38e9e0002056c0011472291c3a7833c81574ca490593f4813315742ad8bd2812f28ac02f8097002a27cc5178bf51391025e4e489af000228e404b8a2b23ea147429c85371462170c2ee8a33098e28d4628839b0ee2107c28140979456017c047c363145d017e00080f7147226bc4e4805f000200544f982b90b8617f43278a3103e628cc7728147016643d410389df19aa008c50c405f802a27cc02f89c8802b0054000408b80c202e2040c98b0366279203fc48f09260cfc0aa407b8932124c4bd4075827a2cda035c5c30bfe025c0a2404d93e627d421989f8808b0bfc4e54041a096109c86740378922433a017c001002a0b344fa8a410eb641b4014cd6117de00bc6b3402586c6265200dc92d13f629544e88a6525fa26da009c0c70709002e010813f00510006047833502b2000421981c88003004c000800b008201347a28181067a0892009c1c30bfa00041be818f035a0532005c00b0c06063c12680448017170c000800b0c0a010432681e10162340413c84c901be002c020802502dd002e05e800b00020df45e5400b84ea063c13740098bfa170420285d50cc10006047801b031e09e42ff80010b2e0112000c33504f217fc0c780010b3210148ab801b01ae050a000c01b0002035c54f818f04f217fc331814315920b72000ca9f031e09e42ff860d0dda3d7c1158001153e063c13c85ff00361834376804108660cf4004806b0c963342004c18f003609e42ff8001067a10cc0c580410116111403d40018e86063c00d8001066a002404785c104f217fc30686fd0dda0e6c3e0800b00262bcc0ca40138b8217fc30686ed01ae098433286db0d6601d415a82bb02fe333408380cd049e3eb42cb80370a920bd432f80130d4e1b4c74b858d1bfa04dc3ba40758b823af42c68ccc801709e40b0817303e20ad456680c90cda18dc0948061072e03a2004c01b03fa0cd42e0827902660e6c3c5818f001609b42be857b06d21474000800902bd002e099807a801304cc00d82790bfe063c63684f903562e0c05a4001866a01fc0b78743031e006c00585c104f217fc099839b0f82000431985d519820572000c74304f2063c00d800b0b820e6c3e09311197a1cfc8a5807f057a0aec0478133075217fc00d818f001204a40008405034e395c0a140018bfe063c00d8e630db617041cd870900ea02042ff85c110aa0fcc34f809901ae035411e80008133107412e8597076101d600d85ff031e08bc0f182bf1cae374420e80cd049e3eb403a8e97061e045a004c01b0266063c0bc82af0bfe170411d800903ba0a7c0a080978492333203fc18f0036002c2e08cbd229601fc0bb8af303b501fe13c839b0f820ad44688632801709e42ff816100161bb40c68b3502f90096056807e8037025c13e807f015a006c13c85ff0156023c2e18025031e026405b819719aa059c8a880cb01b502de13e807f015a006c11382790bfe0a9405585c3016e08ec475821d045600249f38ebd03ba04f49d040b784f217fc03f80ad054a080c4fa8e6327ce3af436d813d27d20dfa04cc18913e623ac0e74097831e023c0b78097013205340c28bd7016e170c18e838b034102de2e181a3050e09e204cc09717ae023c2e1818f013207440ce80a58bae3af204cc09717ae05bc04780250132029416c821c814b0aac012828881330aac0c780f3063a0a240cb40978e86023c2e1818f02de180c8b486f504f2025c0a6921502a5025e047804101e60532040c0810866050a046c0d7036d) (q (ReplayFast.packedGroup 6 0x9c09b818b02660e4c30c85a9156e06ac8bc8571020a03a44dc4027800a092400bcb5901f23e84022855b063a1df44da400b87ce0f940d880d5000a002c09b818b0266186430e85ad0b5213cc0fd823e8017001412481c120fe040c0e18d8b057212ac857400581f606c4007800500163a4c00b80eb01fa257407f8101018a463c0fe8fb920b2426c81a822d0146009c0c1817b215e0fa411f401783620352005c125000b03ac07280170166005c0c080e500160e24002802901da130a014c1810072097c044401781ca002c1c48025070e0e040d88041002e023c0348397005e465401c8089009a00dc0148f9d067e0d52014c39706a604241b683ab005100de072800b005e465401c8017011201341558381011e0e5c1c48387026e07dc0d887250a8a186c19f8037025500be12480e5001606c400b8381011e0e5c0208389004a0e1c00280ed005e1c94749816306aa2f9c7ce892b00f60912017c08f072e3a7403481f7036215c482580298852286a00bc0e500160e1c1c48005002e03b40e9401781ca002c2b58389004a0e1c1c0813703ee06c400b802f00a6019c09d8a570a1e00a2033c4ab219d014e7ce806107c20f2a017c1f7036215c200bc56b008203940058389070e04dc00281f7049206c43928e9300a616b40be806704420a743148dbb02b20e5c11f83e9002e02ac01740678b4e3a4c2b581b103ee084c03c83c300c200de7ce81090ae23a4c0d88f9d0b5a068481d802f083600dc51740538ad607dc095860f0c36264c1e580931a7a137c03b404181ca002c1c48387000a16ac2d885b50256186430d861d045200e402083cb19be0f8c04180a101cd010600285ab0256186430e8229007246544c985b9036207dc044804103d6013406a8094809b3a4c0ad8120808306c40ac8571047d002e00280e50492062c09981930c3216a455b8fa10ab6011400a831d009900160728005026616a400583d922de2e1c0cc83f90169002e00281330b5a00f407281f7036201040058325038a15c40298159039a42c2029c19901aa2fe2005c1f7000a01046c18193004a00f40d580e501f606c405a81dd03320714190800b00ce12ac0d88571020a3464029400b8326062c30e81330b56186c0fb80fb0362002c2b882331f3a04142878a40816b064c03481330b5a062c30e861903ee03ec12481b11a5215c40828a411a32108c029829d17f204a436a813c80a7092467681b1039a05647a38760808304cc2d4818b0c3200f40fb81b105e613c45c38571003e499c0cc83e501aa02d407f8040800b00f407281f7036204dc1c08389070e007c93381c50332090c30c860f0c3a06040be800505d2014c66f80c10ae2020e11890bc80a700940fb81b1011e02241ad8571214e42f402983ab219e04541a58082848700f40728137038a06641c483810486097c12386250c52121c694424781ca0e2401e83810986090e0728137038a0664933801f036202d407f81b101aa07dc2b8824300d108c681d841b01bd04560ac81152161074e2b583d481cb07dc072928d01d600ec0c08193025614f42d4856903a606bc0f380ec81cb07dc07240d187da03420fbc0eb048d03ee1188b7b01d607640bc81f7025603ec4c94243836242c4121904a847f06c411f423183b205e409586190c3a08c2123c179031e050c095820f830200ea038c06f00e2083c012909d22de3eda121c42903d9023e0d8803b011e090c12383e907c24322123c571219d090e034842300a609fc01283dd214d014e01d808f00d2108c520805304fe0092029c08f03620fb41ee81d9001e0414465822d026e0e241c18fc3217a028c056925900a61c02034c069004a0f74862408f8286063a034d09f007606c42bb90c3218a050c2b8403b848600ec200802506d201a461e803b08020094037800d21660f9c123403b84864a34675824d007601bc04783db004909361ef83cc811f4a34037807106be009485d90b9213a4714211822b07ae03b4260403b848633ac859800d06ce00940349121007640dc0478c5c8487090c072c24d004a034607280d0849b06c41ec8571218a083c7e14243831e090c28583d9004a0d947e1424382f204ac0fb8243108606c4169802507b6090c30e8619015a093c1e2822904a2083c7e0824d1f6d094684f824d2181093e1828401004909361158495044909260d880ac847b123c24c80bb0479091e00690bc848b12c483440e5848a01bc04d80e4848b00341b28fba8487090c7de836b2165090e038820f1f7501060d890b1008207b20e6c18b036207340f68433037509060568b510605054e0b289c913be081c62b40bd817a1e240a9408f867a023a11fc1fd216108f60c084bc816f17042e180b6822b04540f18bda824b04941ab4097812e25d211ac9c71f0a28920a7c447160e296207bc55d143d01360a789b0802b0054026401b802a006a041c0150105000607b800081f3005407c4115802a0452033c01500cd08ce00a8250845f08cc000406380c60002115c0151329081e00a8206844f0f3c0004225802a399a111c01507ed087e1d78000843b0054191421b802a0f22108ce850001082e5ab8000835f06bc00041cd839a0002104c0150631021e00a808682930524000420585620002101c0151a910806795800083ff34c400041fd802a27b20fdc01517f5) (ReplayFast.packedGroup 6 0x2c4155801f02da342c00281188077060408586e321ea2b8c3734017841616a42fe81a703da005c08581d10dd61bb45c186f701ea02342a893010391005e1058179038e069c2d381810036077c05881c907da330c0f14011800e06ac0088009002e042c37681810416169c0e0818d1afa170c03485fd158a183200bc18106e900460c0803b06ea001c10582af001206ac00b801126a6003413040118b920044034403b800e00941059171007648dc0df81c10b5206042298f07180e189c3148e930e620d142784017841605e40cb8207002d00ee01e804b023100be10585a90b5a07045fc819900822e1c08c40099a8a01a457f8009001e26ea014c201000d008e0cd8021008e010c0b140218042037412b401b8416169c0ed4013837a15a40ce81cf05fa0cbc0098980801703ac6fa400780d217f4005801b0b7e156c00389a50bae45aa003c00b0036001c03485bf0622147c2ad80230bfa1eac18e87c10e0a18ca011c1770272175c0d2813b00be1d8200dc023003601a400580071a8a00a42eb93ef0ae63af2014cd4500d2002c013c9d513a6154c01f401b8046006c5ac80690bfa2744621839e804707bc034800b02ee05342eb800f8aa63af2005c00700d217f41578009001605940078027005e07540bb814d0046092c2a9805b199a075c194832102ba0334a12833300e9009e034800f005e006e0bc91e30c320622007c00b000e002403481650bfa0c4428f855b03aa05dc09c824b043e0694666813b02ba067c0d691510196003c7d8810e8017001c03482b9001613841b8817904160112005c0690572001c00485fd03aa00bc01d89d50aa6002c1b7802909aa081403e800d0419002e01d81d505720abc0eb83290642002c18694250666041c03a891c8013030c03440078012001c10585a902f201a44d789a5017e26e40a39213004e1f0460e8765136e1394567804f016626b2004c007041605e403485c30012006c0058023005e131c2ad85fd0cce2b5a01dc16505722722017c16b05722742011c9d3057204e200dc01b00120094003820b0b4e05e40c08197005e008c058815900ca012481e8769007602cc5ce81188093035c20d83fa805f001c00d84870012170c10585c9030201a453d8eb88037170c003820b02f2065c12040098b86001c10581790302065c0ca85670482001c0c081f1061a06542a8820b0b523074034801b0572002406d81071239002603482b90012272200dc165061a1544083815d00130c342a88fc7188d001e034801b005e01c400385c30496012460e805700ee0ae40718165098a17f48b48009019901de2e185d716a23af2024c02f000e01c40fa806918860c740a685d70496170c65e86f3156217f418e86670f822c1c03780490c65001e58f800700ee2d6403480a5005d001e03b8b59005e006c0cb80690bfa02f415c8155252a26ec00381e902bd01de4da807100d200bc2eb801b032e081460e8b1f0ae216d47d38ebd0eea01fc05e407180d200bc2eb801b032e01c403e8b1f02b202f47b08ebc80e3267c2e1802f003601a418e807d024605347c68110805f01a42fe802f00e204fc08190770406156c4b489a480e301a401780e1003617f44b8878f046e37d4038402f81c2006c034802f00ae0bdc038c9cf24fe19ac31c89c6805f01f40bb819702b204fc0708069005e01bc54790a8803701c40cb8069139e24ac51789b501ae17f459a81ad0dc615442ad855321ea006c0db81512426363a038c0df00e201a403b807900f610cc4a5407b80d20c742a9893080f301a4038815d00ef01dc21980cc80ef035c21992fd139501c605b80690bfa01c411b808713762c1c1cd83ed01a60fc43b887c1130e501c03b89b709f22d1203bc4c909da04c418681dd05e6264c19b821f24c62902038c0b700d226ec037c5fd015101a60cb80ac80cf15ac74080851b6603ac174401389aa089c307817901420b04009811e802f059406d8017028e025a032c19702b206ec2b890d480bf1254066401983220062029c1570345013624c8a408083012c9514005821a001201dc11d000900e60c28004806f05fc002403193c60fc44ee402f84762622014c51d06de05e410540278476261a012c0f30009005e02f8978801f186c5b8400d993e2692005c2fb01990016006800f032604dc0058b59000a0ffc09a851d07da32dc124400f800a00340078137001614741f6824914f62d6465b400f8016009c00b8337084600bc00783db004a07dc00280310052428a017c1f703b1005e0128069026616a40c58619001a07dc00580050492255400b4027804a07dc00281b10456223a006c025001a00ea012c005027d00360058193004a12d400681f301fa0492012c005027e07dc0128071004e0ce4014c99d047604e2013c00504550096002800b027e0f64012822b213d009600583d9218208f4124400d801612d40d7400b800a002c0bc818f028604ac09f820e8017009400580270056001409f80d10052064c0c0928d00de0034017809b213e3adc10d402f800a04fc70d821b2139009e012800b01a200a400281e7004e09240d8810303860ae40638747065a03548554029800a04fc01d402780de003483d917320f1002e12480050016064c28e8137018e33b42fe80ef004e29ec1df40278302123c24c80648017009400582490362)))) (q (q (ReplayFast.packedGroup 6 0x5dc12581650bfa00e428e8137028a15a409c800b055e0754001809d029a154c666815d002e08bc096833e8017175c0b286330f821b9459a815d00ae05842ae802b0e01002605680251a8a001c00280090016003400789d1028a009a007c9c9015a17f46a2851d0ab63af42c485d300223aaa006cd4505ae02b428e806f13a9002e0028007004a002405685fd1a8a147400589d30ba61dec18081d524c2262400689d1026e275458385530eea0fb4069848f0976273a006c2a3139202b42fe80390a3a156c59689c7016202e448e89d500d60182005c005000e009400489c9015a17f46a281ab0a3a050c0a289d10206156c0278107123a002c2744009815a351415c800905b6086438340098572092c2fe81010a3a330418e855b00120034488817503964fba006c2b924663b9402881910f821f0c37286f30e363d7c1358033015e06e402e86bd01b22bea004c55b0572092c8dd872d11ca2d343e087c300a206440b886e50e363d7c01980af0372017435e91b9236203c406c8c82800f001c00680ad00122304003800d015a002415c85fd000a14744d7800f136e2d9c009400f9a8a001c00680ad00120ae4002814513723b9418f87c0801302fc0b2800d015a17f4003824b0012007c666400982ca1704003800d015a175c00486090352003c0a64009801a02b42fe8007003a07d40ae816702ca001401c851d0052005c004816b062e30dc016878b0272050c01585788013001401c80b1026e008c0048304801b001c00280390c0a006c006815d005200842ff814c8043000409d80bf182204440a4816107e20a940b286050a3a0074011816b00420532011c0390a3a05147a0813900460532014c0bf0c16157400b801c801b006c002800d003f154c0a6400d82ca02fc0a58001027600342c7844700c604dc0b5401b8002001c002801b005226d400f803b007b154c52c401f800226d40ff80f7003d00ee00680358bfe2962014c01b1a8a001c0028039005207fc06f8035123600ec0698143026e26e44db855b06763534300808b134d00ee28e8447026e26dc2ad8af725d500d600d802903fe037c003800504964d4c3758703006a00ec0c38447028604dc10491bd125900ee01c80370cd2200c2594035a6a6452c0ff80df01a604dc01a855b0aea1c2c496403583fe351401c8c11001a308c2c7806100c602e44f24029800a147401480d307e2050c09b89ad1446288492c809e805300a406f8005006a10cc50d40358aba037c0008d45042217fc1298447026e2982014c02900a500be4db8137088d00a600d82ab000e181400280390a3a2d4400f89af135a0fc44dd8021136e051447d89b90047309419f4021862e13ac0f08073067e04f40b4401fa736181401c86010b1e17fc031833f1e82298200dc0011a8a001409f801b1536266200dc51d084a08ec762879103823c9c09b836b03ce3752003c0050a3a001c09f801b000235144e789c902ee2624212823b1d8a111c09b81c0803702b400380050a3a006c1038d4500de28d200dc0ad000e00142e085fd0a3a05dc2128988800f1494003401782ba02c40b040118022274a003c0071349004e89a89b90023050c02740079a8a001428e8007015a00044e78011026e034c58389d4800f001428e8007002332744e84007800e0024006855313a90026002813700ae076c8d28214800f001409b8d450a3a006c02b8305024e271a002c0690bfa001c0d5800900260014006855b002200a44e8401180d217f400381ab00120014006855b00262304014816a800b004c0088005001201a400381ab0bfa009400b88c1003a00a400f8020803b170c091828526a5005e008800500fa00244e48011054a004c0348007035617f4014806713a2496405389c680270044002800900d2001c0d58025002e006c00e801f0042273c4e989c90ba6004a010c1ab0bae23040b28013027500760128069000e06ac00480050036004400b81970ae23bdc56d81bd00ae008400e84d712ce2e04182840124ae439c01a836f118204e200dc5fd001a154c0a689d504460152006c0df0b8618340068dd0802f004400280090b8601a400381ab0bfa267c03e860d1ba2037c006c6ed26a60032009c2a3004604f40948493261a3c3a008c0090b8601a400381ab0bfa00443068c110dda4d4c4e04011801201a400381ab0ab6154c008803b118205ca008c02f004a005c2ae801b0012001c0d5805700260044167403b8ab600bc00d8017001202640a082d91745004e02b8012805f006c0048069000e06ac2fe802f0abe046c37190f5166618ca017c5c30c1a304437693530236330408b401b83aa01a200bc06903aa001c0d58009021601a42fe80050b861bb430685530dc643d4319858d0bae05bc10e866880231b8c87a80691dca33a43194005801201a400381ab032e082c0bc85c90022001424480bb0036005c08586e321ea1b9c772804c8037001424380bb0912004410585ad001201a400381ab0bfa006c157918f025200bc06d82f71706085c24c894a805f01a400480050036121c2e18007035617f415c935301c644ba00dc0050912037c24380bb0012170c0348007035617f403b82f7264e0162002c0110416169c0c0800900d2001c0d58197000a006c15188fb01aa00ba00dc20b0b92005c01d40058416169c0c080910036) (ReplayFast.packedGroup 4 0xe400786011ee2018404e400f83fe00140008009001a04dc30686ed088e273c59a892a801b04dc28e8a2f001a034c5838a348013181400280390012037c51880b11432003433391690f161b1c51a851d09da2dbc1898143146500362ff8a34801318140028039001a002400785ff126202c4512400f8012001400680010c0a00e400880130162003a009d169123e24b44958447028624bc03689268023000433280050546003c0ff856b125a24ac4988b1b088e050c497400f800a14744e38a21046a287c512824b088e13b40a184191606288a004c005000e0034000851d001e06d418b859109da032c12c80cf001224c452c8011165a111c0a18a6680231804087400983ea3dc400080050a3a0c5c27683a9000e00e401b866722d21e3c5968eab0de21e2c37a82390b12132c0048ab103ca006401889e318b609a2004c9cf0012274a007c0011f41003606b800d13a2172c0d6400d8002011400080d7029606b42ff82528017000c00080148013050c22340039a8a001c00280390a3a02b42fe800902ca05dc12585d70006070c09181370abe33340ae8ebd03aa4fc40b0811300560eec7314003815a05dc2eb824b02ca17f400381ab000a000c0b5855b199a3af40ae81650072147415781d50c12053400b8e6f062e03240ee83468007)) (q (ReplayFast.packedGroup 3 0x414589b4800700140018001000e156c00481371f4100260038c43000a35140018001000e0034223803c800f002c00180011a8a001c002851d0012003c0088013028604dc0818c9b002a180c040814912321c2c11d8a9a802b10948b481ad133a266c6cf8419025d004e6a280110002351428e8447133200d4212401181be05240a9400f9a8a000c0058009027e000400380050a3a00440098a83040e286451883f1026e003a009c001000e00142238137153606cc7d04011827e001c002851d1b16287c11281370056003e20087b280130004002851d001204dc006800f060a053c2ff844714b1003e0048569000a) (q (ReplayFast.packedGroup 2 0x26bc05f8d450ab6002c0278317028626b44dc81ff0ad6246c6a689a7054607e2005c55b000226d44d7851d088e050c4dc8cd90ed5002600189af001626dc002800d02860022006c9b90186174c2ad8d451d79002e0028003135e04dc004c33d1361001e00180bf1a8a157c0438007015a3e944d24007935e) (ReplayFast.packedGroup 0 0xa000c4d78007130e00240568001136a00bc4d28001136a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32580 : (runProg 6 (evenMask 217) (s32580,get4 s32580 0) p32580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4203,Z6929,(R u1 Z4 1)⟩,⟨Z1092,(R (R Z5125 u20 20) u84 84),Z1092,Z1092⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5484 u91 91) u117 117),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6044 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z291,(R Z4619 u107 107),Z7552,Z291⟩,⟨Z1459,(R Z5201 u90 90),Z1459,Z1459⟩,⟨(R u126 Z2377 126),(R Z5618 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z6244,Z3376,Z3376⟩⟩,⟨⟨Z546,(R Z4866 u106 106),Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R Z5724 u107 107),Z2633,Z2633⟩,⟨Z3610,Z6440,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1854,(R Z5401 u90 90),Z1854,Z1854⟩,⟨(R (R u56 Z2904 56) u64 64),Z5827,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z3806,Z6644,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4311 u90 90),Z7024,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1124,(R (R Z5142 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u44 Z2193 44),Z5510,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3205 126),(R Z6098 u55 55),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4746,(R Z7692 u28 28),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),Z5222,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,(R Z5639 u117 117),Z2430,Z2430⟩,⟨Z3430,(R Z6304 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4908 u20 20) u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1741,(R Z5340 u90 90),Z1741,Z1741⟩,⟨Z2668,(R Z5749 u117 117),Z2668,Z2668⟩,⟨Z3645,(R Z6495 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5071 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1899 103),(R Z5424 u91 91),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u121 Z2951 121),(R Z5865 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3859,(R Z6688 u55 55),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4391,(R (R Z7192 u28 28) u80 80),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u44 Z2250 44),(R Z5557 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3259,Z6138,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z422 65),(R Z4774 u106 106),(R Z7751 u28 28),(R u65 Z422 65)⟩,⟨Z1568,Z5261,Z1568,Z1568⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5668 u106 106) u117 117),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3495,Z6356,Z3495,Z3495⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4952 u91 91),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1789,(R Z5362 u90 90),Z1789,Z1789⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5770 u106 106) u117 117),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3713,(R Z6529 u55 55),Z3713,Z3713⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R (R Z5444 u91 91) u106 106),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5966,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3882,(R Z6845 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4515 u106 106),(R Z7391 u55 55),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2306,Z5600,Z2306,Z2306⟩,⟨Z3323,Z6190,Z3323,Z3323⟩⟩,⟨⟨(R Z488 u106 106),(R Z4812 u91 91),(R Z7826 u55 55),(R Z488 u106 106)⟩,⟨Z1639,(R Z5283 u107 107),Z1639,Z1639⟩,⟨Z2560,Z5696,Z2560,Z2560⟩,⟨Z3550,(R Z6400 u55 55),Z3550,Z3550⟩⟩,⟨⟨Z695,Z4978,Z695,Z695⟩,⟨(R u44 Z1827 44),(R (R Z5381 u90 90) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 Z2789 62),(R Z5796 u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3763,Z6593,Z3763,Z3763⟩⟩,⟨⟨Z1038,(R (R Z5107 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z5466 u91 91) u106 106),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z3046 121),Z6002,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4119,(R Z6891 u28 28),Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4223,(R Z6940 u80 80),(R u1 Z12 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),(R (R Z5490 u91 91) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6056,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4647,(R Z7589 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1470 u30 30),(R Z5207 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5624 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z6268,Z3385,Z3385⟩⟩,⟨⟨Z551,(R Z4870 u107 107),Z551,Z551⟩,⟨(R u65 Z1704 65),(R (R Z5314 u90 90) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z5731,Z2644,Z2644⟩,⟨Z3615,Z6450,Z3615,Z3615⟩⟩,⟨⟨Z779,(R (R (R Z5058 u20 20) u84 84) u91 91),Z779,Z779⟩,⟨Z1863,(R Z5406 u90 90),Z1863,Z1863⟩,⟨(R u57 Z2939 57),(R Z5834 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3826,(R Z6652 u55 55),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4331 u91 91) u106 106),(R Z7058 u28 28),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z5147 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u44 Z2198 44),Z5514,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3209 126),Z6108,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4756 u20 20) u84 84),Z7703,(R u7 Z343 7)⟩,⟨(R u126 Z1542 126),(R Z5237 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z5649 u117 117),Z2454,Z2454⟩,⟨Z3449,(R Z6316 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z599,(R (R Z4913 u20 20) u84 84),Z599,Z599⟩,⟨Z1754,(R Z5345 u90 90),Z1754,Z1754⟩,⟨(R u56 Z2677 56),(R (R Z5755 u106 106) u107 107),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3661,Z6506,Z3661,Z3661⟩⟩,⟨⟨Z859,(R (R (R Z5075 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1924,(R Z5429 u91 91),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z5911,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3864,(R Z6710 u55 55),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4413,(R Z7254 u28 28),(R u65 Z70 65)⟩,⟨Z1235,(R (R Z5165 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u44 Z2254 44),(R Z5562 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3291 126),Z6148,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4789 u90 90) u106 106),(R (R Z7758 u28 28) u55 55),(R u65 Z430 65)⟩,⟨Z1583,Z5267,Z1583,Z1583⟩,⟨(R u57 Z2512 57),(R Z5673 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z6363 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4956 u91 91) u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1794,(R Z5366 u90 90),Z1794,Z1794⟩,⟨(R Z2740 u55 55),(R Z5777 u106 106),(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3729,(R Z6536 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z917,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z917,Z917⟩,⟨Z1968,(R Z5452 u91 91),Z1968,Z1968⟩,⟨Z3018,Z5974,Z3018,Z3018⟩,⟨Z3886,Z6861,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z4539 u117 117),(R (R Z7450 u28 28) u80 80),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R Z1363 u28 28),(R (R Z5185 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2319 u46 46),(R Z5604 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,Z6200,Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4839 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1654,Z5287,Z1654,Z1654⟩,⟨Z2585,(R (R Z5708 u106 106) u107 107),Z2585,Z2585⟩,⟨Z3568,Z6408,Z3568,Z3568⟩⟩,⟨⟨(R Z702 u80 80),Z5004,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1832 44),(R (R Z5385 u90 90) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u126 Z2816 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,Z6602,Z3780,Z3780⟩⟩,⟨⟨Z1049,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z5471 u91 91) u106 106),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6012,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R Z4137 u20 20) u84 84),Z6895,(R (R Z4137 u20 20) u84 84),(R (R Z4137 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4255 u90 90) u91 91),(R Z6981 u55 55),(R u1 Z17 1)⟩,⟨Z1108,(R (R Z5133 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R (R Z5495 u91 91) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),Z6074,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4671,(R Z7594 u28 28),(R u7 Z309 7)⟩,⟨Z1484,(R Z5211 u91 91),Z1484,Z1484⟩,⟨Z2402,(R Z5628 u117 117),Z2402,Z2402⟩,⟨Z3413,Z6276,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z559 44),Z4876,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1723,(R (R Z5320 u90 90) u91 91),Z1723,Z1723⟩,⟨Z2649,Z5738,Z2649,Z2649⟩,⟨Z3619,Z6472,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5062 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),(R (R Z5413 u90 90) u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2943 57),(R Z5848 u117 117),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3830,Z6666,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4355 u91 91) u117 117),(R Z7097 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2215,Z5520,Z2215,Z2215⟩,⟨(R (R Z3232 u55 55) u64 64),Z6118,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4760 u20 20) u84 84),(R (R Z7740 u28 28) u55 55),(R u1 Z392 1)⟩,⟨Z1554,(R Z5243 u117 117),Z1554,Z1554⟩,⟨(R u44 Z2472 44),(R Z5659 u117 117),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3456,(R Z6328 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z620,(R (R (R Z4917 u20 20) u84 84) u117 117),Z620,Z620⟩,⟨(R Z1762 u106 106),(R Z5351 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2690 u20 20),(R (R Z5760 u106 106) u107 107),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3675,Z6512,Z3675,Z3675⟩⟩,⟨⟨Z881,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z881,Z881⟩,⟨Z1936,(R (R Z5434 u91 91) u107 107),Z1936,Z1936⟩,⟨(R u121 Z2959 121),Z5934,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3874,(R Z6754 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4431 u106 106),(R Z7299 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5170 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2258 44),Z5580,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3303 126),Z6164,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z452,(R Z4793 u90 90),(R (R Z7768 u28 28) u55 55),Z452⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5272 u106 106),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R u57 Z2524 57),Z5680,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,Z6378,Z3521,Z3521⟩⟩,⟨⟨Z657,(R Z4961 u91 91),Z657,Z657⟩,⟨Z1819,(R Z5372 u90 90),Z1819,Z1819⟩,⟨Z2772,(R (R Z5784 u106 106) u117 117),Z2772,Z2772⟩,⟨Z3738,(R Z6560 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1974,(R Z5457 u91 91),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z5984,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4071,Z6876,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4559 u106 106),(R Z7474 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5192 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2325,(R Z5609 u106 106),Z2325,Z2325⟩,⟨Z3352,Z6208,Z3352,Z3352⟩⟩,⟨⟨Z515,(R Z4849 u106 106),Z515,Z515⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨Z2607,(R (R Z5713 u106 106) u117 117),Z2607,Z2607⟩,⟨Z3574,Z6418,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R Z5014 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1836 44),(R Z5390 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z5812 u107 107) u117 117),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨Z3786,Z6611,Z3786,Z3786⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5116 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2044 56),(R (R Z5475 u91 91) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3118 u108 108),(R Z6026 u55 55),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z6900 u55 55),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4275 u90 90) u106 106),(R Z6995 u28 28),(R u65 Z23 65)⟩,⟨Z1118,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1118,Z1118⟩,⟨Z2145,(R Z5502 u91 91),Z2145,Z2145⟩,⟨(R u126 Z3201 126),Z6082,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4719 u117 117),Z7657,(R u7 Z335 7)⟩,⟨Z1496,(R Z5215 u91 91),Z1496,Z1496⟩,⟨Z2413,(R Z5634 u117 117),Z2413,Z2413⟩,⟨Z3422,(R Z6292 u55 55),Z3422,Z3422⟩⟩,⟨⟨Z575,(R (R Z4904 u20 20) u84 84),Z575,Z575⟩,⟨Z1734,(R (R Z5326 u90 90) u91 91),Z1734,Z1734⟩,⟨Z2663,(R Z5743 u117 117),Z2663,Z2663⟩,⟨Z3635,Z6486,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5066 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5420 u91 91),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z5856,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3837,Z6680,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4375,(R Z7135 u28 28),(R u65 Z62 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2246 44),(R Z5549 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3244,Z6126,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7745 u28 28),(R u1 Z405 1)⟩,⟨Z1560,(R Z5249 u107 107),Z1560,Z1560⟩,⟨(R Z2501 u108 108),(R Z5664 u106 106),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3472,(R Z6340 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z631,Z4935,Z631,Z631⟩,⟨Z1773,(R Z5355 u90 90),Z1773,Z1773⟩,⟨Z2706,(R (R Z5764 u106 106) u117 117),Z2706,Z2706⟩,⟨Z3691,Z6516,Z3691,Z3691⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1949 u46 46),(R Z5438 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2963 121),Z5958,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3878,(R Z6839 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z163,Z4443,(R Z7353 u28 28),Z163⟩,⟨Z1296,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1296,Z1296⟩,⟨(R u44 Z2262 44),(R Z5589 u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3318,(R Z6176 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z462,(R (R Z4804 u91 91) u107 107),Z7801,Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5277 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5689 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6390,Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4968,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u44 Z1823 44),(R (R Z5376 u90 90) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2781 62),(R Z5790 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z6576,Z3756,Z3756⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5101 u20 20) u84 84) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5462 u91 91),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z3032 57),(R Z5990 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4091,Z6887,Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4575 u106 106) u117 117),(R Z7523 u28 28),Z268⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5197 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2344,(R (R Z5613 u106 106) u117 117),Z2344,Z2344⟩,⟨Z3359,Z6224,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R (R Z4859 u106 106) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),(R Z5299 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,(R Z5718 u107 107),Z2612,Z2612⟩,⟨Z3594,Z6426,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R Z5020 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1847,(R Z5395 u90 90),Z1847,Z1847⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z5821,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,⟨Z3799,Z6632,Z3799,Z3799⟩⟩,⟨⟨Z1079,(R (R Z5120 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u103 Z2057 103),(R (R Z5480 u91 91) u107 107),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3123 u108 108),Z6031,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨(R (R Z4183 u20 20) u84 84),Z6924,(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4213 u106 106),(R Z6931 u55 55),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z5126 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2083,(R Z5486 u91 91),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6046,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z292,Z4623,(R Z7568 u28 28),Z292⟩,⟨Z1461,(R Z5202 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5619 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z6248,Z3380,Z3380⟩⟩,⟨⟨Z547,(R Z4867 u106 106),Z547,Z547⟩,⟨(R u65 Z1695 65),(R Z5309 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u55 55),Z5725,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3611,Z6442,Z3611,Z3611⟩⟩,⟨⟨Z770,(R Z5052 u117 117),Z770,Z770⟩,⟨Z1856,(R Z5402 u90 90),Z1856,Z1856⟩,⟨(R u57 Z2933 57),(R Z5828 u117 117),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3808,Z6646,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z35,(R Z4315 u91 91),(R Z7026 u55 55),Z35⟩,⟨Z1125,(R (R Z5143 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u44 Z2194 44),(R Z5511 u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3206 126),(R Z6100 u55 55),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4749,(R Z7694 u28 28),(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),Z5227,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u103 Z2435 103),Z5642,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3443,(R Z6306 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4909 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1744,(R Z5341 u90 90),Z1744,Z1744⟩,⟨Z2669,Z5752,Z2669,Z2669⟩,⟨Z3647,Z6500,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5072 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z5425 u91 91),Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z5871 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3860,Z6702,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4393,(R Z7217 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u44 Z2251 44),(R Z5558 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3260,Z6142,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z424 65),(R Z4775 u107 107),(R Z7752 u28 28),(R u65 Z424 65)⟩,⟨Z1571,Z5262,Z1571,Z1571⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5670 u106 106),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3498,Z6358,Z3498,Z3498⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4953 u91 91),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1790 u39 39),(R (R Z5363 u90 90) u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5772 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3715,(R Z6530 u55 55),Z3715,Z3715⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,(R (R Z5445 u91 91) u107 107),Z1959,Z1959⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5968,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3883,(R (R Z6847 u28 28) u55 55),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4519 u107 107),(R (R Z7413 u28 28) u80 80),(R (R Z189 u67 67) u72 72)⟩,⟨Z1355,(R (R Z5181 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2310,Z5601,Z2310,Z2310⟩,⟨Z3325,Z6192,Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4828 u106 106),Z7834,(R (R Z489 u90 90) u106 106)⟩,⟨Z1641,(R Z5284 u107 107),Z1641,Z1641⟩,⟨Z2576,Z5700,Z2576,Z2576⟩,⟨Z3563,Z6402,Z3563,Z3563⟩⟩,⟨⟨(R Z699 u80 80),Z4983,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1828,(R (R Z5382 u90 90) u107 107),Z1828,Z1828⟩,⟨(R u62 Z2790 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,Z6594,Z3775,Z3775⟩⟩,⟨⟨Z1044,(R (R Z5108 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R Z5467 u91 91) u106 106),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z3055 121),Z6006,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4123 u20 20) u84 84),Z6892,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R (R Z6945 u55 55) u80 80),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),(R (R Z5130 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5492 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3181 62),Z6058,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4659 u117 117),(R Z7590 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1471 u30 30),(R Z5208 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2394 126),Z5625,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z6269,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4872 u107 107) u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1706,(R (R Z5316 u90 90) u91 91),Z1706,Z1706⟩,⟨Z2645,(R Z5734 u117 117),Z2645,Z2645⟩,⟨Z3616,Z6452,Z3616,Z3616⟩⟩,⟨⟨Z780,(R (R Z5059 u20 20) u84 84),Z780,Z780⟩,⟨(R Z1865 u108 108),(R Z5407 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2940 57),Z5837,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3827,Z6654,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4335 u91 91) u107 107),Z7060,(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,Z5515,Z2200,Z2200⟩,⟨(R u126 Z3210 126),(R Z6110 u80 80),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4757 u20 20) u84 84),(R Z7733 u28 28),(R u7 Z344 7)⟩,⟨(R u126 Z1546 126),(R Z5238 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2459 44),Z5652,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3451,(R Z6318 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z609,(R (R Z4914 u20 20) u84 84),Z609,Z609⟩,⟨Z1757,(R Z5346 u90 90),Z1757,Z1757⟩,⟨(R u56 Z2678 56),(R (R Z5756 u106 106) u107 107),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3663,Z6508,Z3663,Z3663⟩⟩,⟨⟨Z864,(R (R (R Z5076 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1925,(R Z5431 u91 91),Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z5915 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3866,(R Z6712 u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4419,(R (R Z7256 u28 28) u55 55),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R (R Z5166 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2255 44),Z5565,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3293 126),Z6150,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z440,(R (R Z4790 u90 90) u107 107),(R (R Z7762 u28 28) u55 55),Z440⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5268 u106 106) u107 107),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u57 Z2515 57),(R (R Z5676 u107 107) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,Z6368,Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z4957 u91 91) u107 107),Z652,Z652⟩,⟨(R u103 Z1797 103),(R Z5367 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2741 u55 55),(R Z5778 u106 106),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3733,(R Z6538 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z935,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z935,Z935⟩,⟨Z1971,(R (R Z5454 u91 91) u106 106),Z1971,Z1971⟩,⟨(R u57 Z3019 57),Z5976,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4051 u20 20) u84 84),Z6864,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4545,(R (R Z7451 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5186 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2320 u46 46),Z5606,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,Z6202,Z3335,Z3335⟩⟩,⟨⟨Z493,(R Z4840 u107 107),Z493,Z493⟩,⟨(R Z1655 u80 80),(R Z5288 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2586,(R Z5709 u106 106),Z2586,Z2586⟩,⟨Z3569,(R Z6410 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z703,(R Z5008 u117 117),Z703,Z703⟩,⟨(R u44 Z1833 44),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z2818 126),(R Z5805 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3782,Z6604,Z3782,Z3782⟩⟩,⟨⟨Z1054,(R (R Z5113 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u103 Z2024 103),(R (R Z5472 u91 91) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3102,Z6018,Z3102,Z3102⟩,⟨(R (R Z4139 u20 20) u84 84),Z6896,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4259 u90 90),(R Z6982 u28 28),(R u1 Z18 1)⟩,⟨Z1110,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1110,Z1110⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5497 u91 91),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3198 126),Z6076,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4679 u117 117),(R Z7595 u28 28),(R u7 Z312 7)⟩,⟨Z1487,(R (R Z5212 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2404,Z5630,Z2404,Z2404⟩,⟨Z3415,Z6284,Z3415,Z3415⟩⟩,⟨⟨(R u44 Z561 44),Z4882,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1724,(R (R Z5321 u90 90) u91 91),Z1724,Z1724⟩,⟨Z2658,(R Z5739 u117 117),Z2658,Z2658⟩,⟨Z3620,Z6476,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),(R (R Z5414 u90 90) u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2944 57),(R Z5849 u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3831,(R Z6670 u55 55),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4361 u91 91),(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2243 44),Z5534,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6120,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4761 u20 20) u84 84),(R Z7741 u28 28),(R u1 Z396 1)⟩,⟨Z1555,Z5245,Z1555,Z1555⟩,⟨(R (R Z2478 u46 46) u64 64),Z5661,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3458,(R Z6330 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z621,(R (R Z4919 u20 20) u84 84),Z621,Z621⟩,⟨(R Z1763 u106 106),(R Z5352 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,(R Z5761 u106 106),Z2694,Z2694⟩,⟨Z3677,Z6513,Z3677,Z3677⟩⟩,⟨⟨Z882,(R (R (R Z5080 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨Z1937,(R Z5435 u91 91),Z1937,Z1937⟩,⟨(R u121 Z2960 121),(R Z5950 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3875,(R (R Z6783 u28 28) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4435 u107 107),(R Z7301 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5171 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2259 44),Z5586,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3306 126),(R Z6166 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z453,(R (R Z4795 u90 90) u117 117),Z7788,Z453⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5273 u106 106) u117 117),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u57 Z2525 57),Z5681,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z6380,Z3524,Z3524⟩⟩,⟨⟨Z663,(R Z4964 u91 91),Z663,Z663⟩,⟨(R u44 Z1820 44),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z5785 u106 106) u117 117),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3739,(R Z6562 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z943,(R (R (R Z5097 u20 20) u84 84) u91 91),Z943,Z943⟩,⟨Z1975,(R Z5458 u91 91),Z1975,Z1975⟩,⟨(R u57 Z3029 57),Z5986,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4079,Z6884,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z247,(R Z4561 u106 106),(R Z7491 u28 28),Z247⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2334,(R Z5610 u106 106),Z2334,Z2334⟩,⟨Z3353,Z6212,Z3353,Z3353⟩⟩,⟨⟨Z518,Z4852,Z518,Z518⟩,⟨(R u1 Z1663 1),(R Z5294 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z5715 u106 106),Z2608,Z2608⟩,⟨Z3575,Z6420,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R Z5015 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,(R Z5391 u90 90),Z1837,Z1837⟩,⟨(R u56 Z2891 56),(R (R Z5813 u107 107) u117 117),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3787,Z6622,Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u56 Z2046 56),(R (R Z5476 u91 91) u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3119,(R Z6028 u55 55),Z3119,Z3119⟩,⟨(R (R Z4171 u20 20) u84 84),Z6901,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4279 u90 90) u107 107),(R Z6996 u28 28),(R u65 Z31 65)⟩,⟨Z1119,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1119,Z1119⟩,⟨(R u44 Z2151 44),(R (R Z5504 u91 91) u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3202 126),Z6084,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4739,(R Z7688 u28 28),(R u7 Z336 7)⟩,⟨Z1497,(R (R Z5218 u91 91) u117 117),Z1497,Z1497⟩,⟨(R Z2423 u39 39),Z5636,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3425,(R Z6294 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z580,(R (R (R Z4905 u20 20) u84 84) u90 90),Z580,Z580⟩,⟨Z1735,(R Z5327 u90 90),Z1735,Z1735⟩,⟨Z2665,Z5745,Z2665,Z2665⟩,⟨Z3641,(R Z6492 u55 55),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5067 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R (R Z5421 u91 91) u106 106),Z1888,Z1888⟩,⟨(R u57 Z2948 57),(R Z5858 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3839,Z6682,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4379,(R (R Z7136 u28 28) u55 55),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2247 44),(R Z5550 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3246,(R Z6130 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4766 u20 20) u84 84),(R Z7746 u28 28),(R u65 Z415 65)⟩,⟨Z1562,(R Z5254 u117 117),Z1562,Z1562⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5665 u106 106),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3475,(R Z6342 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z632,(R (R Z4942 u90 90) u106 106),Z632,Z632⟩,⟨Z1779,(R Z5356 u90 90),Z1779,Z1779⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5766 u106 106),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3692,Z6522,Z3692,Z3692⟩⟩,⟨⟨Z897,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z897,Z897⟩,⟨(R Z1950 u46 46),(R (R Z5439 u91 91) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2964 121),Z5960,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3879,(R Z6840 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4447,(R Z7354 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5176 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2264 44),Z5590,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3319,Z6184,Z3319,Z3319⟩⟩,⟨⟨Z464,(R Z4806 u91 91),Z7803,Z464⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5278 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5691,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z6392,Z3545,Z3545⟩⟩,⟨⟨Z683,Z4971,Z683,Z683⟩,⟨Z1824,(R (R Z5377 u90 90) u106 106),Z1824,Z1824⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z5792 u107 107) u117 117),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3757,Z6580,Z3757,Z3757⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5102 u20 20) u84 84),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5463 u91 91),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z3033 57),(R Z5992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4095,Z6888,Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z269,(R Z4587 u106 106),(R Z7524 u28 28),Z269⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5198 u90 90) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,(R Z5615 u106 106),Z2345,Z2345⟩,⟨Z3372,Z6226,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R Z4861 u106 106),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨(R u1 Z1675 1),Z5301,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z5719 u107 107),Z2613,Z2613⟩,⟨Z3595,Z6428,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R Z5022 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,(R Z5396 u90 90),Z1848,Z1848⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z5822,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,⟨Z3801,Z6634,Z3801,Z3801⟩⟩,⟨⟨Z1082,(R (R Z5121 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u103 Z2058 103),(R Z5481 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3124,Z6032,Z3124,Z3124⟩,⟨(R (R Z4187 u20 20) u84 84),Z6925,(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4215 u106 106),(R (R Z6936 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R Z1098 u30 30),(R (R Z5127 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5487 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6048,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z293,Z4627,(R Z7578 u28 28),Z293⟩,⟨Z1464,(R (R Z5204 u90 90) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R (R Z5621 u107 107) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6252,Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4868 u107 107),Z548,Z548⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u55 55),Z5727,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3613,(R Z6446 u55 55),Z3613,Z3613⟩⟩,⟨⟨Z771,Z5056,Z771,Z771⟩,⟨Z1857,(R Z5403 u90 90),Z1857,Z1857⟩,⟨(R u57 Z2935 57),Z5831,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3809,Z6648,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4319 u91 91),(R Z7035 u55 55),(R u1 Z36 1)⟩,⟨Z1126,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1126,Z1126⟩,⟨(R u44 Z2195 44),(R Z5512 u107 107),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3207 126),Z6103,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7695 u28 28),(R u7 Z341 7)⟩,⟨(R u126 Z1536 126),(R Z5231 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u103 Z2441 103),Z5646,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3445,(R Z6308 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1750,(R (R Z5342 u90 90) u106 106),Z1750,Z1750⟩,⟨(R u56 Z2671 56),(R (R Z5753 u106 106) u107 107),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3649,Z6502,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1908 103),(R Z5426 u91 91),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2953 121),Z5890,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3861,(R Z6708 u55 55),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4399,(R Z7238 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u44 Z2252 44),Z5559,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3261,Z6144,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R (R Z7753 u28 28) u55 55),(R u65 Z427 65)⟩,⟨Z1572,(R Z5264 u117 117),Z1572,Z1572⟩,⟨Z2507,(R Z5671 u106 106),Z2507,Z2507⟩,⟨Z3500,Z6359,Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4954 u91 91),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1791 u39 39),(R (R Z5364 u90 90) u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2729,(R Z5773 u106 106),Z2729,Z2729⟩,⟨Z3716,(R Z6532 u55 55),Z3716,Z3716⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R Z5449 u91 91),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5970 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3884,Z6856,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4523,(R (R Z7434 u28 28) u80 80),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1358,(R (R Z5182 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2316 u46 46),Z5602,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R Z6194 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4829 u107 107),(R Z7847 u55 55),(R (R Z490 u90 90) u106 106)⟩,⟨Z1643,Z5285,Z1643,Z1643⟩,⟨Z2581,Z5701,Z2581,Z2581⟩,⟨Z3564,Z6404,Z3564,Z3564⟩⟩,⟨⟨(R Z700 u80 80),Z4989,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 Z1829 44),(R (R Z5383 u90 90) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2792 62),(R Z5800 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3776,Z6596,Z3776,Z3776⟩⟩,⟨⟨Z1046,(R (R Z5109 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5468 u91 91) u106 106),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6008,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z6893,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4245,(R Z6961 u28 28),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5131 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R Z5493 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6060,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4665,(R Z7591 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1472 u30 30),(R Z5209 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2396 u106 106),Z5626,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3388,Z6271,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z555 44),(R Z4874 u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1712,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1712,Z1712⟩,⟨Z2646,Z5736,Z2646,Z2646⟩,⟨Z3617,Z6460,Z3617,Z3617⟩⟩,⟨⟨Z783,(R (R Z5060 u20 20) u84 84),Z783,Z783⟩,⟨(R Z1866 u108 108),(R Z5410 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2941 57),Z5841,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3828,Z6656,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4339 u91 91),(R (R Z7072 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,Z5516,Z2206,Z2206⟩,⟨Z3211,(R Z6112 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z387,(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z7734 u28 28),Z387⟩,⟨(R Z1547 u90 90),Z5239,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u44 Z2461 44),Z5655,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3454,(R Z6322 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z615,(R (R Z4915 u20 20) u84 84),Z615,Z615⟩,⟨(R Z1759 u106 106),(R (R Z5348 u90 90) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2680,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2680,Z2680⟩,⟨Z3670,Z6509,Z3670,Z3670⟩⟩,⟨⟨Z869,(R (R (R Z5077 u20 20) u84 84) u90 90),Z869,Z869⟩,⟨Z1928,(R Z5432 u91 91),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z5918,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3868,Z6713,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4423,Z7258,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5167 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2256 44),Z5571,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3294 126),Z6152,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z446,(R Z4791 u90 90),(R Z7766 u28 28),Z446⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5269 u106 106),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u57 Z2518 57),(R Z5678 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,Z6370,Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z4959 u91 91),Z653,Z653⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5369 u90 90) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2743 u55 55),(R (R Z5779 u106 106) u117 117),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3735,(R Z6542 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1972,(R (R Z5455 u91 91) u107 107),Z1972,Z1972⟩,⟨(R u57 Z3020 57),Z5978,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4059 u90 90),Z6867,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4551,(R Z7456 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2321,Z5607,Z2321,Z2321⟩,⟨Z3341,Z6204,Z3341,Z3341⟩⟩,⟨⟨Z503,Z4842,Z503,Z503⟩,⟨(R Z1656 u80 80),Z5290,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2598,(R Z5710 u106 106),Z2598,Z2598⟩,⟨Z3570,(R Z6412 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z704 u80 80),Z5010,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1834,(R (R Z5388 u90 90) u107 107),Z1834,Z1834⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5806 u107 107),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3783,Z6608,Z3783,Z3783⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5114 u20 20) u84 84),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2030,(R (R Z5473 u91 91) u107 107),Z2030,Z2030⟩,⟨Z3106,Z6020,Z3106,Z3106⟩,⟨(R (R (R Z4151 u20 20) u84 84) u106 106),Z6898,(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4263 u90 90),(R Z6992 u28 28),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5136 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u44 Z2138 44),(R Z5498 u91 91),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 Z3199 126),Z6078,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4689,(R (R Z7596 u28 28) u55 55),(R u7 Z314 7)⟩,⟨Z1490,(R (R Z5213 u91 91) u107 107),Z1490,Z1490⟩,⟨Z2407,Z5631,Z2407,Z2407⟩,⟨Z3417,Z6286,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z564 44),Z4887,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1726,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1726,Z1726⟩,⟨Z2660,Z5741,Z2660,Z2660⟩,⟨Z3632,Z6482,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),(R Z5417 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2945 57),Z5852,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3833,(R Z6672 u55 55),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4363 u91 91),(R Z7128 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2244 44),Z5541,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3234 u64 64),Z6122,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u20 20) u84 84),(R Z7742 u28 28),(R u1 Z398 1)⟩,⟨Z1557,Z5247,Z1557,Z1557⟩,⟨Z2482,Z5662,Z2482,Z2482⟩,⟨Z3469,(R Z6332 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z623,(R (R Z4920 u20 20) u84 84),Z623,Z623⟩,⟨(R Z1764 u106 106),(R (R Z5353 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2695,(R Z5762 u106 106),Z2695,Z2695⟩,⟨Z3689,Z6514,Z3689,Z3689⟩⟩,⟨⟨Z884,(R (R (R Z5081 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨(R Z1945 u46 46),(R Z5436 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2961 121),Z5954,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3876,(R Z6808 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4437,(R Z7322 u28 28),Z141⟩,⟨(R u121 Z1279 121),(R (R Z5172 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2260 44),Z5587,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3315 u120 120),(R Z6168 u55 55),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z456,(R Z4797 u90 90),(R Z7796 u55 55),Z456⟩,⟨Z1606,(R Z5275 u106 106),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z5683 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6382,Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4965 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1821,(R (R Z5374 u90 90) u106 106),Z1821,Z1821⟩,⟨(R u62 Z2777 62),(R Z5788 u106 106),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,(R (R Z6566 u28 28) u55 55),Z3741,Z3741⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1976,(R Z5459 u91 91),Z1976,Z1976⟩,⟨(R u57 Z3030 57),Z5987,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4083 u106 106),Z6885,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨Z265,(R Z4563 u106 106),(R Z7512 u28 28),Z265⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5195 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2336,(R Z5611 u106 106),Z2336,Z2336⟩,⟨Z3355,Z6216,Z3355,Z3355⟩⟩,⟨⟨Z519,Z4853,Z519,Z519⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z5716 u106 106),Z2610,Z2610⟩,⟨Z3589,Z6422,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z5016 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1838 44),(R Z5392 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2894 56),(R Z5816 u107 107),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3789,(R Z6626 u55 55),Z3789,Z3789⟩⟩,⟨⟨Z1076,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u56 Z2047 56),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u108 108),Z6029,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),Z6911,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4283 u90 90),Z7003,(R u65 Z32 65)⟩,⟨Z1121,(R (R Z5140 u20 20) u84 84),Z1121,Z1121⟩,⟨(R Z2161 u46 46),(R (R Z5505 u91 91) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),Z6092,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4741 u106 106),(R Z7689 u28 28),(R u7 Z337 7)⟩,⟨Z1498,(R Z5220 u91 91),Z1498,Z1498⟩,⟨(R Z2425 u39 39),Z5637,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3427,(R Z6300 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z586,(R (R (R Z4906 u20 20) u84 84) u91 91),Z586,Z586⟩,⟨Z1736,(R Z5338 u90 90),Z1736,Z1736⟩,⟨Z2666,Z5746,Z2666,Z2666⟩,⟨Z3642,(R Z6493 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5068 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u39 39),(R (R Z5422 u91 91) u107 107),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2949 121),(R Z5859 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3854,Z6684,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4383 u106 106),Z7143,(R u65 Z64 65)⟩,⟨(R u56 Z1198 56),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u44 Z2248 44),(R Z5551 u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3257,(R Z6132 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4767 u20 20) u84 84),(R (R Z7747 u28 28) u55 55),(R u65 Z418 65)⟩,⟨Z1563,Z5256,Z1563,Z1563⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5666 u106 106),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3488,(R (R Z6348 u55 55) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z635,(R Z4946 u90 90),Z635,Z635⟩,⟨(R Z1787 u39 39),(R Z5357 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5767 u106 106),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3696,Z6524,Z3696,Z3696⟩⟩,⟨⟨Z909,(R (R (R Z5086 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨Z1951,(R Z5441 u91 91),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5962,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3880,(R Z6841 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4455 u117 117),Z7365,(R Z165 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5177 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2267 44),(R Z5594 u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3321,Z6186,Z3321,Z3321⟩⟩,⟨⟨Z467,(R Z4808 u91 91),Z7810,Z467⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5280 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5692,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z6394,Z3546,Z3546⟩⟩,⟨⟨Z686,(R Z4975 u117 117),Z686,Z686⟩,⟨Z1825,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5794 u107 107),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3759,Z6584,Z3759,Z3759⟩⟩,⟨⟨Z1023,(R (R Z5104 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3034 57),Z5996,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4107 u117 117),Z6889,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z270,(R Z4595 u107 107),(R Z7526 u28 28),Z270⟩,⟨Z1447,(R (R Z5199 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2346,(R Z5616 u106 106),Z2346,Z2346⟩,⟨Z3373,(R Z6232 u55 55),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R Z4862 u106 106),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R u65 Z1689 65),Z5302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z5720 u107 107),Z2623,Z2623⟩,⟨Z3596,Z6430,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R Z5024 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,(R Z5398 u90 90),Z1850,Z1850⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z5824 u117 117),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3803,Z6636,Z3803,Z3803⟩⟩,⟨⟨Z1088,(R (R Z5122 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u103 Z2061 103),(R Z5482 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6036,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4195 u91 91),Z6926,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4219 u107 107),(R Z6938 u80 80),(R u1 Z7 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5489 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6052,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4635 u117 117),(R Z7588 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1469 u30 30),(R Z5206 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),(R Z5623 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z6260,Z3384,Z3384⟩⟩,⟨⟨(R u44 Z550 44),(R Z4869 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1703 65),(R (R Z5313 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R Z5728 u117 117),Z2640,Z2640⟩,⟨Z3614,(R Z6448 u55 55),Z3614,Z3614⟩⟩,⟨⟨Z774,(R (R (R Z5057 u20 20) u84 84) u90 90),Z774,Z774⟩,⟨Z1860,(R (R Z5404 u90 90) u117 117),Z1860,Z1860⟩,⟨(R u57 Z2936 57),(R Z5833 u117 117),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3823,(R Z6650 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4327 u91 91),(R Z7043 u28 28),(R u1 Z37 1)⟩,⟨Z1127,(R (R Z5146 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u44 Z2196 44),Z5513,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3208 126),Z6104,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R (R Z7696 u28 28) u55 55),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),Z5235,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5648 u117 117),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3446,(R (R Z6310 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1751,(R Z5344 u90 90),Z1751,Z1751⟩,⟨(R u56 Z2672 56),(R (R Z5754 u106 106) u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3651,Z6503,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5427 u91 91) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),Z5903,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3862,(R Z6709 u55 55),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4407 u117 117),(R Z7248 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2253 44),Z5561,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3263,Z6146,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R Z7754 u28 28),(R u65 Z428 65)⟩,⟨Z1574,Z5266,Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z5672 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z6362 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u69 69),(R Z4955 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u103 Z1792 103),(R Z5365 u90 90),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2738,(R Z5774 u106 106),Z2738,Z2738⟩,⟨Z3725,(R Z6533 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1966,(R (R Z5450 u91 91) u117 117),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5972 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3885,Z6858,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4527,(R (R Z7444 u28 28) u80 80),(R (R Z191 u67 67) u84 84)⟩,⟨Z1361,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1361,Z1361⟩,⟨(R Z2318 u46 46),Z5603,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,(R Z6196 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4836,(R Z7848 u55 55),(R (R Z491 u90 90) u106 106)⟩,⟨Z1650,Z5286,Z1650,Z1650⟩,⟨Z2582,(R Z5704 u117 117),Z2582,Z2582⟩,⟨Z3566,Z6406,Z3566,Z3566⟩⟩,⟨⟨(R Z701 u80 80),Z4990,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1831,(R (R Z5384 u90 90) u107 107),Z1831,Z1831⟩,⟨(R u126 Z2815 126),(R Z5801 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3778,(R Z6600 u55 55),Z3778,Z3778⟩⟩,⟨⟨Z1047,(R (R Z5110 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z3071,Z6010,Z3071,Z3071⟩,⟨(R (R Z4135 u20 20) u84 84),Z6894,(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4251,Z6976,(R u1 Z16 1)⟩,⟨Z1105,(R (R Z5132 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z5494 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z6068,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4667,(R Z7592 u28 28),(R Z298 u69 69)⟩,⟨Z1475,(R Z5210 u91 91),Z1475,Z1475⟩,⟨Z2401,Z5627,Z2401,Z2401⟩,⟨Z3390,Z6272,Z3390,Z3390⟩⟩,⟨⟨Z557,(R Z4875 u107 107),Z557,Z557⟩,⟨Z1717,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1717,Z1717⟩,⟨Z2648,Z5737,Z2648,Z2648⟩,⟨Z3618,Z6468,Z3618,Z3618⟩⟩,⟨⟨Z811,(R (R Z5061 u20 20) u84 84),Z811,Z811⟩,⟨Z1867,(R Z5411 u90 90),Z1867,Z1867⟩,⟨(R u57 Z2942 57),(R Z5843 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3829,Z6664,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4343 u91 91),(R Z7074 u80 80),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5519,Z2207,Z2207⟩,⟨Z3230,Z6114,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7738 u28 28),(R u1 Z389 1)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨Z2463,Z5658,Z2463,Z2463⟩,⟨Z3455,(R Z6324 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z618,(R (R Z4916 u20 20) u84 84),Z618,Z618⟩,⟨(R Z1760 u106 106),(R Z5350 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2683 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3671,Z6510,Z3671,Z3671⟩⟩,⟨⟨Z873,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z873,Z873⟩,⟨Z1931,(R (R Z5433 u91 91) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z5926,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3873,Z6725,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4427,(R (R Z7297 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2257 44),Z5576,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3302 126),Z6162,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z450,(R Z4792 u90 90),(R (R Z7767 u28 28) u55 55),Z450⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5270 u106 106),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u57 Z2521 57),(R Z5679 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z6374,Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z4960 u91 91),Z654,Z654⟩,⟨Z1818,(R Z5371 u90 90),Z1818,Z1818⟩,⟨Z2744,(R Z5782 u106 106),Z2744,Z2744⟩,⟨Z3737,(R Z6548 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1973,(R Z5456 u91 91),Z1973,Z1973⟩,⟨(R u57 Z3021 57),Z5980,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4063 u91 91),Z6869,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4555 u106 106) u107 107),(R Z7458 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1439,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1439,Z1439⟩,⟨Z2323,(R (R Z5608 u106 106) u107 107),Z2323,Z2323⟩,⟨Z3351,Z6206,Z3351,Z3351⟩⟩,⟨⟨Z514,Z4848,Z514,Z514⟩,⟨(R Z1658 u80 80),Z5291,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2602,(R Z5712 u106 106),Z2602,Z2602⟩,⟨Z3572,Z6416,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5012 u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1835 44),(R (R Z5389 u90 90) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u103 Z2868 103),(R Z5810 u107 107),(R u103 Z2868 103),(R u103 Z2868 103)⟩,⟨Z3784,Z6610,Z3784,Z3784⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5115 u20 20) u84 84),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u56 Z2042 56),(R (R Z5474 u91 91) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3115,Z6022,Z3115,Z3115⟩,⟨(R (R (R Z4153 u20 20) u84 84) u107 107),Z6899,(R (R (R Z4153 u20 20) u84 84) u107 107),(R (R (R Z4153 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4271 u90 90),(R Z6993 u28 28),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z5137 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u44 Z2140 44),(R (R Z5499 u91 91) u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3200 126),Z6080,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4691,(R Z7626 u55 55),(R (R u7 Z317 7) u39 39)⟩,⟨Z1495,(R Z5214 u91 91),Z1495,Z1495⟩,⟨Z2411,Z5633,Z2411,Z2411⟩,⟨Z3420,Z6288,Z3420,Z3420⟩⟩,⟨⟨Z574,Z4888,Z574,Z574⟩,⟨Z1729,(R (R Z5325 u90 90) u91 91),Z1729,Z1729⟩,⟨Z2661,Z5742,Z2661,Z2661⟩,⟨Z3633,Z6484,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5418 u91 91),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z5855,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3835,Z6678,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4371,(R Z7130 u28 28),(R u1 Z45 1)⟩,⟨Z1182,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1182,Z1182⟩,⟨(R u44 Z2245 44),(R (R Z5547 u106 106) u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6124,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4763 u20 20) u84 84),(R Z7743 u28 28),(R u1 Z404 1)⟩,⟨Z1558,(R Z5248 u106 106),Z1558,Z1558⟩,⟨Z2488,(R (R Z5663 u106 106) u107 107),Z2488,Z2488⟩,⟨Z3471,(R Z6338 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z625,(R Z4922 u91 91),Z625,Z625⟩,⟨Z1765,(R (R Z5354 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2700,(R Z5763 u106 106),Z2700,Z2700⟩,⟨Z3690,Z6515,Z3690,Z3690⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1948 u46 46),(R Z5437 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2962 121),Z5956,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3877,(R Z6829 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4439,Z7337,(R Z162 u20 20)⟩,⟨(R u121 Z1280 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2261 44),(R Z5588 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3317,Z6172,Z3317,Z3317⟩⟩,⟨⟨Z459,(R (R Z4803 u91 91) u106 106),Z7798,Z459⟩,⟨Z1614,(R Z5276 u106 106),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5686,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6384,Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4966,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,(R (R Z5375 u90 90) u106 106),Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z5789 u107 107),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,Z6572,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5460 u91 91) u117 117),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z3031 57),Z5988,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4087 u107 107),(R Z6886 u80 80),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨Z267,(R Z4567 u106 106),Z7520,Z267⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5196 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2342,(R Z5612 u106 106),Z2342,Z2342⟩,⟨Z3357,Z6222,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z4857,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u1 Z1668 1),Z5297,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,(R Z5717 u107 107),Z2611,Z2611⟩,⟨Z3591,Z6424,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z5019 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,(R (R Z5393 u90 90) u117 117),Z1845,Z1845⟩,⟨(R u56 Z2897 56),(R Z5819 u117 117),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3795,(R Z6628 u55 55),Z3795,Z3795⟩⟩,⟨⟨Z1077,(R (R Z5119 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2052 u39 39),(R (R Z5479 u91 91) u107 107),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z3121 u108 108),Z6030,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R (R Z4181 u20 20) u84 84),(R Z6922 u28 28),(R (R Z4181 u20 20) u84 84),(R (R Z4181 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4291 u90 90),Z7022,(R u65 Z33 65)⟩,⟨Z1123,(R (R Z5141 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u44 Z2191 44),(R Z5508 u91 91),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3204 126),Z6094,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4745,(R Z7690 u28 28),(R u7 Z338 7)⟩,⟨Z1499,(R Z5221 u91 91),Z1499,Z1499⟩,⟨(R u103 Z2429 103),Z5638,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3428,(R Z6302 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4907 u20 20) u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1739,(R Z5339 u90 90),Z1739,Z1739⟩,⟨(R u56 Z2667 56),(R Z5748 u117 117),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3644,(R Z6494 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u39 39),(R Z5423 u91 91),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2950 121),Z5862,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3858,(R Z6686 u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4387 u107 107),(R Z7178 u28 28),(R u65 Z65 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2249 44),(R Z5552 u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3258,Z6136,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z421 65),Z4772,(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨Z1566,(R Z5258 u106 106),Z1566,Z1566⟩,⟨(R Z2504 u80 80),(R Z5667 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3489,Z6350,Z3489,Z3489⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨(R Z1788 u39 39),(R (R Z5359 u90 90) u117 117),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2716 u84 84),(R Z5768 u106 106),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3710,Z6526,Z3710,Z3710⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,(R Z5443 u91 91),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5964,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3881,(R Z6843 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4467,Z7383,(R Z166 u20 20)⟩,⟨(R Z1312 u28 28),(R (R Z5178 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R Z5598 u106 106),Z2295,Z2295⟩,⟨Z3322,Z6188,Z3322,Z3322⟩⟩,⟨⟨Z477,(R Z4811 u91 91),Z7825,Z477⟩,⟨Z1637,(R (R Z5281 u107 107) u117 117),Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z5693,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3547,(R Z6398 u55 55),Z3547,Z3547⟩⟩,⟨⟨Z687,Z4977,Z687,Z687⟩,⟨(R u44 Z1826 44),(R (R Z5380 u90 90) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5795 u107 107),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3762,Z6592,Z3762,Z3762⟩⟩,⟨⟨Z1032,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1032,Z1032⟩,⟨(R u103 (R u71 Z2016 71) 103),(R (R Z5465 u91 91) u106 106),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z3045 121),Z5998,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4113,Z6890,Z4113,Z4113⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4607 u107 107) u117 117),(R (R Z7530 u28 28) u55 55),Z290⟩,⟨Z1458,(R Z5200 u90 90),Z1458,Z1458⟩,⟨Z2347,(R Z5617 u107 107),Z2347,Z2347⟩,⟨Z3375,(R Z6236 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z4864 u106 106) u117 117),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5303 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z5723 u107 107),Z2629,Z2629⟩,⟨Z3609,Z6432,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z5027 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R (R Z5399 u90 90) u117 117),Z1851,Z1851⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),Z5826,(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z3805,Z6642,Z3805,Z3805⟩⟩,⟨⟨Z1089,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1089,Z1089⟩,⟨Z2067,(R Z5483 u91 91),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6040,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4199,Z6927,Z4199,Z4199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32580 ok32580)
