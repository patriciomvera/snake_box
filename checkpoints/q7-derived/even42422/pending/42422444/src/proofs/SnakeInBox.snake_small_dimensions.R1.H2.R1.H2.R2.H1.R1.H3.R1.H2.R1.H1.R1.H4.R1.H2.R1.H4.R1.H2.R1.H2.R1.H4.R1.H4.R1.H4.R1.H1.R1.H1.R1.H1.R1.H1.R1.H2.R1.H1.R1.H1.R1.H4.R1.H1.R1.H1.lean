import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34434 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85765396856843) (lf 8560054939110678544396) (lf 90117)) (node (lf 15101075609) (lf 1035940074682630168) (lf 15101075609) (lf 15101075609)) (node (lf 981896882577490058) (lf 119858310889558) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 134704671031304) (lf 2039929) (lf 2039929))) (node (node (lf 684626317392527492) (lf 11543429131) (lf 7674584207470803320854) (lf 684626317392527492)) (node (lf 103915460059301) (lf 1035913683047727132) (lf 103915460059301) (lf 103915460059301)) (node (lf 136354476007576) (lf 105558888153142) (lf 136354476007576) (lf 136354476007576)) (node (lf 3252619) (lf 1130500274633703462) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 105562176553024) (lf 8560226090190170095654) (lf 1812111379)) (node (lf 136352328261784) (lf 16643981364) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305049) (lf 1053962172055109690) (lf 15101305049) (lf 15101305049)) (node (lf 3506485) (lf 1130531063107223622) (lf 3506485) (lf 3506485))) (node (node (lf 85232590831888008332066826) (lf 139653278580747) (lf 999917877686157380) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 14630469718) (lf 12953526449) (lf 12953526449)) (node (lf 1126030764498567338) (lf 119852807929940) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3285391) (lf 936849886690279432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138823) (lf 1035913685262712860) (lf 8191264172823892541452) (lf 1138823)) (node (lf 12013838499) (lf 1035953268822163480) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989720716) (lf 102259413696564) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9445854497302812360888) (lf 1130517865075179532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887580933094851559428) (lf 13690634251) (lf 972881983183503382) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 1117004868243882012) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675162) (lf 15705145398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 1130507971483648042) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 13690896395) (lf 972891880533131312) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 12482838586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772442819) (lf 128655746056256) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 5460866824533992112136) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 10200989720) (lf 1071984269159415912) (lf 1286173)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 909417) (lf 1144040757645852756) (lf 909417) (lf 909417)) (node (lf 3416479) (lf 972891877848776712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 1138760) (lf 828753600833699860) (lf 1409392645)) (node (lf 125355399856260) (lf 126454307012636) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502259728) (lf 136353133035572) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058959936684220) (lf 134702523662358) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 647199) (lf 105557411676171) (lf 999900282681540634) (lf 647199)) (node (lf 4362477615) (lf 128658162548764) (lf 4362477615) (lf 4362477615)) (node (lf 52232909938767) (lf 125358956036150) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490073) (lf 1130525564072607792) (lf 3490073) (lf 3490073))) (node (node (lf 47832447000599) (lf 126452897726548) (lf 936857586492899398) (lf 47832447000599)) (node (lf 69823216705591) (lf 123158187999296) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777123) (lf 136353133035592) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457353) (lf 972858892499451912) (lf 3457353) (lf 3457353))) (node (node (lf 8117414155484147122316) (lf 981879286968041496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 119858310889524) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 1117018066544164954) (lf 2023669) (lf 2023669)) (node (lf 10200743947) (lf 7305577262904345001996) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 73735) (lf 15436177510) (lf 8560145015501272629268) (lf 73735)) (node (lf 10994520702000933650442) (lf 85766739230748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1531270608053633044) (lf 15705342004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445881521099734106334) (lf 1130525562596212762) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5435957261) (lf 864793387331960843) (lf 882806693175001126) (lf 5435957261)) (node (lf 102266595197074) (lf 15436447846) (lf 102266595197074) (lf 102266595197074)) (node (lf 139652943790238) (lf 9150449853951027707962) (lf 139652943790238) (lf 139652943790238)) (node (lf 3227943) (lf 1130517868430622782) (lf 3227943) (lf 3227943))) (node (node (lf 12416393367) (lf 1008926169741606923) (lf 1071984267011932264) (lf 12416393367)) (node (lf 1581121) (lf 1671254) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 119860458373206) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 7305658325498614562824) (lf 3490135) (lf 3490135))) (node (node (lf 14966579351) (lf 1008889885857595416) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 981890283426496576) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 1103472077786349576) (lf 2007269) (lf 2007269)) (node (lf 83568521052171) (lf 7305604284502109274124) (lf 83568521052171) (lf 83568521052171))))) (node (node (node (node (lf 155659) (lf 864776894657298443) (lf 891813890684928012) (lf 155659)) (node (lf 1008911880251736216) (lf 1035911484024717336) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1053962173196812426) (lf 125358956707930) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 25233924200) (lf 1130531058946473992) (lf 25233924200) (lf 25233924200))) (node (node (lf 83572548509830) (lf 123156845821963) (lf 7674593214670058078230) (lf 83572548509830)) (node (lf 846773498580123812) (lf 918836589034422300) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1558297154224275482) (lf 128655745876022) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 1130511269750145062) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 981890277923356683) (lf 8560289140584953397286) (lf 10134659219)) (node (lf 1414164371814629402) (lf 589878) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821457) (lf 9371981919621785370682) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 1130525565817438282) (lf 3522871) (lf 3522871))) (node (node (lf 102814874558611) (lf 85772107743256) (lf 8560226107782356140102) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 1917014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523735143) (lf 136347495612500) (lf 8523735143) (lf 8523735143)) (node (lf 3359091) (lf 1071957875511640072) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 1409159) (lf 999917873928060940) (lf 1204363)) (node (lf 15235080355) (lf 11544002588) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 105557948629044) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 1130485979774369812) (lf 2089211) (lf 2089211))) (node (node (lf 112710479126669) (lf 9060401204) (lf 7674737329858134196246) (lf 112710479126669)) (node (lf 11879702699) (lf 1035913683047972892) (lf 11879702699) (lf 11879702699)) (node (lf 14832853197) (lf 119852807913526) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1130517867088445482) (lf 3211535) (lf 3211535))) (node (node (lf 86321931657363) (lf 119860458774618) (lf 882809992917844030) (lf 86321931657363)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 9150566950839874437184) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3547567) (lf 972854494452875272) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 13691453464) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 16644866168) (lf 15235375299) (lf 15235375299)) (node (lf 7449944113) (lf 125358956036182) (lf 7449944113) (lf 7449944113)) (node (lf 3441023) (lf 1044953869933412360) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630683653) (lf 1138772) (lf 8191120062033862934548) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 94568469397532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027423888) (lf 126450682986548) (lf 14027423888) (lf 14027423888)) (node (lf 1720444884563640414) (lf 1130511268676403222) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187975) (lf 5637586955) (lf 1044953871141371930) (lf 1187975)) (node (lf 864788446912544912) (lf 1144042958682570780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364418639) (lf 126459138850870) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 134703463465030) (lf 3277083) (lf 3277083))) (node (node (lf 711652314142883974) (lf 119855827861590) (lf 1071965575314260038) (lf 711652314142883974)) (node (lf 106115691405471) (lf 139650862661696) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777095) (lf 1144034160575987784) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244363) (lf 828744803935240200) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 1116987275789402136) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 13691617334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 1144042962843320410) (lf 2007219) (lf 2007219)) (node (lf 83571943833624) (lf 8191020978444014092300) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1122439) (lf 16643981323) (lf 7674737328758622568468) (lf 1122439)) (node (lf 129204227498147) (lf 1035913683047710748) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 102259413696566) (lf 52232641372183) (lf 52232641372183)) (node (lf 9408965512754617893054) (lf 1103478676735262756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9731940489) (lf 102260219002891) (lf 118759605190694) (lf 9731940489)) (node (lf 169328347742228) (lf 442420) (lf 169328347742228) (lf 169328347742228)) (node (lf 193520556818512) (lf 981896881435787322) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 1103490773510832196) (lf 3162411) (lf 3162411))) (node (node (lf 14563877013) (lf 1144034160575987723) (lf 8560181067388035842110) (lf 14563877013)) (node (lf 21475369008) (lf 15436709990) (lf 21475369008) (lf 21475369008)) (node (lf 136355080093924) (lf 125358956970074) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 828755799051681800) (lf 3490139) (lf 3490139))) (node (node (lf 15100797085) (lf 1143997876691976216) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874249) (lf 15704883272) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 1103478674856214536) (lf 8121147479) (lf 8121147479)) (node (lf 981868287690473483) (lf 6272640659568023879692) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 548883) (lf 85770967351324) (lf 7305766414088694906892) (lf 548883)) (node (lf 1335331) (lf 981868287690981400) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 13690650676) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456473) (lf 1130485979237498892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352267) (lf 136350985707640) (lf 972874286601994262) (lf 352267)) (node (lf 846773498580074636) (lf 864776895999770652) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610379350219) (lf 119852807815222) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 1130517866820010022) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 891813893100847152) (lf 10403111059)) (node (lf 105016045559979) (lf 14630469686) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024035) (lf 105558754000960) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 1103509466014089296) (lf 3506491) (lf 3506491))) (node (node (lf 120407194820755) (lf 702645109585575960) (lf 8560289158177139441734) (lf 120407194820755)) (node (lf 6644342851) (lf 15302606938) (lf 6644342851) (lf 6644342851)) (node (lf 131407411994799) (lf 128657490919508) (lf 131407411994799) (lf 131407411994799)) (node (lf 3375481) (lf 7674728314962298044424) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 1138740) (lf 5682272796012252938260) (lf 1597587)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 13690798132) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 138001058529300) (lf 2105595) (lf 2105595))) (node (node (lf 112711552835717) (lf 119856096297012) (lf 972891878788300822) (lf 112711552835717)) (node (lf 11745452199) (lf 981870486714236956) (lf 11745452199) (lf 11745452199)) (node (lf 14832738461) (lf 136347495596086) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1130534359763107882) (lf 3326223) (lf 3326223))) (node (node (lf 85772108734610) (lf 15302492171) (lf 999903583229689918) (lf 85772108734610)) (node (lf 12684992669) (lf 15704997946) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867796758692) (lf 1035953271506518080) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162439) (lf 6124985639985762959368) (lf 3162439) (lf 3162439))) (node (node (lf 12684861595) (lf 123155503644696) (lf 12684861595) (lf 12684861595)) (node (lf 125907840311491) (lf 139653412798566) (lf 125907840311491) (lf 125907840311491)) (node (lf 663601) (lf 1117015860944044118) (lf 663601) (lf 663601)) (node (lf 1105931) (lf 5682263784414951669772) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 882806691967041556) (lf 13221568645)) (node (lf 1035923583015338118) (lf 112161730035740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 119852807929908) (lf 5839167571) (lf 5839167571)) (node (lf 141304358953151) (lf 134704671146006) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1433739) (lf 9328836662) (lf 936849888569327652) (lf 1433739)) (node (lf 105564995960976) (lf 12886310976) (lf 105564995960976) (lf 105564995960976)) (node (lf 105785658223678075989245982) (lf 128658296324150) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 138002669437008) (lf 3440925) (lf 3440925))) (node (node (lf 86871553228934) (lf 123151745466379) (lf 118761215950928) (lf 86871553228934)) (node (lf 140200551866543) (lf 14630469704) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 139653681233992) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 972859992011096072) (lf 3375445) (lf 3375445))) (node (node (lf 1302683) (lf 1035911484024455192) (lf 1302683) (lf 1302683)) (node (lf 126457193447558) (lf 126455380754486) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 9371981940512506298464) (lf 2023603) (lf 2023603)) (node (lf 837753102634795032) (lf 6272568601973985820684) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 1122313) (lf 11543166987) (lf 972891878654083092) (lf 1122313)) (node (lf 129205167022243) (lf 837755296490635292) (lf 129205167022243) (lf 129205167022243)) (node (lf 12618104422856248672278) (lf 981886979388424246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 1130514568150859812) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187977) (lf 125356808290315) (lf 7305766428382346068006) (lf 1187977)) (node (lf 11437512784544503578662) (lf 1671220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 125356808503354) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 1103509465208782916) (lf 3309867) (lf 3309867))) (node (node (lf 14563877001) (lf 128657893621771) (lf 1071975471321563198) (lf 14563877001)) (node (lf 106115691389105) (lf 704596) (lf 106115691389105) (lf 106115691389105)) (node (lf 16644907238) (lf 125359359623264) (lf 16644907238) (lf 16644907238)) (node (lf 3342687) (lf 828759097586614280) (lf 3342687) (lf 3342687))) (node (node (lf 10537345169) (lf 9371783742546483036184) (lf 10537345169) (lf 10537345169)) (node (lf 12175256455500754599946) (lf 15705145516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 1130507969201946632) (lf 8523800631) (lf 8523800631)) (node (lf 1035911486239457304) (lf 8191102043237306908684) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 85767678558219) (lf 972886380558991372) (lf 1138821)) (node (lf 3422871587) (lf 8265123213309972791320) (lf 3422871587) (lf 3422871587)) (node (lf 990906280989769924) (lf 15301263412) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 141303956185273) (lf 1130507969470382092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400971) (lf 102258474123275) (lf 118759605059606) (lf 1400971)) (node (lf 4228259887) (lf 112160655720476) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066907) (lf 13690912822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1130534359494672422) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 123154362794056) (lf 972885283463266352) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1916982) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 125357211156544) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 134705745428584) (lf 3277119) (lf 3277119))) (node (node (lf 8043492070650799079562) (lf 9150287705672744402968) (lf 1044953874765250640) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 131407344877742) (lf 126459138850900) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506553) (lf 972886380290555912) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 7674521155976508391444) (lf 872488965)) (node (lf 125905692565637) (lf 10469687324) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465225) (lf 13690896436) (lf 5436465225) (lf 5436465225)) (node (lf 2105533) (lf 1130488178931875862) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 136347495333899) (lf 828753601236353050) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8486484144393913319452) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034767) (lf 15301525558) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 1130512369932877872) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 5772050443) (lf 936856486981271620) (lf 1237015)) (node (lf 35738356244527) (lf 13691781184) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 1144042961098489920) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 7231790284410349322248) (lf 3293511) (lf 3293511))) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (node (lf 1026932878448541828) (lf 11543314484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 1144040757645852758) (lf 974931) (lf 974931)) (node (lf 702645113813434392) (lf 6493920523659648335884) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 11074183301) (lf 1867911) (lf 999900282278887444) (lf 11074183301)) (node (lf 1400875) (lf 1035922482765021212) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 125358956036148) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 1130496975293464602) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 783713206245867654) (lf 123151745204235) (lf 999917875538673700) (lf 783713206245867654)) (node (lf 3959857203) (lf 1409110) (lf 3959857203) (lf 3959857203)) (node (lf 139653010940122) (lf 864793388808405050) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227941) (lf 138004682702958) (lf 3227941) (lf 3227941))) (node (node (lf 153933305790472) (lf 136348502523990) (lf 122060287705182) (lf 153933305790472)) (node (lf 1144019871287689374) (lf 1917000) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9076843046387410583718) (lf 126457528238164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 972862191034384392) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 837753097467379736) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 102266124812346) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 1103463281693196296) (lf 1859763) (lf 1859763)) (node (lf 83571943997464) (lf 7674521151578461880332) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 79791760533807327459983364) (lf 13691617291) (lf 1044953870738718740) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 85767678771228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15034163352) (lf 1116994970222805046) (lf 15034163352) (lf 15034163352)) (node (lf 3162371) (lf 1103512761596231716) (lf 3162371) (lf 3162371))) (node (node (lf 1712273) (lf 1116994970222805003) (lf 7674737338654227218470) (lf 1712273)) (node (lf 16644571321) (lf 15033172020) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490641) (lf 128655343403066) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 1130517868967493702) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 1144037459110920203) (lf 8560181070686570725444) (lf 1269787)) (node (lf 17248559295) (lf 15435874388) (lf 17248559295) (lf 17248559295)) (node (lf 131407411765419) (lf 15705342156) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473761) (lf 855785093397463048) (lf 3473761) (lf 3473761))) (node (node (lf 15100780689) (lf 83568655663128) (lf 15100780689) (lf 15100780689)) (node (lf 120410282221763) (lf 15302230100) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114800375) (lf 1130512367248523272) (lf 17114800375) (lf 17114800375)) (node (lf 10470121500) (lf 7010528436916257636364) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 155653) (lf 85771235524636) (lf 8781415867995595816972) (lf 155653)) (node (lf 15101075601) (lf 128656551903256) (lf 15101075601) (lf 15101075601)) (node (lf 1053954476615417994) (lf 126455380754518) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 206716307161192) (lf 138003205914632) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 684626317392527492) (lf 11543863382) (lf 972867689532129302) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1116978477548355612) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794139) (lf 981890277923356726) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 134702523793446) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 112163071459339) (lf 8781587019075087368230) (lf 1812127763)) (node (lf 1531963) (lf 17046683700) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 9371927876426256826426) (lf 15101305041) (lf 15101305041)) (node (lf 3522869) (lf 1130534361642156102) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 1144040758250029158) (lf 1044953873959944260) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 15033172054) (lf 141300197695665) (lf 141300197695665)) (node (lf 1126029114627145898) (lf 123151745466452) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3309935) (lf 118759604944904) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204359) (lf 128653329661963) (lf 8560199054298754662412) (lf 1204359)) (node (lf 15235063971) (lf 128658162515992) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 102260219002932) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812229816) (lf 1130525561656688652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1206973497100812292) (lf 9060384820) (lf 7674728322658879438870) (lf 1206973497100812292)) (node (lf 4228243495) (lf 85767679016988) (lf 4228243495) (lf 4228243495)) (node (lf 9224371956933029609626) (lf 136353133035574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1130511270018580522) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 13691347028) (lf 999917876343980080) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 13691732026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442787) (lf 1144019866924793920) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 828739306377019400) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 102264782405656) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 139653010145376) (lf 14161600707) (lf 14161600707)) (node (lf 909393) (lf 136355146301524) (lf 909393) (lf 909393)) (node (lf 3359103) (lf 8560226073697495678984) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 1671175) (lf 7231871355800711905300) (lf 2483134469)) (node (lf 125355869642884) (lf 15704752156) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085556881) (lf 5772050484) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 138001058545686) (lf 2089087) (lf 2089087))) (node (node (lf 647215) (lf 105562444922934) (lf 1044936278955327514) (lf 647215)) (node (lf 1369129474381430800) (lf 1144039660147687452) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 69825364451415) (lf 1035947767908483126) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 1103509463866605616) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 15704162315) (lf 118760544862278) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 15302393920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643271) (lf 119852807913544) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490121) (lf 8191020976244990836744) (lf 3490121) (lf 3490121))) (node (node (lf 1302559) (lf 125355869536280) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 15302230068) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056437) (lf 1144039664308437082) (lf 2056437) (lf 2056437)) (node (lf 10201686040) (lf 7453151215494289850380) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 188423) (lf 1916939) (lf 7305793440084505690132) (lf 188423)) (node (lf 102816082665643) (lf 112160655441948) (lf 102816082665643) (lf 102816082665643)) (node (lf 186922681532436) (lf 139653278580788) (lf 186922681532436) (lf 186922681532436)) (node (lf 9445881521099734106302) (lf 1130534358689366042) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288473609) (lf 102263641669690) (lf 891813892429758502) (lf 3288473609)) (node (lf 169328347856932) (lf 1917100) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 9371810782835944980538) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 138003206357054) (lf 3260711) (lf 3260711))) (node (node (lf 14563877015) (lf 125358956036107) (lf 972885284402790462) (lf 14563877015)) (node (lf 175926223028272) (lf 14631403610) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274569) (lf 15302492246) (lf 7047274569) (lf 7047274569)) (node (lf 3359067) (lf 7674593206973476683784) (lf 3359067) (lf 3359067))) (node (node (lf 14966841503) (lf 125354526556184) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 125357211877440) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023543) (lf 1130493675550572552) (lf 2023543) (lf 2023543)) (node (lf 83572212531224) (lf 7453178237092054122508) (lf 83572212531224) (lf 83572212531224))))) (node (node (node (node (lf 286731) (lf 85770967253020) (lf 936849886958714892) (lf 286731)) (node (lf 1008911880251736208) (lf 128653061685272) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114912724082885) (lf 15705342124) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956300009) (lf 1130534357481406472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1138699) (lf 123156846174304) (lf 972868789043773462) (lf 1138699)) (node (lf 792728653582860428) (lf 8043618171436002656284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224209946) (lf 1116998268757737526) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 1130512369261789222) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 828759099868315690) (lf 10403094675)) (node (lf 1414164371814563866) (lf 1671222) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9445746397716005191888) (lf 1144042960695836730) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359035) (lf 1103509465611436106) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 774704908015468568) (lf 8781587036667273412678) (lf 120407060603027)) (node (lf 1597507) (lf 16643981398) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 139646433149012) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 7305766411889671651336) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 1409035) (lf 1044953870201847820) (lf 1335435)) (node (lf 12013887651) (lf 10469408796) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 981890277923356724) (lf 5302214727) (lf 5302214727)) (node (lf 2056427) (lf 1130496974890811412) (lf 2056427) (lf 2056427))) (node (node (lf 112711552868493) (lf 5771788299) (lf 972886381230080022) (lf 112711552868493)) (node (lf 11879702695) (lf 128653330120732) (lf 11879702695) (lf 11879702695)) (node (lf 14832853149) (lf 15301509174) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 138003206193194) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657349) (lf 123158993305611) (lf 891817192172601406) (lf 86321931657349)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 9371927879724791709760) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178821) (lf 8559919828922833928200) (lf 3178821) (lf 3178821))) (node (node (lf 156132597465100) (lf 10201235480) (lf 156132597465100) (lf 156132597465100)) (node (lf 1613893) (lf 17047519358) (lf 1613893) (lf 1613893)) (node (lf 7449747505) (lf 128657490919510) (lf 7449747505) (lf 7449747505)) (node (lf 3506559) (lf 1071975467697684488) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 1106006) (lf 828759098391920660) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 94568469413916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329734800) (lf 15704162356) (lf 123159329734800) (lf 123159329734800)) (node (lf 1720444884563640382) (lf 1130512368188047382) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302673) (lf 9328820278) (lf 828753601907441700) (lf 1302673)) (node (lf 105564995961004) (lf 1409076) (lf 105564995961004) (lf 105564995961004)) (node (lf 105784551419033653416149022) (lf 15705342006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 138001998348358) (lf 3293467) (lf 3293467))) (node (node (lf 711652314142883974) (lf 119852807929867) (lf 936859785516154954) (lf 711652314142883974)) (node (lf 140200686117051) (lf 1671240) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407277777063) (lf 128658296324168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293515) (lf 7231799291609604079624) (lf 3293515) (lf 3293515))) (node (node (lf 4228112407) (lf 83566508015640) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 11543412790) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056439) (lf 128658163105888) (lf 2056439) (lf 2056439)) (node (lf 83572212269080) (lf 8559955859918876213260) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1237127) (lf 16644137080) (lf 972886381095862292) (lf 1237127)) (node (lf 129205167038635) (lf 128653329858588) (lf 129205167038635) (lf 129205167038635)) (node (lf 65427317907479) (lf 112162668757046) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249067257) (lf 1130500274499485732) (lf 17249067257) (lf 17249067257))) (node (node (lf 1187981) (lf 102263910203450) (lf 999900283486847014) (lf 1187981)) (node (lf 30239992635415) (lf 12482723892) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 125358017298490) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 1130517868833275972) (lf 3195179) (lf 3195179))) (node (node (lf 119307280490633) (lf 125359359058016) (lf 8781541996272953114686) (lf 119307280490633)) (node (lf 106115691421881) (lf 1917132) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080093924) (lf 1035947774753685594) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539291) (lf 7305676339897124077576) (lf 3539291) (lf 3539291))) (node (node (lf 12953313433) (lf 7084387477402337886232) (lf 12953313433) (lf 12953313433)) (node (lf 12101532530700077023300) (lf 13691617364) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121147447) (lf 1130500272620437512) (lf 8121147447) (lf 8121147447)) (node (lf 981868290979348504) (lf 828753600296828940) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 548899) (lf 85767544340491) (lf 7453340366678639755276) (lf 548899)) (node (lf 2617548835) (lf 1008889885857857560) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 5637586996) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905775456441) (lf 1130494775330652172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 614411) (lf 139649520484363) (lf 855785094336987158) (lf 614411)) (node (lf 1433647) (lf 1026926278626246684) (lf 1433647) (lf 1433647)) (node (lf 122610379350171) (lf 126450682888246) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 1130525563401519142) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 128655745875979) (lf 936849889374634032) (lf 14161207443)) (node (lf 105016045559963) (lf 15033172022) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 125358017347648) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 1103512764549021776) (lf 3522875) (lf 3522875))) (node (node (lf 120409073901723) (lf 1026906487148216344) (lf 8781695123058330501190) (lf 120409073901723)) (node (lf 5033746499) (lf 126458467762266) (lf 5033746499) (lf 5033746499)) (node (lf 140203773485231) (lf 1117012562409111636) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408249) (lf 972885280778911752) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 1105974) (lf 6272568606372032331796) (lf 1597603)) (node (lf 1315079680977813508) (lf 10469572636) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7449731143) (lf 119852807815220) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 1130507970007253012) (lf 2056413) (lf 2056413))) (node (node (lf 112711552966797) (lf 15301246987) (lf 8191291199919214952470) (lf 112711552966797)) (node (lf 12819226795) (lf 1035913683047989276) (lf 12819226795) (lf 12819226795)) (node (lf 1008927827197264028) (lf 139646433132598) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162391) (lf 138001058758704) (lf 3162391) (lf 3162391))) (node (node (lf 83572884127876) (lf 15705145355) (lf 1044939579503476798) (lf 83572884127876)) (node (lf 864795044787617948) (lf 136351925076026) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 128658162843712) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 6493920521460625080328) (lf 3211591) (lf 3211591))) (node (node (lf 14832345243) (lf 15302066200) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311429) (lf 16644915320) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047094321) (lf 1144037459110920278) (lf 7047094321) (lf 7047094321)) (node (lf 9060139019) (lf 6051198665889813790732) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 891813891221798932) (lf 10000375941)) (node (lf 126455045701766) (lf 94568469659676) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 15301525556) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887647) (lf 1130525562327777302) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302663) (lf 119852807667723) (lf 118759605174308) (lf 1302663)) (node (lf 105564995944592) (lf 1409096) (lf 105564995944592) (lf 105564995944592)) (node (lf 140202833862875) (lf 139653681233974) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490077) (lf 16443441336) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 126452897726550) (lf 999913478834339920) (lf 1253401)) (node (lf 140200551866527) (lf 15033172040) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 119860458373204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 8559964864919107715080) (lf 3391829) (lf 3391829))) (node (node (lf 1302679) (lf 128653061423128) (lf 1302679) (lf 1302679)) (node (lf 15436669062) (lf 15704883254) (lf 15436669062) (lf 15436669062)) (node (lf 2056419) (lf 136355147186296) (lf 2056419) (lf 2056419)) (node (lf 837753097467133963) (lf 7010438364923710062604) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 40133852209157) (lf 11543863350) (lf 8191291198819703324692) (lf 40133852209157)) (node (lf 6862972516324592599178) (lf 864776894657511452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104419007622332438) (lf 1008908577555300406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 1103496268921569316) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 1035930177937129530) (lf 8560145025396877279270) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 688180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321437) (lf 1144016568389894202) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 1130534361507938372) (lf 3178801) (lf 3178801))) (node (node (lf 14564139161) (lf 1117015861950873696) (lf 8781695118660283990078) (lf 14564139161)) (node (lf 12953575609) (lf 14630469716) (lf 12953575609) (lf 12953575609)) (node (lf 16644907236) (lf 128657894506592) (lf 16644907236) (lf 16644907236)) (node (lf 3375457) (lf 7305703361494888349704) (lf 3375457) (lf 3375457))) (node (node (lf 12953297049) (lf 864774696976515096) (lf 12953297049) (lf 12953297049)) (node (lf 1486230763019452426) (lf 136353133461624) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986798679) (lf 1103489669972656136) (lf 7986798679) (lf 7986798679)) (node (lf 1116976279532273688) (lf 8560036924712169029644) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 8191246158425383026700) (lf 1204357)) (node (lf 6644097059) (lf 1026940572009185304) (lf 6644097059) (lf 6644097059)) (node (lf 936861435992506508) (lf 126450682740788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956054201) (lf 1103490769752735756) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1663115) (lf 105557411659787) (lf 999900282413105174) (lf 1663115)) (node (lf 7449485359) (lf 981896879422521372) (lf 7449485359) (lf 7449485359)) (node (lf 122610245001371) (lf 119860458373174) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 1103478677137915946) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 123151745351691) (lf 7674737344151785357360) (lf 1220629)) (node (lf 102816351084699) (lf 16643981366) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 128655746039872) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 138004682965102) (lf 3309887) (lf 3309887))) (node (node (lf 8043618172539944263818) (lf 9371648634557661675544) (lf 1071975472529522768) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 15302656096) (lf 13624713411) (lf 13624713411)) (node (lf 139654017663150) (lf 15705342036) (lf 139654017663150) (lf 139654017663150)) (node (lf 3539321) (lf 8191246156226359771144) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 972859992816402452) (lf 1409359877)) (node (lf 94569074278532) (lf 119857237147676) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510223439) (lf 119860458373172) (lf 6510223439) (lf 6510223439)) (node (lf 2007261) (lf 1130494776001740822) (lf 2007261) (lf 2007261))) (node (node (lf 253969) (lf 139646432870411) (lf 891813891624452122) (lf 253969)) (node (lf 16040583343) (lf 1053962170041843740) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701915) (lf 136347495612470) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1130514568956166192) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 9328836692) (lf 118760410644548) (lf 30238247673875)) (node (lf 69823350956091) (lf 12885590080) (lf 69823350956091) (lf 69823350956091)) (node (lf 56631493189671) (lf 9372062987713613070400) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7305577260705321746440) (lf 3342663) (lf 3342663))) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (node (lf 125357547602052) (lf 13691617332) (lf 125357547602052) (lf 125357547602052)) (node (lf 974899) (lf 1026943874973302874) (lf 974899) (lf 974899)) (node (lf 702645106632753163) (lf 828743704692031500) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 13221666949) (lf 1867915) (lf 1044936278552674324) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 128654404452380) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119860928987282) (lf 1035947767908483124) (lf 119860928987282) (lf 119860928987282)) (node (lf 140204310388927) (lf 1130507970409906202) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 15301263371) (lf 828755801064947750) (lf 1187857)) (node (lf 3959873587) (lf 14631141466) (lf 3959873587) (lf 3959873587)) (node (lf 123160269373598) (lf 8043645209526441345082) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309861) (lf 1130511271360757822) (lf 3309861) (lf 3309861))) (node (node (lf 153933305774088) (lf 136347495612427) (lf 127557845844072) (lf 153933305774088)) (node (lf 9371810785588751483038) (lf 16643981384) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266164902) (lf 15705145428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359063) (lf 828752500516749320) (lf 3359063) (lf 3359063))) (node (node (lf 12819095707) (lf 864774695634255896) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 981886984891613242) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 1130484879457419272) (lf 1728691) (lf 1728691)) (node (lf 112160386777099) (lf 8781325796003048243212) (lf 112160386777099) (lf 112160386777099)))) (node (node (node (lf 9740205138888510980100) (lf 13691617419) (lf 828747003898052630) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 981870486713974812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136354476007576) (lf 1144016568389681206) (lf 136354476007576) (lf 136354476007576)) (node (lf 3187075) (lf 1130534359360454692) (lf 3187075) (lf 3187075))) (node (node (lf 14027202705) (lf 1144016568994218042) (lf 972886382303821862) (lf 14027202705)) (node (lf 136352328261784) (lf 1867828) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321425) (lf 1144016568389910586) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 134704671539270) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 15705341963) (lf 972891881875308612) (lf 50031738724379)) (node (lf 106115557171377) (lf 1917012) (lf 106115557171377) (lf 106115557171377)) (node (lf 129207851638955) (lf 139653279219838) (lf 129207851638955) (lf 129207851638955)) (node (lf 3490145) (lf 882806691161735176) (lf 3490145) (lf 3490145))) (node (node (lf 15101075613) (lf 981896879154085912) (lf 15101075613) (lf 15101075613)) (node (lf 129206375243971) (lf 126455380754516) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130791) (lf 1130514566271811592) (lf 16712130791) (lf 16712130791)) (node (lf 94568469200907) (lf 7305676342096147333132) (lf 94568469200907) (lf 94568469200907)))))) (node (node (node (node (node (lf 286725) (lf 85765531074571) (lf 828759097855049740) (lf 286725)) (node (lf 864778000343957648) (lf 981868287690965016) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1053962173263995018) (lf 15704883286) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 206716307161192) (lf 1130525561388253192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 79174032212100) (lf 119858310889483) (lf 828753600967917590) (lf 79174032212100)) (node (lf 97318390243469) (lf 1144000075715231772) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909840411) (lf 1008911876090232886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 138001058676774) (lf 3293443) (lf 3293443))) (node (node (lf 3422740499) (lf 105558753935371) (lf 999917875672891430) (lf 3422740499)) (node (lf 34638576050203) (lf 12482723894) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 1144039662160953402) (lf 15101272273) (lf 15101272273)) (node (lf 3359031) (lf 1130517869235929162) (lf 3359031) (lf 3359031))) (node (node (lf 102815008792731) (lf 136355146457208) (lf 972891882009526342) (lf 102815008792731)) (node (lf 17248559289) (lf 1867862) (lf 17248559289) (lf 17248559289)) (node (lf 9224444022773874507946) (lf 15301525588) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457393) (lf 999900281473581064) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 8781559983183671934988) (lf 1335431)) (node (lf 11476983971) (lf 1117018062114979864) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 125356808290356) (lf 5436465223) (lf 5436465223)) (node (lf 9187586568371679461560) (lf 1103509461450686476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1206980094371930122) (lf 5637570571) (lf 972885281718435862) (lf 1206980094371930122)) (node (lf 7449468967) (lf 981870486714220572) (lf 7449468967) (lf 7449468967)) (node (lf 9224362949183415074970) (lf 139651667968054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 1130512369530224682) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 13690912779) (lf 1044953872617766960) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 12482936890) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474425541) (lf 1026940574693539904) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 7305541231908302716936) (lf 3506497) (lf 3506497))) (node (node (lf 156132597514260) (lf 105563317338136) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235342531) (lf 15436906598) (lf 15235342531) (lf 15235342531)) (node (lf 909361) (lf 139653681234004) (lf 909361) (lf 909361)) (node (lf 3383707) (lf 8781587002582412951560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 1106004) (lf 972868788909555732) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15034097868) (lf 119852807913524) (lf 15034097868) (lf 15034097868)) (node (lf 69826975227967) (lf 1130507970141470742) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 81605370723245044590002182) (lf 9060286518) (lf 7674737332057157451802) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1053968767111708700) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451407) (lf 1144034160575987766) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 1130534360165761072) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 136347495596043) (lf 999907981276201030) (lf 84023517438318590189256710)) (node (lf 96114251527134608588390430) (lf 126456722931776) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108608643239) (lf 126450682986568) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 8559955857719852957704) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 1035922482496585752) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 102266124582966) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 1053968771272458330) (lf 2007267) (lf 2007267)) (node (lf 94568200732683) (lf 7674512144379207122956) (lf 94568200732683) (lf 94568200732683)))) (node (node (node (lf 319495) (lf 1917067) (lf 7674728321559367811092) (lf 319495)) (node (lf 129204361732267) (lf 85767544537116) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641470535) (lf 1144040757645852724) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445881521099733975230) (lf 1103473179177041956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5435957257) (lf 102259413696523) (lf 909828290939273254) (lf 5435957257)) (node (lf 169328347856916) (lf 16644407416) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556818512) (lf 1035930175722291258) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 1130525565012131902) (lf 3309863) (lf 3309863))) (node (node (lf 10268876937) (lf 128657490919435) (lf 7674737351848366751806) (lf 10268876937)) (node (lf 175926223028272) (lf 15034056800) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032777) (lf 136353133035606) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 972868788104249352) (lf 3391835) (lf 3391835))) (node (node (lf 10671595673) (lf 1035911484024471576) (lf 10671595673) (lf 10671595673)) (node (lf 44535120437257) (lf 11543412808) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 1130494775062216712) (lf 8523817079) (lf 8523817079)) (node (lf 83571944112152) (lf 8191048000041778364428) (lf 83571944112152) (lf 83571944112152))))) (node (node (node (node (lf 548875) (lf 85766739034123) (lf 118759604977676) (lf 548875)) (node (lf 1008911880251703440) (lf 1116976278525345816) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 114912724082829) (lf 128658296897638) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956299993) (lf 1103463281961631756) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 106507) (lf 15302230027) (lf 7305703369191469744150) (lf 106507)) (node (lf 846773498580123788) (lf 1026922980091314204) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1558295504352788506) (lf 1144019866924613686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3482023) (lf 1130514568285077542) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 125357210992647) (lf 1044936280029069354) (lf 12013707411)) (node (lf 1414162721943142426) (lf 688182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 9372062984415078187066) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 1130534361910591562) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 702645108377616408) (lf 999917877820375110) (lf 120409073885339)) (node (lf 4765294659) (lf 17046683734) (lf 4765294659) (lf 4765294659)) (node (lf 13503584176538181550126) (lf 125358956036180) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 972881982243979272) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 1105972) (lf 8781650055176219508748) (lf 1597579)) (node (lf 15235113123) (lf 10469425180) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 125357210992692) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 1103478675661520916) (lf 2056411) (lf 2056411))) (node (node (lf 95118293049477) (lf 9328836660) (lf 8191246163922941165590) (lf 95118293049477)) (node (lf 12819243183) (lf 1116978477548601372) (lf 12819243183) (lf 12819243183)) (node (lf 15101305037) (lf 126450682986550) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1130525563669954602) (lf 3260687) (lf 3260687))) (node (node (lf 702645114753925252) (lf 123158993657952) (lf 936853188446388286) (lf 702645114753925252)) (node (lf 12953559213) (lf 15302344762) (lf 12953559213) (lf 12953559213)) (node (lf 9003056068993060733092) (lf 1026943873228472384) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 5534689829625983565832) (lf 3195205) (lf 3195205))) (node (node (lf 10537361557) (lf 10201251864) (lf 10537361557) (lf 10537361557)) (node (lf 46734143692867) (lf 15705358438) (lf 46734143692867) (lf 46734143692867)) (node (lf 860241) (lf 1144034160575987798) (lf 860241) (lf 860241)) (node (lf 3539327) (lf 8560289124092278980616) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000343173) (lf 704523) (lf 7231916391796985692180) (lf 10000343173)) (node (lf 127005338427555) (lf 864785696924631068) (lf 127005338427555) (lf 127005338427555)) (node (lf 15034097808) (lf 136347495596084) (lf 15034097808) (lf 15034097808)) (node (lf 1720444884563509310) (lf 1130514567211335702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 9060401206) (lf 855785095276511268) (lf 1433745)) (node (lf 97318457409680) (lf 1409078) (lf 97318457409680) (lf 97318457409680)) (node (lf 105785658228184424664121374) (lf 136354743648310) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375389) (lf 138002266783818) (lf 3375389) (lf 3375389))) (node (node (lf 83573018345606) (lf 119856096297046) (lf 118760813297738) (lf 83573018345606)) (node (lf 140200686117039) (lf 688200) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805324288199) (lf 1144040757645852744) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7305586267904576503816) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 83567715975192) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 11543429174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 1144039664711090272) (lf 2023651) (lf 2023651)) (node (lf 83571943850008) (lf 8781316788803793485836) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 1368199) (lf 11543150603) (lf 8191246162823429537812) (lf 1368199)) (node (lf 129204361715875) (lf 1116978477548339228) (lf 129204361715875) (lf 129204361715875)) (node (lf 65426780905495) (lf 102260219002934) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 138001058660388) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879456909) (lf 102260353220619) (lf 1044936279760633894) (lf 11879456909)) (node (lf 34638307581975) (lf 12885426228) (lf 34638307581975) (lf 34638307581975)) (node (lf 23623114832) (lf 128656552181818) (lf 23623114832) (lf 23623114832)) (node (lf 3244331) (lf 134704671522884) (lf 3244331) (lf 3244331))) (node (node (lf 119309428007061) (lf 125359358738443) (lf 972891881472655422) (lf 119309428007061)) (node (lf 106115691421873) (lf 16644669560) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638249700) (lf 1117012568046501978) (lf 15638249700) (lf 15638249700)) (node (lf 3277151) (lf 972870987127537672) (lf 3277151) (lf 3277151))) (node (node (lf 15100797081) (lf 8043618169236979400728) (lf 15100797081) (lf 15100797081)) (node (lf 12101532526851584983048) (lf 15302492332) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8523800679) (lf 134702523547656) (lf 8523800679) (lf 8523800679)) (node (lf 1008889888475185176) (lf 7305658327697637818380) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235786780) (lf 8191210129628363997196) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1035911484024733720) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 5771804724) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775325369) (lf 1130496974353940492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 3624304651) (lf 891813891356016662) (lf 1155211)) (node (lf 3288719403) (lf 9371810766343270563868) (lf 3288719403) (lf 3288719403)) (node (lf 121510733373595) (lf 15704064054) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1103509463195516966) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 9060384840) (lf 118759605272624) (lf 12013756563)) (node (lf 103916399648923) (lf 1867830) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772459235) (lf 128656552230976) (lf 15772459235) (lf 15772459235)) (node (lf 3211583) (lf 1130534362313244752) (lf 3211583) (lf 3211583))) (node (node (lf 120409073868947) (lf 8486204919017992585240) (lf 999917878088810570) (lf 120409073868947)) (node (lf 5570650179) (lf 15705260122) (lf 5570650179) (lf 5570650179)) (node (lf 140203773452463) (lf 1144034160575987796) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424633) (lf 8560172030501967134728) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 442379) (lf 828744804740546580) (lf 7158066364012550996100)) (node (lf 160531180961796) (lf 13691486236) (lf 160531180961796) (lf 160531180961796)) (node (lf 7449862223) (lf 126450682888244) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 1103489670777962516) (lf 2056381) (lf 2056381))) (node (node (lf 6346382602072256233604) (lf 15301959732) (lf 8560226081394077073430) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 119852807929910) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 1130507971886301232) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 139651667968011) (lf 1071961177267748926) (lf 85771907383428)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1144039662563606592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 828743704423596040) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 126454038577176) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358017388738) (lf 17047568510) (lf 125358017388738) (lf 125358017388738)) (node (lf 1657385142991847472) (lf 126459138850902) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 13691314187) (lf 6124985642184786214924) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 936849887495585812) (lf 11074117765)) (node (lf 126455515504774) (lf 981879287236476956) (lf 126455515504774) (lf 126455515504774)) (node (lf 6107619411) (lf 126450683002932) (lf 6107619411) (lf 6107619411)) (node (lf 141304358887615) (lf 1130534358420930582) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1433735) (lf 119856096297014) (lf 972886382169604132) (lf 1433735)) (node (lf 1466419) (lf 1671340) (lf 1466419) (lf 1466419)) (node (lf 140202833862815) (lf 1144050653250650166) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 138003608961118) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 15704178699) (lf 1044949475108126800) (lf 13745439023113)) (node (lf 864796144299262110) (lf 1867848) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394278) (lf 123158993305684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 828747002958528520) (lf 3424597) (lf 3424597))) (node (node (lf 1564831) (lf 1116976278525083672) (lf 1564831) (lf 1564831)) (node (lf 126457193447558) (lf 112162669690938) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056403) (lf 1144042963648626790) (lf 2056403) (lf 2056403)) (node (lf 837753102903230488) (lf 7305586270103599759372) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 40133852274697) (lf 102266124582923) (lf 8560226080294565445652) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 112160655458332) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136904298930329) (lf 125356808290358) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248821441) (lf 1130525563267301412) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940553) (lf 128655343173643) (lf 8781505954281794551846) (lf 14026940553)) (node (lf 136902151184537) (lf 704564) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025179345) (lf 981886979388653626) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 1130514570432561222) (lf 3211569) (lf 3211569))) (node (node (lf 119309428007049) (lf 1117015860944044043) (lf 7674737355146901635140) (lf 119309428007049)) (node (lf 12953575601) (lf 15033172052) (lf 12953575601) (lf 12953575601)) (node (lf 131407411962059) (lf 1117015866581385312) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 7674638242969750470664) (lf 3408225) (lf 3408225))) (node (node (lf 15100780697) (lf 1026926278357811224) (lf 15100780697) (lf 15100780697)) (node (lf 1486237360290619402) (lf 11543429204) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7986798647) (lf 1130511267736879112) (lf 7986798647) (lf 7986798647)) (node (lf 1143997877296545816) (lf 8781397853597086302220) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 8560181039900245147660) (lf 1335429)) (node (lf 11208532131) (lf 9371927857734559154200) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769868) (lf 136347495350324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835801273) (lf 1130512367516958732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1155085) (lf 9060286516) (lf 1044936278686892054) (lf 1155085)) (node (lf 3154468903) (lf 125358017052700) (lf 3154468903) (lf 3154468903)) (node (lf 120410684874907) (lf 15302492214) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 1130500274902138922) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 136348502523976) (lf 972886382974910512) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 17046683702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 1144019866924777536) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1130534363252768862) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 11543969816) (lf 8781695128555888640080) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 139654017630382) (lf 139653278580820) (lf 139654017630382) (lf 139654017630382)) (node (lf 3187075) (lf 8560181037701221892104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 12886040640) (lf 6125012668180596998164) (lf 2483101701)) (node (lf 125355869642914) (lf 123155772080156) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510223433) (lf 15302492212) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 1130496975025029142) (lf 2007229) (lf 2007229))) (node (node (lf 385041) (lf 102258474139659) (lf 936849887898239002) (lf 385041)) (node (lf 8781505959783715651750) (lf 8486511165991677591580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332690034719) (lf 139646433148982) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 1103496269726875696) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 119852807913483) (lf 1044942878038360132) (lf 30238650343447)) (node (lf 69823350956087) (lf 12885606464) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 13690896456) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 7453151213295266594824) (lf 3408201) (lf 3408201))) (node (node (lf 12684861581) (lf 94568200962072) (lf 12684861581) (lf 12684861581)) (node (lf 1026932878448541828) (lf 11543412788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 679987) (lf 1035953273251348570) (lf 679987) (lf 679987)) (node (lf 702645114081869848) (lf 7010429357724455305228) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 1071957876316946452) (lf 13221798021)) (node (lf 1342097980609806346) (lf 85765531271196) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922681647172) (lf 1117012562409111604) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310257855) (lf 1130512368456482842) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1140957193) (lf 126452897726518) (lf 828759099599880230) (lf 1140957193)) (node (lf 12550824099) (lf 15033794656) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479582) (lf 1026926280639512634) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162407) (lf 1130512370872401982) (lf 3162407) (lf 3162407))) (node (node (lf 10268893333) (lf 139647037456470) (lf 130856380727406) (lf 10268893333)) (node (lf 1144019871287591070) (lf 17046683720) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870067985174806694) (lf 136353133035604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408215) (lf 972867688592605192) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 83568521297944) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 128655344107578) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224480056518695862450) (lf 1130485978969063432) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112160387719192) (lf 6272586616372495335436) (lf 112160387719192) (lf 112160387719192)))) (node (node (node (lf 9740205143286557491204) (lf 11543412747) (lf 7305604289999667413014) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 1008892084880850972) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644776088) (lf 112163071459382) (lf 16644776088) (lf 16644776088)) (node (lf 3195139) (lf 1130496976098770982) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 1144016568389681163) (lf 8560181054193896308774) (lf 1204243)) (node (lf 16644513944) (lf 15435874356) (lf 16644513944) (lf 16644513944)) (node (lf 17248821471) (lf 8265123232001670463546) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 1130525565549002822) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 136354743648267) (lf 8191291225207982391364) (lf 50031738740763)) (node (lf 12953559225) (lf 16643981396) (lf 12953559225) (lf 12953559225)) (node (lf 1126030764498763978) (lf 136355146989688) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 12953264273) (lf 1008918476918358040) (lf 12953264273) (lf 12953264273)) (node (lf 129207314784459) (lf 15704883284) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114783975) (lf 1103496267042521096) (lf 17114783975) (lf 17114783975)) (node (lf 94568470110236) (lf 7453250294686092181516) (lf 94568470110236) (lf 94568470110236)))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 855785093665898508) (lf 548869)) (node (lf 1008893188419813520) (lf 125354526801944) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8634058123378647646346) (lf 139649520484438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 25233924214) (lf 1103509461182251016) (lf 25233924214) (lf 25233924214))) (node (node (lf 83572078723204) (lf 119858311290970) (lf 7305658333195195957270) (lf 83572078723204)) (node (lf 103915460010125) (lf 7084387479601361141788) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558297154224275530) (lf 125357210992694) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 1130507971215212582) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 105558888153099) (lf 1044953871946678310) (lf 5570224147)) (node (lf 1414164371814629418) (lf 12885426230) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821465) (lf 1053968769124974650) (lf 17248821465) (lf 17248821465)) (node (lf 3424567) (lf 138003206455370) (lf 3424567) (lf 3424567))) (node (node (lf 120407194837147) (lf 139653681233931) (lf 8191291226307494019142) (lf 120407194837147)) (node (lf 17248559281) (lf 15435874390) (lf 17248559281) (lf 17248559281)) (node (lf 1957999) (lf 126450683002964) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 1044936277747367944) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 1144000075715018763) (lf 972891878117212172) (lf 1597575)) (node (lf 12013854883) (lf 1144039659879251992) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 1035930175722176564) (lf 6376005711) (lf 6376005711)) (node (lf 9445854496202495295672) (lf 1130534357749841932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95118293082253) (lf 9328820276) (lf 7453376400973216923670) (lf 95118293082253)) (node (lf 7449600047) (lf 125354795237404) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 5772050486) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 1130514568553513002) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 119860458373131) (lf 1071975470382039088) (lf 46732801122309)) (node (lf 12953559227) (lf 12482953274) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 1053962172457762880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 7674476113383164837896) (lf 3522881) (lf 3522881))) (node (node (lf 156132597514252) (lf 10201137176) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161633475) (lf 1917156) (lf 14161633475) (lf 14161633475)) (node (lf 7449944145) (lf 1008926169741606998) (lf 7449944145) (lf 7449944145)) (node (lf 3408255) (lf 999917873659625480) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483200005) (lf 688139) (lf 828755799856988180) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 139648446742556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159329734800) (lf 15301509172) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826438225983) (lf 1103489670912180246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 9060384822) (lf 972886381498515482) (lf 1187979)) (node (lf 106114751766673) (lf 9371981903129110954012) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451359) (lf 125359358738486) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 138001461477438) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 139646433132555) (lf 1044943977549987910) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 15705047104) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726957799) (lf 136347495596104) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 8781316786604770230280) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 128654404419608) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 11543314486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 9371981937213971415130) (lf 2007251) (lf 2007251)) (node (lf 94568201674776) (lf 972858892767887372) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 581639) (lf 16644104312) (lf 972885281584218132) (lf 581639)) (node (lf 102815948431523) (lf 125354794975260) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641470487) (lf 864793387331960886) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445881521099197104318) (lf 1130496975964553252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5436219409) (lf 112162668757003) (lf 936849888703545382) (lf 5436219409)) (node (lf 1387137825643986964) (lf 17047060606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 23623114846) (lf 112162668970042) (lf 23623114846) (lf 23623114846)) (node (lf 3326247) (lf 1130534361105285182) (lf 3326247) (lf 3326247))) (node (node (lf 12416393365) (lf 128657491320922) (lf 972886383914434622) (lf 12416393365)) (node (lf 21475369022) (lf 1867980) (lf 21475369022) (lf 21475369022)) (node (lf 136904835916005) (lf 1008926176989413466) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 8560036922513145774088) (lf 3440987) (lf 3440987))) (node (node (lf 12953313437) (lf 128653061439512) (lf 12953313437) (lf 12953313437)) (node (lf 57729259970569) (lf 126455380754504) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 1130496974085505032) (lf 8121147495) (lf 8121147495)) (node (lf 981868290710913048) (lf 8781343810401557757964) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 286739) (lf 112160655245323) (lf 1044936278015803404) (lf 286739)) (node (lf 1008911880117485712) (lf 1143997876692221976) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 121509793849541) (lf 102258474139700) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956299961) (lf 1130484879725854732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 221195) (lf 15704883339) (lf 7674638250666331865110) (lf 221195)) (node (lf 846771849111306380) (lf 9371783744745506291740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765570287405265141786) (lf 5637734454) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 1103496269055787046) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 125357210992651) (lf 882806693846089776) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 704566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913024067) (lf 112163071524928) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 1130525566220091472) (lf 3440955) (lf 3440955))) (node (node (lf 102815008776339) (lf 7084252369413516525592) (lf 1044953874094161990) (lf 102815008776339)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (node (lf 140203773485287) (lf 1035947767908483156) (lf 140203773485287) (lf 140203773485287)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 425995) (lf 8781695091172493295628) (lf 1335443)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 1035933474257109044) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 134702523645972) (lf 2056379) (lf 2056379))) (node (node (lf 112710479093893) (lf 119852807651339) (lf 8560181045397803286550) (lf 112710479093893)) (node (lf 16040468655) (lf 1144000075715477532) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 15704162358) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1130531061228175402) (lf 3293455) (lf 3293455))) (node (node (lf 702645114753925252) (lf 15302492167) (lf 118760007991358) (lf 702645114753925252)) (node (lf 12953559197) (lf 126456320278586) (lf 12953559197) (lf 12953559197)) (node (lf 1099004218327990436) (lf 1053965470992695360) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227973) (lf 6051198663690790535176) (lf 3227973) (lf 3227973))) (node (node (lf 10537361549) (lf 119856968712216) (lf 10537361549) (lf 10537361549)) (node (lf 1459205866317692932) (lf 136354877866086) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 860209) (lf 125359358738518) (lf 860209) (lf 860209)) (node (lf 83571943604235) (lf 5534689831825006821388) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 855785094202769428) (lf 11074084997)) (node (lf 95668720124038) (lf 94568469561372) (lf 95668720124038) (lf 95668720124038)) (node (lf 1728595) (lf 139646433132596) (lf 1728595) (lf 1728595)) (node (lf 141304358953199) (lf 1130517865746268182) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302667) (lf 5771804683) (lf 891813892295540772) (lf 1302667)) (node (lf 864788446912544912) (lf 12483657786) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424395685918) (lf 139653278580790) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391773) (lf 134704134553680) (lf 3391773) (lf 3391773))) (node (node (lf 86871620378758) (lf 123154362794070) (lf 1044946176573243466) (lf 86871620378758)) (node (lf 140200686117023) (lf 704584) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108608413863) (lf 136355146301512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 7674521149379438624776) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 125354526539800) (lf 6375858207) (lf 6375858207)) (node (lf 13356253318) (lf 119858310889526) (lf 13356253318) (lf 13356253318)) (node (lf 2023635) (lf 1053968771675111520) (lf 2023635) (lf 2023635)) (node (lf 83572212285464) (lf 5682272791614206427148) (lf 83572212285464) (lf 83572212285464)))) (node (node (node (lf 1630343) (lf 11543863348) (lf 8560181044298291658772) (lf 1630343)) (node (lf 129205167055019) (lf 1144000075715215388) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672326) (lf 102260353220662) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067201) (lf 1103490771363348516) (lf 17249067201) (lf 17249067201))) (node (node (lf 14026940557) (lf 981886979388424203) (lf 1071957877524906022) (lf 14026940557)) (node (lf 65424633159703) (lf 589876) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025212121) (lf 981886979388637242) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260715) (lf 1130525565414785092) (lf 3260715) (lf 3260715))) (node (node (lf 12416393353) (lf 1035951068658057312) (lf 999917877283504190) (lf 12416393353)) (node (lf 12953575613) (lf 17047322750) (lf 12953575613) (lf 12953575613)) (node (lf 136355080093924) (lf 1144034165810774106) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 8560054936911655288840) (lf 3318163) (lf 3318163))) (node (node (lf 15101075615) (lf 1026922979822878744) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 126457528811622) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 138001058430984) (lf 8523800663) (lf 8523800663)) (node (lf 1008889885857349643) (lf 7453232280287582666764) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 7453376395475658784780) (lf 1106053)) (node (lf 2886000675) (lf 1143997876692238360) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 119852807667764) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956185305) (lf 1130500272888872972) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269899) (lf 9328574516) (lf 936849887629803542) (lf 1269899)) (node (lf 3288719399) (lf 112160655605788) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 13690896438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 1130531060959739942) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 119852807815179) (lf 8560145030894435418160) (lf 14161240211)) (node (lf 105015911276699) (lf 15435874358) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 1117004870659801152) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 138003609223262) (lf 3244351) (lf 3244351))) (node (node (lf 6862900449933387776138) (lf 1053928084912439320) (lf 999917878491463760) (lf 6862900449933387776138)) (node (lf 6644392003) (lf 136354072559706) (lf 6644392003) (lf 6644392003)) (node (lf 139654017663206) (lf 1117015860944044116) (lf 139654017663206) (lf 139654017663206)) (node (lf 3449251) (lf 7674737322161552801800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 1138742) (lf 7453160227091591118868) (lf 1089541)) (node (lf 125905692565667) (lf 10469670940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 136347495497780) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 138003206012948) (lf 2105565) (lf 2105565))) (node (node (lf 7526974222789667537028) (lf 126452897726516) (lf 1044953870872936470) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1026940572277620764) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 123151745466422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 1103490772168654896) (lf 3227927) (lf 3227927))) (node (node (lf 85772108734596) (lf 9060401236) (lf 891820490707484740) (lf 85772108734596)) (node (lf 35738356244535) (lf 12885491776) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 1053968769527627840) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7010429355525432049672) (lf 3260743) (lf 3260743))) (node (node (lf 10537312397) (lf 15704719384) (lf 10537312397) (lf 10537312397)) (node (lf 112163408068740) (lf 139654620758136) (lf 112163408068740) (lf 112163408068740)) (node (lf 974947) (lf 139653278580822) (lf 974947) (lf 974947)) (node (lf 9060401163) (lf 6272559594774731063308) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 13221601413) (lf 15033524320) (lf 118759605043220) (lf 13221601413)) (node (lf 1035923583015338118) (lf 125355869569052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 139646433148980) (lf 14698569923) (lf 14698569923)) (node (lf 141304358756543) (lf 1130494776270176282) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1433759) (lf 123154362794038) (lf 972891879727824932) (lf 1433759)) (node (lf 3691421747) (lf 1409108) (lf 3691421747) (lf 3691421747)) (node (lf 140202699612319) (lf 864793388674187322) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 134705745166440) (lf 3195173) (lf 3195173))) (node (node (lf 153933305790484) (lf 15704612950) (lf 1071971072872398928) (lf 153933305790484)) (node (lf 1144019871287689390) (lf 15435874376) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 8781695141208057757862) (lf 15302492244) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 7305604282303086018568) (lf 3490133) (lf 3490133))) (node (node (lf 1826975) (lf 1143997876691959832) (lf 1826975) (lf 1826975)) (node (lf 44535120453701) (lf 102266124795962) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 1130480481410842632) (lf 1859795) (lf 1859795)) (node (lf 864774700399067160) (lf 7453160222693544607756) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 9739988966106397196292) (lf 105564659515403) (lf 999917874464931860) (lf 9739988966106397196292)) (node (lf 8633913991695816810634) (lf 85767544553500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16644833497) (lf 128655343173686) (lf 16644833497) (lf 16644833497)) (node (lf 1157564758855778496) (lf 1103509463061299236) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1450129) (lf 128655343837242) (lf 972885282792177702) (lf 1450129)) (node (lf 12886417560) (lf 14630469684) (lf 12886417560) (lf 12886417560)) (node (lf 15101321433) (lf 125356808519738) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 1103496271203270726) (lf 3244337) (lf 3244337))) (node (node (lf 7969822186296669536392) (lf 1144037459715145824) (lf 972886384317087812) (lf 7969822186296669536392)) (node (lf 141300197744817) (lf 1867860) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411962027) (lf 126459139686502) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 972874285662470152) (lf 3440993) (lf 3440993))) (node (node (lf 12953297041) (lf 9371810764144247308312) (lf 12953297041) (lf 12953297041)) (node (lf 12175256455500754599946) (lf 119858310889556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 1103490769484300296) (lf 7986667575) (lf 7986667575)) (node (lf 10469212171) (lf 828755799320117260) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 125354794778635) (lf 8781541968785162420236) (lf 1597573)) (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 990904631520952460) (lf 139646432886836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812360920) (lf 1130514566540247052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9887580933094851559428) (lf 4832264203) (lf 7305766419586253045782) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 1035940074951065628) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956933029675210) (lf 126457528238134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 138001058709546) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 139647037456456) (lf 8560181059691454447664) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 981890277923536960) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 1103512766159634536) (lf 3375425) (lf 3375425))) (node (node (lf 8043618172539877081226) (lf 10200973336) (lf 1044957173837004894) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 15705309280) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712696983726) (lf 128658296324180) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3219847) (lf 972888579313844232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 1105992) (lf 7453178241490100633620) (lf 4630585349)) (node (lf 1026915284114751620) (lf 15302098972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416017) (lf 126457528238132) (lf 5436416017) (lf 5436416017)) (node (lf 1810621) (lf 1130500273559961622) (lf 1810621) (lf 1810621))) (node (node (lf 647185) (lf 102263909990454) (lf 118759605092378) (lf 647185)) (node (lf 1450033) (lf 1035953269090598940) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 1008926169741606966) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 1130517867491098672) (lf 3408153) (lf 3408153))) (node (node (lf 47830836387863) (lf 15301509131) (lf 909835988728627270) (lf 47830836387863)) (node (lf 34638576148527) (lf 119859653066816) (lf 34638576148527) (lf 34638576148527)) (node (lf 65427854647335) (lf 126457528238152) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424585) (lf 7674512142180183867400) (lf 3424585) (lf 3424585))) (node (node (lf 14832345229) (lf 94568201224216) (lf 14832345229) (lf 14832345229)) (node (lf 125358017388676) (lf 11543429172) (lf 125358017388676) (lf 125358017388676)) (node (lf 1666396739890462770) (lf 128658163056730) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 10201653272) (lf 7231790286609372577804) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 972881983049285652) (lf 1105927)) (node (lf 1342104577880973322) (lf 864776894657495068) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 186922681647124) (lf 126459138850868) (lf 186922681647124) (lf 186922681647124)) (node (lf 140203773386943) (lf 1130514567479771162) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473613) (lf 15703916555) (lf 855785095410728998) (lf 3288473613)) (node (lf 12550824083) (lf 1867948) (lf 12550824083) (lf 12550824083)) (node (lf 139653010940062) (lf 1053947878403735610) (lf 139653010940062) (lf 139653010940062)) (node (lf 3211559) (lf 1130514569895690302) (lf 3211559) (lf 3211559))) (node (node (lf 10268893321) (lf 139646433148939) (lf 1044957171689521246) (lf 10268893321)) (node (lf 1144019321196232862) (lf 1671252) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908841) (lf 139651667968084) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 828753600028393480) (lf 3424599) (lf 3424599))) (node (node (lf 12819095703) (lf 83568655515672) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1144016571477246010) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040053) (lf 1130488177992351752) (lf 2040053) (lf 2040053)) (node (lf 83571944095768) (lf 7010456379322219577356) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 9740205143287027277830) (lf 11543863380) (lf 7305649325995941199894) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 125354794991644) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007576) (lf 105558753935414) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227907) (lf 1103478676869480486) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 1144016569262653498) (lf 972891879862042662) (lf 1543675923)) (node (lf 136352328261784) (lf 1916980) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709890961617) (lf 1026940574290886714) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473717) (lf 1103509465343000646) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 136354743804024) (lf 8560226106682844512324) (lf 85231410240267290920763402)) (node (lf 12953559217) (lf 17046683732) (lf 12953559217) (lf 12953559217)) (node (lf 1126030764498763946) (lf 1144050658485190776) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3539297) (lf 909828288926007304) (lf 3539297) (lf 3539297))) (node (node (lf 15100747921) (lf 125358017019928) (lf 15100747921) (lf 15100747921)) (node (lf 129207314768067) (lf 139649520484436) (lf 129207314768067) (lf 129207314768067)) (node (lf 139654621749478) (lf 1130517864806744072) (lf 139654621749478) (lf 139654621749478)) (node (lf 85770967089180) (lf 8191120057635816423436) (lf 85770967089180) (lf 85770967089180)))))))
set_option maxRecDepth 524288 in
private def p34434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf463b532984c21bb43c786e125be4c9e2998596a64b17bc25f864ca6470b641715321812e18ac317827904ee00bc06b9226a537074494d531f85b60d04184526386120b6457f47a38f4a1e8c931408381e2020a8e6d1cd1bbd131e0be84c71cc14c26218842d26114c76314862b0b354c6e3158ae2a6330974062929f0dd51ba63ce86e8a62f03a404053158b563c12989c04f010d4c46316862b1d4e484c752530f842e14f4125530d8f1e1b8234cc78f0d314c2e316862b1bf6484c6fc52fd80ca4bf2748c5ab1d214c2674692131d154c1e03180c525a2051a982c7a50e153c0629b853d1e014c0e07c850504194c0607180df258a4a346eb4e1d8c5a18ac04d9213080a38742068ef8a5ff13847564165809a059297ec03b00ed3bd6746853d1de91a863cf86a09c273a449468e12a5f7015405a52f98122019410b92df04ba4bde36f92f58f3e1baa967d2cf0dc14bce03292dea5e31a9c3ce869ea5df025402580b4a59318bc3158d068dbb01ac344808382be020a344c6350c66012c02681c08d0f1cec06286890d6119ee36e86e50cf61a1c34a873925911a0634092ed8d560312975c0c50d4e1aac33d86810d2a1cd4964d2c900f54ba606283c90d564b9e3c78734a5cb01940338e8aa5c7084413d52e1a4fe3b5296fc217048d4a3604a862d0c564a3296ec62d0c52138296dc393090a0fda96cc0770006050a96bc04f23ad3b462d58ed08deb027c16186a10f3e1bd296ac09b01b14b3696680c48d6f1e3c35b52d38c562d1a968c6b7259f1e3c35552cd8d5a481c0a152cb8b5637fa964c00707914b1e04780911cb14b1607380e31bfd1ace3ce86b2a4f301dc06292790d294b0e15b92c180da093a95fc7810d914af615b92bb8c5e18a40ea835ea5730acc1af52b7852e019431786290de60d841ab5291856e0d7a940d2910db949d6316862924ea1bcc78a927725014ad60e28142a53706bc94d52b38f3a1b72958c06901014abe94e92aaa55b1e7c36252ab8c6a18bc315828d0522026415992a6a5530a44953c21f04f54a96316862b0c52484c208840d1e063bcc78a838d07ae4a8c2708f1c8e631e7439852a3884a019c0e480c50d4e1aac33d86810e9a1cd422084b7078d4a86362929f8f3e1aa294ec1d50c5e18a4156837506b54a6e317862d0337025c0cd52998c5e18a40ea837306b54a5e0ed9226a52b04240a446b98d721e043715293828601dc35992918f3a1a52947c62f0c564a0e04c9282a51b1034202528b81361022944c6870dc94a1e37280c50d0e1aba942c62f0c520d5a941c2b304ed4a068e38f1c848749fc76c423d847a0074121527f8c5e18a493ec37306ad067e04b819ea4f7085c122419f8222067a379c2c3018a1bcc93cc79d0d4d49d6316862b01ce0b0c379867b0d4e0314211842524e949de316862b086210b493acf0324263c32939c0cb019a0d7a938c06d056e1e1610e824e8d1b1a343c245c38ba6170c02780510a5d49be8d88602a4db007c019823aa44f18bc31691b5812e067a1acc5e523690d5e1ac80d706ad1c2621e8565244d1a463488708a497492c3854229844e08a42ee526b88be49a63ab86070d1f1a3c3cc526781521082932c17b0349498e2f2864ca47748ec38552618f261bee3d086fa8d171e54345872306c9497e228845ea4bb17cc1e2846ea4b71dec347872506cd496690280348d271a4c38f525789ce11443bb92558eaa117a929c5f10c99494638f87058f4a1c12927c4e50ea61e843ba46fd8dfa0d9c3458722a49b1e8c925c7a50df149260a082f28f1b1e342df52478da21d563cb87548ec71d8c3d286cca48b18a42fc86628d831a3c36052438ed21df438852418ea248fe3d28762a47b1d8c91dc7a50f2148e623792378ea21d6e3d2875aa46b1b44919c7970df948c611682b504e948be2fb814108e148b61978640a4570acc139522989520ff420c52278c06489627292238f2a1e5c3bb52218cd6188290fc45108b9487600d8031076d486e10f828104e548661a5831e810f01a40435217865a0c9c5ea521587421002909c09b07421022908cfa107ba3e62313c6710c4d0c8e31783290645483e3178322a41b032c26d520b8c5219bc904c32d0c81059603480f102ca020a903c7810d71153603783d10a8615342ee52058442088c2ee520380de0f3a900c09b0c5610228ffc167025947f630e8173090147ee256841ca3f3075c26d51f78bf618928fac031026947ce07881d302be081a8f8c0f100d247be0b78080a3db03c40348171010547ae0b48480a3d312b4210420f8192034c1054209841e032c10451e78bbe189a8f2c5df0bf2188a8f1c4fb0899478616891df81ae082a8eec6290c5618bc68551db80d247660798084a3af01a404251d581ee0e0416851d3855e1672200c09b0801474628485030c8113e627c84f10c81473e22680cb09b947366fd84851c09471604d839b2389472e037839907a1472603480f50109471e0eb84fb09b947162058400a38712c419886408bab17542e3832f238312c432051bf856a09da8dec22504e546ee2568640a373154412b51b78bca15642ae855f0b0e46d630291b38c9646c63c891af8f4a1e8a8d6c5e90c0d46ae08b8198a35317ac30351a785b60cdc1834257844a0ac412b51a5896e11542434d75887a35d28d1c3c507d5) (ReplayFast.packedGroup 6 0xe5472684851b92191c95d8e44872b0d140e88e39011e070c06780610c5a18ac90984091c9600c400f838b073614f4724803f07b60f2439987350f3e1e3c33e86ab002a031408080dd1c5238447218167036e04ba1b1c337067a2cd21a2c0d7019e18ac3178211042e09ec71e42ef99b60bbc1b182ed190a1c641cb80dd03ae0bb4352810305da0a8c06b80cf00c218a4315862f072a0c141a28249048a14cc10882130b3e09ec7358e671d6238543238a6b03ce32321a2c1c30c5a1b94370876f0f1e1aec38b8147068a12fc2618c8303de32fa1cbc2ed190a040c04782a3038601840eb86a5072e084c12286e50dc21dbc3c786af0d761c5c062814709920d12352c62f1daa3b041c08c830d4a319a38cccdb05de0d8c1768c8500c2038c9cb871903ae3c7404782a30c5e349c75683051609349e0e180d7019e18b4315862f04f600cc20486f3085e3c2238cc06105460bb40719397190a023c0e192750c8e10d438c4c85854607440e180d7019e18a43158e611a721b843c78717068a191c2cd8e62872f035c3148395060a39ac1cb8381190632340bd84bb14e607a464243979d3e4d7c73643958c5a18bc6958c7086c707441b18e5b19b604e406b81d7273e0bbc9d08ec7072a0e5c9cb8ee68d97035c2cd439783a2396c97180610c5a18ac15286cb048e1b943b78739072e3b7c2428d268d9718b4315853d1dba484c76f8485167d0e560e88e5b011e070c030838126fa038c14b93971dce10d4379436381ae4aea177c1d101ae4e1c0eb82ef2576396a177c0d7270e4e7c1b08cdb0c5218ac942938d25c6023c0e180d701a6018431686290c560bbc77080e5084e031435486ab0f3e1e3c3a386e1048e14cc2cf8ee70a7a3b749098edf090a0fc41c583d085df4e8417782eb25c6040c0308395048e1b943b78739072e3b7c216848506c50e5e067862d0c56484c2048edd071611a421883cc872b035c06986290c5614cc2cf8ee70a7a0f4c76e4363811e070c03086af0d0a1b2c062818101c606849c98363002a1c841ca83970f171e843c585bea7434b8c081808f0386018431686290c564e8412286e50ede1abc35d814708d23b8c76e92131dbe10b424280c5198a039425f8ee10a0a32fa9d0c0d70c5218ac9c6c2a527194e7e95d8ee4a70f336c17693868d4b023c15180d7019e0184315862f060a05ec756827b26e20844711824501ba00e404f86a50dc94e1e314862f163a4e0e19d8b049cc3075c73053098a0a1132695c6290c5e31ec2618c6e99b7074406b80cf0c5a18a4315862f1cae4aec0eb8e871d26336c67184851d1a484c2048e8b006611a413d8e7d060a31bc19e8cfa99c718b4314862f27060cdc19e8d0299b7035c314862b19c64e1a641c62d0c5218bc6418d2b0682336a671c1d71d26035c95d8e8703a2395c314862f0c8e4c2473e830518f6338c0f589f1028233ea984c1d71d26035c95d8e870c8e0a9c98481d11cae023c0e180cf00c218b4314862b0c5e09ec01984091d1a12146958e8507023a0407186f2a73b0e641db539b82da04b29c8c06127214e661828342a72f035c98e53958d321bda9c9c0cb019e00dc01c803f1c324e4c76d52e381ae033c315862f0422085c9715393882a02da03fc06100fd4e4601e8076a71f0a7c14a8eb4a71b166c773538b81ae18a4315842b085e3bf478e93898aa2167a9c3c59b1d314c26316862b26114e161538eb0a5b30f6c1e452938a66094234dc0610d361dbc3728245001e0014949469b80c21a6c35d92d8a4ef10d493b52cfa59e09229c1c62d0c5218bc662833b18e11c6606283450d5a1e0438c5381a6e238429bfc62d0c5610b42188e4d2426392a9beceb505da38fa35bc6b70d8d4a7e00a80c5253e19f2378c76f0de139ae315862f1cd63a74953c099254d4de69bc8e62a6bf087c9af537b80d607840a55379860a3ac29bbc37306011cbe3c7872ea6eb087c146414d80d6053239dc71d0e754dce1b882d0a6e30254315862f04fe09da9b7c60105f94db60848132a6d70abc2cd52f1a5e203129b4c05505064d9e10f823aa6cb1aa406252a1860a0314950817ea6c73a741828eb4a6c302644e9535f8c5618bc04c827d04f14d7603080dd013e01e49adc6990d454d66182825aa6af115425b8488a66f01b499b5355855a0d6a9a5c0d726954d4e048825aa6a318d4315862f05220a3c9a7c2a904f5274e315862f13a54d363d3870d8f421c32377c7810ddd4d2e06582d0a6931874180534781ee0b429a2c06f07320f3a9a1c05902654bee37886a58ede1a92625c0ed050a0b22555c2ab05a129ae04a80ed050a4bea505c7950e45274e11282b104f5265e4cb89d3189604845354997932e047c0918aaa932f282c0928996a6831bc400a876f0d094cfe155824ea67b01ac084814ca677166c72a533988a649aa347c68f0ead4cde1558784a66b488c27353338bca1812998c7a70ecb1e843b247958f2e1e52997c6af0189498e315862f166218a45da926306822c62996c7610efa1eaa931c62b0c5e2cc43168b950c522ed45c485ef098619343d387a10e1a498a3a9c7a10ea54cae16c82e4a5c709ec7504cd386c218ac3178cd32656477269cc0650c5618bc93d824525c63962669c6290c56334c19b83411a71334e314862b19a60cec644470b86ca1a4e349870aa657)) (q (ReplayFast.packedGroup 6 0xcc10882a5072e14cc1e88ef482fb0fd40be808f00c218a4315931d05260ae415a8e931d5a085c9944d2b884601841c98d2a9d130184695c3df079132161b88ed487eb0fd421b931d056a0ae4157829301a212140e4817d011e18b43158d2b24261014946840b08120e2c73a8ea900c218a431585970a661a046428e8a8d03018421886811d113aa607180dd1c2d3a2603087350dc20f241ed92df1d1139d624281c9011e018471493111d46037401c84311ce934ae15a82b9052601847538e8d190b085c314862b26510fd698e82bb05260344242862d0c560fd47338edf1dc210241c58d4887eb4c7415c82af0526034424281c9011e18b4314862b07ea34ac909840907160e6c9938c849ceb0f6c1e7c3cf018932160e4808f190a3afc77c8eeb01c610c4738c3db1c7132160e4808f00c203942138d49190a3a2a695c0610c5218ac7828e8d01ca109c10b9327072d0fd698e82b501aa12140e483f498970d7c76f4719a53a3aea1fac3f5262105f60be8719057639c4772471985de18a43178e7106be3b920bec17b02fa023c0308c4b1a5610dc98e82930576336c38c80dd0072027e978809e9cd7009c06c4d2b9896023c319862d0c5639ac04d840508120e2c1cd8421013a4c7414982bb19b634ac7334e6b9896121417786290c5e3b7c15d835e98971214316862b0c5e0c1462580250042009c06a827b1cd539c6314862b060a36b47564e5b8576166a625c6290c560c146258dad1a71391631780990c560ad413d80330c5a1022625c305090a05ec0be808f05de018421883f5086e03e47228ea71c52026c06e803901b2028414992f087eb10c4242808f05de18cc316862b07ea026c202840900660e2c1cd8421189603ac6a480d9056a3aa21fac0610c5618bc7538f050132274c15a80e507e93916314862b1b5b0ad42cd4d49811e34ae07283df2545312e315862f05260a6406c827b01da3a721fac27b07be3a3410f82a31ce2031401e83cf8d561a6403d42efa4c636b4316862b0c5e340417781d5060a3b8c0ea83f501ca0bbc1828d2b1dc10bbe06b82ef18964c746d681d703aa4d84069862d0c523a847528ead1d62191c6a483cf07a60e642a78ea307ce3aba6d6c3f501ba03946258e1d1b5a3c1c62583f501ba039470e8dad1a563c126d6c1d7090a3c5c1fa80e503ae3c3c695c0cb2611312e0eb81d503a60bbc9b0862d0c5618bc9cb8c4b1a5636b471dc3051a01384678e84691ca936b6316862b1dca39142348daa9a5718b43148ea11c7a3ab475884690c8e36b2625d39703ae074c0ea83f501ca037407182ef26c238a47088cdb060a38ec695848518963b0271dce491c76393e711928d1e1d38ee314862f1c753926713928d1e2934ae7868f090c8e4a4a625c2ef26c20fd406e80e503ae38a40ea8cdb060a074c7088103017a074496380d7072612147118d2b1cea29ac0f38c4a99b73b947708e19090a336a708d2db1c224a347274e299d5a38547548485251a3a9a695c061007a08549a0826087eb498c69581d105de4d8496381c301ae018499d81d303aa075c93a8e29018a1aa43cf86c50dd61d1c9be8e5b0c5618b49be9213270239240818183060a0fd476f53818c5a18a43158ea11d5a3ac49bfc6471b914df67258ea51dba040c18281829c9339147268e4907ed1ac635880c4a67734ac0e882ef26c24b1c0e180d700c207540eb8e6724ea34e471480c50d521e7c375825ea5c7191c8ee425f860a097a96dce53090a393293ad275053e0a8476e8e5b1dcd49d69b08ea11d4a396c9424e6da50a39b2714c0d70c5a18ac98e92771dfa4e2c7144e678c5a18ac76e8ee52426121476f4d39a62212147564d2ba4c634ac69c862d0c56075473392751c8a11a476f84851b5539b675082a11dcd34ae69c8e6d272e07441779361258e070c030813903be34ac7508ee705420314354879f0e8e49d496d8edea4eb07441779361258e39b40e180611a724e5c7738ea10542031406b80d3019e18b4315840924ea0e6c76d528782d211e269cc1d105de4d849638e6d038601849cb9285018a1ab43c0876d1a72498c9718eb1250e3a9a975c3db00f54b8e9cb926303a20bbc9b092c71cda070c0309285018a1aa43cf86eb060a096c17780d701a6084412752d98196035c16652bb8a660952949c62d0c5218bc6818cfb090a11a472652878386074c0eb8e3d1d5a11a4323848509a14a1614f93849a73033c316862b081200cc69c52758d561e3c39a838b006601841ed9293079139b69cb84330862075c78e4e6b88123a9a733c1d703aa3b92730c6990e9d396e314862b2711392614f83051c7f004c1304e3b88d2191c67d4e3980c24baa714d2131e1134e617780d701a6093a695cee503c23912693c6a70189336e9468ede991b4e3c14c8ea0990b085c1cb47198c5a18ac21684311dbe484c76e47178e2e0a941538e868e2f3a641518ee68dcb18b43148ea11d4e191c2428dc68d4b14f496f43958a7a4b621a2c6290c5618bc32383051a150bbe0e981d705de07440e180d7019e0184315862f1c7238ec729808f068a4dfc1ca8e3d04f600cc9cb8e55054a1a941cb80e301ba4e0471f46a581a614cc29e83d51c951326314859a872f4a1c123439585de035c314862b26760bbc71d829d03ae394c9bf81d11c72035c31686290c56) (ReplayFast.packedGroup 6 0x97e78e82a10c5618b49098efd0866018406286a70f3a1a7c12f8ec10b563c3c946834484bf18ac316921304be3c7477e84330542018406286a70f3a1a54355878f0e6a1b841ca806d0d521e7c37582ef0556312c78786a525763a22352c2a11c7d0e5678e82a11dfa10cc17780610ba6172c3178e930aba085c29e824b11e60f2417680071ca601e40a9814e84c305f40528f1d0c5618b405e92131dfa10cc04d808f1d5a274c74982a50a7a1a941ca8ee5038e0982352c0a51d5a02f40718dd505523b02130c25f0c5618b49098e391df9097e315862d24263bf41ed83df1dde471478740bd82fa0294047825f01c603747608e23253a3b942048ead060a02f415591d51da902f6314862b0c5e342c0718ec101ba388c2048ead017a3c74749821704c21bb43c786e10b1202f403092de8d033a4c78e85d30b9618ac3178efd0aba131e29e8d0688130aa49b8425f82fa029478e8f09085e097c7728409257a3a4a204c0a5011e05e4314862b0c5e10247608bb5256e131c598440985de18a431782ad190a0d6a1cac2ef0c5218bc95c425f82fa029478e842f011e01840e382a7018a1aa43cf86eb072a4d8412f8eac872b05f40528f1d085e023c0e38061054e0314354879f0dd63a4c1ca8ead060a0f4610b8260872b02940be8f1d085e023c0e38061054e03141ca85a51d810e56353879d0d3e029404782a926e20d1638c8e22814b05f41a280a5072a0f4420480dd01ca4af466d4409814a05f41a2839507a2090c15092770392023c03080c50d4e1e7434f8409257a3ad42d5871919b510260be80a5068a0e541e8824305de0aac62585a3253a3b821e8c1c9011e0c141e880dd01ca4b8c72443d1a5c649dc14f8061018a1a9c3ce874d0d3e18ac31692130c5218bc781840907a22cd2204c7191c910e56052834502fa1a94357839501c603740728cdb055a23fa1cac17d068a029435286af0486026c316862b08120e6c1c58293242649dc0e4808f00c20314355878f0e6a0e541568e170d0214f4738439582fa090c0308e671d0e0e5476d46af813618b4315840907360e2c14985cb2426174c2ae92770392023c03086290c5e0c1435780c501ba039470e8e490c8e342429e8e128d5f18a4315862f11f61aac3c7873524ee01847818ef323ba0f6c26183c68d4b0d1473586a501c603740728cdb253a23fa352c0a502fa39ac315862d068a484c93b81c9011e1abc70b9277011e072412182a100c20314355878f0dc21a947438e71a4fe3a1270bcedd1d164adc75c46af82fa49dc04781c9014a39ac12182a100c20314353879d0e9a18ac316834524260bbc6258e751ce2023c0e482a100c203143578e169ce318ac316921305de18a431783d11dba0d6c1b88eca8d5f1abc7384e1785de18a43178e871c2e0d6a357c6af0ede1e0c150853d0b19312e04d862d0c56312a73ac2ef0c5218bc1af8ee09ce34a7476e4e6b82fa18ac1a280a50392023c314862f060a23ec73580dd01ca3922735ce99042e0a7c93b80611c530314354879f0dd6096a625c0fb1cd610221e8c3df09761102052c2ef0c5218bc05283d126c24a4475043d182fa02941218345013649dc0e4808f0c5a18ac1e88c4b05260acc15484091cce3a1c75a839b0a7a038c7388eda98970f4462583449c2f0dc47424c4b8c5a18ac04d862f189535263158589259205ec562424384863b9a1e8c17d1d6239f41528d39068a026c316862b08120e2c1cd8d491ce902961a2809b02fa49dc0e4808f00c218b431583d1052610241c5839b014a4d841558d391d463a746a4803f01c638a41fac0c50d4e1e7434f80a2814b0d1404d862d0c560f442048033052618bc1fa82a904f2029407180e511ff3aa49468ebe814b05f4315862d068a484c04d84090736101493b81c9011e0184314862f018a1a9c3ce86951cf6191c47f928d1a16023c03080c50d4e1e7434f817b014a169470b48ff8c6618a4315862f084202cc47f86290c562b2273dc0611e063bcc01f92ea87eb05f41fa8eb087a30d140be8dd507a24d8493b808f0392018494280c50d5e1dbc3c18eb10c8e1634299825580da09526eac09b05de18ac31780db01ba0394714827b004a03621e8c17d066a1c5c315862d068a026c93b81c9011e018431780c50d4e1e7434f83d107ea312e13d8033081123fe0bd8d0a8e3300e405143f58c8e05f42e5862b0c5a0d1490985d30aba18a469c8e7d0a7a37521e8c09b011e0bbc316862b0c5e3ac413d8033043e101c73d92a5007a028c7134345890a05f493b81c9011e0f441a28edf056e0ab438c8eea868b12141fa8ea702fa0d1247dc6471a150fd60be83d1090a0aa475d85a51e190f461fa817d090a3c3417786290c5e0f4447d8c4a8e33038c38c48fb9d4e18a431783050c8e23fc47d8ee381f20362757c161029d0f460be84851e1a49dc0e4808f07a2038c06e8ebb26e2387a1fac17d090a49dc0e4808f1e0a03941fa8eaf1d4e3b8c76f82b7055a3bae74692b71d753b8e2428345868a3c32757cf051e1a0aa475743f5890a3c14072817d1e1a49dc0e4808f05de0184314862f07a23a9c15080c50d521e7c37583f500da312c7828f0d0c5218bc182864711fe036407b8eaf8b563aea1fac2ef0c5218bc6258e8d042e0a84047935887a30184315862f0132274c13d8e8d004a))) (q (q (ReplayFast.packedGroup 6 0x21412f81c7011e029412d8cc51c2a379c06f80f10dba03121e0c0a50c6a18b43178e0b26f23c7420484851905057e0528deb1d023a741e0815e8e2b3a6403286f28dcb026431a862b0c5e4aa413b44c98c5218ac31793631d8a342c32392dd1d8102163158085056a1322042c62b0c521b2c042425b8106331431a828d0c5a39f47568e3d090a0bb45e740858106097c0e3808f014a02146fd8e8d1d4e019410b830504b6012c8f88ecc84b73a9c75d86350c6618b4314862f051a387c06f8bdb04b62f7c375879f0d5203142628f09238e1d32042c083010a27b46628cd100961b94362c3050c5a18a48e3825f038e18d431784851d260194362879f0dbe1c5463b8cdf1daa49ec204833d05122f7a66fc30519b718ac3178cde98ef01a43168629238e097c0e386350c620d841c4939902de053c63b46c5811e1b143758e3899a318b431491c7014a47346ea4cc5860a020c31a862b0c5e0a345ee43c1860a18b431491c7014a18d43178deb1d8212141e0840919070a245ed49ed8c5a18a48e38ead090a27b41e04bd5809647c24f6c0a51bce05bc07c89ed040e141475549ed8d1247c2356c6ad0189131e2428c82810b020c04284c71cfa0c144f6804b23e23a124f6c6350c6618bc146874d883a2f522e1c74d1d25131e041808525ba057e032825f038e057c2638305042e1d3478784230b851d360af804b090a1b968f883c08b87023c76080e71c51131e02580691d5a12141e0824382de4c5a0afc6350c660a3420e815f060a090a204c04f23e10f0631a86310712320a121c62f17a9057e31686290c5e3ab424289ec810b097c0e3808f014a37946ff8de71bd601940738423060a085c7144083a4c6020c0528df11d8e05bc1c082f68107020c06b80cf014a18ac317815f1bf63a342048e4d05da131c753808504f5057e04181d70812090c0af83c10106035c067862b0c5e170c13d80850d03029431686291bca377470591cd1c0a0bb466245c38b860c1467a86808b873ac473e8e3d05da336a121d3970105057e041815f1dbe0e543a6848503ae3b920afc5cb01060e542e9855d0c561b9404181d70b96102404183950ba6157406580d701a6033c315862f02be33f412185c304f634e400e8c77190607ac04046e59d1a3c3477a81d319a23932204c1d30105090e3728eac81070294315862f01060264154827b003a009412191d91bbd090e31780830c560264154827b014a090c0428df08487023c674862f010618ac04c82a904f60094204935f038e341c121808581e60212121c0a51bf60294705842f1bca01941214cd185da334269cc5cb0ba615743168d391d323a2c7498e97090a14d46614d398c5a34e46618cb51e0238447814d398c56121478e8f0119a1341e07d80d899fb172c2e9855d014a18b43148de51c1637e48e68dc71c0933a6041862b05521322042c025003a02124f6cce91ade0d0464d4243814a37946ff8de31bae0a8c02180e107e9020e0528083072a498c4f6824300de33f46f88ec701e60e04680c16f040a1a240404cfd8c5a18a4317830519fa3a347268f0d05da31ec32384e11e1133f6182862d0c5618bc68084c70c5a18a42708c7699eb31dc67e8c831a060e0476c4c77890a4b6c1768e92898f0c143404243872a498c2e580a50ba618ac317855d098e37c47438edd048601a4079853d0e9a341c0bd8ec7158a1a248f744c793da0e549318083098d2a1e538833d150d131e18286810b96174c2ae862b0c5e131c6698e850702337a263c62b0c5e0bb472584c71ca91a06315862f18ed057e182815f090a1a024f6c39524c6020c31686291d4239f471e8eb105da27b41e084e119b718b43148ead1a7233163238cc493db174c2e5862b1d4a157470e8cd082bf18b43178c8318e233d40af8381040227b40a08e4282bf18b43178c7119b63a4c1768e5281073924931808302bd170e2b685c30109057e052862d0c5618bc6f883051a024b748e6408382be01ac0a5801b010539260528de702be03cc03580888dbb18b431486ad0f021db497f80a51bce3a9c758842f1cb23a843238485099a138c36e91f28dcb3ac42e985cb1d4a157470e86e49c7f012c98b4e3b855e0b4271cc25b001e085c0c18e8d090a3a4a646d38f191a3a72711c091260d029605292629c3b3ac429e8e7c9c2f03dc06c4ce38e621a52343c06101261a1c695474d9d0e090c31685d30b9618ac2ae874d1db9320e6718c829c2718b43158b949bab18b4315862f1c751cd60e3873518950296315862d014a2e526e3c6470a7a371a681c62d0c5218bc18286471a05342606287470d5133f6316862b0c5e38ec7564cdb8c5a18a43178d0319fa12fc67a4c858c5a18a4315937e87e30e4c1f84c4b838e07247724b31a59e03124e9c29d24f523fe39987478f3e1d1a47dc09905520362202c09b08091a9e03080c50d4e1e7434a807b000a0e5a479c0f7040d1d3629e8dc485df03149688144814b0294316862905de138239ac62d0c52471c77046e18c5a4802357c6290c5618bc96485891a151aae03682ab01b11a961f28440872b18a4315936a868b18a4315834482fb071c047817c868b0ae42cd426185da1a6a12fc29905463a020bec103017b0bb498340a582fa029405e826104be4b84772425f868a023c0e3830504bd0d1606e80e51c9d) (ReplayFast.packedGroup 6 0x18c0a3414580c605120a1c0630285028604680a087ef024c1fb47718f2e1e323afc7970ebd1cfe3cb873e8e0f1e5c38346cf8f421b3a33fc78f0cfd1b663c786d88e8b1e7469346798f3a19e2394c79d0e891c9e39487268e271ca438947038e521c0a36ac7290da91dbe3be877a8ed31df43b447618efa1d823abc77d0ead1d0e3be87428da71df436947418f0e1d022dfc7a50b7d1c7638e87708edb1dbc3c146db8ede1b6a396c7810ed919f63cf867c8daf1e7c39646858f3e1b5a2dfc7890b7d005634280148d071a0c00a467f8cfe005233ec67d002919e633c80149bff0c140e3829f0685274e03289d29bf7040c03192b49bf303a402592b09beb01b499f4df1813248c26f7c099245537ae2ef92208c4f177c3134de78bbe47da6f2c0992435378e07a844c9bbf03e48f140b9812a02e2295c5e10a55377603691b88807026c20144078136101a2bfc62b0afd094e036825284a301b4128427b813209ea139c09904e509d604c827484ef026413b4ddb813246f213cc09904f119a631486688ccf18a433346638c52198a18fc62f063d198631486608ccb18a4332461f8bbe187a250c62d0941160e3158582894718b425144a58c5a129224fc62d093d05460358150811301a404440b7812a02da05ac0950169052e035814a8a53178429445318bc214c2296c5e10a5914be2f0852e8b0318ac2c045858c5616122bec62b0af918862ef86208c4b177c31246238bbe188a192c62f06490c863178320863b18bc18e4dd7812e46aa0ccc0970331065e04b8196833b025c0ce43d380de0f4a6eac3ef0d51096e04c825a9b9302949854dc78742480a6e2c04f23b5352607a92d69a7301448f6425780da095a685c0a51c15340e0528e049a0302947014cfd814a37fa67ac0a51bf533a60528df899bf02946fa4cdb814a37aa669c0a51bcd33460528de4998b02946ee4c85814a376a641c0a51bad31de0528dde97bf02946f84bd5814a3822564c66d0c81052603581d302c205220aec1d300d6057494a49ed8a4200d247bc41508911e1607192fc8ddb074c0a7c06b029d131e26386ec8e9b13ec8fc471b836e014c09b471583ae13dc10346ef89ee08221eac06f07a91bae30e847e8dbb13dc364c1d709bd1b1637786c88d8703e422446af8ede1c6a34dc1cb0d351aa694e80808d03498c31686290c561a0435786290c5605ec6a48ac88d0337242c48dc489931e7436144c78f1e1b6411a424f80da00bc12743d1851e0f0607682d084bf025c0ee8d0684b718ac317934e810302040bc9262848702946f740818102498a041c06d0f0902061218ec70486020c12d80a51be203c49b0806d0c6a18cc0b7840901020a24026804b0d12014471983c11c31096e0528df101e24d840368635266e097c147804b010205bc763424387a21d3412180f10106096c03686350c620e240b780888487096c0419361068a090a15ec21d098d090e0528deb0c5a18a470582bd0485131e15c92c087a3020c9b0825b00da3a7c0528de701e218d4319816f08120204144804d00961a240288e2b1c2a0f0620f81a314a1096e041806d26c2096c31a933704be0a3c02591d884bf03dc15582cc84b703dc15582d102bf02941c08dee818b032c27040838106498a042c099237d020e04180851dbe03140eb92dc818b3b942428ec7014a37c420483c10c6a18b41448ada810b020c3168629010a057c8e380c51d764c5478640c5810a020c316862902be471c062825f04b63b4404180850c5a18a40af91c7018a1a0412f42bda38e170a12dc25b1d65097e041808502be075c15e84c904be1d3474f425f8c5a18a48e381d7018a170c07880691a01031612f81c7011e3b1474c8f1500ca108c07380c50d521e7c37583d11db202941e08e0a87a3023c758937907a10af6318862d0c52471c12f81c7011e18d41c484c7057a1a0612d85c302de01a471f840902de03c403480990c6a18ac31786dc857b023c0e3825f0c6218d41c484c70c5a18a48e382bd1d2218b431491c70b8605bc034842f06c2071c0478e3f00ca16ac3628e208b87029496542bd857a075c052862b0c5e37ac9b1806901e223dc06c44c786c218b431491c71d8a3c5421180e70e29057e0428083014a057c6fd8f0d1e12191c26383c11d99131e0528dfb0b861024766415f82be029434084c71c0a3b541e0c0f100d20264315862f02de10241e080808d03057c3408ead0e9b0c146698cda8d03057c2634243814a379c8e68d031c09057e042808304be071c04780a50c6a18c41b0838902be37ec7468ebb1e1201a403292770d8a090c70f45c38c6a18a43178ea705120c145ef415f8c62020c31a8389010a057c2e1868117aa02948e68c851c091a0604c86350c5618bc37280d5019a035c340816f08121b761488279003a0202362c0df0de51a0675786808b87096c1b0825f038e023c0528e0b1e3a01a40b792770b8638fc71345c381be1c5212dc099014a18ac3178deb01e205bc204825b07830074025935104f1096e05292b11bd5057e31880830c6a0e2404280a50782096c0af8de51cfa3a4c2e186c51a05096e31880830c6a0e2404280cb03a6079c12d868108120a24977415f810602141e0842f02be1b745ea86808487012c12146dd885e057c0758095010a020c15e806b01b1057e032808302be)) (q (ReplayFast.packedGroup 6 0x1fae01482f5003204b4068802b25824e949d987eb05b6026404b88ad05ca1be49dc88b102820bb44a6817b207922c68198305206122b604b88b1115a05ec0a09030a7730b6c3829305061205ec4a693b78bee49223f5c2db012e1f2c3f582e502f61be4818903d260a0bb418453b385ea026c04b93b3094a113c16d93af10614ed6380875708bd4ece06780c7094e081a9d8c5f702820484238923708bd4ebe22f93ad85ca4eae3818758a75307cc17e53a7803200ac11d53a5819e00a40a845418a8217729d1c32d012a006404c802b24164e8678b828ea73f0a3406880c705a14e6600c802b04811a4634882f2a7171c0c9c546918d221e6a9cbc44d08394e4e25d8488a71f1a3c22f538d81a2031c166538b8f3618129c4c2ab270908b6115822d0bb94e1e0488295265d4e1610e8250a56b4ad419880b691ff10ac1c983cd11fe0fda9c0c065042619e29bfc42f072614f41e6537d8546073c9764233842608ca9bcc1db0632065a9b8c5ed0c954dae07b936383aa03629afc0f726bb075c06c535985520b329a8c2a904fa4d3e10f8272a2234444895934183aa0ab41ba83548f471e8c3c8533fa61e036404b920ea6774cc4244533785ee188a994c0f901d63f12993c03901414c7624283f68d6f055435b5317838a040c0bf5315855a0d52988c0e527214c3e04c82b301b14c2e27981bf04154bfe08a91b485df018c17746b781fe068c0e2817f0d6e051297ec52704814bee02e8034a5f319b433052f1858e0cb4055828c879310cc29a83c8a5df0764975c11102a14b9e0ed831905660d52169c4e50eea1ddc3a9879508c6117c1ec85b90c050b2e16980cd05954b8e9198722a5c306ec32052cf88a24b3a96fd32525b7139c968c76f0f554b3e992845f25971d543d452c78ce61902098c137003604c295dc3ab08b9379615a8de4a57303bc22552b785ea188a1dfc3a107a90ed61da801f077d4ad607780b8a553015c20892a587360eda951c61f0b9a14aa950c4bb09cd123e261848ea53b11443a9845ca52b0cec1855293831a0702948c2d7067a0bca942c70f24664caa940c26b064549fe28a857ca4f712a41fe849ea4c712ac93152778ea612fc93ac77509c9498e0c684a0a4ab146401a448b8976122a918c08f0126476422992550ecd48ae2f28606a4430acc1ad521b8f26181a90cc45d0756108421b84eca403173429751f7865219028faca0b06cd47ce0fc81e901b147c609281a8a3df0cd41b351eda60a1b328f4c26b0afd4796135831ca3c70b6418651e18cba0c7a8eec08f011a069a187c2db06820c3a8ecc45309191ce6032873925ce4a24976800b048d473604a80eb01b146fe00d823aa37b12a425251b980ae02da8d5c40525160e6c8f4511980b20902811c6a10e65338e1e48ce300f53c760eb8ee29e2f17841204f158a3615f2787c0df1e1b01141fa4f09a23a3c1e1ed91189e0b012c05b4f03812e134c06c802303313c0628d859a9dfb03cc77cc05123ad3bd60e582ed02853bce08581d1035a065a777c1970336045c24f4eeb837a1902773c03d00f527b629189ec9dcb120c26d4ee18c86138276fc1bf037a392a167c2ad059d3b7633886409db7075410243a3874a0e8c2ee4ed981220a7c9504ed5a502091a724c2ed1c913b461c3837f0c813b3622984869d974e44763c6970d0a08d2762c1d506a93b0610993912502091275fc0fb05a13aee34a84270e89077e03581df01b13ae601c80769c5713ec106477d80b238ac3be4eb586f61902759c03907ca01e4758d35b01413abe28a85289c930a7410b80ff0286392435a42c9855e0b22756c2af05993aae1ba82ad268d3aa607b84489d4f078c1aa4ea582e614143754ea3860a071c0bf4ea1855a0b421a4c34901b1341e15681e31a0d3a460f18e909d3f16742cd8e9d8a36160a74cc38d078d3a5e01892029d270e7c1dd4e9185760362746c5150b053a2e32f8e529d1300bc0994e198072037470c4e8785b20c1a740c0cd01960d5273ed0170a72408a73dc16f05ed39d601982409ce30b8c37d872106c91a0e0a292070d0539ae075879e850f0a1c32040078e8a1ac434a873b000d399e30e847c800f01ec00383c69cab11a40a34e5385761672727c1e309b5390e72183549c9b059c17b4e4b8a0e1902724d2f504b9390e15d86609c7f01540758287037a02d271ec65f05760d7271cc1df029d38ae01781349c530c0c1b083549c4f1a6403f4e218d3201da70ec3990775386605092fb04b938461b982f69c171c9c1b3439f873e0e742ee4e0983921d12702c61905f1195615d865506b9380e33591e4898f0854263825c9a4f01349584b318ede13923d2c2970deb037c02186f4821304240a547a18c3a15c23cfd1d108991e7600f91f48deb023437a43f5811a0fd21cbc065072d1e5e0328b308d0f10ac343467b80ce19ea352c0e50d490fc604983f082fb0a8c0be478f80ce4c3a3c6c08d26b91e2607b91e08f0f01bc6834719811a1c623c1c29d25f11e0605291cc8efb016411d477b8c5e486203dc06100f501de030807680fb018403e407980c201e20bfc08f02fd0916032824481470234051425d812209720c0c08f0301060e04781828793019c1e443f381260fca1e3c067078d0f3603383cc8797019c1e5424b80ca092a123c065048d09260328248828f) (q (ReplayFast.packedGroup 6 0xf5c79c413b827a04ec94f493787be0f9489b4833a0460282416c833105a212a48cc91900d201bc03593d51e9924660a9806f00d60fa49ec90ae919b0f7c1ee8fac918f0f7c8a247ed887a1fb2275c4eb10a610f441f489d85ae39c2275c8cd09d6231c44e491581a601bc03590b1230a0bb429e916d1c7a466a44ec89d122219ac30f80d3019201bc036806b00d2009c00b844d1f4242c487f9185106620fc17683db22da45ec71e919b0a7a4f341dd491181a6137a44ec0d31139231e46382f5278e212a466c4eb1199240675f912291bb01a47d348c789d6231c8ac48cd819211348cb48c781a6231c33584de918f034c311889d8bf2137a275c0d3119a137c275485984961ae40a348218046005c099480b82aa425a275c4eb02a601ac9e493d921651fd606980c90faf083419782068fa33e1484d815520b11f3649b8123115113ae275861d119a034c26f93ca89d713ac3e6861510b11f3646687f50f9a231c46e47cd919a1fd406984df01aa1f343eb835d2262202c41085f5078a1f42410c91f067a2402405c911067a260a3fac0d500de01b42fd85591e02156a3ebc0d3119a137c3e687fd0bc617ec3e887d7078a25bc4a084e50eea1d4c0f9925f1042049445b47d7922a246427287750ea607cc92f880b024a22723e8c0d309be01b44ae894f12a613943b991af0c9214f429a91088f9b01bc8a244eb919a034c3f687f527de1f343eb87fd0ba21f9426f84eb066a2cc492944eb8fda034c064913106821f44193831f02f2081c275818d0eea1f9c3b293568faf1f3446687f501aa034c3eb835d067a137c89853f3966219329f8c5890c914fbe46687f50fda18543e685f127de2cc432453ef80de01b42c3855b0b121fc2598cb310f554fb61b293eb8e4e1eb29f4c6fb05c91dde9198776a7cf21741dd53e5878a212a9f1c4b1040d4f8632084b1076d1ffe06a80c905a11ee63ff87b8a7bf136c33253dd895619029edd3ab26551f663f887d9078a1f929ecc7bf27ab212c0a08832919b4f542fc861d10b1231e46288d7119a4f44463485d80de01b49eb485980de01b4429884b107e211422884e50eee1d7c92e885d10b24f5e2898558a7ab17e4064806f004e005c6f5844d22824f541dd93cd10960f1441f53d580d23e04037914122720f6c41f53d3802e009412053d188a249749e7c4e50eb61dca9e6c56710b94f2e8a993c9819211329e3c8330f7e20b64168845246f11449e29237245d4f16091925ea74318f49d053c3852e0e5a33dc67b048d4f069288366a77f175c2ed822ea77b0ca418f53bb84264ee61528246a767014404353af8e5e1d229d2c51b0b094e5e066865f0b3d4a9620892098736100282fc499236908a611492c0a08b0cac8e0503d890a060a81bc1c50206051a819c063039a4cba4c9c3a90bb9228e14e824a902303a48eb47df8aea0ea420147c98f921f7c4c98123154d1f7e08f8125140d1f264e78a670242311a3dcc7b90fbe04943e447ff91461ffc09188109147048408f88a2a0631d8c0d34ed58c5e0c9c3204e9d8bfa19826f2c5e70c05253633a92089277013404345b98b7216ec9d7492d83aa4c3a491c5151d1a37942be48d587fa107a448c52b0a520174952488f8a2a09942bf48878976121a441c33101660a3243fc33d06cd21ce04d80991d39216e7af90e107b6438a41cc09b0132216c7468864906317ec3fec6730c411f1e76a807a8f8720e417993a5106e1f0c33a81fb1062220c3e3862310e6223a3e3c7fd013600a400c809708ea04bc43f87c708a204840a093b1206240dc25a84850a02128c443487381a2026c04c85cd0bf617e4439487b8242497a418c83111211f0e441887b0f8612d4494892311a924a604d80970956128a46ac92d096e24a2445c29d0e891f0e43d82f3106e4e9406788d509b607cc44587c2924712c447548d5865e02540148019012e12ac0e081f30265222e0a0909a90f70bcc43d80cf09b6025c44587fd110e05ec25b90c090f7235443d88eb818e026c04a939691ab12a443d48d185c21772453c09b01323a3404a802d0032229a465c0950052006404b8133038122fe258841c91631e4c8d448738b3a1612437c4db0ccd21ae2c3864a906321cc43f82db0bd620c23dec4a70f7920c604d80990c0e1e4c43d88310f1614342c1888e9063026c04b844f08a646f444342f385e621ac41c883110e64ea443748a78776107a437c2db0bd621fc3fe886f024a225e17288498e061e6c3034831870220561968803812a026414647eb85ae047c17247e385ae0b923eac34106b11f2e3c986fb26451ef604d809709a6128a179d3a505ea1ef419787cb10620bd419780950052006404b8133038212c4255885105ae0bcc3ea88eb02460b943eed3ab0f9d0bce179932b1092048c3e142f385e61f74091892285e71f0c38087570df21c1404c809705e624ec3e7c45308bd1f2e04a80290032025c45f87cf112e0b643e582e50e021d5c09988cb038212ac22f845311a91f2e09188ca85e70b6c17947bd85ea1ef43f588bf112e232c16c82e50e021d5c92f88d08f7b1ef440187cb024a1f8a401c121023e229a3dec7bd1006048c40a47eb8fd600a417a8019025a4e9404c80970fc623ac45382db05ca1be4382893b05e717dc0a088b105e51fae3fc87eb107122b682f82ed2089) (ReplayFast.packedGroup 6 0x3cce034806d1e62084c799806b1e5a073402f86b10e3a133c1cb864301aa01a429985890b3a3d1a837d06707be04141ee80691e8a027c30e8572a0cf041404f806f0f3e419c834806f00d23cec1f4906f223318740b9847ca0cf0414a01809ea0671a3c30450278b120cf49b847a5894612144a44105820a1e7e04f837b81924c2209dcf3520a60f7c82a4105813e0414a039054820b04ec034809f07be041209dc09f00de501c8294105a80e3cd204fc09f004e008c00b8105095a12bc1db813506f50416082809f0192111c209813b06f701bc0348f4120d60f6c833413b813e0414064813b088d041604f94190f3e041406980c90376059c10341058046005c25791fe813f0b4c25a806d00d601a4012837b285650643cf809f020a10c446e8f771f423d447b280e7052e0f5c2348f930f6e44648198f5d2512084c12282ed1f1a1e94a19850a8f4b034c06481672799041603780691f31027ea0c810500de41b483984b500d600948c2911d21560f940728427052e07348bb911921aa00f43d280d3019201bc02f850b0cea059c10281a1036e4064046809e820b506425a806d00d6009421884f107b60f841ef917b21fe42c48909119039a11a4071943121ae1edc0a980730426409c9e1850b07861864082542b80d650ac052942d279250ec1ed9423287a50e481d543d85a6509ca1dd42b285a4f24052806f20d63beca1cd41d23a150de3029435a4c20b92a19c0d501a619d4336835ca86310c402f81cd08d21edca17c0e3052e1d141778695000601daa16c06f05a601ac8a19427213150ae169806f00d23e6403594271ea14a6606a80270dc24a6404054298cea50461be864086f70354064806928220dec3cf94291bb23afca15844ca8530dec3cf941101aa0324a1483db1c6a4f2475f942b929a0b32a14c79f01aa01bc82983811d7d1e7e037879f281741ac1ef90708f3f01a47a0437b8f3e502ca0c837b0ffd509e234884aa81718f4a0880d51da23afa3cfd411019201a4a059419284e37b43cf5427a8325044064806f089a509c76491d0a84f50641ed942323a1506603794192286507e1ef915091bb13c446e5417a2ee0f9c8c7540b82ce208279bc3db07c2460a46ec06f00d248447d444f187be0f848cc42d385a6502c46e941707be0f6c2788f36a5bb508c06a913b1d6a3afa278d41b230213c48bd4f3791ba505c1ef8f3705a6502c96e941f283a4542a0fcf3705a6502c46e9417283e4b72a12c217072d507e27d941d22b14b761ed942325ba507aa11d4131dd9507e0528640a82f3cdc169940b11ba4b74a0b806f014a450c8c28efb07ca45dca0d941ea82f0b4ca0584fb282d4bce14e92f2a82f01bc8c649019202465a96ed2dd07be13f42849196a5bb01bc8a186710cea0be2130c1cb04c12376a0582d31e6e01bc03494171f32506403488dd25ba38047d083d71f26506c27e941ea8431e8c999541f8c8250760b38023002e06e4096541b804e005c25683b6a83301a47c1541785a6502c27d88dca82b17e430f52dd81a64b72a09c027002e17841dd541180d2009ca07c6e1281b375467a540ba80e3cdaa04c8492655501e0b48820a2fb14148be540582da04caa01c16d10411e9606980c900de059c103820d034206dc1b087a520310b4e1698852a0ef1e4c37d87e2a0e701bc03690faa0db46141f4918e9e6f0b4c4298f3700de41ac27b906c9e87009c00b83b69e6f0b4c4298f3707be3d0c27d84f720e13d0e83b850520e53cde0348f4328063cdc275847f1e813cde03494049e6701a40368f3101aa032415182971e6e4dcc799421b843608642df540589ee3d02a01c0691e6a05cc7a0496b8d1e180a3a1c52512d50b4e064806909c610f416987432803113479f474389c61d0a7c8c3d91f211d0e3a184eb087a0b4c0648069089a11fc7d04743887a0b4c06480690e8611347c0474382da0b4c03480c9087a11347d0453f8a2614aa09dc023002e12c409a41078e861e62082c29700be4d9499793c30cfa4a2429f853b020a041c12285bf02761e4430187f285a70b4c2af843d278e489430453ff8e8e1b7a9fbc2a304c14f1e2758866a04f01b487f829701a603240a98207041a06840db83610dea409a88cc52722310b4e16993f7087a032403793ff278e11348c253c789d64f1a9ffc3e105a64fdc21e84eb01924f1c2269198a7fb113483a455b8df60ba22abc55b0b9a155a169c43d019201bc169844d20d10b4e21e82d2a797034c06493ca85a713ac1694e35804e005c2f083bb1c694fe60b987f4a7ef10f406493f7089a41529fbd3f702d24fe29fbc43d01924fda9fdd14307c2456a9fcc4eb09014fde2269150a27b44f41f383db228d44f689b83e122794f4e8a0884587b644e2169c86705a62112142c52727a508fe2938285047d388671086a2a7eb1ec43a253ef8bca19229ecc3fd0af94f560598420a79b0dcc10653cb82e608329e3c16d08fd44c63c986fb05c51ed6034808d01261ed479184111efd448e3db82eea21324dc7be50b3887a235a7d6c0d301923eb2811c06f00d23df41ee8f8699c7004c0028ce29f5b054c1064f5380de01ac0348f5307ba3d32780c43d10a537ae2fc8dea8daf00fc03c83af0dae1a5a738c45124b9260e1e2905292a701a47bd413d80de04f41ef83e520c504f603780691e76))))) (q (q (q (ReplayFast.packedGroup 6 0x42540828155002e00941bd914101ca10e434a939125fa433a21cc101020a027c035806f212a055407f826106f64504072843909ee45140e6842709fe0cd428385011d9201a467480c9002e13243c0911106061904083832b065242ec05a9317034640223c0c06f00da438c02f829727e913fe035806f212a01b4871805f22560a8c176846b8f664b3221cc06f020209841bd8f01228109860379143020301bc2678101223a040427f9413013e041401d806f04c2055421c846b20e61e1434b8685050a435410982348db30e14702446b80de01a467480c9002e11ac8368447256a4742260c027002e102c1db443984c20554071803b00de41cc3c286970d42028c80c426180de01ac8554233a826032400b8e6b082a4ad2080c4ff2826027c08284cf00de01a4674806b02e60dec130861d050a13040aa80752152423483f8781213e08cc7ea87b9087206bc080907c846701ac037806d02aa421c0b9803b0192017c04686f50342047c38a8233215a1b64213937c8deb0a5c37a836105f510e6035806f00da421c14b806919d2504c1bd90a902e6017c3dc81af0f5e41f495f808f038e10e435647b981a6032400b8205040e02d4280894c8f5f01ac037806d210e0a5c0348ce900be06840d7907d011e071c0c08483254a429c21186f306c20baa3c0c61d02e64dda260c1730f7d09860b984cf01aa034c064806f00da017c3c0815501fe1ebc13083732796081427b81a10f720fa487c911b230e0a5c0718785039a1a5435984c90e8a0514260835503021f9c0c690c48f730554037806d00be43f48c4911f23220a5c0728785039a3aea130c78100de01b43dc90fd2312447c8b4829701ca09823dcc06f00da0fa487c911b22ca0a5c07182608f0301bc03590a907d242ba27fc10500de13fca0b837b0dd513fe082806f013e1e0488c84fe8f3f08040fd87b88f034f24281806f00d233a43cf94290f011e7e7528efa8f03133c037806919d20354069806d00d6017c3c08f0901c63bec85590fb02aa03fc3c282970d2a1acc2648ef522ce4f248e884fb020e463486381c9011e1d140a284c106aa0c0c0c147818a0a4f2a375c6eb07ca0f9c8c446eba2ea0fa48bc44ffa2ee0f948c244cf87021ffa235d06d082a505a175c0d3019205cc9e58edf04090b4e1f38ee8827f12a420e410580de01a404f8f7d020a01bc0348f9900d63d3407f82d3027e4f247cb413fa79601a4037806b1e9a0dcc7c581cb00da3d841c08f73052e0bb409f80e708724c1c0be808d1eae06bc79242d380de01a47cc81730a0a01ac7a684f71f360734175413f82e601b403780691ec201ac7a680d301921c5410282071f360e041b98505039a3dcc7c58f97052e039c17684270f6e4c1a082c06900de04147cc410781a6008c0d88313032d0416034806f05a6041404f806b1e9a3df40838153027e0baa10dc21b0c810bae034806f1f2e13dc7cd84270a0e14040368f611bee33a406a80d30192017c012864106fa08140d081bd06560cc47928273011a010407080a11ed605b6445869e820f01a403782d31f2e04140358f4d1efa009c00b84cf09ee3e6c0e6846b08ce109c083861d0c2a3e740b683bb10ba158c3f84107820e1fca10dc37d0601041e3d7810700d201bc7cb809f00d63d3407f806d1ec23df406a805f00920f8c30191d50f223dcc10d829701ce4bb4966867f05d60e442df44cf80d201bc0b98f7c85a70414034806f0a0a3e62082c06900de3df408281731f31041e2b28603020e0fb2082c06900de3e6423f861d27923e5c48c87ec813f0324169844d0f3e04140378069013e3df47bd83d71f01027e082879f013e05b60378069027a3e3c7cb83e31f3904f64a48f9507ae3e8a04fc13d013e05b437582d38f3e041404f82d300de01a44108f2f1bb213fc2678ce91d6a3cea267c4ff1bb201a43c084cf1d6a3ce2267c505071a0f5c21884e301aa01a402f813d1e5a05b40e684690e363c9c8ea8f751e621cec38e83cd099e14cc29e86430b3a3e92798c08d052e037c3584f2f8f3e041404f806f00d23df47bd83d70a0a3e0227fc023002e13fc257939b02793cb603580691e960f5c7a7494987ba3e4209ec069027a3cfa3c0c4b501a601ac0348027004618b466286e1244e11a43c089489bb301a40118017280a3762410c79f013e01b40348f5f28063cc23cfc09f0f3e14149e4879f8f3e0f94410809f00de4504a0190689d6b5074725479f9042041404f806f0f3e45d41f4806f226e45e430e906302da11f271ac5130a5120861ef83db05a604140358821284e428a410c8210a0a027a410ce3502a60f7c1ed810510423cba71ac3df020a027c064806f1c6a4c249e94e3585a6027c08283db07be3ad4796806d1e8a05b471a90431e5e12b4799943120993d16169809f020a0f6c1ef8f2d1e7b11a43f24f2fa7924192796c0c900d64c248514eb5820a0f6c1ef80c900d63ad422490a29d6b509c1694105804e005c1db8105013e008c00b9405013e0b4c8338f2d1d6a509c7974f3380d232141c14f2f80d6141481c4eb59e5a419c082809f1e5e0f848fe8f3287071ffc1c18eb49e6703249fe4f2f80d20324a004f2d85a6419c2188105013e01ac03483df07ba3cb47a2846920de3cbc27191fc9e5f01a479e85271e5e10fc7994f3d811a024c79084111e79) (ReplayFast.packedGroup 6 0x187494c821a80bf040421c80a5013e017c0824383870a4f2a02fc0411cce504c1ef8027013a0e0c3708017076e103c23580e1011a0f7421280d501a60324036806900be00947b3850709ee46ec466837d039a08140d0833106560284139869f11163dba235c4810c361fd43204383804e005c1db843701a603241c191fb27c510e6052817302090e0e0138017083a0eda1bfd289048d08fe27a8ee48467126c0cc416da6a61bc49c3410788b61772052c09f01fe0404036810707b60f7c0aa816d014a237487f917b046608043ff912101c61e1414b86950d664acc14290d71d82084c1238261122a465a119c107013e05543df40a582da040408383db2846027c0aa80a501fe041428184fb07061304119837f28521f94234823e870705b427d85030a12027c083815502020f6c052806d21ee460496e94311e0d0dfe04f816d040213ec080810702aa03fc2608233284e08fe08083e107be027c01d80d500da467c8829029232a240404683930f0a1a549c0828521b105b60809427278e040408383df07c205b4234846d0c061e643b784e510a505b6083810107c20f7c4a786090f321dbc276410782da0414080809f00d208fc7d083d7084a3e4c235838306fe10e40e581071f1910e607f806900be4b3404680931e523e7c2088f4286ff01a406a80e70871041e0348101047e3e841eb8f930c32506c0e28f59020e0dfa1c1c069020208fc7d083d71f261864a0d8105013e03fc0b68425070601b47b280d305da3e34a19850b1c7a1d0c33e8f768e87133c082467d80d216ac7d54619847e01a47808fa088d701b40348f6501aa0a5c21cd1d51eed0e0e03680691eca017c1c083731eee3e3414b80e705da072c235423f82da040404f80c9089a03fc06980c900d2008c00b84e309f63e9c0e6843108d209843f286bd03ea1c7440b84cb090606647ac81a3090a3ca47cf840d016d05b60348101013e034c064815302da3e4c1eb8fa1047e083427d8fa708d21f3211fc79f279105b603481531c02340408280d30192009c00b816d040e08343fa838527c105b608280691c023404a0d816d070a50420b6d41b020201a404f810502a605b47d080d30192081411f837f820201a47d0842500de484446e8e0100da3d94680809f01fe041432083830c3219b427e8f771f4e0a5c07381cd08d21edc4ac895d0b564c1c1768358847f0684212806901fe0354069805f004a06f40d8833106563ca47ac827301c207147b68ed906aa3e320b6c0691c02340406980c909823e7c9e4941b09f647447d3942908d208140d887a51eb1041604f8069020a05b411f81551f0508fe0b6806b213105b604f810500d20404035816d1e920f7c1bd880a82db027c082810102aa08fc0b68469105908fe034810112a60f5c1bd8f8082db0dfc0348105013e05546f681530486040406980c906f63e04212823f1f5a0814a0d850709ee3e140e687b50c82068403680691ebe035402f8025037a0cc41958f2304e60384050816d1ed108fe0348105013e05541bd8f81004e005c21c823f076d10e6082809f03f6205c08f88a8847f04140a980d30192081c258806d00d2041404f81551ebe37b40a982430fea08fc320437f80da01a4082809f02aa3d7c6f681530486034c06480410092011c7918f7b1eb61e0471f82330c823e04283820d047f0de47bc82ed21650416080809f00d601a400b8025020a3d2407f84391f020f5c21290231ef60dfc0e684690f5e3dc433e8041008e3c8c11f8f5a8cfb1f9c3d98069020a027c0358f4901fe10e47c0810107ae3dec3a186b50d42408c0368f5f00be0a147ad82130cfa0e4c7bf84111e46038405147e780d2041421c8f8102020f5c7a18f7a8f670414034810108723e041eb87b51ef51ebe034806b1e9201b47af829701ce448a1bfc10500d2040421c8f8107ae3dec81183dd28323e1427b843d11ae13ac4b980691f0a01ac7a4806d1ebe01bc176837f1ef11d0e0828069020210e47c083d71ef6408c1ee9419013e01ac7a480ff00da3d7c0378ef51ef209847c284f7087a13ac4b9837fa84225dc32f865d1f1214f44b787430ab908ce06488f6820b041407180dd02020f7c1ed806904860dfc889910f046640121bfc10501ba04041ed80c906fe112422687af082a141489d47af8a0a40321bfc06f02020f7c9e9810501ba402c767806904860dfa36dc6db04691e060138017082e0eda1bfc0d50192005c3df82d103e60e1c1bf80b7082e1902082c09f0076041403b44ffa82603540648ebf0892113416684131299083e2058448820b04041f083df019201bc34a8729020a44f49fd91550a0a111c205914f08560e4c1f941058d2a1acc34b810107be027c036806b020a10e4a0c909721ce03fc77a912d0f02083c27b826122a5083e04f810107be504c350803b004e005c1db80d30046103c208900b014206840d1820f217a0de427f4781813e04041ef806b212e03fc03690e70d2a00ec8a5809307264e0414290d08873032403584392612426221cc0c9261201a4080809f023601ac0bb93c909f63cf48ac4261839a11a40a2410582020f7c1ed913b2272141408083db07be4f2489c4101819201bc082810104c210e449b878088730984082806f0202032421c914707d21e06984914089ff3b540cb443984c2027c035806f0202)) (q (ReplayFast.packedGroup 6 0x3c1e19e8f0689d713ac2314f75824a16e47ba502384620b8a80cc459032a1282804c5d10ef539260928e48a00b12fc92b4fd99c161eb23dfc7bf0cc93656654833d1b293f560e881d506413eb6191831d03b606627d5c2d722613e9e058828c9f4b491c92f4f9b8c5e47da7c8c3812562090a7c5c7930eca46927c4c5fb0ab93dd62ad86069ee749843044f718c92168c2724f6f89ce488c3014f6d897e36a27b5c32d1d653da621e84ec9c8b0cdc7224f678cd625ca48ec01712393d8e154827a9ec300c49454f2981ae3ca27adc76524e93d5e0bc91e29ea700c400f81329e9f048c1724edd8bbe3b727a5c2bf06d13d2609193389e8f1bec2de82e29e8b17c419e864a9e87079406c4f3d89621e4c3cc87530ede486279dc7ab0c913ce63368e9c9e6f19bc3304f33a4963a1a798c33b266648ec7434f2fa65649849994f2d856a3ca2795c5fd0ab90ea61d4839b0a513ca613d8033251537962b08de49e4f0eac2944f258c0e25663c986fb0ea62562791c0f908993c2689886089e0f1bf43f14ce38696338a782c5670a263c1271ac5671c6917b62f693f09e0b17ec2a94d378b1234da781c5891b3d266e092812313351ade23486b68ab7156c3c94ec988a6221c2f28ec89dd30494774451f88ba11bc1eb84e489e313c428f4f0188a64764920845c931f0494091898e9deb01741204ee98fc63b7e97183689db30da450586049cb3114472c4773a47e1dca767c01f04813b2691e86049d8317043204ebb804a035413d4eb5858e0a42671c66f19c53ace2ef92c69d4b488c3044e6ba3c6492c99147a38f46181a733c4bf06764b7a731c12524bd397e901855c9cbb0494275925e9cb304942f4926a9caf01742104e51a0ee46a2724c7030fc5391e16b8125286a46a2722d1f5235138fe1d982390a5d38f6100847c9c0b16249b84e0183a203626f8d2330fc537b61d984209bb70aa41684dd9824a354623193ab05d1352e11282b104f5338e33386650bfa1e124bbc0cd019609ec017819692e717e4332496f83a2082a4aed34d0c95256622f85bd05c910e625f843892a7071c76c494f83ba3c0a343c1cb1c9119f60728686814710dc33e40438086028a4a4c0651e6125061f0894892333cdca0b4915839240f246ac4a911a9240607080a091ef075c98548dd855a4daa46bc4512761123e22a848e919b038475943f188560fc23c7c2a10f1d202e255880a916f05c4142415985560562119c1dd046522a625893d4914f0abc8ea48a3895a229a445c33d24a5219e0f18e3c8e33037438c477b864e1dea3f3c08f0c5618b40498e5f242639740488e5926c2395c7228e630ba6172c3f348538c5a18bc0ce80310c56066c94581db0101133e0ee84ce909719aca0a481180962042416c5771be120a6335924490430ac46ed48178a7a19ea405c18d09451fd60c687f38942176c90747f1811e02448f147ed856a03623f3c53d0aba217a3f2d23505c91f660d4812512851f368ec89428f7f174418e468f8d1e46b23dcc7950c091ede1a586628f6b0aac12a47b3805e006c12047af843a094a3d2c5150a551e7e071867a8f0b0ad42bc85988cf7338c33d4781842e228a3a1c66d0cc91bd602c81348cfb0f7c375461b9aa216246a5461996b618562b08b5689e313c4908451f9f5213c6278906c8a132d5427fc5651751133e08b905e8983084c151824481d303a4782447f8a3e00d221cc5e524de19221c2c35f06ba0c9c90743838a920f521bdc117093a46d2175c1db25d50a16078808882b3152c12a413d84d60a22082c08f0206071494f410180a24ac2069c207129a0812052c0f30111027e0438069803e480a02fc53d2771005e035810100be005c05283df21624f2400b805f0202027c08280a500d60f7c85883db214a506c7288069198a50a406980c923a204f41028331105104f6035806d014a422c1f090b707b642941429083042601a466283df216213fc848829702a61e141758694814b01ac0348f50802f01ac034805f020a040409e8385002e0dec7a791fd1ea5005e0648027002e02941ed843902b201ac0348cc50706190221cc0d3019212c40b98206814b111c1db80a4870b041409e93f882b301aca098e46827b1414035805f00d204f47a7810502023d4c30e817307ba1efc433884b0bd2180c3cc86c102b10bae95993e5048d04f6080805f014a01ac08283df07c242d430e806b2836504c14285072102133c847806b00da42240b98069198a034c064864106fa081417581a10dea3f62052c06b1e5a0f6c1ef90a280bf0404052805f027a0f6c1ef838509ee11fc8be4385814a040409e809f02aa10e41c2447f813e04f40aa810108723cf209ec05f08720294082810108fa01a430e837b02790e16260847e80bf0294082838500bd11b6229845c80bf017c21c80a5020a040404f846d02aa009c00b83bb0a12217430a847c8a1301b403485090c3214e41bd8f628c33250409188b68a1301a41bd8fa289d71d4c3ba84ec89833cf4275446d887202940828101004e005c236861527ce1f62236c43908fa0292235c6492362181a1c2c61d087211f210dc2132785017e21c80a5020a017c06980c9004e005c10387f507060edc94c94132381017e02f810107ba0f7ca098439014a0414034941b2532141c10d8f2b0f7207ec175421ba826) (q (ReplayFast.packedGroup 6 0xb421b1c331051e0a240538e3a8693009c31585e1066212bc3208edd0a2a160c118823704720d24294839b080223143f98af116722c2c1b1889c918b026c2e78459006a035442e859c8fe70cc428a8583004e12bc3158edd0bc2190411b8239069214a41cd84010fe614cc2c892c105f216bc876878322190d2604d851506920ffc48885cf08b200d4036806f01aa005c2ce891d123e23144718341236d24461ff809b0a2a178431587f30b22151c2ee82e1004647ca3f9c4af0136167406a8035031613f425043498a2a1784315840100620e9c17085dd0a8e17fa013c3310a2a09ac2bf8349004e063425587f310ce0c82013c51504d615fc2c1939b0802009c04d8331122235fc6b749119ace1454135857f0b064e6c200839b004e35b41a4809b1b06244471a84771b612446198859d1ca6033448883209b630cc417c8b97176e36c4867828c9b630cc405381b506423a446d891589b07359c1a485e10a2a09ac2bf8583273610041cd83310c56190433b8e3523a6394c6c1828c9acf4e6c6b6851504d6160c2bf84010bc20cc4257862b1dba190433680270136161c6dc832102f2359a9cdc3490a2a09ac2bf924b9106433e15793469adb1454135857f0b06026c20080271ada433c15791f2a19f09ac28a857f0b0610041988d6d004e026c1468d831b730aec8f94d83835e0c826b6c51504d6160c20080271b0635b26c5c65b0bb9360e1988d7f814e03dc1464d6d86921454135857f0b06026c1988d6d1adf164c06c8353275935b630083310bc219dc7cd891106420aec9254911866206140da80d906ef0abc14643498a2a09ac2bf858301361784867891106ee09ac28a85830afe4e6c198809b0b0e18ac1a48401004e4ec41a3832102f2061406c82c5051a06d47b58d679ada359499d8d7e86ef1784867826b0a2a160c2bf939b06ee174404d8331016612c471f888307f60a3c905917923a62174293844d08410d2613585150b0615fc04d83ef0bc21004013839b0a5209ac198939b27620d1c190818501b216446dc855f0c061e4c3b28179219e161c1a4848d23b211546c1848b1b150d266b38d6f087235821a3c347069124469cd8331031a12ac3f983212416244474853b18b260d2c06c93ad830a0c82867c62b095e25321bbc09b06620c8c18e8185031a0d1c06c80270802433c1bb8882a7370cc405382c705194e4e0c684a4a70344548a885ab22b94df606680cb06b94dde156835ca6e30cf41b244718bde11c4324448988aa122299dc5ef0986115499d8648a6d719c423a92b6a167114c859532d88ea0bda891c35122460c7228ec44301b111fe28e847e88e34cb423847a38bca1e8a65ac5e90bd632d2852c2d70be21dc20b6c29502d942362f590a4891317dc244472da7561182244c14109111ab60fb80d88913423424444cb8d5a1cb426553378bde1154261933b0c993d3e16b8f4ea6170b5c2fb8770a5fb17bc2f88bcca5d7222c926d24d20c530562f785f11829284625d84bf14214b8e3359044a5bb0ad441452c786ce4afe97182e48d7f1bec35f4e89803a3a22846d08d08e14ad603780d8a26317e4898529f87460f5294cc123275949de294805d047546ce8d9860690df0ad40a6c66f10dd044e089814ca4eb17f4331526fa11a4692935cf5b090d49a693b921ea4cf493c23652618c3e0bd423c5257897e17b292ac455096e48ba925c1d506b94916017803308b541b6091906ca22300cc888496b8bd225ac90f472b82461f3a33cc6790e560eba920c5eb24d211b2912d2250c0d02e60e080eb017148f600e8033076d488e2299392a43317ac2f38cac9bdb12c40578deca42317c432551ff85ae17ac17851fd89b24562010c09700424602888c02f08b644428fbd1790639465e25f9236a32b03e48535191a13243a47c1911520ae44bc34dc2a305da0554071869a9b7317946dc518da6ae12dc7ad51878aca2bba8c0c31f064202648bc517d812e0264190517985ba0b7c01a5175812e02540e05009a012447a8b2c1c101d608328a7d28b083d44f6077844ca26319ac99b5123856a198a88fc66f0696199288dc39b080544462f0862f05ba14642ee46258ace1892887c4bf16624fba882c2d505c543f60bc831ea1ef4fb432550d9a4061562867c5e12089431e7a2833d27d943160bc848c89d710f427544078736101a846c75f0ecd419e335906699c70c9c671866f211942de02980b48ab7156c3044f6d89763db26d8c4c3097636c26dcc5e70bd236e23f2c5d9063906a616b811f0fca06a285ac11b0fc542ce22a8bf48d171a2c30250afa44a4cca856c33d113942a631f84af0332483a853c4b124cd3e2e7c58602a08b18bc82250a585ae1e2c90d50a3898636ba84fc1231e4936de25b8db6a12b007c958509181d602d24ebc12113ad423e2e085c50aa542361a587bea1174eb42315089803a37d2843c4bf0c91420e0c983530942173c332508188a24ed26a8c2310756354283fc2d70bea16fa83ec5310a560ecc92a451f8ede1d843ab85ef08a212fc28f507788a241ce9da87e2a0df12742ee4991824626427d5cfab235141b69d693c4a0cf17e4330506385ae0b8a3fac4ab06561fd24c9c3a71325417e1938eb2a09b171c3205043889e118281ec1251e4940e602a80b6a0470b5c8115029857e0a22792c5b91e49) (ReplayFast.packedGroup 6 0x10548dc54a183964a5a8fac0f70521455e07294129c3b17ac8fa4aad8bc23872536caad024629b250fc1251479285e31d85c722ae136a508ca11142e287aa4fc51b0afd5276876909d05da44ca804c1d703a240229fac34b1ece20a4193866f27e9526e28d858f0afd40a619b91a706ca09648145499a8c61572a4bc267064552562c78552a92703c410354918b1e419a405c3fd10154ed60ee93b4a91f17f42c785549e9b018403180671e990096019802b004a007419591f6a72b4e549c853ef89764fbaa46c63f05194ebe1c783f3275e0ebaa45c6e10736020291cc45124710c1e1a082db060d41be317906f241d08ce1358321063a176408a82330b051a8636f86a10085042e085810f0941522604c82b51dc5205e2198816a90f0e0471d548581ba01eaa41c2b504f51c2e8d383370e154fae33793ed0cc921fe9f5887ea90303e4285547f975251f62b08ba4825b247c096547b82060602a3cc153029508b61168272a8ef076c18c8eeea8eb120c0cc5473845a37ba9cad395058551c64298c76a8df00e403c546d83ba065a0f0c1e1029d51ae048808f1fb9359e01980311acd51a607a8088a8cf0cc45db54658a26159c2955463844a0ac4960546181e62aaa8b2c1d322c9517e0268132a8bb03c4106400d801a516e0098396a8b30ff48de5457894e134c2505455857209529f4c12327d1514e3158eb2a8a30ffc24f544f80ba4baa95cc40d2571505ea0b922aa89b14f429b91468f3f0a5c3cf544b84de098c571544983a2025c7715447840e08142568ed0a88b07440cb4eeb837e3baa1e7c061079d510e2a791caa88310ac1c983c6a87f0de41b786409cab073472a4dad8af236b2a1ec5150afd509ea1387208e7b1d4c39e543ba1d20bb48975439a1024caaa1ac0e300f550ce14e84c6a863146c8f4431f8bb60c7a8d9d3eb236547862e885cf031a498c19591e0a85f15fc12c91e2a85b0fbc2be542b8af2100aa13c70d06114d5e0bd9356a84704943f1542199c6127a184c2d906115076228846ea2ff0f6c8bf541b8e1a0c1a9c7d38f0c05506616d833705e1505e94e8792a3cb0ca48f25415a3d209ac3f24911816624429c9c4ab27253cb62bc8f2c827b0ca409e404381be010a47bc0eb11ed25ce3358972913b12ac44e52cd80c64b32456c15511594b8619792e0a8270f9401f80789dbf3b7c9955411858e0b1406c5299a78a0b6494c49738bf2198415d8972a80f17f42ca8662a80b0494995540388ea188aa00c05b076d499693293fda46a4caa9fdc663056a448c190811503314fe610193eca3eb47d43024897823e225a9fac38927e30abc9af53ed869e0d3406c52bfa57e46ca9f3d0571f06055484c53e585220a3c162827aa17f12ec9294eb5814e3ad235bd143213240347c190bf20ae1adc8ac53e38afe20842ae53e1812a026c20f5157812e026c252491992323e4c8ab8fa8a7ab173c2e8811880430cac06780d106ba00829e9c5310a56145c1db4c21867630829e6c33b13b14f2e0ea9220a793146411b852a9a7707448da4cd599aa34ea9e3c035031246029dcc0970132483a975c09b25d54ed60f1831e913b062c44e53b185520abc2bf53ad85fe44ba6d8c5150a5636c49cdc05d0a5124060228900a4ef087c13c42218bb2088493b538383b204440a5534d83b646d28dfc02f237d4bae1cd8034a52f03fc0a25291856609ea926c033005e4a5c370c6e101010e9e1d38400869314541a4524b8dfa0b8a8dbc2b704a134362f8929099ab343419b8cd4a3670cec1b3515787b23e628a6c2f902ed433e89791590c8e457268bc18709411a462f286912455322e68b8c8a96932c7459a8337169120fe41f9383160d3d0e5bf846d17313cce06680cb06b53b2663791529b730f741f48f7c9b6314542c193670a55167e066859e86930d242bf483f867a0d0458f4017802e20fa6c1c2b904a135fe2f291b288d717942354ce180ca50ba645cce10682322a6b7d151229a43a489791431f06457485f82a50a7a071c33e4d6d867619349a6830a98df455c323912c943b07040f291b4943302cc45f495d867625741854a1386760cf463749f1866e27c2508ca111432130c5094a17943a12dc50b4d6785c20e7a66bc05b026531fe66b834118fd345e19e833b18f131ee6598cf3234e34725dbc4af1db9247e086810f0bb924760f88f42922312c420f48c58956127a42ed32306763cca305c7cb26650d8e9268f44869314541b1852b046e14a402e858307360d2404d83310bc218ac30584ab118a190433b8911095614542f0862b0bf6164442e85dd006a043408a81c10942075c8e64911869214542c183630a5214ac02e82370c1612ac1cd88c50136167406a80d7006a062c471460b8736492c200436386c60d24293860b1c6a151c013862b0bc20cc433b8641096214542c184ab080200c411b83a711a1182e2ce8239046e0d2428a85830136035406b82af0c1612ac1ff803503161164471c4df0941182e198828d110614542c183ef004e18ac2008031074e182a3f9c33b1c09182e11b855f0bc20b842ee85e30fe6182c0df82868fe7220c11887f311c62e5c5db8d1716362e8425d92ea91c718143c986fb2646418c6398c7118f63b2463647f396022be457b8b031d922bca1a4c3630fe60d2244ec45909411fce44182af03f2)))) (q (q (ReplayFast.packedGroup 6 0x3a5c7e08433038a53f40478063265e1db429e81c306e20d74321858c8a8b3a5c7e084332a223ebc0e294fd011e04647da853d0f2d046608c8343805e094a08cc02f258614cc7de81191f96152c2a2891482ff3a5c7e095111f5e023c0e280fd29fa4c1c7e384691f924b340a98063265e1abc9b292ad06861bbc0bf49859d2e3f04a888faf011e071407e94fd260e3f1c2348fc9259a054c031932f0d5e4d949568ea31bfe1bbe0d083610ddd245674b8fc11f9a10cca888faf038a023c03194fd01fa00c40e195131f724754a319365265e3edc956876d060a060c241857f25163f0c48a858d1dc23f2208cd5111d2e05e42af81190572093a08cd3d5130a154c2eb8118aa3b0ab41598fb91f6e4754a12551b9f7a4c3c7db4d07aa223ebc01180290386341c07d8fbd0d560bb47da55198b56532aa21d4431f955456a8a807aaa2f50d4a8ac0050489000600087968d731ae43c055138556093a363c6c7261a085c1768244aa233eec0b0950f8386053a10dd1d50a7a086c7d985ab1a923f12a86d32901b1542e32c85dcaa13008c01481c301b60362a83c27b277a09d2a7ec293005e4b04a7e5503922a3f0aa7ec02300523ed415182971f7a23747dc52718cbe49c422c84e0a90f196c2bb85dca8f351e47d75037854a11a429e9036854f10a415392eca7233ef40e58faf038e3ec408881c302c2052a453c2af01b10a86150825c8d4f1ed47da42279f9a229c7dd4225a5121e020e1c2270386540c7e294fd1f820f94a7f41c3aa063f140e184272721070ea818fc52a0a521c1128fb5038653940e881d51e423ec47de808f05461a9aa82c0e5044d521e113853329fa3f040e1948707aa0efc1cc8fc31f7e024ca835487844a521c7da54fdaa0a53f2a83c03f079d5416a818fc5084a08947da94e503a2075c0ea8f211f623f247de80e508d205f2a81c0cb2a034c247e354878546521aa7fd3451f7d521e0ea8fbca723075c7e451d581c6089a567c0e32721089ea728f20844b08948ea8fcc844b035c960821d044a3edc11380cb03a207547d883251f7a3eec182948705162b3a8eacfc723aa3eeaa6fc433085e537c7e054fd83a63eba8eac0cb01ae47547dc85ab29f74c247e254f9a8c602447db54f784fa0b329c3c0f71f7121660b98fc68563108c1c783f284970f9c007c3d507323efa005c53300163f141588fb705563ee415c8fcd00c60a4c9c3876d0b1a035c32186471f9213ec26f400b85563ee415c94ea8013072c03182ed00124bb4983930d001e092a004c0090016216281bc24b0d7240daa65ce8b1f994e560a58fae9c530a549ca8e2926a50f2e3988ddd04ae3f04299854b07960f847e5527183c6197c2bc94cb09c105169388fb28023004400981450d72091aa7ac27d05950a7e048829f25d902fe05f80c1084a108c21384291f823f0c7e48fcd01360efc9f894db1f714dee0b1937aa5f70e7c97d54f38b663f2aa78c0f126523c84a71803d29cd53be0b78088a9db0e047dd54eb8b563f32a74c5ab1f89539e072807aa9cb03c4044816f1f75538e1ef83d71e423f1c69c8fbea11342248eb54e19b8e3f02a12c091284953767db92e71f61446e07382a5102f0f7c40b47c78816446a000c00100161f1aa6dc53303ae01bc2a885491f6a3f2c14b883929b63c7406c8fc501e23c841f494dd29bf371c7e154dd8126108c35354db8a923f2c2ca81d709be13ec2d98fc4a9b33eec0b081c3029d4f3629e838d08660f322a0c5470a81335666a8f9307be45ea66ac3d707b63e82645c33b164929266678d35066e34124fbc9f7190e0d0466e49f7867a0cec63a49f193ae27c44fb49d793ae27a2507cc8b19a926fe8d48cce86470ca419149bd9336283a4c5c98b137a294c0918a48937b047c0908bbc931726fc4c581251379345e2558d16a65b1d1c1f9413580b604d2717c5df060238ba556c99f135604944c44aa98bbe0be476b4a6f80ae2ab21e3c011078d276e30f932d0c410c8e19181db063926564ca8aa9024629a24ebd3cd13b5266e4cd89d714dd535e110823c98e70cec19e8c728d0f05543434d2382ea51a268ec115032d33ce6598cf3066e347267dccfb197a0cdc69152cba59611b27cac3df07ae3e52a6ac01d00660eea9b6c05b26d9259ea5d8966a9a7026c04c809706420c9431f85db094948ee8d4923b234d53462578ac890ff21fc44554cfa48612329d2c09b01324e924c2c5d10bb2154a4bfc97f297626123e1c32d064e1f0a74fce9f0b0153360aa904ea57f0b6495f46eb8abe0f8437554cb89be129c25254c98132025ca6254c78132025c1948320a98b0c9c19054958bfa146ca4a54c3806600c417054998a26526275dc28f05223aec47d546d8062115c8de946d093d2b263148ac8a97f0ca4a5f826723ed53060ba93b2a97f00d40ca9180a97b00c413582df1d1a0c8c0ca8400a977026404d8e8ca97309ac194813d051e03b405b54b39c0e52cc78854b7a6b61c62a53c3df07ca529a4eec4b524f5272e4e589dd024a2632a5ac1251459529ea538efea9670f7c77f53b98b9218f40158099003202549dc93a10f8552c624d91f8a95f03940718ebc8433084c10c82e2a95b17ac9c590629ceb017473a83baa95717842ef8572984705ec61154a9881a03bc22454a79de2017455654a58426528e14b8246a373) (ReplayFast.packedGroup 6 0xc474b8fc100263ec408a8117001210cc218842b084a3f347e48fc31f8a126c94585750bba19648e34009804600a40e1800901b24ca474b8fc100163ed4a718029004602f47e6800d1f924fc47dc94e51e421e7c29995111f5e53f403180c50012542402f800703963a2c7de40bd801202f47dc80c52a223ebc0058fb52a1253f474b8fc10a7a05f205ece971f82002c7da800d1f920024011802929ca3c74790911b1f890026062800b1f6a3a5c7e095111f5e53f405e814703063f3429e80091f7a0ab41598fb91f6e16ac9798fc50dce1cec9bf93cd1f8647147df4147818a002c7da800d1f923a5c7e095111f5e03f405d950523aa3f147dc8d07055e0aa40a38fcd1f6e1aec29e8224830703140058fb52a223ebca7e80fd05760ad47de8fb703960bb471140bd818a002c7da800d1f92004c7d895111f5e53f407e849b1f86024c0c181951f9a0aec7de81cb017906560098fb1001a3f2424d8fc3090603140058fb51d2e3f0429e88fe830703140068fc92a223ebc07e80bb2a0a47547e28fb91a0e051c35a8747030503160058fb5001a3f2474b8fc103863f1c062950523aa54247e28fb909ea341c15782a909b63f347db853d0f024ffc0c140c59d2e3f04a888faf1f8e002c7da800d1f92004c7d88023005203140e58fbd29ca04647908fcd032a3c747e2911b26be3ee210dc8591f75065627b80cd0dba47e41a6818b12dd03160058fb51d2e3f040ca8fbd018a0ab415982bb1f723edc7e68091042e14f49e140c58436017c0628fcc8437002c7da81951f7a3a5c7e0800d1f92086c0058fb500263ec4a888faf00c653f4a1283971f6e084c18c92e71f664d441b086f31f71086e299853d2995065674b8fc12a223ebc0058fb500c653f407e82ed032a086c7e6805f25da4b3434c930d02a609241e284c12a2a08fc7d94249a9fa002c3cb8fb4847f4c4c790421b832a002c7da8e971f8253f429e8797018b3a5c7e0800b1f6a14f42c3800d1f92004c7d88031004600a40e180910126217c7db8fc309364a2c06c80c50af63caa0cac00b1f6a00347e480131f623a5c7e080310386065404880931f6e3f0c15a849b25163f34270857b0a7a3cac42f419580163ed4a888faf00c653f4976930d032a3f3415a89d31f6d065674b8fc129fa14f4124400b868654447d7824f05563ee48ea82b71f7a072c005418380263ec474b8fc10906126c1f88fc28233197c36e400d805e00347da92c31f7a00347da95131f724754a888faf039a00bc129800b258100360068fb91d2e3f0408c8fcd0a7a060c74b8fc12a223ebc07e82a9055a3edc7de82ed0d7239520c1d5091d2e3f0408c8fcd0a7a00347dc95111f5e11a4a7e817d80123ef47dd8371268d04660068fb92a223ebc0e68e971f8211a40098fb129fa03f40e182af2a12017c177930702a60bb47de837501ee0d540c4820480bf004c7d88031005e02440498fb702323f0a006d1d52a223ebc0e68e971f8211a40098fb129fa00c4017800d0a7a14e47e68fcb00be02440498fb71f860ad408cc57904f60654945405faa223ebca7e81cd1f763a5c7e0846901fa0bbc98381531f8e0bb47de83732691003639c800d0799004e74b8fc12a223ebc03194fd011e071408c8fb506d63ee410d91d50a66004c7e4846908621ac439d945b0799004e0be8fbd00520dac7dc805f0046070c0098fcd02f23a5c7e080310036197c0c1842b1f8636b411f418380263f340be8fbd0cbe00a41b58fb900be008c0e191d501b254447d781c5011e018ca7e80fd26ca4ab41af83030306120c062417d86d63ee408c8fb52a223ebc176817c86d7004c7e680230052070c1578e1684373ee48ea95111f5e0714a7e808f00c60e149b292f502323ed410d8fbb05da3ef402f836b1f6e04647da821729fa070c9a9830306e60d521b5ce971f8254447d781c302f2004c7e68fb900be086c08c8fb505da3ef47dd836b1f9211a4014802301b247540e294fd011e018c1c286b10e3a4d9495680fd00620fdc32184d1090612147e1857925150fde0e1859f06be15e4181950286d700a401180d90062006c32f939710ce0d7c1b5917924e2483a1c2d5111f5e04647da821b05da3ef47dc805f00263f340bc8e971f8200c400d80230052070c218842b01b23f247e1865f272e15e411fc35f22f20e1210dcfb900be3a5c7e080230052070c10d8fb902fa3ef48ea80131f9a54447d781c5011e3a5c7e094fd01fa4c1c234817f9d163f220bec05f23aa004c7e681191f6a54447d781c5011e3a5c7e0806329fa00bc0e1823f26ca05f44c2817f0e8e11a47db83031f923f1c13d85791f860e4c1fb848309ee136a11fce971f82008c01481c304371094a86405fa3aa004c7e681191f6a54447d781c51d2e3f04a7e80fd0062070c15d82b51f7a3edc17683050d8e26140c184310856120c7e48fc32516164c270401382323ed4a888faf038a3a5c7e094fd0a7a10cc009805f1f7247542a282ed2a3a3ef202fc0131d2e3f0408c8fb52a223ebc0e280fd03860aa41568fb71f7a085c18282ed206e1e3c2a28fc91f8e1b7ca8292ad1f8a08fc0c14013aa123a5c7e0843302323ed429e95111f5e0714047806329fa4cbc35892890e7615142c68fb90436017c7908013000a0f340a092788b1b54447d781191f6a15147dd82ed1f7a)) (q (ReplayFast.packedGroup 6 0x50f2061c307263e09743628180817f079c0d9814f27a902d6135858280df0ff42c1406b816a0334077922904e9004e15d936280131044203400593ae27c419e834113d5000e00080ed04fe4d62000c003000203dc7dc82991f7a0a547db829b1f9a0a5c7da80c32a223ebca728f21000a3f040048695079611a47e381191f91002600080f71f7200147e0800305323ef414b8fb529e20512002c003052a3edc14d8fcd052e37747da40038002032400180bf2651000e001800502a638447dd40058002004c03786950dd254447d781c51f62000c0028fb500d63ee406d80cd29ca3c8400481c302fe3edc0a3814482ff4de40fb92e6828f08547144013800600147da80130002036ca728f2100c2051c93c40138002033400481c31c1e38340488093011e3edc7e18fb1063246d424a943f06a900160008005265203dc7dc80031f760dcc7e38153269253ca002c003000a0dcc7dd400580d63ee400195111f5e0004a728f21002600140e68fc9265205fc7e0911b10ce3f320bfc0012a223ebc99481cd1f92000c2d985ab03065462037c0012652036ca728f21282601fc7df94e3268a3f02002c06b1f7254447d7800101b6539479080610e8a4bb493c8ce10d2a4c34002807f048e0f140bf406b81ee0002009c091011e5372001c001270e000406d94e51e420184a888faf1f7a072c03592ed261a1d1434a806f1f7e000c7da82ed27ee1e5ca8b80130a6601cc01191cb1f81000ea728f210006051e01e8fb3043a0004060c0cd2581000ea888faf1f7a072ca728f2100c2000406d806b0e8a1a540378fbf019a4ca404180031f6501be00094e51e4200fc994406baa223ebc7de94f91f6a0bb441a400789ee52c2001d4e51e42000406d807b29e23f041f494428003000ca808fc5000e3f0403780012a223ebc0e581c5039a3ef47d88fc9012e3a44a75403f807e0f94a73400381823f0c04980071f8201ac037800100063ed414b91d50386077ca1281472a35077e003817f9f8214cc1e9414780d600040018fb5052e539479091d500c200240e183970f2e0014176947924f1030600394e080d73f1c0358fc9084e53ea035d4df1f9a03040038fc100024754a6d83d2800f001c009c1471f89001e00080031f6a0a5ca728f2123aa070c88d83df084a3f3433d853300263edc04c82b501b201ac7d7817f0f6201843a292ed079e001c34a930d000a01fc0a0824482ff072c0bf8fbc8027000c7da94e51e42000414b842523aa0f7c33d853322363f3400480131f7a0aec10d817f1f5e077c04b8fb103923f249bd8fc682ff07340bf421b80063ed410b8091084a539479083df00020a5c8ea80610012070c3a292ed000e1a54986807f048a054c0a093948027000c7da821701221094a728f2107be000414b91d500c200240e180130e8a4bb434a930d00fe09140a982ed2729004e0e5823e8007000400182b91f9a5404a74400f82c6052a001c06d0386004a000cfb900023f2c00780031f6a153c3da40039f72003c03781c311f63eec0a38fc51f72003c037800300023f2c0e18fb725e64c3411280d90136086c43042259f6e0244a8294e51e42018415782ad1f9a3ef49c882a68437150c2a4858510c9035605e894d0899003ea808fc10006070c7e280d51f86086c7db809911f61aac7da822500d63ebca728f21044e19f4151800e844f072c007421b9f82000ca728f211f8a03547e1822704923ed414e821b0cfa08fea6c8fae844f03547e18fc11f8a089c5558fb4844f000ca728f211a561ccc97a82171c760a847e640d581aa3f12112c1c30ffe23ea06ac1c301361aac7da8fc101aa089a10dc42529ca3c84a8280611f760dc47de939105da0a7c986878081ab0a94a728f212a0a205a011c3df29cd003e1ba8fbc8007000c7da853329da38ec7e6853d1f820efc0078fc51d52472c05e841e801f53b471d8fcd00063ed429e8fc10a660efc7e194e51e42003c217803f07ca4eba006c213007a3b1ca7340038a661ed2000c0010a661a9c0008839038614dc29c8fcd1f820abc95a40019f76000400180d526e5000ea728f2100da3ed40378fc100d600347d781c31f7a0a8c7e381cb044a4fdc21281531f763f141c093028003086c7e688390abe539479081c3047e09247da8557054a23ec06c8fb700060ab49798fbd25661a54011807f02a6543c7d781cb05da537c0004023a9ca008c79042499072070c355423f8d4e086c7e6883929ca3c840e182a511f603647db800325e64acc34a823f1f8210cc112423fa9ca3c8412594e51e4201ec01f800e844b0f8433d421b9072070c4534195855253da0c1cfcb0a923f320bec5150a5d051e7e3814381f24c22062c399070502f622484ad0899003610d800d1f5e20e48ea8fb92a0a3f140e1807100061e1c7e083e101b602f47158fc908d227e205ed1d529da3ee2006d1d51f7254147e281c302a63f1ca76930280073c848ea8fb92a0a3f1406d82af05560aa47e68fb51f6e14dc97986e70e76000c7e0800d07260e347e18fbf08163f1c02fc505088d000e790951123aa3ee4a828fc503863ebc7dd83810006054c9818fc6800747547dc82ab1f6a0ab47de82ed055e3f3429b82a91f6e4bcc95986950dc6481c05d8143000601f4011c3e729fd004e41c80d8801b0f841e4400b81f6229a004ce0f1c1a) (q (ReplayFast.packedGroup 6 0x3a2c18c94589d170ff403785810a363a2a8cdd27b1016175c8bfc4a907fa01bca3b84a2a2ef371ca4c516b802e3a8ca2880348aeb129c26985d70b9a127c2ba90a2a29f0cac94951278bba27b600b89eca237005c26987bd10de428a884c163029d43d62d48364899711a426550a98b1e50c2851c4d325f142862548640a1130d442c98662a10f13dc83340c984b2032274ed11f0b9e129ca1045d58b1e3a720cbc4a907fa49ec25185d508b2065a841d25b09d941ce00b87f524c6099c75150378632066a7fdc0171c5609ac05a85810bb20c8c0054ddb81ee376a355c0fb0d553f8e09290729f9b124c3df4fcb85ae41b27e4d17321ea14e48b54c4d85ae31327e3c33101660a4205dc0bb00f13f1633692748d1f1a3c90f4fc3a87642627e0c5fb0c453cae2c78f2a8a234f642eb927a8a1f143c2884eb99d7242827dfc62f04d64a0419085c90bb2078c320865523d110be193834b22fa10ba7dec17b23193e8e9f683848147028c7d1917f23113eee2f385eb162d219e2be8583056a08b2051c0a310ce3e727dcce391ecd3ede6e3927e9f6b146410e852a9f673a440c1857c9f632b0481e8d9a9f5f169c2d991269c03025c7004fad8a123b5a7d3c79b26653e5695e80809e7b14fc1dd4f3b88c6049417340c1843a013c0604f21811a024c7f14ee18bba3b1e24b83a69d7f0ca418e48978bd2225a75cd16f08d2459a75ac06708664ba2270c4e109b53ab631685dd1d47116422b80349d2f45742d5911489c3138433686629d27013c1204e5f8a2a292652484d090df19b43a1886f0a151bd637a81350a5d015602a824084bb085c14e825c9cab148c134857e9c8753347bc4e2b865209ac14647ed81321fb2704c08f1c112a3e0ed83171a391e7e1ef879e81ab03ec75680d51c7527e6065844c93af27e44eb8a8e9b9b428c6e647cb8f96180a714c34b1c470c9c18e4e17a35246c47a240c18182475a708d19b0b524482707c66327e21992706c091011a3fea6ffc26b287937c67ec8e049bbb02cc8a74d83a43e1cf41f54d2b87fa3c52693c3430ab92a560bc8a949a0f15c43d242f185e20d9a670c5711d5d33560b08208997b490c2454c81a7623afa626c5eb286d2abe25a84e6955703c496b4a95a84e0d9a548c4b510fd2a1e19b82db258d2a160ea824e94170254145435b85760d6a4dec36714164cca4cdc99b137a2abc08f8c4e94db05840e989f093a305ec09289d09493164478a4a17981e29c40928c6c941b2a140928cb293f32a1c4ebc9d713f22a52504d21d026927e61a08a7293ef037475c49f1a90208124f5c0eb040927569ed87ce933326645368121023e31324ccca0d133204944ea49d786760cdc54243f581be0fd24e8d3fd0aad26566f886d0930b33c4a118a8c92df09ec14546978af6177203bc69700ed245612b8251057250f2173d3ab05cd23fe4fb8a48833b067425248a78682494a44bc5eb0bca32f2437c0f9002521ae2f7908690cf0f747ca43f987f251b2119c329046521960eb8e2a90c30cbc75a474781ae1d1a373c5c50dcd216607d844c8b6f19cc2db41df895a077a41ac0f3211120ce0b58d26801f074c0074817a5564c6a3ffc51b291d1ec631594668f2f0374a37478f819e285a3c3c03929090086016802083b30234a35419f83b2067a2acc62b0c52172c2e985970ab218b49098e5b01011e0607791b88ef30d449fd477386564f1a3b6c32d27c91d862fd8e5e8e8f0d344374741894e42a2010c01900411ce626b90828e6708f4120821f2919016602c92588773015c1cd841107711bbe0ed930e828f33540a391768dd344248a046e78b9a17642e9929e8dc70adc12a46df88a23cf236ec4bf27e519e625f887e8933176c2e7911f09321dea288c5110cf10e1633783848d8f0c6c7d391788d8b4cd48d646bf843e520a35dc7410ef10af62fd8f0527ae0af429f46b98b560da2358c44d0d5f032c26f46a785b64eda33ec4ad159119ee2c483588cbf16941b245b78bf64ada2cfc5e10c811636090868f24bd16162f7845108de1d8479d4147828e4612231c12508c5155e09281a48a8b10f48d1454389520fe41d8841e89eb163c78a44d18b0615f4260c2b50b39126e0489318890f016c1dd444981ee08321d1d4c30745111e0a08156845f09c41174385870a1992178d25105e110be1a58385223d10b628685b710d615fa203c06f0bae51621fbc7cb24550f3e19d9324879b11442f4938e8797047c0918a90879303dca23406b8a2a01bc0be88d5043e0154141806a872f152ca2a43858cde0e249f88662833b065c0ce81dd093d0dae02d8f5307750d7e0708039106634aa1a1c3a324050a9e15b8ea6854700bc019923d20fa0eea150c9950542048409289d08543282408f8c48853f015c749429b884212a4945841a853319d476a42758bfa1992127ce430cc9092e216931c8493016402a81c0848f075410580cd06a90916194826b297a009c7d640b780a602da0abc11f02ae1afc3f1423f94263202113c4e70ee6121a112c583254a0a3a10dcba50ac62d520efc5c10b9625320e5c319099d070e1358329051d06ce14582910c7e0ca4796841c80db026c03682b901b1060e04d935c8303425c82a81551f0105fe6c1857e828f33541f28f98828b0cbc193819682330b5c44b40ed824a4f6c23140c98b0e) (ReplayFast.packedGroup 6 0x507e8a1941f1f0549a687183df21cd460e2ce857ea2f7371c2a4927ea1af0ad413950d58afe160404d89ec9f27460c8bd83e91f253d767ae90d707be435287dc3b5028d2ec65ce8b7924d22ec27b2cf6521f60f7c87f5147884210126dcc0cd01ae081a375c03b00720002051c6eb014524de67e8cdf07ae33a2422cdb9228d1ba63748937108a3e02708ce11234244942d59198a28f3e1c8aa83df228d509e0a08b8aa7fb4ff489d5425961a05045b851618ace20c249bc93707ae3dea463c8c722a545268a490ef0a7245829fecf8307b6450a097c05b090e00c4097539f8c5a12ac2cf5241831600d24abc957163135ce15c86629a43306453f903d1955346e52d812517f9255e4ab8ae299f30d047024caf813202549cf495795fe0b5c4ab85eb207250dc521812516f5255e2f590391a3618143c9879b0df61c9c4ab931d15fd255e4ab89e783ea279a4abcd1b16f635e46b985eb207218143c986fb195e1e6c39387990ede1d4c386833115fe52b411890292482348467c8dab12ae4ff2690c451284a487a68dc9e71a42346c0fa8d2e9a3717ac81c86031a2a02cc36f8d1aa483114c9209425a11a0eac286852ea8431f3ca0dc46d282b046c8625413813202541475411846252b29dbc0cd2a0d42d64088efd052141fe22a907e9e73134c79c4cafa16a2bfa4f3d3b713ce2bfc84f8caea76f26dc57f90390bd6180c3c986fb1e9e2dea7b1c527115127ce7e38ddb2371263e1478f6305210f2e4c783cb13e529862e78742939b22a49498a18932327344c88a60831f0f148a340298052063a839c92920e5453e31690a0854700ac151507d8d8e41f281bc1db206d3c86255914e8fcb0ca43f243f989520fe2432c0f910c91b1e28b93b68d13023c790404b80961a2212dc6350522096c147404b8036214c31a86330c5e18b4025804d1a7502fe0dd80be862b0c5436349db8ce2276a9ffc629290d1de606b8778857b159c15e41198bd60462151c01d05454bae1f494a6a51f4a3ca3951f7a98e4baa8bed17d23ed349e2e78d26a4f30d4c1a89278a69319b42698a85950a1d0a7d7c34b269138467d78e10a18b0eac86253fd8956453c05684e7096a41ca9fdc56114814fe62fe910ea7ef28fc81e8b76a7eb0b5c7c753f38bd217ac65c465583b619529c7c5eb0bce33228c3d32320c631d267bccff096e33da8c0c1932302128c2ed93b4a303064c252418f865200c400d91f72302098c0c780d893d3048c4f44b49907e2d2281cd1870c293e5e9c782889f1f0494845494181d60a32375c6eb12823e3c1f18f969b7336e47c083e12281370e07790389b6f36dc6e153f1a8361e9a9eac5e50c95461e9ea85130abe461c2b2852b04623eac58453ed867a2d729f5c5e10cf94f960988000a7c72c747d58b02a7b720fc32553d7894e06729eac6010a114f360929080a78f11fc2aa53c38662167a9e0c5e90bce31529dbc3b10a514eae2008e8ca72f144c9eb839921b148b6257867524594e562b08afca72315845a24f3b81ee0b3230ac5650c2916f62de845c902f205c040417f84ae05fa2dec45308a231442de845308a23cec558435b83b60d6a9c7d039051908862ec82210a5549a69348b86a70f2aac0bb537f894e19026e6cdcd1b75287e50f8b74902f503440b529da53a1e9a02ac28900aa0a3214fc419053e10729bdc5e50976489288dc1ff0025443e253911a8b2b165406c45ad8b5a168488742e788a20494173845ea6f30ca4a0a413d86e204f2928c4b124a14dce2d785a1218d4d960f09098a6c70ffc2be50c5896243129afc59101b1494e9298f14a6bb28cc5848aef26b3269c2238b4ea6a703ac81c5031a06212329a8d1cd05154d262cc8662a67f07fc06c51df819a477a99ac185258d4cbe0fb81e723f21fb40c694c49c1f19bc1ba8e0e9a7734ec0e05329a3f2199298ed06304623d2a437c5f910de419a353c33727821a9a98cc3fd09e93d2e7a58fc6a61f0afc7e34a1d866202cc50e51b9866246e2983c24f2607075433243d187a20a228b2d38322c9349e2eb85db1a4d26464e689909f671de410180d89d3b134c74e4017802e3eca3f6c0170fd9380600b8e009f47005c7d14ead802e3ab2751c0171d4510be00b842e90df005c4374059802e0162707c0171c1d4bee00b93f48ddf005c3774385802e0e12363c0170d8d060e00b81828547005c151447f802e11fa96ac01725a94be600b92faa5eb005ca27400b802e002a009c01700251ab600b86aca5d7005ca5f52e9802e4faa966c017291147de00b91f6a58f005ca0852b7802e4fb295ac01727f13b8e00b8ee2a55b005ca2452ab802e4fc23b9c0170ee5247600b891ca527005c9754347802e0d1a28ec0170a3945e600b9178a303005c8c0507d802e41f2496c017125923ee00b88faa513005c9875279802e4cfa46ec01711b9473600b91cca3e7005c8f94f1d802e3c72748c0171d21097e00b825e81b3005c06c4035802e00d24e6c1250242273293ac9ed23d149c625b86c4a4b7134c93d5259824a50e2929cdc70ab93bbe77784a2a4a3005c05988a928920702921c36504b20afc44142b384f6520c1598662a18b0cc4059891103820fbc86251d58a364f8a8e2c32f0962514a8dcc0b3051d46c600b81f71f45468ea4a921509e93efe1948fbe8fcb09ac3f280b49d17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe0f980bea18329d48b54e8b9d16466a06ac39501a91e7e212879e8dbb17bc36e4315812e0c52803c26b04661efa7e2c2d705b22c127b9d3f715f53da62c78fc49c23427c6ab4d9ba13e366a6cbc4010169357ea028d569aab01dc5b34ca584d64cd4a624c078b0e4de25ddc32f27520e2254dd4c3132529d604b809b094529461978cf2941f0cc49cf49e78b0e50b24acc91f0de91f566a594830ab90c362f0852b0ba61902064c4771c2101de0648ca1207203240be83ab00ee283c65293330f261d4c64b846d193501de186862b00ee180425589e70faa25649e149e780ee0324255817d075618ac2f0832f0c8219bc6528c97282e32623eacbc901932dac064817d20720eac2f589e70c09032656a87d5019201dc198939f0c022562064c07715aa12ac81c85eb0c0a009c2f0920b0191279e3c98753299903263c9870d164603245b747d580ee279c186cad500ee12bc31585e1066253444a6834904ca52ec8f942db85b60c32064c7d501920c1a4fbc43d26f525663d2943b13ee19da396c1250b722564301407780ee328403b8d5b0e5a40e42f586050f261beca11807714851cb603b8afe88c70494396942280ef29440be8077075640e42318f2b192e29d40768c6a88c71824231879294a3304403bc07715e217ac81c860502fa1e643b787930ea61bec1d58a51243e508c54c4a519aaa3da469e44638ea6118a03bd0390c021e942b8817d243a48f41d5851500ee178433a8af114a20cb479594a705c208946cb82590bd618143c987530e1a1bec5dd942308da2a6a5ddcd5f060e339a528d0390bd618143c9875302fa0eac23145ff9ee6508a231cbeb14a2118c5dd422f83d607f497b407792ae1e94300817d00ee0ec428a822f1c7e52ec2f08a09180e18ac1fe93d900de09a401a8ea3237a045475685410bfd301e300903912ae05f43d2822f00ee282444b86030f2246bc3c987530e1a0eac28a83b727b63d0a504d43b13ef52242b843b7865209ac11242358c560ff49ec806f04d200d475191bd24f60454a854107a96e27da03bc1070c02255c1178c0702fa3cac1ab83ab0f4a52ec81c889714120be4a1d86030f261d4c11a912f08ee0edc028805700ed08d6645921f047d01de9d690cd21be413c0a9804704263de4803823501ba01da1dbd21d247a0edc75190c0a257204477e828a9b2744ac89683df1ef1041e603895702fa08bc79586010f4a145431585e1247a48741708d93020e151c904927e9e5752e402b81c2980f255c3d28515298e45eca3c8f2a941f1e9430085710a2a5212117c95702fa0eac3d2851520721804a63943b29b2522456a83b107664f642c38547045e283c1ac8c0716fd08be28a94bb0bc245e41178eaca9b3255c0be83ab207218243c9875329b2536c56b422f85ba08baa6dc46d08c62bdaa6cca3b08da28daa66cb5f08da2d8a5e3c0f11df1293e5278bc728462ee2a65c3fd09a1531e4ab94bf8f4a18042b85363a6be4d8a117c7a5287608ba083c5ff020d529e33a8a10a7b717944ab883f27b6161c2bf93d904b252fc183830b294e28b2a5fcb2508da2ca2a53c17b16214eb623e93ac980f1a3c6035499894e1282893c62b224d364e3158d92a8d7028c5aa4d938a2a364a13cd46b04f152562b8852aa91f163ca1e52f7a976521a4e9c9d325ee0972a45cb5512330f5448c52538a36494aa44c5150bfa163c92954878b260362727c5fd0b1e17547278662a90b17f42c7947909ea48542ae54078cde0d34a0354798b1e518ca4f547784b20fbc74652838bfa163c94184f4a7af19bc2fe858f0baa198c1a784daa5074a0c9054aa3a7ae2a8c22a8aa4a8e70ff425494590946175c32993d8a7af114c2288ab09f6b094ca1d8fb4a13b4f5c8874687a21a416c84e90ed1f0e1a1c899528389223cda92dc747269d37762588ddc9dc319b42c7949f0baa3f1413292828fff496c3ff4d978bfa18a428d85d51dc213d243dd24710f5364e083852e9b1336246c993571b2d51be1d9852e859f0b3c33351b792e616626b9c5830afa164c9a7425184a246dc6b9546d89ee4c1a941c4d506a9021604292830cc551ae1398def01ae164c27086689c7315fc2c085210801345e71c81e10cc91a160cd81db03ba199203bc68500ed0e7e26b8d16804700f40114107873e041aa2dc659080215f29eec47b22b54d8e86a809913da4d8c01a53af887a4eba9ebc5cf1de6515a92dc821293533262b08cc88aeb134c2ba925b22fe29829bfc4b50b0e1442878c31d06ba0c740ed920e941f322c11f868f141d3db63578eee9e070f148a1400586ae0012509c9ed1426026486a4da59e06369267dc5370a6a43c2679c62d27b93366066859c9427165c4f6857701a23db211fccfb047e0d045098cd8991733cc63fcc8b18fd35d62c190d70af935066ba8d40a2df18ac3204a118c5a4dfa002c00509b228448b750c187fe4f5a849c1cd21813db62ce90d49b9b0fec2c14db79b9a3db46db4e439c86424a8a3c6330c5a18ac040948b228d51461fd8e8c8c3318648ad42ab855608a2a27c4f1273a3e4aa24c0310775511e21e8b64a23b3ddc89083df2239510ea0380d89f53510c5a94f939f26511c1f183e51f51511e7d083e72331509e4dc9427163527f621e89fca88712fc5ae543ba8c60e5ca1e5269a4d23d7a7e0c6731f81) (ReplayFast.packedGroup 6 0x2e441fe8b66844f2e6c5c284bf0bde089c5d48b67126e21ac92b8ba70b0e2e9478a83ef07fa2e4422a926b0b4e3e2a49bcba9170a1ea43ca91ac90e72e145cd87ab0ede12fc273422796ce2e6c5c28b77174e53ac5d584bf09620cc4a298b43044e1d448d7886b264a0f3c2c3833526f22cb2113c0b308a2487c1d588d512222e441f7822682332a9c6558119188d1e86439935e8d9726445a6461b81e253ba2acd3ed1611155687d8b548743546c541438b98b2314c22991ad0f261d4c3b2925f282a487a176ce170b4a4dc2129c5731f59052625f8b3110d5050e00f91470486052400f91470c5218ac018803304a60bb42cb85591cb615240409293126e050c68042ed84a6052400f91470c5a174c2e5862b006200cc1c5940d1baa484c9498dc90aba337c1ec82ec8717007c8a382530c5218bc66d92731a1618b42e985cb0c56484c2ae85a905db2f543d08d0084a7052400f91470c5a18ac018803326c237d496192c119b632345ef808101ae0ae498083ef24264a4c9138d0b1b9224dc66f8c7700ce10cca5481c71e1a320a0a4c01f228e18b4314838b006200cc2aa814926c2094c1cb8df525864b042a78cd31cda14cc6858cdb1f2a035c67480910b564c049138cfd1d6a31dc8e38c4a8293090c314862b0c5e00c40198cd10742396ca4186cb17be334c9138c77060a052463482ed19890e8612185d30b9618a4315862f1a16186c2ae83a124e749f404045558ba6172c314862b17aa49cc2ac8d0b0aaa186a939cdf52582336c15c85a91a15451e314862f1022475c07a9273228d47b68f691f0a8a30cbc2f086290cde4702a01c671280518962fd86248b234da40e043478a2a38fc194826b23d251448be91791ca60d1c2c84f2b8bf6540a1dbc515004e09ac0be83b700de3caaa70c5130ace17ec86c80830572480c78254638462355296dc027200d365e7678d969f6f527ca3192529d433edc7824c29a6fa3a82610cc21185149e611c823700691bae37580788e5f45e419243af9372268c3e5899e871b1a8c397838d075d1a8610986a1294547ee31c82cb269623ec14742a7872e0a9a8c0c05d00ae263a878c09501361072826c3290cde0d2c65290069cbf41341fe891129c1202e3d683ce89f30cac255862d07fa49e440591810b8e175c27c91fa9baf3a3472f934e9b1712fc96d886a86470ca431785e11d1614546ff826b1c7e14848be917905764a0419190f11bae362aa8fc675237554761d19202a37717848dd551b824a32c2443c7930f221d948d78886aa3315241e95517a07a2d32398d423169910c621186a4862f0c5c97f43c78d661cc42348431078e0982922d245240954566bd8c9d067a344aa89c1d503ae3d9aa88cf6710521354a43550f89ee5114a4c458589861612153c829054e419aa78d4f1038154369a58448a893006ca24499393261002a85cb1302822e0aa84c2ad105151563719455105142ee583814116791a9e5848b3716421a9c5a74f559eaa42f41ef90ba9f0b4d148a148c7918e3e12a2ec6390c6e07040e8945caa0f12ac4715505a1c610c48755355a4424d5414655038ace188224dc217053a126aa80c28f1bb60a4250ec0310166150c50e54fba49e53ea8dbd1b720cd53fe26d8660a9fb10f49e854fb82fa263aa7cd3c9006a08e483e524f8a3208dc297494192823e5a857c4bb249e1f3a21cc4390b4642baa7bc62d09523daaa79c999090204c483854f183a21122a76c12518c153ae2ef86290cd6470aa74c51529954fc69f8864aa9cb18ac91654e3875608c40be54e18a2a05f41fe8d72a9bf125c26d54dd8a2a460a0cec4a907fa0672a6dc3ab1d5d53662c394cd8a2a4f62968c4bb25a1531e25f92d0a9731b9c8e58528a5a3139496885ec82ff08740bf4ac39586318c0928d9ca96f4a4c20e54898506107aa17c3ff09a11dc616c85ef02f6115499d93570b0e1d9c3b587710e261434a175235a46a06aaa42c3ab11a951e60928b7ca8e717bc5c349dd889e2772a1dc5871a5504260849164861305ec18447d781f21f5a1fdc3fb122150b621e86dca53b4a7443554179b8e4d1420f53f7a4f64f6403794590d5e07743f653efa6be15fa9edc01321a94eb6134909aa75303d4210539384ce00929bfc019005a0eec9f04a0b8132282a72bc4b1015e395a911c269237147ee8fd857d0b0602a43f651b5a6b61e1a860d04d0656488a826c4b10c560cac860904d24f143060c69472a13712ac44e90c0a1273d848da507ba136424c83d509b838a072484d537b99ae23529a8c56b1dad32966528e2aa14f03d48534ec18b963b0293cc3fd2725488e25883fd1016460426f516989620ff40c384a29d9f00cc7674d1b9a361dca879c23d1aa940760bd92229fe73fcc29e901c8de345a429e90f281630ca413581c3016202ac290809522f249e48be425d8de2097299ac0b10775448e7a2937f111543c613590f09a3709c48be494f8cea0c9c256916f0b8217243bd9123223e080c4a749e79632346c6264887a7de279c4434e8b87fa02d43f285d71d150d1e13591e525e20d1a928ccef28462a2a2c8c26b2862164487851b1806206628cdc07722f72a7461e8d631cb2355a770d0a91dc145d67928b0ca2d724b49a84dcd86624942290c5211b9944b619691b090cf18ac43350cda2ea247250ec4b11439)) (q (ReplayFast.packedGroup 6 0xa44569402387c6054c02190e102023d7c86e8feb086e16ac2d990ef21da031487192690a8642140aa9041025e149c011454382a64db436590408087054c1f1804307ca02247af404380863d7c7f585430d461c622a1c5431ebd170e00790848087054c021455d8852109c87792ab21d5010e1f1808880474374865802326b6010a1f1c0cb019a47347f580f11ebe0f8c8da87188a871a643c3453182ba421227ec5ab21dd008e7af802321950f8e07c90e709fa14c487683e30a8514c627e951909fa43bc2988543a68a4382298c0f921ce0f947af80f30b56437227ec0f901e249a2278c66b0bf2419c753866289c3177c971445b8b0e3a82219d26d237e116a1fdc3fb0f49107e2fa833d0b1243da1fdc3fd1bad0fd62f091c0818f02cc46a825f07fa18b49ec8e550b02175c2ec85c50b9a0994a2c80c725f20a421cad20b274607dc0f385c5290e4f621c1c1c1068b09647ab430d831a09ac3fa43058b8a4f6213fcfc7057e3b7a12fc18b08b2516212ed0c115c5096e1988291051202b49d6424b84624c3a0e3cfc70d7e220a0b6c5fb0c3d039e51b8af3023e26aa014c5310f4a4f2400485e102da0cb4320941301ce105c83e82c70eda3aac014416d8a5617343d282f712ae18845d94129a5121fb427040fba8163d02073c641082e0a42060c153020d01162ce92f70b3100262e98e3f000a0024363852b0a52011453584151022336c67e85b317a9011631a804523ae3bf406686e505190116316862b2516205a004c6330c5a18ac31780050182352c004823704fa149c14192912906107c210871707de484c21b8d491b924b9466f947119b6320c6858433008a1cd41fa40098182001442987e70c6a174c29783b1216a51c4004940f05210026317862b1a96334403280990c5a0024055841504fe020467a8cfd19b6108c07382970b56342c1c18e9119d2340c1c9824b03923422060c5d30c6a18b431580c1051e14bc14480090d51030631a86330c5a174c2e5862b000a149c9f0812901820a3420f8421072a484c07d8d491a1633a406c86ab28e2334c1568cd10aba2f7c29e830525910306293862d0c520014060928d1a92471c0408cdf28e2334c67a8d03257a0e3c1258cd104ba1d2a060c0ab000a29ac319852727c21064060825b102218b4315921325ca0fbca388cd319b633f46e492c519a2342c212821700262f7c18281c702d903060028a6b061a030412f430d8b0e18b431586330a4e106490980050ba6172c2ae868084bf170c66d425b868a03046854129825200c40ea86e0825318cc29393e1028649e2063c4b11432097c24f40058a86001479188a8800b1784186825b0c561454307891f018e04a42a18c7709fa4c4c0d6810f28b20fec258833122de009c205852724061864a75860d000a13c4353461985ee47ac33b84f10bfa1862307c3fb0a2a38fca5d9279244600d21fdc3b107f50c362a1825b004e0c3450e8c8c861b0cc425880b30382074412d94bb0a8618ac28a8e3f0bc245bc01380c7061a19dc11a8d3b25fe067c01781170bba17f4328864f122a223c48e945d089211ec17d91908a87096ca5d85e10662031ca68834904ca47ca186c331096202cc0e0825b297618ac2f0916f004e145406394eb0f62238c4f98111022e062c08a8aab0bba183c306817727ce001212dc0c7016612c4198825b03ca0c346f688a9117e43c41d88543038227cc11b92790312331232bd3471105150e12d830d11520ec425890f10252238a186c25b03e207d4226425b816612c419885e104b60c340198031003e150c4e691d10c5e2442186c25b01660cc42f0830d23a24abc370430d816622fc12d8ded096243c418644fd818e27ca186c1f903d20cc42f091ab19e613f444e907324f23aea12dc0c7016612c419885e111d631dc12d862923823234945830d1bda21949e494f91d46062c44e839f0382195c224820d021a4edc44148659152031c29389f2861b031c25888eb10ca22741864c8d818e00c400f83b1232a083406b81331b9924460998d3a84b731dc48886c704b531de50c80f91919096e25888eb11c6096c9454911818e3c8c7b189f291c7031c186d27913e5096e364889c818f02cc258833118ee031c186825b047208dc293891103e607dc0f392c701b2220c1318cc50382238c018813291c70cc425880b318ee031c12d8239046e0c34293891103ce4b1c44181f701b2098c66281c103f6178490580351bba043c4714cc5a126150c92043798c5e3ca4913425b896202cc7e383310bc207cc76885d304b64934297802f19ae0702186c0c718ee02cc258833127921b1ca7c8cc500361db418683790ee5031e04d80c703f63232662c1e703ee1b1ca7c81fb04724f2463b84b10bc2482c646928b1d46062ca834c8d889a286263bc4b10bc218aca5d8ed103ee079c441826501b131a6a0286f9247e4c148ec947723c5312e9d88f968feb3efc3fa4b318662029c8fa4a95952a046c99586f90df64c1439092431d0d2a5625880b306622a540e04991a9b2192a18ac32d23ca09ac9bc82330a42174419092f125d2474c18a47e5865a09ac9bc87e50466338c66c91d31f2d24de08f92350fd521ce2f094e48ee34b2c85f45a78952171c2eb920b2995089e5cd8227147e2e14439886b24ae2e9c2c38ba51e2a50c45968afb0ee2) (q (ReplayFast.packedGroup 6 0x44691587930eca1d4c2f288b5066202cc0888c59018e23542c383ab08d6277422e4111a672114ca0d410f821a2f0c61e8aff188e043c8548e8b18324f0462c91a92672114c3c9811b040e1f22087c10d188e30f457f810f178604c4059838b0262097c9bd410f821a311c4e7810f14ce1634629410f821a30f457f8bc309620cc405981c103a2043c0888c2d072a1ecc69d4111984a391460c410f9f8e46e407b88fa821b044409781bb023204340f4810e823304bc0888119021e055408d87c9042a289c84f8d9c842b0fdc91582310f261c340894119837604bc088821504c20464503426183760444097826b237208c47d58caa842b427c7928a2702361f24745922b14361e4c22982078ea61d94862845c83d302c41188fab13c6427c65541bb9b36288a086c155023604343e441559ca245d2086c111025e0b64086823105c61c0c3cd8137a0721822086c4b10662232c0898fc70e1e1c3415f87950e420da4303810d0bc6383a097c9c3213e2fe2089c4b1066202cc1c191b8822338444ff410f93de427c678410d985a346484f89f4820716bc70e40fd815a0a32072c4ad1db9038671a9465057a01749ce40cf82f64c7a05dc4ab061902969c181e10226128203ec4ad095e466a03cd1f300cf134c85182bb0e85018612a85fd0451017e1ea94c3253d010633787b68047008c0204049a202467429e91888087440c29c918a804751348a4400f8b122eb2003c00721ce0f8c98490e8800f001c872800f21c20e3c0208f5f004603941f286d6801f4d140074041a1d20f8c067400f801e074c88490e8801f438c1f190850086012423490eb21d205c438a81a11bf23fac00780408093001c87290e3072610ac02f804880a70c649484049800e43948719085072610ac0218053208203fc033809300460f8ca5090df25ae432c02383f30e9219fc10a892d21b5010e84290e3000e4394029904100463d7c01d804300c20124a20406180a6410484280ff000e439487183930856008c9348ddf21d6098402fd32d0d69010e0308f5f210a438c23490eb21d2010c6ef92688087014c820803b000e439487183930856008c02f90e701ca01e4021869480bf438c00390e500461d3402f8483082a0fc47f587490d321e5a030c05320823d7c01d908501fe001c87290e30856008c870885b022243ac03090e70e9a120c1f887490d3201f2030c00721ca008c8ab86950e520ac202fc4f707c6112a024c7370e76481c34e80bb252d001e87483e3000e3fac024840d00bd0126873810321d2043c21290e9014a008c07090e100923d7c8ab86950d661a64072806107c6098487584f72962060c85c8293011e071497640a580a6410407e80ff0b8501260038feb21d205c46fc400781c243a40299041000e42e40d18041001e01246e3885a8093014c87480e12082001c85c81a30082003c7af90e100920432007c17128d1001e04690e900a64104011800f210a03fc00390eb039a04bc95682931b8e438ca82846905de037406f8f5f21ba05c4052412fa1d2003c842800721d6014c82080ff01c2438401190e702060f5c212811184c211a435e873b1d31038687480532082008c9548feb1b8e438c09790e7008203840d190b91a723d7c93486eb0d2a003c84283c7000e43aa007c111001d04be1f1820e8207371c8714041a1d2439c07080532082010401181031ebe3884993410fa10a058c37641039a72439c04e802321c223347af810f07ae438c8748dc70836040c0b889fc821f439c8708023119a3d7c0299041008243a408790e3020605c423c410f871a2402086c0230f19040e9a290e921c2138c87383e309ee43ac21381551ebe033e0b88088816f455c730843080a743a4086810f00a602dc8708399280212b4a0b40b7821a04dc08783e310663d7c0dd8423019d014e0868137086e04341f1812f016e12b408780531b8e1062029c1e9025e014c0878399026a472c0818f3c83d304341f1812f016e12b485b8e831d0a141c143410f87c604344198f5f09c6438c0f490e724d210940728441021e1d3a0f4c505021906ee08684e302ab008c8ab8e610d4904be0978165034204340d681e903f642e429881550a0a43a20aacf5f01ba018404690e7037605542128423019e438a0ddcf5f01ba1a7c9934155838a008c35984c90e8a37ec98b8293067e0c0c1aa90de826f1414873412f836e3faa087cf5f0046389a086d28721d1040e087810d07323a0c742854c8203158451240cf9b8e4392011d0e90046439c28283e30899010e39483f28047008c0a98df90046033c0219040819f054c7af8155025d010e0a9871a80473fac09b81d12172010c1af90851ebe0554820810303aa437c01180cf0aba018c0708153026206840f389531bb6436a021c04321c2054c1f18100826f43a402190e100460d7c842815307c63a0c74293b31ebe05548208137040a11240dc81bb1c9504de0a9804321c20d7c84293b31ebe0554820805b040e07ec09b420780460e1c1af90851d060f8c0a9804321c24ecc7af815520823a14970820686bf054c376402382a6008c097c6ed2109008e01181a11fd60f8c0a9804321c204047af803901c2055482081b9025e43b41f48eb129cd04be09790dd018a13f2097cf5f1fd610dc8719269025e121c2b6839b0a660d7c872412f8a4e) (ReplayFast.packedGroup 6 0x2cdc77485b11cba2d3a036caef16aa0e34519806d16a20b245a58ad316b202c45a682bb16410b265198aef04622d3458482d705910e361c68b4a87372c845a7925916990c4e2f5833d06250e361c68b55000a2b4a1c6cb5b1466545c5774315a8ca03862b394e10d8e0382189d0390d150bee9b589da859f0b7402a42c985ce2d3a15bc515297602d401392f5064652f214ac7cb165509d618a87e484bb0cb41a592da849f05eca67929482231d4c3b28110846b163ca4d90a904ca13c2102c0050645075657f85871bfd043e2fd8567272e14b2020c58f0bfa010408740efa45203bc46a41cf87f208d20d8c5e12415060e0c184f482ef05541db4165801e2ed20a5cdf901124ecc9d4410ba0aa187483840dba9c214fa065c12516e9008e3de80231e72134c336827500da4fe488d847c80db008c9fc84a70cda01b423a85fd26920bdc2ef8f2b1f362b7a03ccff3205d019e77f83db1de1008e3de802300ce06b4a2b85cf00f1019e25384d30046042c036866d00ce2a1484e85cf2a1d019e0118067094e134c08581650f7a19b439c80db0b9e173424f94570196142ca4092ad06a2199ca4387c70f3a1bd42b5948a8197032c01140db8046443c065c1690261019e25384d30f7a21bc23a81308047019c01180cb09a63d9c036866d0cce1d0c2e7945703a21ef4a4389571ba5032e01184d30e86173ca2b92ef0cda199c253849f0f0a3d9c033806d019a07fc07882fb04aa0e6a011c067019601b426984a703aa008c06680db03fe07e407c80f101d63a0480c814b02ee0f4c8db8b550aea0ed42b680a282ef01b426984a709c6120c17d81b12146173c2e6849f28ae0efc9738f4d15be47a44ab825d1332023482a9047209640d482c905320ba10a40bb41b18b3238ac56f4177852a073426540238f7a004c0ea8067019601b426984a72146173c2e6849f28ae4b9c0bb82b706a2008c10281cf15be15fc441828b1d9e100a011d0a30b9e515c97784a709a6127c1df85cd20ce019c03681f5288a06c40b7857f12ae2ebc2b48022836306c4282914c83632d542b49449014505de3de80d881971ef446e80f709a619b40bb406780da134c33684a70c5a019c07b80cb0b3e0ca49a081778cce0abc1e340cb85920b3a033c5e100da134c33684a700ce128c24f81d10b9e199412783131421019e03684d30cda129c03390672146199c1df85cf28ae4bbc973943d019606c44ab866d05f20e942828176836307d433681710a164ab41a8944500364722065c4d300ce01b433686672146173ca2b92e7287a075431680cb01e208140d891bb212a100a065c06d09a619b4033866703aa428c2e7945720ce0bec973943d12ae4bbc253862d019614144f893e7278627220e7c1af13d5032e269806720ce129c336847d0a15019e2f0806d0f7a134c33684a70c5a1e1403391f30b3215d428a83ff07aa19041d080a5078e032c06d948101f203c407581cf0bf23d9c127889106263e6c30e8f4d20f60e344c583f0871f0f2c52f41cf894e02947a684d301b615d403687bd0c86138c24182fb07c601dc1189385000e0fcc4c581551d020a842b08de50f261bec1c781810fa2390c21381cf099a126c38e8ff71292442a1f9d03520b207341f8d055208e4164213849a87c701b417d84a7014a2664a139034878f1ef42698e0100262984a2b43a183fe07b497b406780da134c33684a70c5a033406b897300ce164c2e785cd12ae0efca2b92ef07424f0c10282f9074a14143e393870a5d0e9628581711a9e15c442243a189a625cc2c9806d12ae2b92036c7bd09a619b425392b51ece01b471e850a873715aca3f868680db134c0fd84a71d3a07bc777866d0f7a4ad4333820301b21d0c2e79457288a006c77985c1055e01b410080a50c5a1414a1492b123210e66a439274872b49bc92a438f933e4c8ca5689d8871b0bdca2a80068717407425d8f5a82db159c0b64387895a3e6a1c1c5f908f90d7e50b82e8868b4e6c295430d861a49b41ea433f8742307219cc5e90f950c361ea91cb06190c76373852e861b0e9429742ef8a2e14ba15ec28126cd0aee0bd8c68856319042e4831c84c308c4173425d93324f92116c121023e304a0d3c17b09ce069c25c84bd06ce0da419c8f0e821f17842c794070bfa043a103c5e11299055628a80b5046e08e4a5e83ff006901ae72f806a825f18b42f0800504ba48b44ab411988a6221a087c629291e2084693822c8207040c56f810d183232ac65c8e5914fe46b405986df03ea331a081c155021e17ac30387930f361bec393820705da04bc57d85eb0c0e1e6c393895715be39447d582310162046419b810306c9081e6168d1928462a4a0ddc33d26e626f20aac10f15be02cc4ab85eb0c0e1e4c3a987650376311c0888154837717ac303879b0e4e1e4c38686fb0166255c7288fab263a046c1188113038633720aacc5318b2521490f410f821a07cc087812f0bd62bec56f810d0c0e39447d58fb10f2608c438680b10232055410085eb0c0e1e4c3b28e51037607a60928a3e83772a9c6c28b7526ae36320aac66f065a4c64254914f07fa169c25285c5068a160a097cc631586394208cccf1024a2a32087cadf021a0804113410d821a2f0c086810f187904462299420821f043c0868aff188e318c91587930ea604443e4925f18a5)))) (q (q (ReplayFast.packedGroup 6 0x48bc4cf40cb81ce3f0457e80cb01ce3f046ac81250196120c0738fc103e62a7a065c48301ce3f040f984710402032a238ce031f82039c24181f30996138c23844cb958e04946d040cb81962af2238c48303e611c407386730c4617347e08e03097e132c0928ac5299647f2265cfc101ce2de2241c0e70ce6188c2e58fc10bbe0a8424191c523863032241c0e71f8235640918a0088e3039c7e08d871f82039c62a812502462acc0f98a1481cf11c45b884711c062dfc2c4848308e2068407382011b162dd2241c4cb090611c451b448388e207ec0f98b75097e26aca128482899711c47018b7e897b1b8c3da838888e312f4091812508e2380c4dd81f3148d12f62388e03160511c623884cb03f628ac09084bc899711c409184bd8402036a238c47115ea048c0928471097a28e2241d36522b111c6238849b15f111c624186730c46178c092811d024e048c23884bd83e6036a238c2d7147a162422884bf24ae106c94e84710f4e018c3c5880d0a1d120e25e8ae90996120c586812514f2133424d8a7c899b120c5748b0d024a048c100898c8907132c25e81fb099a329c2418b74899b07ec0f984cb15d212f409189df09362782265cae91f8232b40928123150207cc4f244bd9c06307c5068e03183e07cc4f48cb2893716246c544838836323a22dc1430dc1112e28082068893158466481411b6904060808a20888319b426a930288730abca844431835a04c2213c6e905910e2e9918b2a853f0e2c14f84311b7e05ec8c685a326750e2e14f8431084e10a46e98e671a6653dc605429f88820a7c1c585fb08622d5421e81490b0e3eda1c5c439086236f45aa8d99087a0e2a14fc4410bbe109c315843103420c0c32184e309520ff422494cb0bae17642e6927b0d5e113414f444987fa12a42ef862b0a3617ec9fb85db053e11344fc8f6c8883109c3158439086210a432184e3175e146c22084a907fa34ac9fb85870b8e173c2ed829f086e0522220c429097e11043d388a719991106214876526ae370221cc43108362d52218c42708820d0421484bf09c610c421e841b029213942c387750df61d949ab8439089253347508cc288932bfca029323046251946cf44398eca1bec21c8aff280a368a21cd4cd18ba50146c44431884e11041a08429097e17bc21887a724ae19242c38c950a2a53342bf927f04b2371c648817b26ae1dac38991e3186e3c1461a4431884e110419d84290df61d949ab8439280a10c221cc76526ae109c2208429060610e46104441897e4b7a21ccc37186653dc5dc44319a22350c6a394f717c9109e2188e67084d10c62188e671a2510c60d080b1097e10f427287750df6357c61e44278862068421384391a1e10f40a4845b1a2910e621385fb0ace138c3399261106110c621484bf09c6350427287750df63104a028d5c885312fc2d68438884f109c2148d3f24ae1e9c37d8c31280a34f2214c427097e10f420d84e50eea1bec61f94051ab1109e54f841b152d109628a857f29ba336462544238312148482289ed22fa19542bf43fb8a2a0fec2b394ca881b0cc48b743f98bd61e54087d0390c0903862898567280e0384296810f05464b02102c34704ba08121d7c34124210c060738121024628aa06dc0db1365063e25793c281b70fe42f0818f0cda26a425680db1f36267206dc0db060226e44d682c91352267c2b285e913460ebca048231155a27cc4ce418f831e0c064db83f9133e036c4dc82c90aca21cc4c4872d1355063e4dd80db13720b242b289ad0602103421189b50ae20f4c0c7442381b626e44d089a51c2e39142c389a328622672206c9571371036e4d483f901b626ec01189af095a26ac2f086290ce2267c4ce94671f362ab44ea89a281b726a416489ad1356036c2b389b507a60f144ce83f9095a052c674946702622ab4835861d20a5036e20686c701b510364d682c90c8626d4a5c83c50ac616248c985970a2a532c2c289ae87f30fe44d48989135626b42068425136a0b244d5840d136226dc28a8422884b519471a8231075637644cf4423887a4f4420d84b5096e26ec7b3917f135d0fe61fc89a8883710f4a63440d9352267c4dc89ab207a26241fcc00513390fde5208b1727ea2de21f9c7dd0fc50976337825c82ef52ec0bb412f878e04ba07ec33101f90de6316837887e318bc82f43e3838a51ea1e3c4f921810c5e0ed8316874b141ca3643a18b9a516a1cdc1fb265d0e3628d8a12834b047c0d242c995de2d3c1648b2100da0e6c4d3406d96aa0e845a98b4f05922c84036838d16ba07cc7338b36871b01b41c684b116950e361c6866b0c520e9403643a180da0e3433884af07422d743148b55074b4f0c56943a185922c84577806d03ea07ec4d38b37257e048c5a6439ba5322d32164c2c9071a01b43358b4b065618bc1fa8b54859321045698b4b16b20d1c5aa406d80da2d740588b3714662c242ac8aef169a508c37c86fb235e1c8432f8f4481630e3457780b1169a0b2423a8b4f134e3f2c58442c9969e01b45ae8b5314662bbc5a681250bde3ea492f87510ea646bc3ba8f7081630e349ae85b716ae2d3c5848a3315de01b45ae858901622d4c43587a70df61cc2058c20126b901b60368aef071a17e451980b1085e0e6a058c06d15de28cc1c682f526b22c22036cb4d15de2c240368b531466) (ReplayFast.packedGroup 6 0x1d943ba84892542251a244c4b708aa0bd433983f10ed61c4c3f8846f0daa1d9c3af808f0126023478091f10756122442f925d03e62032244c5df1c6a207c822893087f70fc43b3875f1156227c45284b71ce20fec459446f87e21d9c3af88e911da239425b8e7111e20fee795885e87e3023c04991d9234a24e21cdc1a512ea25844a884550116023c049848d15f21dac38987f116560e6c46c85f925f6447c17a84b509121fba1cdc97911b225442f8808f01261154261848f0ece1d543af846f12362dd41e2921f10be0eac71a896c834b0694434839b0ce6177c1fd83f114a212a440743fb87e212a44508921011e023409291f10da21d5492f892487370e6c43a94f711cd0e6e33985df07362944417808f011a1fc438886d323e215321cdc943124253dc1fd888c80f3217c046809100f212647f48fed0f0a14d47fa407990be0e6c046809120021e1403c4499811a14dc29c901f0af238321cdc093011a39f47f741a5811e02340d288b9073623e43f887110da6126441291f1128912664be832f0cde4e7a1cdc66f069612644ad8543104a4784931839b0cc5150e45c808f011a25140928fa523e1069641785f9011e024c2a185690a8a069409888bd223e0fc40658493092240fa0d2c5430fee1514047808d0fe21c4436991f1034a1f822a2c7f7011e02340a9855d0a8915a63fb808f011a24dc2ae87c10a8b15a43f888e9024a47c492385448ad3023c04687110da647c4423455d8bf2023c049842f223e0fc417a8493092204c43f08125207d156643c84e110e9153640794f70ff515162fc82f5085e23a492f88ec8a87177c3378a508a63469c3c1941884b7096c13280a709ae0362296c4bf0bca1c22291c4a924151486256945280e701cc16440d18132026c0688e9e8a2f113445444f1803213c2283d17d23620c8227ec2fd225913e69ba829089d700cc27544f1805652ec26644eb8a4613aa111c241044613ae134848289a700d48bc9496899b0904a0944838802160a12acbfd213e271a124c6370c720922116d39315c5056e17e838482af075c06c406d83ae524a026c0cd0899012e025804d05ea036c03681310602055c0ad8a2d145628f451b8141246e465c81d84b51f72291a0adc06d009a0bd406d804b060204c40ad8447161a4f1494c906d0eb22c1416a86d5064e0dcc87e81a482b7056c06d4157809a0bd406d804b060204c4036815702b72ba40a086ed2075055e02682f500da012c0ab813101b60c0471b815b095a3dac5668fcb01b5056e036804d05ea012c0ab80db278a1d6438183010fc62c2a0abc0db146e5094586815715e5039e2f985f7162d012e025804d05ea036c0368af116163f2c5af404b865e013417a84b11d66340402593b3214e4ac2036c04d05ea19cc5b080e7065e2e1403683f481cf2e1402682f5026228e457a80db16e22c3c339816d01ce056c6dc825481cf19cc0b6804d05ea04c451c8b6115ea036c5b88123095a039a0adc1230fc61c04360815702b60dcc45640e7809a0bd41648e371ed6052c1f88f411f8a3e3c1ed830d20d5032e4e5822d14ee048c52e406d850a3402026c0e715d201340738af4809b01b4164804d01ce032c4cf841b04022be2065c0e7009a032c7e082c915ea054c0a083c507a642ac99e906a81cf13ac03684d3098619cc8f38fc10ada039c8e5848327661334036804d0196157c70187e30dfe1be434691af1c0a33e419a84f1086e507c16444f18b1216d415f8389064e0cb490b8bdb29d22f72269c6731f82039c8e5848323ce4ecc266804d00da16242af8b4f283e10dc26986ff0df21a348d785b51c0a33e415f833507120c9c1968bd889d7013403685ed0f4e1bec269c4cd01961f8a266c0cb009a039c2418fc12396133458481fb0262260c58744cd9f82039c8e5804d099a3c0c58444cd9f82472c1d5804d01962d3c7818cb709d6329a241c0e7178e19cc16480e71f82472c10086230b961334241941e899b0b24026806d15ba106c56c406d899a039c02680cb1f82380c8e584d300da13c427c8f031b6513e633980cb099a039c269806d09e2188c2e5843d22a211144fc84130fae3aca278cb4f01b6050484c933d20ad01b626980e70756013433991e70abe380c0368ba3171a10f42a286bb09d9134e06581fb040204c482b44cd9c062c72265c32d071209f471140e78ce6479c7e080e70ad9089e1138baa88e32eac1138ade81cf380c7e084711556039a238c2c907a64ff2073c17d02ca165c8ae404d9f82039c5ce84cd0ce6380c7e080cb01ce11c4265804d0c4617342e88c93169e13c419a834109a63392278d2cf1a8913367e084cd170d134e1938e23071203dc0ca852e899b10f47018fc10196039c238804d285a052419a858722a21ac4867404d9ba2353421e915120ae0f4c9fe804d2391132e7e08ba4890711142098f6a88e33f041d580e71c062e745d881df887a0b22073c0e701963f0433986230bbe11c40ef8c9f17de0cb4a5383f31ad5077e0738fc10ce6188c0ef8c0317a208047e589c488e335640ef8bfa81cf039c7e08c4881cf3f0462a80cb1f82380c63280e7200a2be2073c6731f82188c2e780cb1c06319460d80e7040229a460d899f0262050446b903b096a12fc26192ef15f2526462d40e788a2032c0fd8af9097e497c3a8875b03e6)) (q (ReplayFast.packedGroup 6 0xbac80b8fd708d22132018c5df0126023404881af00b2014c08480311ffa1a2403c8f6720ce25cc9a68317005e045c9ff827a80f306bc0188689011a024c0488ffd00a601e48098f330ddd01e60498031011a06bc03c902500b2014c084812b204101e60d7808d012600c4029868906b6404c02c819f1fae0424810838d08d2405c9a280791c6a36da03cc08d012602442608ffc806304240298059035e177c0468091006238540ec8079018e17e4a758f67062e264a063c33103b20ddc046809106b63fe432b8091011a07640cf8fd11ffe48547068469071901e6084805320ce0d5c04681af0122400c08490671ffe014c02c812b1ff100c6084805300b206bc0468f2d20ce00c42fd835710be0efc12b80c70a86067c03c40318212014c02c8f2d20ce177c0189221018e4bfc1bd846f0c561a5a063c10920ce014c02c81af011e02347f28fe702563f7a018c10900a601647969067035e0cc4047808d006212c49e581d11fca3f9c0e08fdf0c8e046c06340798386062a018c10920ce014c02c81af242a1004018815d033e4d340c5820d00f2242a106c55d1269070e1c6808d0256407c2348fda8317023480a90111fa611a44a8895f0976252a0aec10920ce014c02c81af011e02347f28fe702560d5c7ef412b8c8e0e344bc84b712d104260298059035e023c0468091021207740f186891fba3cb441484d88213016426d405380b206bc08484e100a61374095405389c20cc402984b1011e023404881851fba070413581e51ea64a2a095c1af00b20424270833100a612c4047808d012204ac7ee8fe5038209ac1318dad24263f9c7f0835d02ba3f7c7e7864708d2257a095c10909c204ac18c9377110504ae9c98189035e016408484e100a604ac066944b23724bd428b412b831206bc0848331255a273472b950080a7022c049808d012222fc7fe86891ff6099c13180530b36404c81291cf2042191c4c341098212024c04681af012204ac7fe4109821204ae1358932821301640d781d9030a04ac084893282570c5c31785df080a264c71585f926ed04260e1802726f21f7c6cb4059835e016405d808b031a023c048808d1fba098c084808b1e420634344808f012202347ee8263123a3d4c201410989c2247436484ab06620634790889d09424d0c2ed829111ba4ef2063c8fd07f622ea02cc05929d600140d78109030e04ac198808b0126023404883fd018e22fc9668ffc82570164002897a8213023c04680910d123f741fe8dad27963f9c7ef89810c8e1914047809111ea35b448940598662177c02c866b19e501660d7808f011a024448180591fba4f2c2c28fde80f331cc4bc40599266062c25581af0116083406686af00f2175c46280590af604aa03cc20d0d5e03340c581af01160424462805907fe022c0d784ab025650ac066862d166249e41a183bf02fe15b403c43438bbe17ec114876082570cc4147828d268653c202cc8c507fe18b425583310bbe4334095909b09f209a472a91d300b20a3a084c331035e061c9aa84ab0c5a022c049808d0122173c2ed849d1ffa404c81082691d460e341a18109025643321a1c5df012602347eb84690686405a1c6c90712be0cec476420d811606bc255838d003e061c198820d02560f3c29e85770afd14f6198808d0122146c42f858d051e0a341ea8e0d20064e2429e8fe88b1b12ac198857784ca43321e7c093011a02443d083cf1ffa15dc26843cf9b5a474c146438d8316061c198838d079e00d427c82691caa4ec43d09182879f062c1c6818700664d8ca17420d830e083202cc5fb00b106be1e7866b035e1f9c1a9c5df1dd50b7e940826b05be0c841a983988aeb1fc445d456991c21fc444d43cf81660f3c49a8569125615760478093012215744814569866206bc05380ad0166022c499928104d60b7c9ed8320879f15a405985751206023c048893511ce4a5438987ad079e24922c2c9350676239a2bac0bb126515a6059892a8abb239c4938cbd2529151605182c8835315140d4454d804610122a2c7b106f2519a2a1cff1205a14f480d446f9e52424a1bcc093011a024431687e708de38541bc8e1e88df4a6c3f341a9811a02440d487e726424a6c70a41a983522eda1cdc16d15bd06a60fa81a8872b21c42f88d6c83530cac423886d0f8a048c1fd88748007000c0fd81a886f33d841bc41a9800621a40d4882f0932012c23a839508de0e6a1cac08f011a1fec3e283951101126642987e688df12b47b5439b811e023440787db124a0e5643d91f08353000c434804b08ea023c04688a50fc2204c0d488c8834b04844cf4169a3b21d8c8f84003834a0e6c434800302d211bc3f0846f012624e41ca88c8891311e4025446f88de267c04988ab072a2252237c093011e47643b587130ece1d5491886730bbe1cac09287f10fa61eec82287da82d305a44a543fba50a1fc20b4c0030fd222bc49e93c50eb21c0c7a788d28007022c047808d05ea0fec457893d00064bec47787f10e221b4c8f88963124e514440d4003809624f448b894b05ea19cc2ef808d012225a426c84bf0a3e249c38887ab0fe24c944778335064e41141c4816910360494001904887f70bd433985df011e02341f8876b0daa1c4c1fd87f108de122449c91f1124a411440c448981160bd433983f10ed61c4c3f8846f25f6) (q (ReplayFast.packedGroup 6 0x41341359007298a06d415840e58f26031c0018791235e1c3404580e511b625ec4c085eb02aa23c4135812f02560cd465280b3126104ae3258e05025505560478091061d04be40f87930d9e023c04688b323e224fa095c587293e217a072c0c70f2246bc04580e50b0e04ac57f889511760ebc44c8205114104ae06387930e1a1fc4095800500b2009c499412b8f261b3c047808d02561f64411412b8f2601e437d808b040a0edc0aa8231220a091203cc70d0fe21b3c047808d00f1042613582050849039608480c70f261c34072812a8213145443140e58f261c343f886cf011e023408480e523e223a48f489428257023c0488aff112a22ec6ff830f11310426002805923d224ca072c8231bfe201a063c08f00061e4c3b2870d0d9e024c046888d10e2031c03b886d10fa1fc48f891d910ea1fec0978884818f1e4c37d823120c621b2042c62b06f101e640391f111d1016600288e68063226c43b88c10006255c045890f00620fe438785690646240a018c003011e0244013800511c2031c03b4003800620aa009c8af23b22292001c0310026023c049808d000622bc40088a508a640c2001c059000600c403c893d16ea0fc43b191dc80f3023c04691f100f21b444699233284501e60478093011a05a202cc0310026023c049881b102647643b392330315000e047809300061b443669233247e02140188013103622bc49e81250fc6234a001c0310026023c046800300f2206c45791f11279000e0098003011e02344048059113501e600987f7011e024c03c8085a3b2123422a893880f3211c3b5871300f221a42ef808f011a02448f88895234e2264194867d114101e60188013011e024c046807912d204ac413407980f20394042803116ea25840478093011a47643b586d523e22be2072c0850062000c0478093011a0394484810923b21dac36a91f111350426001890481cb042404281a9033e24e40d4819f011e024c04891d908a61dac12786d502ba03920d4c8690ce200c449e81a9095a249a0d4c03110d2177c7cd88ef115e04941fd419f811e024c24787690f56130c22a8091049e222c99b933b066a161c9bc88bc81cb21a40098499011e0234072819f23e222820cfc86900261264072892082bb0ca4476410980620424047809312ca123c4aa410992f61dac38988690ce2004c24c8003011e0244489929511ea0ca48dd8932810b004c41181090ed20212084c0310026042440d40858026201403c881d00062024018886909321c443d580851e8a0ca4135858701ca38e2084c08f0126123c40c40798062004c00181091012209c40d807910090426018808f012602340848969025740c422a895e821300c4047809302124774366923f091622bc49e81251e0e234a084c0310006023c049808d11362424245876b0daa0162018c031025622ec09588690026000c011880111362be48ee86d30e4a47bc084412b8006023c046815d033e04ac48291f1024a2652095c15d10d206a4335819f0256177c00191dd0da21b4c919872520c6508c1b4836704620afc19a8f6711d20ca47cd88f7052106a60cf815d0062477436892332846251a0cfc15d1192477409286d10eaa497c467415d80261fda095c013025620040ae881283172014831881904621d54228930b243e14341d5852f103d05763f8870f0eaa004c04780911cd62064118921f0756207c0be882282570574047808d0316008c57c812b16e9062e018808f011a251c0c587110da647c445d418b806215d20aec03110d2023c04891dd0d9a4c143f8830b066a22ec084d1dd0daa1dfc029caaf1ecd00c600980030062014c084880902ba3a2c470829f120d05760848003120504ae8f687f08213023c048810923ba1b349829295235e00c408b8e8b224622f208bc8e702ee24c2084c03100260424745880e8213004c0298807010a2064389880a80a721a42ef80130006023c04680531012242c33884a71f36238444d87f10e221b4c02cd1f11209014e01888690026126402c83291d16014c49540598062004c0018109100e23b444c85ef022e0cf402c411791ce023c04688e923e21b3447891af13210426018810900261fdc0478091252a1c4c3d687110da602348f8892122462322084c08f01224a5438987ad0fe6217c01888ab0bde2574a1d88a0818f08c473540858026000c0478091100e4a544044031800600c4009808f011a024441188f512264a5438886d30fb22bfa018c0311265014e2538edc8063000c48988690952004c24c83291dba00c4029882312e2477436686d50da646bc3bf87250c921ae427440538be2237a018c4a910d2004c24c83291dba25c425f8954802721a400181a90026014c01883030ab1014e42a80311076014c4278871112601e619e808f0126122c99890be80a7004c0188ae3078e21e2009c0310026014c047809110ee21d41ca889280b3230419d88bc80a700c40098889112612fc44040138116014c7b390671d02004a029c05900a600c433585df00f218a477581d880f319ac2fc85df010a15e441481e329be4a3a02cc05329623d9c4b981db06a9014e01880530cd618a41a940538cd617e42ef8093011a02447fe8689010a014c7b38829099e20b443340538cd617e4046809301223ff404286890c52177c6f7928f0456072c8109491253e) (ReplayFast.packedGroup 6 0x60118601207201dca288131090200043d2899720f1000603b9451004605a41d9866f0c52178485084a9241600042e787c321220dbc3328497002604fa000c60102d214940368000814b09cc13b802f033901b62fe8570800301dc2f0866f0c5242842ee836f00ee5144011860102d2120425485e10cde3b54052920b0cca135c68e91bd08220bf4098806d13164f9c00081071e8105a62f080770cde180431490a1004614bc2e6838d06de19940f0936f00ee14bc2e6866f0a261464a2881310c0209447e180cb02d10e36011847a8717418c9918c6a86f7049c728435b86b63f221bcc01f24da1b1c9e94043808614dc29a90f886372a3c18d8fcc834f1bec0ae87530d9e069c5388c6d0e5a303a0d3d323182629740d38c16864752ec1914377a16a2044a7d41a7834e11b21b6caf5096e2bda1b4cb17168a2e1c597823120c61be498287050bee14c21aec33d1c150d6e67d86f086ab0cac76e40b58a2a02d21a9c32b1a350d0e2b385fb13b50c862fc92611bd50c661a29366862f120c5f8430fa8de01da05ac3290c5e178413580b5040a41bc4c9430b99ce1cb45444207895a00241034305847238fc03b43038bc22562175d21d247a0b82001c0030d050b6e001850e8563000c3a2401580060052154c0030de50a56a1e8572841f33642cb859d041e292213ac305229d099e927817d2521098630e86e8848b2e445c08adb16222bdc5cc86290cd6063c51d81eb16e5083662d8cc31572363c0f5d3cd2845078e7cc861d1f39077657b8b990bf24dac4d78b911732038458882c917020b5c2fb814116e611449f4875d08e60f145c941d9809644c20e5cfcb253231c20e1c7930df605720e0cabb207a36420cdc2310c0a1e4c37d93231516066c677414d8ba238a43a385fd069619bc2cc8667276a05320dac66f265101e61a58079215209d2089c1130d263d2a0d7d323295a31c20d4c329200d067e6b08c9b13f63f2c6a9419b824a0ba465a938a832b2a6c200419384c205f2034c06923ad062e1eb82c882d311ec82b415589f23a4a0a2c36d058e13c495b412f83320514063c5fd107217e4063812b025e055413a8b01171629145be81252872497c63c8e490eb10556063812b0b82148c2fc8d7c825f20e433785f90b9e2eec1cf92c68257170406385231aaa08c42fc85fd0bc6181c3c986fb02564e54831808a8257170406385231aaa08c409585e3003604bc0aa85f905fa19bc08f8aff0f9633b20aec38b15f105562fe866f0ba24ef48f28e230926098c2cc8666825f031c2e085231aaa08c409585f900360bf433785fd0bc61744a3f8ecf025e4ef471191f70326124c027866707aa4b340b98554825f30f43e58cea8257170433786290c81031e06385f900360bf4095866f0b8218a48508bf0825719bc2e0914f1aaa08f42e0866f023f08bc31481170ccd03960728bc8818f17e433785c1018d045e93f84910c81031e8a78bf281270a5457c408da8f22c0200dc08d003619bc2e086290c8219bc2fc85e30ba212a425580931792328c6aa82310996181c3c986fb0ea6031c50b93231821031e64c925f192d024e25585f90bfa1734049855f0a5608c40638fab2729024e25584a90bf2024c11880c701cb18243c986fb20c62bc2063cb01171629145be8125011d024e2fc84a91aaa2db2046cb150cde17f425e85f90ad651fca4e86ed02c6456a00dc66f0bfa12f42fc85e3011a0804376801b28fe15aca4e8b1b13c6330460c8f491955006e3378389011a07ec10080f70bf21744314801b01b62e5c5c580c7183a2a0c049811f059a49941548e2318f1031e06d8b0105ae41b45be401b8cde023431491bb071217f40f782010dda07ec07b84bd1aaa0654989801b018e112c7e18092818f03dc2fe85cd059a49b415793b1080a0f54333874d09ee35ba049c1fb0402112c09880cb20ad024611894be811b024c337808d0712024441c81eb258d02462fc8091207217e42fe857127b9024e337808d071212d433382af1e7502465cb8ba1096e2e2a046c66f0bfa12f4046408fa1020ba2046c08f011a17f45c385f90bfa0242047c093011e1b145c7408f811a024c93885f90bfa15c40478b9c812717e42fe8baf011a02462b8808f800e17f42e6852923f2472c8af8539228902362fc85fd28fe15ac8fc915e81172c6c2b08b16810b19bc33185950ae1006e0cd81990036141a03cc34b065e19bc826826b0f7e4de4053832103ba521a02cc51b00dd004e6dc8f1c8007004c3c98085000500c60bb824480271c34048808b018e004c490805911d2081449f4013818e1d94047809323b201e4009896301223a2c38680308027024c047876523b21c34367809100260d84046892711421fc48f888e70176203a03cc093011e1d948ec80c70e1a01e404888a1124e1fc408b4079800a0244045820500f1031e423887910da024c047876523b2221438686cf012202343f891f110ea0f1c3fd40918006004c1b08956810b043c04280028027000c00980858bd617a446740138006004c08740598fe22292018c8b30fe223c2009c7930eca1c34018808f0126031c072866f010a06c4095825d00f2016450787f1002501e6386808f012201e444a82db113104ae3b2812b12ca12a4499412b811e024c3e640858cde0214196808b12f622cc3f888f10696))))) (q (q (q (ReplayFast.packedGroup 6 0x1b405f8041012608dc196834f069a005c94891cd0519005e03c806d017e0dcc0208093047208c41968803069e0d342f086290a2a005c09680c9239a024c03c866f000201b434280bf069e1784300862927ae3eec68b860309b61e4c37d805f02ba0db4991847b0d6d005e0498515069a19bc0fe822f002e1982064c19d0386182205fc12f00f301040368079065a4d040cb4079812601042e685fd01d20cb40d8860100f20a342b88529082e111405f865b019102fe337860117764d4a03cc0930b9a17f4074806d000218043a392a71412024c020806d0b9a17f407480010e8e4a9c196812b0afa08dc0d8852925ea103c2598093008202fc0d8406d80820cb4000834b299201e40a6806c81d31804a4a406d869604ba020c09301d25144020903900d9037e81e8c6c80830104074809328a2253c1a580df025f00040da4041812604bc02094be828b17ac2f3921927821cb4540412f8126145409740e981be024c2f080010c5201dc0748bf10a2a35cc1d38a9b240a09e49d5412f81be1784000811fa37e18a4922843311a103a633780df01d2047c57190890c020d2c88f800117764834166411f812603a433785e1000212cc76a40e981be19bc1a5911f29920c9c00081fb09aa3eca06fc0df03de024c074807703f617342e880010cde49b48df81990ef60c5c9a79277043e435c1a6816881d3024c06f85fd0b9a19bc3149451237607bc101820106fa053c07483b302624ac41c193e701b503a630085710a51037e08f809301be17f400094bf24b650f409580930bfa037ca5f91bf028a0544000811f24b650f432d87af01d2180411788f329260df40974145812617f406f8001297e047c92d943d0cb61ebc074860125b204ac11781d306fa4c4c097c47b0efa4642095c65b0126180400d822f05f9047e074809301be17f42e8834b0ef652fc8df81d1025d03a681c809328a201dc11880e481bf40e40498bf128a201b2049c0e903ce024c605812b01d20cbc000866f01be12c48b785c1277207dc337948729fd037e879809381d20cbc000866f0c52024c08f834d01be17042e68ec10cb6470c2be84f108024b54963801f014e1ccc43040df812603a406f81f30289037e19784b103ee037a0a2c0e901260cbc000860109d613f400c84cc812704ac07480010cde024c0a293df069a07dc9a092b7273245aa0a2c093039203a41978601069653240ad4093825603a41978001029a04ac0e490390bc6071c0a284370002518c30187910eb61e4c37d8093244a33dc9918c1918b2314c92a899e839307cc07441c7828a10dc09580e92072000430487930f321dbc2768dbb02222dd20cecea509cd05160a2811e832f0e0400d41698742199a08fc0e90c0207cc17e80e903ee0cbc3378389058a047ca0980d8828b04ac0748601069607cc0fb934106e6051440a948708f64e020a2c0e9025607cc1b9866f0c52180423d8ed3238635e2095c1fb01d3040c8cd82310cde000407481211c9e1804a3f8c3d295a3272090c2010219047e196837507024e6400d8e0e80274b1c163801281d3040c6bc401389aa4ba2000c001002645ec0008102818f040c879406ba6463eac63a4013865e07cc063801309ae1804337806b258e07dc95b8bba80d7000460584ab065e004c26b81f700d6037e33793a31d82521c95b866280d7004c035800121e5031e25588ca80d712ac19784d7004619bc13a916f0b261e3c356401380d6004c0fb89290cde4adc97486670b9e0e7ca4340138cde004c03580c70cca0d3c0cb919b0462000404240c780d600042e7927b22f5021661e8fab193901ae009806b010a00046bc40b1a072466c11894ad1995021633784a9241629d42e385c10942199479b92b7058e4bc40e3897680d70004605401380020c9c1a593f30256447c25a802320723dbc5cd40018046180423b806b002619bc2f08a510002180405883270696534c095866509ae07f404240b18bc22b8c2918077046202c42f0852300ee08c46ad8f7515fd01ae009860100d601dc98c85708163157c5448a990672298a035c66f0bc22944009852700d628d4009855f0cde178452882310a4e01ac30487930df602c4009852700d62bc2058c72d26462fac0bb830a802740e400985150f4a08c405880c700de0392063c515068a4d9c3d240b180261e9428a80010bc219bc19681b10a464f24941817702fe02c413e8283023e14541a294bb1d4619bc2f08a51069e031c86484951a3a4ffc93f40c7a24a40ac06f9107052e019428a834529763a8c75785e106c20bac75693ff0cba46848cf843503920aa2058c0130bc21e9428a866f0a4605dc1a28a510242051405840138cde1784528800100260cb40d893c9018e03a41a58ebf06365312074c001002619bc9e485e10a4601dc063823914a20484058837122b502c6196828d1b8603a4a2780b082430cb4337812b22b6199417984d7258e2502063c32d0cde04841599291018d048604c832d0cde0d2c131900902563ebc0fe94428027004c29f83d3231e30345f483c5180901b64f38afe802708c457f8fab17a5000633785e114a2008c300847b0262180400082fd20ad00064cb80010462004c4c585e1250605dc15085e70ac201b43e5830a80db267c53181211871004e00082310bc212a490590391316156c5de83cd177d) (ReplayFast.packedGroup 6 0x408087230f2a46a46648b0d198204448d141018206040208fc0e9000218243c9879b0e4e040408b8103820633040888c9c822f34940888d1282071c3437d833102064c740888c5882070214118902919d5040637d8b3b1956311c98e8d5681d32b7c81c86090f221c1400080e91676024c5eb8bcb177a17ac626923b2832011ca1940e98c1200040748bcf17b639145f040e98f261d4c23680c9075605f400b85e10a2a047a048c0c9002e164c04880e9020250f41368278820303242c9809115be03a672a8265111e38e44548ef52371024606680310899023e27280e91d990186198828904b60a42018c01700620184047866d095e032420680011dc218a49e1860103ea0bfc9a8408f8cda12bc064840d00023b8431493c30c0207d417f81011a2e1124720406d895e07d446540618062008c0369039011e024408180611811040e0118bc08123008c0368bf6811f008c5e74061804601840008cb50c0a1e4c37d81af0f221c14626812717b6045c5f0406d95ae01b4064808f0abe15942b087ff17cd023e06480c7011e01b430187930ea611b41d5817d0462055c565408f8bd217ac5e6406d8062031c030c5e1012100c6018810300c100c603080c90cda18a48dd800100620ccc036949b06223da2036c03100da2f9481c81450c0a1e4c37d8a4e80db032403694be80f31b6c00a406d8aca00c41188093046215940a286050f261bec0188acb20c604b2030caf1006205348cd40318062000430080c91dc20184a3f806d020630f2036d4ad0462040c8cd40619a4200c606480170c521454181806100f200c40368a5c80f3018400080c91dc252fc1188629002e145418194ad145601b600080c91dc219b430082f9297e52ec2f080230c522bc42568205050e15c4342900f20b6068c8614061819200047708614806300040648ee1297e08c401887030f362c5c30085e701161812018d4bb26460ba41718a1705aa08140184049a72252b458340178092005c578405f985a306491d8c24802f012400b85f91601005e2f1921b0ea6040c2fc85fd002e19b4030806d0092008c3148d0704622b2c0c7857129b616f2024c06d002e19b42fe85f90bc61704024805f011e01e40a7904502b608c4683415ba072055e7d587cb1789053e00b802300c20124047806d00f2178c0968fab1ca2181c11881250f2605f45518753257504b67928125149501e600b808f00da017c451804900c219b42fe85e30c52063c10294bf0c2a08c4a5680791e49023e024810300bf04b4024806d002e19b42f185c1029e017c047919b046221248c3414f97da04b602480170c5219b4096818f00ee0536118812e825b012403680610bfa178c2e88077046204b4097cfab179104b603b823100623dd47d593fb0f9629c2036c06d019300044ab40618bf201845be409186565342030c06100022ddc4ab85fd02560244049cbbd295a2f2a030c01716ee17f42fc85e300c200044ab805f1f6a52fc17c80070462032430287930df6024c9f582810ae244344e9906315e503264ab94bf272a15841b440938c0a1e4c37d838b1871023e257840c802f023c00b80930bc62cec5ba85fd019204ae2b085651a89032630387990ede13b42d88ed88127024c0648c3d011e032404980170bc617f430387910e0a1e4c37d8c9d1aee35c44978d631a26508c1bd87e30d1e418c095811d025a35a48f08ceb022f045c91d412da0fe12dc38482da8193024c5788093011e178c30387930ea604b422e83ab019104b603b82311e8e1e4a095d19b204629fa08bd4332831024e04781030bc6023c00b86070f261d4c4ab809301920eac236921f18a240f45588005180103a621d93ae819317e4047801712ae17f4670405f8b9a174402f40938b9a173c9ec865924f5023e2fc80491601017e8f2865b23d1012602485f916d90126030805f0bf217f40368d0704622b94002808f009232ea047c5f905ae2e2c1738a4480db17e45d940618bf22df202fc5f917510126658833f011d010e13080a28037006c5b54041a88e0b2200dc66f0c52006c2fe94070a3617542c78663069601042ef80432a3a3e22021c62909ea3b1c03040418036010c0fe8001008226e2021c66f0baa501c0c14041803617f4337858f0cc60dcc1b78001008607dc62080411ac9010e2fe858f274a3e8a020cca3088e2a8200dcb670cde18a42f080410bf2006c93f882920ce0d2c1b7811700bd006e00d8041045e1222020c01b088a14540008baf1a8215c43d2852902fe472c020822f0086079c0fb92f680870004a7940418086012200dc1ef04064bdc93f94bb004614542f0866f0c52006c0d8943f0cc6199ca8883a114120de200dc4f31122419c2b840018002024c3378041002e06c4300820105fa18a40c781310a02265c82b40018082024c0d8801700fa18a4337818f040e0cb430094bb040608049a9800105fa4adc00d4001812652ec00b804104ba081c19685e10002004c02f828d24fe0ad495a87430406055a00bc01700da024c020832d019208c41bb40c981d240e40648aff00da18243c986fb26463eac58240e99556005a064c09300024f5ca5f40bf90223714a464017817e0dd405f806d012601040d8832d002e01dc1448291082e099a03cc7cb142d017e3148194802f01041968803017e01e41b9912d2072)) (q (ReplayFast.packedGroup 6 0x162c02384c6801b158433d400b8026002c0b780ac8017019c034800b0bc2177c04c8533001a00f46f48e9b1cfe52bc97992b30d2a00dc27f85731d8500de00585e11dce01ec03f8e69006e00ec0a987b3026638b201ec5df001a0264299806700d2002c2f0863d007a08f43d98055003a084401f94af01823a3c14b94a3261a4acc37b869505860d8404a84ff0169030616485e10bbe15cc975409580f601fc01d8153026638ba01fc5e10bbe01a401f400d801a4da431d8069043e3c5c02e84210bc22d9a006c06700d2002c2f085df007a3af46f48e691cfe52ac76184ff001900f62ef80690bc200f401fcdfd0b6615cc703403d8bbe019c03485e1007a3a3c2d985731d2900f604c85df019200f429980690bc252949598695286a13fc06085731e22025401f8a6f1de10326299806700d237847328e730f3e16cc2d58e6f1cee152473c409980d2002c2f085df0ad651fc76185b11e21019e00585e10c7a026412b806705122b7a033c00b0bc218f410e80668133026406440c180d217842ef857329650266060809900d2153c2a88f110b563c7a064c09900d203242a594b3059103262f085c50b82177c2b985528183002c04c8ec30a9e002c6f480691d7a3adc05cc3df0591026600580991bd201a475e80b787d20b2204cc069013216a42d98f130aa23bdc057c3e10591026603485b31bf901a604c8068812b002c2f0863d05222b7a034c5e10bbe01a42b98f1880d3177c05b406780aa08f200ccecf2405004e2f085df04a5002e04c85e10bbe15cc0058067106a381a005c0670b8a170400594ab21b2381c00f91da801701a403380190bc217042ef83d30ade3bfc70388111b8a0254005885926964b6400991d280d3019c2f085df00d215bca3f8e0701e620446e291d7003e0f5477f80951e32348c76b4069a956019c2f085df211e01a42848e0680d303cc034406780ce02bca5585df05924d1405c80b78a0a11da057c0671b8e18ec05b80af282d02dea5580671b8e01c416485e10bbe0ed40648f9302a611dc27185091e163c4405b8ef0816b15cc7884067a95601c416485e10bbe019c1da80b52966105478c8e25018211f205ac5e1076a0b242ef83e907c23bec77b847d082a054c0838e1a80cf01c405a806681930b242ef847d01733bb41f38f18816b02d41698df6816b0f641f08df2815f29bc20c40998bc2177c2844095859218ec2f08f111c0e0f5c77883b528920a8c02894b68033006404c802b012a4e849c640ad8bbe0bf2054d3431a75026e2f78341249101ae257806a812f046c089409386c61694856409181a20ca4013810881170344194810880d718bc1aa405fa3661fca024c6730c52177c02f80491aae2fe48e18aa680bf012451b945116bd012616485f905ea10bc5ba843d16e22c9456b8b5f29ee3ef45b94031819200c45bb80310092017c81e8a3e80932bec018c00100d6017c04894bf0462022c024803115960b6430a8f0880930124576408b95d63eac06f8a70806301aca5f82310c0200c47d582d901163c22018c515060a0004018805f00d602447da860105f2001c03294bf046252ec2f093950c121e4c3cc879b0ede1c9c7228c11039e069a048c09104e2017ca5d801705ba02d428a806b222201bc8cd823101ca04bc9ca4091800218a428a80172976178403580911d1a025c3d283450a520ea411883ab056e45e47dd85dd089e181c3c9875308ba04ac04940978c022822048c06b04d6145430094bf0ae20c62035c01700d603242c7948f22ee49fa042c985142d01ae02f8f7280c3026404d858280bf017c03080170192000456f806b0c022b7c50480c880d752ec28a85e106563abc3d28345044236c49b3920f20de108c9044061865603240d080010c02009c05d826b21520184715828f271215aca3e82f9155232bc76787b3221a403c003829d042e38647c3804f0446108c26940618656025405380ad05be06240c2839880bf02a419880b927e6032404880e9113a12ac53a80970062000405c80170c0e1e4c37d805f07fe01aca4d80af010a08c41478061014e02b495c9487077a00d41cf83bf277e0564a30946a815f2274334857f21aa175c07e839f262901ae2bc82651d8a19a202fc0c9095629d400084a3118a061c2eb857d0b06521c12c805f015e01aa074c097006202e425a93f30c0e1e643b784e71ae102be1188b30815302e456f4097806202e404880c9002e0ff498c825f271e181c3cc876f01d212d405480970afa16042eb85d90b8a026489380af089a04fa04bc4d70b2603643f68097080d02a61fe8601015203bc09f83ab086e1394a3f8b7512d636ba074c3fd095629d428891690b26521c0548ee3027d02e604886010062032400b851501d202e41fe93191ae6341a05cc0910192145400b803101d201dc6b98001297617842558629237e040c00e9205043e125c24e943d0b2602e448e9342817302e431c9306820746fc314823b05c2177424b849d04924c1a074c0c9297614542f084ab0c520cc45078005060a01dc11b909b1d5a194c170943d24fe52c448f8590812303a40488005020301dc118813715e21e4c37d838a812303a400080911676321c08b88b08123047c2af80e90662024406481010f2646a43038c1919922c342dc91a3021a046c25890cc8203047c2af80e90192) (q (ReplayFast.packedGroup 6 0x7644088153141621bc26a8e031096012c01185f90c5219c434282a70212044495287811eca3d740b38161239a0a4c10980650abe447407d8047020a038c765410583c63e7c7d08f511eb20e4c215843f0209044650585f910de18a4084802310221d340a3400b80162a6a087c00b0745043600592448213002ca8e41038016529a07ec00b250503be00582aa81ab002c06a40e980164112072c00b0531037e0058ac881a7002c6b340d18016470a067c00b1dd5032600583c8818f002c48f40c580163e6a061c00b01a50306005894c8177002c11440b580160a1a056c00b241502960058640812b002c2ee4085a9764e6203ec119007901be6ff8aea80cf44f4a0b405980ce00ec03b8059000a255c57f81f304a9019e033803d007601dc0be83ab00b2001481c806f1796021401d9039059205f41d58067007a01bc02c807d13ee2dd203ec5e5207221cc03e8b3a810b00ec81c817d0756019c01e806f00ee0164002809480df40cc23640678062225c81c8605007601dc28a806f00b200141e393d90b0e096481c82c90f261c34033808510e62dd4018843d17fe05245fa40858062322c1ac8c7a80cf1e4c3a9803b0a2a00c403b87a500de0ff402c8005078e35d41158067089e4aec0be406780164f6431585412995016601d80b5010a002c03b94bb0a2a1e94187803102fa0ec48bc8059007a0d1c81c83ab0c121e4c3cc879b0ea61dbc393846d17962ffc05682ed16ea019c59d4059801618aca65805927b209c47518540810b00ec05a9039006205f41d580850c121e4c3868753014a00f42368bcb01762ffa052d0390c121e4c3a9870d0a2a00c40be83ab00ee532c02c93d904b20ad4052844f08ba2f2c5ff830717ad02ee52980cf17ad02560188bfe810b00ec16480b50a2a05f41d5807729761e9418783b1006202ec3008085052a096404a40858a2a00c481c807729761e94187817d076202ec30487930ea60eac01e846d0c02031404a808504b22dd4746912b040e102c17c83571916364a04ad0390c121e4c3a9803d08da1c340188077010a2dd41038b3b1916025463d40858c121e4c3a987990ede021205dc00b299601649ec82690a8e00d47518ead022a516205acaff16f640e43968a42816312a401e40ad80624a845ff4085807a00c49508f4280fb18141ae879a802b0dfc00a403b80fa000e164810d000600ec690400382a600c40d080b1167624346438c2d1a6a0b5c0428e510f261e4408e81270df61c343a98705015a23fc66e91ff0f4635fc34882a50432073400140ad810a1e448d78793015a2f8a001c0c308da130c1d68002816300c40588c190376318a058cadf00620cc405888ff010a1e4c3cd86fb0e1a1c9c8c3836504620afc14482591d0e31d41ae8d04816300c404287930f221e6c8d780ad19560d746ce40ad92ae02ec01e826b08a604446bd8c9d2a2a10b48464085a45626fa03ec0c700fa0004113407d83f62bec000903900fa333c16b85eb158650da03ec00b00fa40e433a832d15f62b040588069294e00f40569333189a1e4c37d870d019e0212056cccb00fb002c33a832d22de12b454e800b0cea0cb48b7807d04622bec3008f7519561424a56409b9d1605da04cc04b05ed025e222914080ff158c16440138676004c798403d97222b6c01e800516c501ee04b827e807f0cf437e403d95b6026403f803d0ce22e5a01ec07f007a01a45b1403d807a2cfc03d8b9100fe00fc23a816d17262ca402f8244807f00fc06d4099807a2cfc57b8031173232d404c833d1b2a40f453d4099821e02563c8879b235e1c9c32f93d4807f2e440a98851172a2b6c5b18205007d01fe57b807f171e28ec164843d09da1dd437d8b29280a2dca03fcb8f162228ec01e807f18562cec09290771a3d01fe03d8a3b16222bdc03f86fb2846363451d8b1100f62bdc03f86fb28463644588807b15ee01fc37d906304620edc56d407f8e421dd41b38335067a014c5cc407b947600f403d8c2b1a5240f459d407b80f62c440dd8b9680f72e640188b9680d3002c1c3403f81b62e0457b81cb16e500f601e803f172d012600b842e807f2bdc5b1803f065a2e440008b99207217944b381c1040a066c99987930e1a1bec28a817d040a089412c8049060e4942024ca7b0e5a32a201fc2c90aca2f045e78a550bfe2fda01ec04b007a11d401f806900922dcc6608fcb143501a601e8dab1802358419685208093002c025803d08ea077401f8049154a32a450282d70fd61be4382809b1aa633bc033c4ad05310126005803d009611d401f8673033e081c2568ed50396270201fcc591876081c5e0403d8592122417a803d007e31146288c5922c2316c20d94fd15fe2e6425a822f20cd00fe164803d087a012401f8da9156e50b40a4829f066a36fc2c38cff26f2302201fc0490592122401e803f05ea45845c0851f08361c0455c9423198501265c0848905ea2e642fc842f059200f401f867300923cac55b925919fd01265cc820d091219cc190855f059200f421e803f078a360c1d5856d09120bd42fc842f059200f401f804914f64964638404985ae28ec0c98b94807f0bd46c68d8122c2363c024841b173100f657c8ab5197e2dd40f58da6807700ec5498c2d1c8e2cea01dc1bb00622eaa01bc6f90df646bc39090f50c95004e1ac8f2f0c16) (ReplayFast.packedGroup 6 0xacc06680d71692054472180db08ea082a064d34b0f12500c064402d8bf600b2077c0a501f6050c1dd40bba8920ed42fd94d50c6218e4339867101f60eec23f839d1f121f5405d80ef019a035c441820a80cf019c22240af826e02bc0948f80826f04dc7c3415582aa3dec05c913682ab062c08f8f7c829f3cfc83a80af20d1053689c8f8102424502087d26d00b100f618f803c8207040c0878112828f1144230413f9e6a0484829408d83f604fc0a2808d0155051623a804a827f07ec070413ba6fa113201bc7e3067a00da09bc0b922a904ce0eb8ee4825f0fb4164412d87d60b22095c3c3059104a61ee82c882430f6c164411f87ca0b2203ac0750591046e1ec82c882330f9c1644117878a0b2201ec4a10079044e252803c82230ff401e410f87fe00f2086c191007904160c6803c8207115c01e410188b200f207ec4a7007903ee00e918081ef0dd461440eb81fa4f5a072d4bb0409038e092900481bf2cf45c680d9867a2c3a060c10f07a902d619482ce800300045d4408d80020232059c00112fd02ae0008a4481530004599409b80022db2040c00115c901f60008b0080ef00045be406f80022eca02cc3b105dd01164088dc502a900ee831932306bd00c683193231789008e28d8061019a035c13793ee802712b4072400d8a36018406680d704ca4fba001c91905910006018800100b208c49f140018076003400980030002026c5bd4001800600ec009800d00022dec01e84bb1bfe161c23540038076004c00680012456000c28a809b00f9000e5b5800100260034001903d004600f47458afe800700ec00980050c86000c0064023a4561e643b792a0802700042148ad8801b00340098b2d00622ddc5d5903d1e4a28fc08d8023042a2b7a011cb6700270b2400680130002008c9158799008a28dc28f8a38808b00340098023059240f4000852d16e1008e0188a47207a2dfa009c101000a000401882c90aca182456b8ae70f32147c56c400d95f62bc40068a2b000a2b2a006caeb15ea0004018829f1605000e3fc8a43068e28a2000c0130006003456580011f8a0b2402c856504620b8ca5687031f4e2c72009c00d00061804009804500de2d9c011820102620bf40708e3080df0cb41038103007a2bc45b58a3516460aec5af404580de004e00181fb173600145b2400d8006004c02281a103f600345cd40458026000c022806f95f22c4c51e8e4716e9011631780231aaa2bc41188fab1615004e0018add02420c9c317951f15a90036001800d03f6009c5cf400d800628f41038a34800702ac05489570006004c1988005004e01dc11880b5095e037c1a48b4904b22dbc0068ae910ba2c12006c00d01022bac0378045075d02062f29063006e52b2009c013145a0fe43d480310166291a009c0a90006255c018801312ae2c0c58e8b7f16de04941918a871669004e0dd8ae901022c1481c8012810320e41028b0a80df161c040806e816b2c4c1fc87a900622e8c059c3130b4a3d12054c0a901572bb458382c900b21594a0840a9959a00c40dd8ae6814f301c57f40a3883a4cd420c4099893e00f2040c5eb234e1c2c38785a90f7101162f587a70f521c343838530808707cc021832f008a0a446fc8043008a3f1c121862d0c560dcc2028080808b010c430832f0c5618bc0f98045131e00747c8404583e637e40af404383e64c4c121832f06e60204316862b080a18cc316862b0c5e02cc7b080a8804712b40604019804613dc00c402d81a60eea00cc01915be17e43a18629005a0dbca8f801a805b19c401185f9015601148e58475276600b4164862913b60bdc2928043027603840358a84808b008c23a9067005a0b24022861d2a320a1437440458bf21d0c6f5837313b5010e1648f53018e480c66b945f008500b62828023805a076400c8023007a0eac0fa8acb159a28a456b90b308c500b67018099005a13ec281886f27c21b0a016c045109617e431495130186480c0849519005a20a41a8933e808b380c0258e7a8033011483380230e9a0062022c0a70032028c338951309f6140c07c897310de4e640b68044803302d405380a301b20062070c30115590366338816d07a502d605380b50186028c02e80a71096149c12080230bf218a408640c3828e0b2205ac0a3014e102470140a7814611d49898505014e0f4c9a28e3501460064053c5f909ee1d0c053836f06520e92053c629014619c428080b5004617e408682c90b3e029a055c0e10685029e02183b500ba512425694b68147028c07b80a30872029c02582d0814f028c05384ef0c7e504c21c85f925d24d2c06c40a7887202b416840a3814617e414580a7015624b43a140ab8046135409440a7814e07fc0ec40a78146008c05380ab059211d4051828b004600f42fc801b0a0a13dc0fc874320ce40dc06182f71bd654644638f55090a452c7bf83df227d030e2bc854c815711d414240a7888606cc84340a3814618fc1448a0b2a2603ac06c928925b9028e0718475141617e431480a3014e02ac22080c2814f282c07180a308ea17e4220801b13d5028e23a8df90c5219c40c780a729d60ed428282c908ea17e431484410146165406c8829280e0d4417b81090dd1028e164856d07a6028a071c0e303ea0762071ca0b004617e443784d5239a19c407d80e3059103ee194877881c7)))) (q (q (ReplayFast.packedGroup 6 0x43088525018d00e602580391f01012e0a98284807301c402580510072402a028c00902a608240df81b7037a45940c0404b82a6012c37681808073054c01c86ed212d00e60048153041200e406e8071027206040d690bd0012054ca869113038a08240d080632a1642ec16080a10d3e132415883e3097204cc8a9404b801200048a88019267a24ec09890971f02068403a8073009242ec27b81b7037210c48a9900b00da42f4004804b22264d1c46e82af18dd012e03182c101421a7c2648e09098a0f8a024cb7f171a2c0c024812520ee2c72024cbab148e2dbc0028ae680370394064401396e2004c00d800916762dd433c8b0c8087000416b906324961c0419a876f00a500a60008009065219ac2fc826b21120f4200dc0090002004c5ba8b7f1676077c8418ad7161a0cd419b8f67164a08cc5bd4013800200645bf800100122cec3388b7706862de402f8ad7164a01a45af40098002012c009861d008619cc00d804900120cbc1fa8b5e801300a400d8009161a28dc2238b708093006c5bb40298002004c17a80da8037000400982f50012006c09180da8037006c56680010096004c30e800905ae0fcc84583ab005202c4077402997da3abc5f8401b8002012c009861d00860bd40048f6b00360b5c1f9908b01620eac0148a031d5e27fa014c0010026012c30e80431ed6002400d83f305ae422c1d580b11f96358c7578b6a8037004c004801b016227543e787590e060b9417482d5046200a46658c75027a4792014c00100260bd4025861d0ce600a200dc0010026012c30e8009194232743d28d511d5d004e053801b01c2012400d80a70262004c004801f07a6414c09f811707ed007e9d99469010e414482a801f03160f54829404980262e1c56c80010026029c00d80e1026201fc82d856d1c62012c22584788037000400d80a7001205140248b8314722e345b8812503be42bc7098b61015a2b62024c0130036014404680510026006c053800900de497c7318049148e531c520406f80a2025c2fb80130036029c00487510eb21d6c3819423148e290425f8117283901460008097028a0024028806e812f00040a28b13161e004c00d80a700122c3458e8b17145a039c25f81172472398a046cb7909362dfa037d07716e9004e000916100122ddc0378b9b028a2e1406d929916ce004c596406f8002458400d84e308e1014604680a7143e0022024c08d0012077c50f401b812e006c0ef80b28037000400d800900de029c0258b77024a4154098879d02d6480c2438426803702cc0ef801b012e01bc024800900a204945924097800200647914051800245846f585f90c52029c025905502620c0c0b585250dce109a00dc0010166077c8b08097003601441868001003201bc2fc8629014e00246028bf50a2a04940768303089a03d409f4051800201bc2fc8629014e00246028bf50a2a0494181905480370004059806f03be17e41968839070a0cd4004801b09da01443ba870d0611025e00080b300de077c8b08fbd012e03ac028801a81d7002492c8bfa812f02cc03781df00120b6404b800915ae2b8c17394e300ad025e0008117016601bc0ef8fbd22c20f4c02880010032025a037c001020201bc08180b30032029c5608a9d14ae0144075810d157d040e0538a3680df029c51b8001016604040ef810322c2029c004810f158a296454f8051096e01bca719266821f0004059810103be45841e98019009218a4053810d022e015c8a083ab088a01440588a5b1d6605f40888922820701240538a2e8203029c51c40b3800200640248b2b0012029c5ba8a3d024a5014380875708be11445c140a7800207ec0f9848880132bc40008009238a2bfa004c0010012026c0538019178603ac63040a7800200240538afb28ca043ca7040a78012026c6298c6301662be40ef81010dba052419a80a6816702cc000409b862a0002004c0011596040c08981150012081c7b58af90162048462b809b170d04860ef810d231a29a4632817b0292075461341158002044c5658c5318be318c24d8af90167051425680b282270004025801908f20bd40248af91596014408181df022629a45c38fbd184d044e000801915f2014457a810d83be12dc2f98117279e5072081c0011596012c5328c43188e312400482071ed62be423c80b103be126c17a918d189e0124611410198a6299c14f8c24816700040988f6b029602ca07dcf350172414a077c00100860df475940438002172c3fe82f5050a010c09880b381c23212021c043263502b60588f6a815700042fd8567272e38d204cc3bf013102a68b1916702423e3204dc1df25a1023e5a18b1517563c1c57d40819f0644ec090914280fb035c26f40778222146c78a85830b0e09649f84059824a051a00bc5151c7e18ac0588111015a49fc2c18059006a040408a810d013202543f680170d5d01be4ea9323024e1be4380923f0eae1dbc047846c8003026c059800100de0204072807d000a02a405580bb00ed015e90f873d00ad033608884d081932cac05dc0bb057602c202cc3b12912016205dc5151c7e501415d86f902224c142c1825904d2478c0bc80ad8206044c080803480af045c03f812c80a302c4056402da68a0ed49bf94d5289202ec077863506620cb473a8135005a015c02885fb0c460324145827b2522) (ReplayFast.packedGroup 6 0x466201ccf77224202dc8924003827a000a01acafb162a508c000803f009100ce94091e504d61ecc0ed8740805b021c0034019800e030c88c8544800f001c00c81630dda0062015c1250025007e20c80d3014500660158033005a007c42b80191736144c064816b000a1b1c01c80ab068a46fc1268034807305ac04180aa8067007c00c801f005a00ac57c8b13173a00e4024819b006500e60578589083e0d8c1258adc805b004c00f802d17062bd451c8b0f03be508c3bb84ec805b004c00f845100562be45898fe3147900ae00f81df00f90086a5a8ae8803f001c09e80db000e04f40108131003e00b481a8137032600040158b15028201bc19e8048805700b4003813d004204c4000904f00560574044402d800e04f401080e08057001c09e8021026200040158e42803f001c09e802101c2001c09e80210262007c8278001005705740d3401f87a60004003813d004200ac098801f01f61414016402b9336032c19e818901be06940874021800e22dc015802d008a001c09e80db0486000401081991ef2390c05b811f2266012c8944021808a0004003813d004200e47448f530ee6016c901815480730114003813d01b6000402484af1c8613dc3e88067098600e2033c0d900dd0116000806b020500ae2828007800e01140158067022e2b82033c00715b100ae022807e801f00ac77c818a800f01140078007028e01c42b6400f808a019c0d6802d07a602040af80070ada04dc292820f011e065c7548181033e01a4007408f808a06b401683d30102001c121813700ce15b40c787810a4e057c14883290206023a033c147000d003e0d9815f001e066489a40458266029c09b800680330104222802c800f057c00c8133032a029c31b8639000e011474b802d13f211146f1806709be02048ac8415009206d473a8290808b006409980a710b200b402280f31b8a20440ce404581723e140784007803205142a49143000e03540b7802d01e602e2003c019028a15248a1854b000e04cc0538639032a14cc88a8045017201f6791802c808b2044022900d0d42434a00cc15f00324564357807d035e03d49c0815f0d6100660af8019170e012425f8b9c8033006403fc3d32285006603f915b0362057c1cb8007036614ec0db80191ca644ba0dbc465097e2be458980af214a1ea481341b595b212fc56e41b382be01220d8d15d02be162402441af80fa16720d6c0f10172472c8a140f1a276047c7c140b981723e0a038c0f1026e029c5e392d7240100ce0008adc805745b47c680b922cd0076019802b003a01c20c5d16722da062c8b1402f805e00ac00e89ed04e215fa047c199225d01b60ef806c80130024047413b801204ea06fc009071d006600480de80030064000406b80d600020d3c0091db5068e17d8000834300040048234833f00249bb419d801247ea0cdd4eb000106660048b48832f00249a541958c4a00020c9cf2b0001064600489f2831b002411f418980120f2a0c3c00923bd0616a3380008307002441f4181801232020bfc00913ad05ee0048cd482ef002453641758012091a0b8c00911fd05be0048e3a82db0024645416ba8ca00020b4c7b10001057e701800080430024010415d80124df20adc00918fd05665db800082af419c00041519c6a00020a7c0091a6d0536425800082974a8c000414980124b4a0a3c627000105166f38000828700243c4413f80120cca09ec475000104e630f8000826f19c400041358c260002099c5fb000104a60048b06824f00245394123801234ca090c0091911046e0048c7c823300245a14115801220f2089c0091185043e0048b3a821b002459c410b8012344a083c009146104160048a4c820700241ab4101801234b207ac00905a103be004820881db002461740eb801234ba073c009168d03760048d308193159c00040c78012321a059c009059502be0048b40815b00245a240a78c460002050c00915a1027e0048c66812f002458f408d80123372043c00905ed01d6004802d1c9a01d203dd455000100de2f8803680eb000403a810b20e901d603a855f005a41a40a7811b20e253048324075805a4d1483281191e7e41c40ba809e80e70e6c000405380a2014a038c3530459014e02986dd15e901be0048b3c80db45b489090ff20e23e8434d90b080c70024a7a405395f200245768009000200b417b847515d22bc40008671095a2a44285405195d20cf401ec00915d900e61958105007900b601c802d00a202ac1e9914100a6053429380ae80a300b402891511cea3b3c9018171084d00e6000802d00a2454410e847525824b0c06b82b91052137c037402d80020024016946500c600e459e8af516e22e240be83b707562c9c5b080ed00f628e201cc001005a5194028915108ea00e45ba8b9d022e015c8a083ab063900e6031803915fa2de472e8a41000a2da2031cad915c200e608b83d3228100b656f90d100a245440369113005a402c03181711f0100b601c88111f022b3c34a8b67256601c42998073005a5294003402d8002454430b854b0a9e05341dc84171e2a03140164073800201448a884751bd6089a038c56d04364552036c06d20160024000805122a211d41e0843900fa0ab4157806f9d920122036c0531f02018e01c810680a745440b88050808b011411e40518072036a025ccd706d6)) (q (ReplayFast.packedGroup 6 0x7a004c03d022a043c00b8149000600e4004400b800600e4314800b0032002600480a08033002c08a803d021e005e0508119021a039c05d80e5012d002e000800b002e2be400c801b947a215c5ba8b9b16ca006c5cf40198002066c5b240178016001c0018039002e066c00c801d0043077c276401d8efe1c9c57f8367066a0cdc0d48aea8033010c003401783be005c0098af1146a39745b04017802e002c19880010c52001c0018039006a2bc41c58b230df21bec5b393050e42029481480c9234e149c22280c104b202fc00c401780162d9c0138b6a8017001c0008add00862b2a003c0071599002608380d10219001e574800700922c3441b8b1516322c2c0cd80e5145a02ec5824007962a001c0028b0a800f000c064864302522c5c003805f01162c12001c00b00c2002411880170006001e07380931631000e0018009007e001c04885151d5e46fc6d894d7068a4bd49b3802f29ba394c06b801d064a51d40668ad4800f000c004803f047a09ac02591d3016a394c75f40038046000c00b8061001208c4010918700561be400385f105ae024c8d7810b0246040404690bf00ed008601280210046005c0048231000a002c003838a805700940118021002e32740638a9518e90096011801700c20024118823d237e4e9c01886f9000e46bc0998513068a08ec10e93c70b0e4bf4325402383060182010c0610306018400b8009046200ec3808757007e040c0038133004208f401b877d0026535c2898151024a38cc04a83ab208500860048231002e00ec00380610df61c8437c91af007e040c010864b0b0e16842d2911706ca018ca4f80e6804316ec2f880132496031c093809f0242046c08980ba800f1be48d780611c0a00fc081800728e6192a003c6f9235e018470286fb0e4200242c385a10b4a445c1b2806301ba50f40a74003802e01840048231005a00fc0d181330bc6001c25780fd0006008401d86f9235e193470280548007008c0038003005a068c2e88133001200fc04880328047001c2568b6a800f000c0168137002e01840048231007e07d406281a30bc604cc2e7813d0206008409b803b0df246bc3268e05096a2e1c0038eb909860262010c1a30b9a056c0c681f5007605fc380875700b23c9c0b84003805a00240018023026e068c2e5823d027e46ec56a4003805a00940fa8009005a08f40d1813324da000c9b3803f1ca650f419a80170462004c015906300420ba2015c5e30266018401f86f9235e05943254025801200b40d1813324da000c9b3823b274e005c11880610e5e00940bc801300560ba438086d30aae28a2015c0210056024c0834037820a024c5254003809e0174001401780b62bec57f803d005a005c57c8061034604cc5798c15007e00242e580370b0e3f6432540379d5e01743d78137287a49fc12c82bd26ce09ac1f783bf0b3e0564081835b01fa03b45348c2708a6093a00bcaff15f63abc1d58009010a2b2c9e4805b09c601840ef8053088a001400b80130ee22ba2004c069006e01ac3d28061001200fc0b280670b5e431a035c03700d201840048b15174a16bc20f403780d2002429f8061162a2bec5bb8adf006e04945b38191147d01a608c87a501cd019e3d28b1880b7014403040098012019a00fcdf115f90026030806d0012046419e8b14801301bc036802d0012068c2e58133026e00fc035806901a2040c02d81e9003e4182037cb6700db00b4004813d026e052a004c00900d601b43d2800516d501b6035800903222d9a035cadf0f4a2b8a004c06b007e01845898a3d16ea2be409294230df246bc00487a502d603ac8138dce80d7004c033803f00c201ac52187a5044e28a2035c12500d601bc83b812880d704940718f07161d019e57f87a515f5018601f804880b700fc081816d002605a42cb8da522e500561098014807f053401f802c80ab130c5c3404b9caa0ca4135937901ee0152022c12d262204ba003c177000d00fe0b9800680731b640034035826a001a00fc167000d003688c8006801700e40648b67000e00e430d91191a02002c0228007007244640068001007e04cc0438103033207fc01a800e8017001c022803f001a00e430d80ef0286061c0bd816702ea012c009800701924464099800b003e030c2a7806c803f5354960806c80172be45958a3d280a04944e8870101621b4c00f81ab0016044404e829b1cea53544b7403f801a00e4064805b0286061c0258329007e004c5608dcb03be53b403a405b800e00e406486d900d22b7a022c00700721b6406780d10962505c003803901921b6401681e503e203a460581330f424752011c1f500590036361800701f200e46ef86d9026600342a48157017a008c06280358206116c0844023807200342a480c91816153c0999252801b00e4064800d1816001c022841300721b6430d8023014a032488c802d02c200346ef8331018a3c8c000810303323ae4009806f006a2b02022c0070072186c06486d922323c8c00084ad0096031408180448097001c01c86d9223201ca022c1710151008e00391191a01003607c8f23001a07b4016400d8a360184099851d26be003401191d48073001c01c8173010d00fe715826b1faa473201cc09b029a04cc09c8137044e04cc09c81371e4604cc0038139026e186c01c81df15b900e605980390b5e) (q (ReplayFast.packedGroup 4 0x2bec06481df15fa002c02b8af480170eac0be8afe8013001457d8643000a001c11880510012000c064800d0b2e33641e98e530a2a05f4107800e8013001400180c915fa1624565864300a200240068f1b22e20614081808b15fd00263218003000a003457c8afb0192077c57e80530b12013409d80510b3a45c2002c0090016000c0028ba7034215b2002c0090016000431480070462000c01a800d0192001403d801116d62da44218445008200a487f80750182084c023811d230a04ac03c40118006001c11880090002002c00280c91072066c008801b002628b458c80bb00522c12009c7e30e021dbc0104011800208c40928a3d148629040ef817d0756015c51c400b8002001c118800315be2b8c56b8add019205f40ef8ae10756015c56c4005802600145af40098012028402480070462000c08c8129019202b40058183076e039a005c5890be2043c32587a70df6508c0838005021900260018007005a0024024823100162c5c6f88183159a2c541db8b188017000c003802d0012032458a40098092054c2af82d70be20cf41b3887f1be20bc439087230e3e019437d87070e7e46bc3f18d0d1e8a011c0e680ff0b164eec00a92b300221a5423384690b7e0e440224007800e002c024800901262bec003800b0092002419e80030192) (ReplayFast.packedGroup 0 0xe08c4001800515e60024024800115f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34434 : (runProg 6 (evenMask 217) (s34434,get4 s34434 0) p34434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h54 h56 h64 h80 h84 h90 h91 h100 h103 h106 h107 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s34434 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4059 u90 90),Z6980,(R u1 Z4 1)⟩,⟨(R u80 Z803 80),(R Z4854 u38 38),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1919 u103 103),(R (R Z5277 u22 22) u107 107),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3071,(R Z6014 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4219 u22 22) u107 107),Z7210,(R Z188 u84 84)⟩,⟨Z1107,(R Z4961 u91 91),Z1107,Z1107⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5434 u91 91) u107 107),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3322,Z6408,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4422 u100 100),Z7625,(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u80 Z2493 80),(R Z5562 u53 53),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3569,Z6648,Z3569,Z3569⟩⟩,⟨⟨Z621,(R Z4691 u50 50),(R Z7812 u44 44),Z621⟩,⟨(R u80 Z1649 80),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2769 u118 118),(R (R Z5753 u106 106) u107 107),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3823,(R Z6843 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4102,Z7024,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4889 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u118 118),(R (R Z5328 u90 90) u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3119,Z6084,Z3119,Z3119⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4271 u38 38) u90 90),(R Z7261 u44 44),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),(R Z5010 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2344,(R (R (R Z5460 u38 38) u53 53) u91 91),Z2344,Z2344⟩,⟨Z3373,Z6460,Z3373,Z3373⟩⟩,⟨⟨Z453,(R (R Z4515 u38 38) u106 106),(R Z7723 u44 44),Z453⟩,⟨Z1497,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1497,Z1497⟩,⟨(R u121 Z2550 121),(R (R Z5621 u53 53) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,Z6713,Z3615,Z3615⟩⟩,⟨⟨Z652,(R (R (R Z4753 u20 20) u84 84) u91 91),(R Z7851 u44 44),Z652⟩,⟨(R u65 Z1698 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z5782 u106 106),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨Z3875,(R Z6874 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7097 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4916 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2052 u38 38),(R (R Z5371 u38 38) u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6194 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4319 u91 91),(R Z7359 u28 28),(R u7 Z315 7)⟩,⟨(R u56 Z1191 56),(R (R Z5043 u50 50) u53 53),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2412,(R (R Z5482 u50 50) u91 91),Z2412,Z2412⟩,⟨Z3437,Z6524,Z3437,Z3437⟩⟩,⟨⟨Z503,(R Z4570 u106 106),(R Z7749 u28 28),Z503⟩,⟨Z1566,(R (R Z5120 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2640,(R (R Z5661 u38 38) u100 100),Z2640,Z2640⟩,⟨Z3656,(R Z6744 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z703,(R Z4776 u22 22),Z703,Z703⟩,⟨Z1765,(R (R Z5200 u22 22) u90 90),Z1765,Z1765⟩,⟨(R u121 Z2949 121),(R Z5826 u50 50),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3979 u20 20) u84 84),Z6894,(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4172 u20 20) u84 84),Z7143,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4940 u90 90) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5404 u50 50) u53 53) u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3258,Z6284,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z338 7),Z4371,(R Z7589 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5068 u20 20) u22 22) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2453 u103 103) u107 107),Z5519,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3501,Z6584,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z578 80),Z4623,(R Z7768 u28 28),(R u80 Z578 80)⟩,⟨Z1606,(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u56 Z2671 56),(R (R Z5717 u38 38) u107 107),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3722,Z6811,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z749 71),(R Z4806 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,(R Z5239 u22 22),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5974,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4011 u106 106),Z6925,(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4071,(R Z6994 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z807 80),(R Z4863 u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1923 u103 103),(R (R Z5286 u22 22) u50 50),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6024,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4227 u22 22),Z7222,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1124 u118 118),(R Z4968 u38 38),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5439 u53 53) u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z6420,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),Z4439,Z7630,(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2500 80),Z5580,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3579,Z6664,Z3579,Z3579⟩⟩,⟨⟨Z631,(R (R Z4733 u20 20) u84 84),Z7825,Z631⟩,⟨Z1654,(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),Z1654,Z1654⟩,⟨(R u56 Z2830 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3833,(R Z6847 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4122 u20 20) u22 22) u84 84),(R Z7031 u44 44),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4904 u20 20) u22 22) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6104,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z288,(R (R Z4278 u90 90) u107 107),Z7273,Z288⟩,⟨(R u71 Z1158 71),(R Z5016 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2382 126),(R (R Z5465 u91 91) u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z6476,Z3384,Z3384⟩⟩,⟨⟨Z467,(R Z4524 u38 38),(R Z7733 u28 28),Z467⟩,⟨(R u126 Z1535 126),(R (R Z5107 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),Z5630,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3620,(R Z6727 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4757 u20 20) u38 38) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z5181 u20 20) u50 50) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2885 56),(R (R Z5790 u50 50) u107 107),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3883,(R Z6879 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7115,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z4921 u22 22) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z5377 u90 90) u106 106),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6204,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4331 u91 91) u106 106),(R Z7393 u44 44),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5053 u53 53),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2418,(R (R Z5494 u50 50) u91 91),Z2418,Z2418⟩,⟨Z3446,(R Z6542 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z540 u91 91),(R Z4590 u107 107),(R Z7753 u28 28),(R Z540 u91 91)⟩,⟨Z1582,(R (R Z5126 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2645,(R Z5686 u100 100),Z2645,Z2645⟩,⟨Z3665,(R Z6754 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),(R Z4782 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5211 u22 22) u38 38) u91 91),Z1788,Z1788⟩,⟨(R u121 Z2953 121),(R Z5834 u53 53),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3986 u90 90),Z6898,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4183 u20 20) u84 84),Z7153,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z4947 u90 90),Z1056,Z1056⟩,⟨Z2207,(R (R Z5419 u91 91) u100 100),Z2207,Z2207⟩,⟨Z3263,Z6358,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z361 71),(R Z4383 u106 106),(R (R Z7593 u28 28) u44 44),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5534 u38 38),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3517,Z6602,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z585 80),Z4647,Z7780,(R u80 Z585 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5143 u20 20) u38 38) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z5726 u38 38) u50 50),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3739,(R Z6819 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u80 Z788 80),(R Z4812 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1837,(R (R (R Z5254 u22 22) u53 53) u100 100),Z1837,Z1837⟩,⟨(R u57 Z3021 57),Z5986,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4019,Z6959,Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4082 u106 106),Z7002,(R u1 Z16 1)⟩,⟨Z811,(R Z4868 u107 107),Z811,Z811⟩,⟨Z1957,(R (R (R Z5316 u38 38) u90 90) u91 91),Z1957,Z1957⟩,⟨Z3105,Z6036,Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u22 22),(R Z7244 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),(R Z4981 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2323,(R (R Z5446 u91 91) u100 100),Z2323,Z2323⟩,⟨Z3339,Z6432,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R Z7690 u28 28),(R u65 Z424 65)⟩,⟨Z1475,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1475,Z1475⟩,⟨(R u57 Z2522 57),(R (R Z5588 u100 100) u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,Z6682,Z3595,Z3595⟩⟩,⟨⟨Z638,(R Z4739 u100 100),Z7830,Z638⟩,⟨(R u1 Z1669 1),(R (R (R Z5166 u20 20) u50 50) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2864,(R (R Z5764 u53 53) u106 106),Z2864,Z2864⟩,⟨Z3858,Z6858,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7037,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4908 u20 20) u84 84),Z864,Z864⟩,⟨(R u7 Z1995 7),(R (R (R Z5352 u38 38) u90 90) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),(R Z6132 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z292,(R Z4284 u90 90),(R Z7283 u44 44),Z292⟩,⟨(R u71 Z1167 71),(R Z5021 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2394 126),(R (R Z5471 u91 91) u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6492,Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4531 u38 38) u50 50),(R Z7738 u28 28),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R (R (R Z5111 u20 20) u53 53) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u118 118),(R Z5638 u50 50),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3642,Z6735,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4761 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1744,(R (R Z5186 u20 20) u84 84),Z1744,Z1744⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z5800 u107 107),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R (R Z3903 u20 20) u84 84),Z6885,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R Z7129 u28 28),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z4926 u22 22) u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5382 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3244,(R Z6218 u44 44),Z3244,Z3244⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4336 u91 91) u107 107),(R Z7526 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5060 u20 20) u22 22) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2427,(R (R Z5499 u53 53) u91 91),Z2427,Z2427⟩,⟨Z3454,(R Z6552 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4595 u107 107),(R (R Z7759 u28 28) u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨Z1594,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1594,Z1594⟩,⟨Z2658,(R (R Z5704 u53 53) u100 100),Z2658,Z2658⟩,⟨Z3707,(R Z6760 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4794 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5217 u22 22) u91 91),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z5846,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3994,Z6905,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4195 u22 22) u91 91),(R Z7163 u44 44),Z141⟩,⟨Z1067,(R Z4952 u91 91),Z1067,Z1067⟩,⟨(R Z2212 u44 44),(R Z5423 u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),Z6380,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4399 u50 50),Z7598,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,(R (R Z5545 u50 50) u106 106),Z2482,Z2482⟩,⟨Z3524,Z6622,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z590 80),(R Z4659 u53 53),(R Z7793 u44 44),(R u80 Z590 80)⟩,⟨Z1637,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1637,Z1637⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5732 u38 38) u50 50),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3757,(R Z6829 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u80 Z795 80),Z4825,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1893 u38 38),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3031 57),Z5996,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4030,Z6968,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u107 107),(R Z7018 u44 44),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),Z4876,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1971 u118 118),(R (R (R Z5321 u50 50) u90 90) u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3115,Z6068,Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4259 u90 90),(R (R Z7253 u28 28) u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5003 u38 38) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2334,(R (R (R Z5455 u38 38) u91 91) u107 107),Z2334,Z2334⟩,⟨Z3353,Z6448,Z3353,Z3353⟩⟩,⟨⟨Z436,(R Z4486 u100 100),(R Z7708 u44 44),Z436⟩,⟨Z1487,(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R (R Z5611 u50 50) u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z6694 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z647,Z4749,(R Z7844 u44 44),Z647⟩,⟨(R u65 Z1689 65),(R (R Z5171 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2874 u103 103) u120 120),(R (R Z5774 u50 50) u106 106),(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,⟨Z3863,(R Z6865 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4136 u20 20) u84 84),Z7048,(R u1 Z36 1)⟩,⟨Z909,(R (R (R Z4912 u20 20) u84 84) u107 107),Z909,Z909⟩,⟨(R u56 Z2036 56),(R (R (R Z5363 u38 38) u90 90) u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3203 126),Z6172,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,(R Z4307 u90 90),(R Z7322 u28 28),Z296⟩,⟨(R u71 Z1174 71),Z5031,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2403,(R (R (R Z5475 u50 50) u91 91) u107 107),Z2403,Z2403⟩,⟨Z3427,Z6508,Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4555 u106 106) u107 107),(R Z7743 u28 28),Z493⟩,⟨Z1555,(R (R (R Z5116 u20 20) u38 38) u84 84),Z1555,Z1555⟩,⟨Z2623,(R Z5649 u53 53),Z2623,Z2623⟩,⟨Z3649,Z6740,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4766 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1761 u100 100),(R (R (R Z5196 u22 22) u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2940 57),(R Z5810 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3974,Z6890,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4166 u20 20) u50 50) u84 84),(R Z7134 u28 28),(R u65 Z69 65)⟩,⟨Z1023,(R Z4932 u22 22),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R (R Z5391 u50 50) u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,Z6248,Z3254,Z3254⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4343 u91 91),(R Z7561 u44 44),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z5512 u107 107),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3491,(R Z6568 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4614 u107 107),(R (R Z7763 u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1602 u91 91),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2663,(R (R Z5712 u38 38) u106 106),Z2663,Z2663⟩,⟨Z3715,(R Z6775 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R Z4799 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R (R Z5226 u22 22) u107 107),Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z5958,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4002 u100 100),Z6912,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4211 u22 22) u38 38),(R Z7168 u44 44),Z163⟩,⟨Z1074,(R (R Z4957 u91 91) u107 107),Z1074,Z1074⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5429 u91 91),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3317,Z6398,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4415,Z7613,(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2488,(R (R Z5555 u53 53) u107 107),Z2488,Z2488⟩,⟨Z3563,Z6636,Z3563,Z3563⟩⟩,⟨⟨Z599,Z4671,Z7801,Z599⟩,⟨(R u80 Z1642 80),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2761,(R (R (R Z5739 u38 38) u50 50) u53 53),Z2761,Z2761⟩,⟨Z3761,(R Z6839 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4840 u100 100) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1902,(R (R (R Z5271 u22 22) u50 50) u106 106),Z1902,Z1902⟩,⟨(R u121 Z3045 121),Z6004,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4052 u20 20) u84 84),Z6973,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4060 u90 90),Z6981,(R u1 Z5 1)⟩,⟨(R u80 Z804 80),(R (R Z4855 u38 38) u53 53),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1920 u103 103),(R (R Z5280 u22 22) u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6016 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4220 u22 22) u107 107),(R Z7211 u44 44),(R Z189 u100 100)⟩,⟨Z1108,(R Z4964 u91 91),Z1108,Z1108⟩,⟨Z2295,(R Z5435 u91 91),Z2295,Z2295⟩,⟨Z3323,(R Z6410 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4427 u38 38),Z7626,(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1447,Z1447⟩,⟨(R u80 Z2495 80),Z5565,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3570,Z6652,Z3570,Z3570⟩⟩,⟨⟨Z625,Z4706,(R Z7813 u44 44),Z625⟩,⟨Z1650,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1650,Z1650⟩,⟨(R Z2770 u118 118),(R (R Z5754 u106 106) u107 107),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3824,(R (R Z6844 u28 28) u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4107 u53 53),Z7025,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4890 u50 50) u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3120,Z6092,Z3120,Z3120⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4274 u90 90) u106 106),Z7267,(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2345,(R (R Z5462 u38 38) u91 91),Z2345,Z2345⟩,⟨Z3375,Z6464,Z3375,Z3375⟩⟩,⟨⟨Z456,(R (R Z4516 u38 38) u106 106),(R Z7727 u44 44),Z456⟩,⟨Z1498,(R (R (R Z5104 u20 20) u38 38) u84 84),Z1498,Z1498⟩,⟨(R u121 Z2551 121),(R Z5624 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,(R Z6721 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z657,(R (R Z4754 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1700 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z5784 u53 53) u106 106),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨Z3880,Z6876,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4145 u20 20) u38 38) u84 84),Z7099,(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4917 u20 20) u53 53) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2071,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2071,Z2071⟩,⟨Z3211,(R Z6196 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z316 7),(R Z4320 u91 91),(R Z7360 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5046 u50 50),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2413,(R Z5483 u91 91),Z2413,Z2413⟩,⟨Z3441,Z6526,Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R Z4575 u53 53) u106 106),(R (R Z7750 u28 28) u44 44),Z514⟩,⟨Z1574,(R (R (R Z5121 u20 20) u50 50) u84 84),Z1574,Z1574⟩,⟨Z2642,(R (R Z5664 u100 100) u106 106),Z2642,Z2642⟩,⟨Z3658,Z6745,Z3658,Z3658⟩⟩,⟨⟨Z705,(R (R Z4778 u22 22) u50 50),Z705,Z705⟩,⟨Z1768,(R (R (R Z5202 u22 22) u50 50) u90 90),Z1768,Z1768⟩,⟨(R u121 Z2950 121),(R Z5827 u50 50),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3980 u20 20) u84 84),Z6895,(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4175 u20 20) u53 53) u84 84),Z7145,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z4941 u38 38) u90 90),Z1051,Z1051⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5407 u50 50) u90 90),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3259,Z6292,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z340 7),(R Z4374 u100 100),(R Z7590 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,Z5520,Z2454,Z2454⟩,⟨Z3503,(R Z6588 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z579 80),(R Z4627 u50 50),(R Z7772 u44 44),(R u80 Z579 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5140 u20 20) u38 38) u84 84),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u56 Z2672 56),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3733,Z6813,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4807 u50 50) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,(R (R Z5241 u22 22) u50 50),Z1830,Z1830⟩,⟨Z3018,Z5976,Z3018,Z3018⟩,⟨(R Z4012 u106 106),Z6926,(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4074 u100 100),(R Z6996 u28 28),(R u1 Z13 1)⟩,⟨(R u80 Z808 80),(R (R Z4864 u53 53) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1951,(R (R (R Z5299 u22 22) u50 50) u53 53),Z1951,Z1951⟩,⟨Z3102,Z6028,Z3102,Z3102⟩⟩,⟨⟨Z194,(R Z4228 u22 22),(R Z7223 u44 44),Z194⟩,⟨(R Z1125 u118 118),Z4971,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5441 u91 91),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,Z6424,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R Z7633 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2501,(R Z5583 u53 53),Z2501,Z2501⟩,⟨Z3589,Z6666,Z3589,Z3589⟩⟩,⟨⟨Z632,(R Z4734 u22 22),Z7826,Z632⟩,⟨Z1659,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1659,Z1659⟩,⟨(R u56 Z2834 56),(R (R Z5760 u106 106) u107 107),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3835,Z6849,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4123 u20 20) u22 22) u84 84),(R Z7032 u44 44),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z5344 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6124,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4279 u90 90) u107 107),(R Z7274 u44 44),Z289⟩,⟨(R u71 Z1161 71),(R (R Z5017 u53 53) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2384 126),(R (R (R Z5467 u50 50) u91 91) u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z6480 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z477,(R Z4527 u38 38),(R Z7734 u28 28),Z477⟩,⟨(R u126 Z1536 126),(R (R Z5108 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),Z5631,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3632,Z6729,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R (R (R Z5182 u20 20) u50 50) u84 84),Z1712,Z1712⟩,⟨(R u56 Z2888 56),(R (R Z5792 u53 53) u107 107),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3885,(R Z6880 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7118 u28 28),(R u65 Z62 65)⟩,⟨Z943,(R (R Z4922 u22 22) u91 91),Z943,Z943⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5378 u53 53) u90 90) u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6208,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4332 u91 91) u106 106),(R Z7491 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2423,(R (R (R Z5495 u50 50) u53 53) u91 91),Z2423,Z2423⟩,⟨Z3447,(R Z6544 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z541 u107 107),(R Z4591 u107 107),(R Z7754 u28 28),(R Z541 u107 107)⟩,⟨Z1583,(R (R (R (R Z5127 u20 20) u38 38) u84 84) u100 100),Z1583,Z1583⟩,⟨Z2646,(R (R Z5698 u53 53) u100 100),Z2646,Z2646⟩,⟨Z3668,Z6756,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4784 u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R (R (R Z5212 u22 22) u91 91) u106 106),Z1790,Z1790⟩,⟨(R u121 Z2954 121),(R (R Z5839 u50 50) u53 53),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3988 u90 90),Z6899,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4184 u20 20) u84 84),(R Z7154 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R Z4948 u53 53) u90 90),Z1058,Z1058⟩,⟨Z2208,(R (R Z5420 u38 38) u91 91),Z2208,Z2208⟩,⟨(R u126 Z3291 126),Z6360,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4384 u106 106),(R Z7594 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1355,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1355,Z1355⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z5536 u38 38) u50 50),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3519,Z6612,Z3519,Z3519⟩⟩,⟨⟨Z587,(R Z4650 u50 50),Z7781,Z587⟩,⟨Z1633,(R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84),Z1633,Z1633⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5727 u38 38),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3741,Z6822,Z3741,Z3741⟩⟩,⟨⟨(R u80 Z790 80),Z4813,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1839 u44 44),(R (R (R Z5258 u22 22) u38 38) u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3022 57),Z5988,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4020,(R Z6961 u28 28),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u106 106),Z7003,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4869 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1961,Z1961⟩,⟨Z3106,Z6052,Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4251 u22 22),(R Z7248 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z4985 u50 50),Z1129,Z1129⟩,⟨Z2325,(R (R Z5449 u91 91) u100 100),Z2325,Z2325⟩,⟨Z3341,Z6440,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u53 53),(R Z7692 u28 28),(R u65 Z428 65)⟩,⟨Z1476,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1476,Z1476⟩,⟨(R u121 Z2535 121),(R (R Z5602 u38 38) u50 50),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z6686,Z3596,Z3596⟩⟩,⟨⟨Z641,(R Z4745 u50 50),Z7832,Z641⟩,⟨(R u1 Z1672 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2866,(R Z5766 u106 106),Z2866,Z2866⟩,⟨Z3859,(R Z6859 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7041,(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u7 Z1996 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),Z6136,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z293,(R (R Z4291 u50 50) u90 90),Z7284,Z293⟩,⟨(R u71 Z1169 71),(R Z5024 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2396 u106 106),(R (R Z5472 u91 91) u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3422,(R Z6496 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4539 u38 38) u53 53),(R Z7739 u28 28),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R (R Z5113 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,(R (R Z5639 u50 50) u53 53),Z2613,Z2613⟩,⟨Z3644,Z6737,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4762 u20 20) u50 50) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1757,(R (R (R Z5188 u20 20) u53 53) u84 84),Z1757,Z1757⟩,⟨(R u56 Z2897 56),(R Z5801 u107 107),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z3915 u91 91),Z6887,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u20 20) u84 84),(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4927 u22 22) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2089 57),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3245,Z6224,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z327 71),(R Z4339 u91 91),(R (R Z7527 u28 28) u44 44),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5061 u20 20) u22 22) u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2430,(R (R Z5505 u53 53) u91 91),Z2430,Z2430⟩,⟨Z3456,(R (R Z6554 u28 28) u44 44),Z3456,Z3456⟩⟩,⟨⟨Z546,(R Z4602 u107 107),(R Z7760 u28 28),Z546⟩,⟨Z1595,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1595,Z1595⟩,⟨Z2660,(R (R Z5709 u38 38) u106 106),Z2660,Z2660⟩,⟨Z3708,Z6762,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4795 u53 53) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z5218 u22 22) u53 53) u91 91),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2958 121),(R (R Z5858 u50 50) u53 53),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3995,Z6908,Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4196 u22 22) u91 91),Z7164,Z156⟩,⟨Z1070,(R Z4953 u91 91),Z1070,Z1070⟩,⟨(R Z2213 u44 44),(R Z5424 u91 91),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3303 126),Z6382,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4402,Z7603,(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2484 80),(R Z5550 u106 106),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3545,Z6628,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z591 80),Z4666,Z7796,(R u80 Z591 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5734 u38 38) u53 53),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3758,Z6832,Z3758,Z3758⟩⟩,⟨⟨(R u80 Z796 80),(R Z4828 u106 106),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5266 u22 22) u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3032 57),Z5998,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4042,Z6969,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,Z7019,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4877 u50 50),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1973 u118 118),(R (R Z5322 u90 90) u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3116,Z6074,Z3116,Z3116⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5004 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2336,(R (R Z5456 u38 38) u91 91),Z2336,Z2336⟩,⟨Z3357,Z6450,Z3357,Z3357⟩⟩,⟨⟨Z440,(R Z4487 u100 100),Z7713,Z440⟩,⟨Z1490,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1490,Z1490⟩,⟨(R u121 Z2544 121),(R (R Z5613 u53 53) u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,(R Z6700 u44 44),Z3611,Z3611⟩⟩,⟨⟨Z649,Z4750,(R Z7845 u44 44),Z649⟩,⟨(R u65 Z1692 65),(R (R (R Z5172 u20 20) u50 50) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2875 u103 103) u120 120),(R (R (R Z5775 u50 50) u53 53) u106 106),(R (R Z2875 u103 103) u120 120),(R (R Z2875 u103 103) u120 120)⟩,⟨Z3864,Z6866,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u20 20) u84 84),(R Z7049 u44 44),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4913 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2038 56),(R (R Z5365 u38 38) u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3205 126),Z6184,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4311 u90 90),(R Z7355 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5032 u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2404,(R (R Z5479 u91 91) u107 107),Z2404,Z2404⟩,⟨Z3428,Z6512,Z3428,Z3428⟩⟩,⟨⟨Z496,(R (R Z4556 u106 106) u107 107),(R (R Z7744 u28 28) u44 44),Z496⟩,⟨Z1557,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1557,Z1557⟩,⟨Z2629,Z5652,Z2629,Z2629⟩,⟨Z3651,Z6741,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4767 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5197 u22 22) u38 38) u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u57 Z2941 57),(R Z5817 u50 50),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3975,(R Z6891 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4168 u20 20) u50 50) u84 84),(R Z7135 u28 28),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z4933 u22 22) u53 53),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5392 u90 90),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3255,Z6260,Z3255,Z3255⟩⟩,⟨⟨Z334,(R (R Z4347 u50 50) u91 91),(R Z7568 u28 28),Z334⟩,⟨(R u57 Z1248 57),(R (R (R Z5065 u20 20) u22 22) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5513,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3495,Z6572,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4615 u107 107),(R (R Z7764 u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1603,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1603,Z1603⟩,⟨Z2664,(R (R (R Z5713 u38 38) u53 53) u106 106),Z2664,Z2664⟩,⟨Z3716,(R Z6796 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z745 71),(R Z4800 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5227 u22 22),Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z5960,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4007 u38 38),Z6916,(R Z4007 u38 38),(R Z4007 u38 38)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4212 u22 22) u38 38),(R Z7178 u28 28),(R Z164 u20 20)⟩,⟨Z1075,(R Z4958 u91 91),Z1075,Z1075⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5430 u91 91),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3318,Z6400,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z370 71),Z4418,(R Z7614 u44 44),(R u71 Z370 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R (R Z5082 u20 20) u50 50) u84 84) u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u80 Z2489 80),(R Z5558 u107 107),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3564,(R Z6638 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z609,(R (R Z4679 u50 50) u53 53),(R Z7808 u44 44),Z609⟩,⟨Z1643,(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),Z1643,Z1643⟩,⟨Z2764,(R (R Z5742 u38 38) u50 50),Z2764,Z2764⟩,⟨Z3762,(R Z6840 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u80 Z800 80),(R Z4851 u38 38),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1903,(R (R Z5272 u22 22) u106 106),Z1903,Z1903⟩,⟨(R u121 Z3046 121),Z6008,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4055 u22 22),Z6975,(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4063 u91 91),(R Z6982 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z805 80),(R Z4860 u106 106),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1921 u103 103),(R (R (R Z5281 u22 22) u53 53) u107 107),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6020,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4223 u22 22),(R Z7217 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1114,(R Z4965 u91 91),Z1114,Z1114⟩,⟨Z2310,(R Z5436 u91 91),Z2310,Z2310⟩,⟨Z3325,(R Z6412 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z401 1),(R Z4431 u106 106),(R Z7627 u44 44),(R u1 Z401 1)⟩,⟨Z1461,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1461,Z1461⟩,⟨(R u80 Z2498 80),(R Z5576 u50 50),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3572,Z6656,Z3572,Z3572⟩⟩,⟨⟨Z628,(R Z4716 u53 53),(R Z7823 u44 44),Z628⟩,⟨(R u80 Z1651 80),(R (R (R (R Z5159 u20 20) u50 50) u84 84) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2771,(R (R (R Z5755 u50 50) u106 106) u107 107),Z2771,Z2771⟩,⟨Z3829,(R Z6845 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,Z7026,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4892 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R (R Z5334 u50 50) u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3121,Z6094,Z3121,Z3121⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4275 u90 90) u106 106),(R Z7268 u44 44),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1148 7),(R Z5013 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2346,(R (R Z5463 u38 38) u91 91),Z2346,Z2346⟩,⟨Z3378,Z6468,Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R Z4519 u38 38) u107 107),(R Z7728 u44 44),Z459⟩,⟨Z1499,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1499,Z1499⟩,⟨Z2589,(R Z5626 u50 50),Z2589,Z2589⟩,⟨Z3618,Z6724,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4755 u20 20) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R (R Z5178 u20 20) u50 50) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z5785 u53 53) u106 106),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨Z3881,Z6877,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7103 u44 44),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z4919 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5374 u90 90) u106 106),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3229,Z6200,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4322 u91 91) u100 100),Z7378,(R u7 Z317 7)⟩,⟨Z1210,(R Z5047 u53 53),Z1210,Z1210⟩,⟨Z2415,(R Z5487 u91 91),Z2415,Z2415⟩,⟨Z3443,Z6532,Z3443,Z3443⟩⟩,⟨⟨Z515,(R Z4583 u106 106),(R Z7751 u28 28),Z515⟩,⟨Z1578,(R (R Z5122 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2643,(R (R Z5667 u100 100) u106 106),Z2643,Z2643⟩,⟨Z3661,Z6746,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z4779 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R (R Z5208 u22 22) u91 91),Z1773,Z1773⟩,⟨(R u121 Z2951 121),(R Z5828 u53 53),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3983 u22 22),Z6896,(R Z3983 u22 22),(R Z3983 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4176 u20 20) u53 53) u84 84),Z7147,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R Z4942 u90 90) u106 106),Z1053,Z1053⟩,⟨Z2200,(R Z5411 u90 90),Z2200,Z2200⟩,⟨Z3260,Z6350,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z341 7),(R Z4375 u100 100),(R Z7591 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5071 u20 20) u22 22) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5527 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z583 80),(R Z4635 u53 53),Z7777,(R u80 Z583 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5141 u20 20) u38 38) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),(R (R Z5723 u38 38) u107 107),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3735,(R Z6814 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R u80 Z785 80),(R Z4808 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1831,(R (R (R Z5248 u22 22) u100 100) u106 106),Z1831,Z1831⟩,⟨(R u57 Z3019 57),Z5980,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4014 u107 107),Z6929,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4075 u100 100),(R (R Z6997 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u80 Z809 80),(R Z4866 u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1954,(R (R Z5303 u22 22) u53 53),Z1954,Z1954⟩,⟨Z3103,Z6030,Z3103,Z3103⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4231 u22 22) u50 50),Z7241,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),(R Z4973 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5442 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3335,Z6428,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R Z4445 u50 50),(R Z7650 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z5586,Z2507,Z2507⟩,⟨Z3591,Z6672,Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z4736 u91 91),(R Z7827 u44 44),Z635⟩,⟨(R u1 Z1663 1),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2851 u53 53),(R (R Z5762 u50 50) u106 106),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3837,(R Z6852 u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7035,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R (R Z5346 u50 50) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6126,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4280 u90 90) u107 107),Z7275,Z290⟩,⟨(R u71 Z1163 71),(R Z5019 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2388 126),(R (R Z5468 u91 91) u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6484,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u90 90),(R Z4528 u38 38),(R Z7736 u28 28),(R Z487 u90 90)⟩,⟨(R u126 Z1541 126),(R (R (R Z5109 u20 20) u50 50) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2610,(R Z5632 u50 50),Z2610,Z2610⟩,⟨Z3633,Z6731,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1714,(R (R (R Z5183 u20 20) u53 53) u84 84),Z1714,Z1714⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z5795 u107 107),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨Z3886,Z6881,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7120,(R u65 Z63 65)⟩,⟨Z956,(R Z4924 u22 22),Z956,Z956⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z5380 u90 90) u106 106),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6212,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4334 u91 91) u107 107),(R Z7522 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2425,(R (R Z5497 u50 50) u91 91),Z2425,Z2425⟩,⟨Z3451,(R Z6548 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4592 u107 107),(R (R Z7755 u28 28) u44 44),(R (R Z543 u91 91) u107 107)⟩,⟨Z1588,(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),Z1588,Z1588⟩,⟨Z2647,(R Z5701 u100 100),Z2647,Z2647⟩,⟨Z3689,Z6757,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4787 u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R (R Z5213 u22 22) u91 91) u107 107),Z1791,Z1791⟩,⟨(R u121 Z2955 121),(R Z5842 u50 50),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3990 u91 91),Z6900,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4191 u22 22) u90 90),Z7155,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,(R Z4950 u90 90),Z1062,Z1062⟩,⟨Z2209,(R (R Z5421 u91 91) u106 106),Z2209,Z2209⟩,⟨(R u126 Z3293 126),(R Z6364 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4387 u107 107),(R Z7595 u28 28),(R u71 Z363 71)⟩,⟨Z1358,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1358,Z1358⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z5538 u38 38) u53 53),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z6614 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z588,(R Z4651 u50 50),(R Z7787 u44 44),Z588⟩,⟨Z1634,(R (R (R Z5146 u20 20) u38 38) u84 84),Z1634,Z1634⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z5730 u38 38),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3754,(R Z6825 u44 44),Z3754,Z3754⟩⟩,⟨⟨(R u80 Z791 80),Z4818,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1842 u44 44),(R (R (R Z5262 u22 22) u38 38) u50 50),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3029 57),(R Z5990 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4022,Z6964,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4084 u106 106),Z7006,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4871 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1963,Z1963⟩,⟨Z3107,Z6056,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4255 u90 90) u91 91),(R Z7250 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z4990,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2330,(R (R (R Z5450 u53 53) u91 91) u100 100),Z2330,Z2330⟩,⟨Z3351,Z6442,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4474 u100 100) u106 106),(R (R Z7693 u28 28) u44 44),(R u65 Z430 65)⟩,⟨Z1479,(R (R (R (R Z5096 u20 20) u50 50) u84 84) u91 91),Z1479,Z1479⟩,⟨(R u121 Z2538 121),(R (R Z5604 u38 38) u53 53),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3608,Z6688,Z3608,Z3608⟩⟩,⟨⟨Z644,Z4746,(R Z7837 u44 44),Z644⟩,⟨(R u1 Z1677 1),(R (R (R Z5168 u20 20) u53 53) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2869,(R Z5767 u106 106),Z2869,Z2869⟩,⟨Z3860,Z6861,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7043 u28 28),(R u65 Z34 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z4910 u20 20) u38 38) u84 84),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1997 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),Z6138,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z294,(R (R Z4292 u50 50) u90 90),Z7285,Z294⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R (R Z5473 u91 91) u107 107),Z2401,Z2401⟩,⟨Z3424,Z6500,Z3424,Z3424⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4551 u38 38),(R Z7740 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1553,(R (R Z5114 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2619,(R Z5642 u50 50),Z2619,Z2619⟩,⟨Z3645,(R Z6738 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z687,(R (R Z4763 u20 20) u84 84),Z687,Z687⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5189 u20 20) u53 53) u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z5802 u50 50) u107 107),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R Z3931 u38 38),Z6888,(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4163 u20 20) u84 84),(R Z7132 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4929 u22 22),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z5385 u90 90) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3246,Z6232,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z328 71),(R Z4340 u91 91),(R Z7548 u44 44),(R u71 Z328 71)⟩,⟨Z1235,(R (R (R (R Z5062 u20 20) u22 22) u38 38) u84 84),Z1235,Z1235⟩,⟨Z2437,(R Z5508 u91 91),Z2437,Z2437⟩,⟨Z3458,(R Z6560 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z548,(R (R Z4607 u53 53) u107 107),(R Z7761 u28 28),Z548⟩,⟨(R Z1600 u91 91),(R (R (R (R Z5132 u20 20) u50 50) u84 84) u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2661,(R (R Z5710 u38 38) u106 106),Z2661,Z2661⟩,⟨Z3710,(R Z6769 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4797 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5224 u22 22) u38 38),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2959 121),(R Z5865 u53 53),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3996,Z6910,Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z159,(R Z4199 u22 22),Z7165,Z159⟩,⟨Z1072,(R (R Z4955 u38 38) u91 91),Z1072,Z1072⟩,⟨Z2287,(R (R Z5425 u50 50) u91 91),Z2287,Z2287⟩,⟨(R u126 Z3306 126),Z6392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4407 u53 53),Z7604,(R u71 Z367 71)⟩,⟨Z1439,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1439,Z1439⟩,⟨Z2485,(R Z5551 u107 107),Z2485,Z2485⟩,⟨Z3546,Z6632,Z3546,Z3546⟩⟩,⟨⟨Z592,Z4667,Z7798,Z592⟩,⟨(R u80 Z1640 80),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2757,(R Z5736 u38 38),Z2757,Z2757⟩,⟨Z3759,Z6834,Z3759,Z3759⟩⟩,⟨⟨(R u80 Z797 80),(R Z4832 u50 50),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z5268 u22 22) u106 106) u107 107),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z3033 57),Z6000,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4046,Z6970,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,Z7020,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4882,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u118 118),(R (R Z5325 u90 90) u91 91),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3117,Z6076,Z3117,Z3117⟩⟩,⟨⟨Z247,(R (R Z4266 u90 90) u100 100),(R Z7255 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R (R Z5006 u38 38) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2339,(R (R (R Z5458 u38 38) u50 50) u91 91),Z2339,Z2339⟩,⟨Z3359,Z6452,Z3359,Z3359⟩⟩,⟨⟨Z450,(R Z4506 u100 100),(R Z7714 u44 44),Z450⟩,⟨Z1495,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1495,Z1495⟩,⟨(R u121 Z2547 121),(R Z5616 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6708,Z3613,Z3613⟩⟩,⟨⟨Z650,(R (R (R Z4751 u20 20) u22 22) u84 84),Z7848,Z650⟩,⟨(R u65 Z1694 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2876 u103 103) u120 120),(R (R Z5778 u50 50) u106 106),(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,⟨Z3866,Z6867,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u20 20) u84 84),Z7055,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4914 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),Z6188,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4315 u91 91),(R Z7357 u28 28),(R u7 Z305 7)⟩,⟨Z1177,Z5037,Z1177,Z1177⟩,⟨Z2405,(R (R Z5480 u91 91) u107 107),Z2405,Z2405⟩,⟨Z3430,Z6514,Z3430,Z3430⟩⟩,⟨⟨Z499,(R Z4559 u106 106),(R Z7746 u28 28),Z499⟩,⟨Z1560,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1560,Z1560⟩,⟨Z2632,(R (R (R Z5653 u38 38) u100 100) u106 106),Z2632,Z2632⟩,⟨Z3653,Z6742,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4768 u22 22) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5198 u22 22) u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2947 57),(R Z5823 u50 50),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3976,Z6892,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u20 20) u84 84),(R Z7136 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4937 u90 90) u91 91),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5395 u90 90),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3256,Z6268,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z335 7),(R Z4350 u91 91),(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5066 u20 20) u22 22) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2451 u103 103),(R Z5515 u50 50),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3498,Z6576,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z573 80),(R Z4618 u107 107),(R (R Z7765 u28 28) u44 44),(R u80 Z573 80)⟩,⟨(R Z1604 u91 91),(R (R (R Z5137 u20 20) u84 84) u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2665,(R (R Z5715 u38 38) u106 106),Z2665,Z2665⟩,⟨Z3718,(R Z6802 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4803 u91 91) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R Z5231 u22 22) u53 53),Z1824,Z1824⟩,⟨(R u121 Z2964 121),Z5964,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4008 u38 38),Z6920,(R Z4008 u38 38),(R Z4008 u38 38)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4215 u22 22) u106 106),Z7181,(R Z165 u20 20)⟩,⟨Z1103,(R Z4959 u91 91),Z1103,Z1103⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5432 u38 38) u91 91),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3319,Z6404,Z3319,Z3319⟩⟩,⟨⟨Z387,Z4419,Z7616,Z387⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2490 80),Z5559,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3566,Z6644,Z3566,Z3566⟩⟩,⟨⟨Z615,(R Z4687 u50 50),Z7809,Z615⟩,⟨(R u80 Z1644 80),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2766 u118 118),(R (R Z5748 u38 38) u53 53),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3763,(R Z6841 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u80 Z801 80),(R Z4852 u38 38),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1905,(R (R (R Z5273 u22 22) u53 53) u106 106),Z1905,Z1905⟩,⟨(R u121 Z3055 121),Z6010,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4056 u22 22),Z6976,(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R Z6992 u28 28),(R u1 Z7 1)⟩,⟨(R u80 Z806 80),(R (R Z4862 u50 50) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1922,(R (R Z5284 u22 22) u107 107),Z1922,Z1922⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6022,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4224 u22 22),Z7220,(R (R Z191 u84 84) u100 100)⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5437 u50 50) u91 91),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z6416,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R Z4435 u107 107),(R Z7628 u44 44),(R u1 Z402 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u80 Z2499 80),(R Z5577 u53 53),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3575,(R Z6660 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z629,(R Z4719 u53 53),Z7824,Z629⟩,⟨(R u80 Z1652 80),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2825,(R (R Z5756 u106 106) u107 107),Z2825,Z2825⟩,⟨Z3830,(R Z6846 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4119,(R Z7027 u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4893 u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z5335 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3123,Z6100,Z3123,Z3123⟩⟩,⟨⟨Z287,(R (R Z4276 u90 90) u106 106),Z7272,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5015 u50 50) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6472,Z3382,Z3382⟩⟩,⟨⟨Z460,(R Z4523 u38 38),(R Z7729 u44 44),Z460⟩,⟨(R u126 Z1530 126),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,(R Z5628 u53 53),Z2602,Z2602⟩,⟨Z3619,Z6726,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z4756 u20 20) u84 84) u100 100),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2884 56),(R Z5789 u107 107),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3882,(R Z6878 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7108 u28 28),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4920 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z5376 u50 50) u90 90) u106 106),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3231,Z6202,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4330 u91 91) u106 106),(R Z7379 u44 44),(R u71 Z318 71)⟩,⟨Z1222,Z5050,Z1222,Z1222⟩,⟨Z2417,(R (R Z5488 u50 50) u91 91),Z2417,Z2417⟩,⟨Z3445,(R Z6536 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z519,(R Z4587 u106 106),(R Z7752 u28 28),Z519⟩,⟨Z1581,(R (R (R Z5123 u20 20) u53 53) u84 84),Z1581,Z1581⟩,⟨Z2644,(R (R Z5670 u100 100) u106 106),Z2644,Z2644⟩,⟨Z3663,Z6747,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4780 u22 22) u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R (R Z5210 u22 22) u91 91) u100 100),Z1787,Z1787⟩,⟨(R u121 Z2952 121),Z5831,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3984 u22 22),(R Z6897 u44 44),(R Z3984 u22 22),(R Z3984 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4182 u20 20) u84 84),(R Z7148 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z4946 u50 50) u90 90),Z1054,Z1054⟩,⟨Z2202,(R Z5418 u91 91),Z2202,Z2202⟩,⟨Z3261,Z6356,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z344 7),(R Z4379 u38 38),(R Z7592 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5072 u20 20) u22 22) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z5532 u38 38) u106 106),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3506,Z6600,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z584 80),(R Z4636 u53 53),(R Z7778 u44 44),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5142 u20 20) u38 38) u50 50) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z5725 u38 38),Z2694,Z2694⟩,⟨Z3737,Z6816,Z3737,Z3737⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4809 u53 53) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1834,(R (R Z5253 u22 22) u100 100),Z1834,Z1834⟩,⟨(R u57 Z3020 57),Z5984,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4018,Z6931,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4079 u38 38),(R Z6999 u28 28),(R u1 Z15 1)⟩,⟨(R u80 Z810 80),(R Z4867 u106 106),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1955,(R (R Z5313 u90 90) u91 91),Z1955,Z1955⟩,⟨Z3104,Z6032,Z3104,Z3104⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4240 u22 22) u53 53),Z7243,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z4978,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2321 u61 61),(R (R (R Z5444 u91 91) u100 100) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z6430,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4447 u50 50),(R Z7689 u28 28),(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2521 57),(R (R Z5587 u38 38) u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,Z6680,Z3593,Z3593⟩⟩,⟨⟨Z637,Z4738,(R Z7828 u44 44),Z637⟩,⟨(R u1 Z1666 1),(R (R Z5165 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2862,(R Z5763 u106 106),Z2862,Z2862⟩,⟨Z3854,Z6856,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7036,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4907 u20 20) u84 84),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z5347 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6130 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z291,(R Z4283 u90 90),Z7276,Z291⟩,⟨(R u71 Z1165 71),(R Z5020 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),(R (R (R Z5469 u53 53) u91 91) u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6488,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4529 u38 38) u50 50),(R (R Z7737 u28 28) u44 44),(R Z488 u106 106)⟩,⟨(R u126 Z1542 126),(R (R Z5110 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2611 u118 118),(R Z5634 u53 53),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3635,Z6734,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4760 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5185 u20 20) u84 84),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z5796 u50 50) u107 107),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨Z3895,Z6884,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4159 u20 20) u84 84),(R Z7128 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4925 u22 22) u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2083,(R (R Z5381 u90 90) u106 106),Z2083,Z2083⟩,⟨Z3242,Z6216,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4335 u91 91) u107 107),(R Z7524 u28 28),(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5059 u20 20) u22 22) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2426,(R (R Z5498 u50 50) u91 91),Z2426,Z2426⟩,⟨Z3452,(R Z6550 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4594 u107 107),(R Z7757 u28 28),(R (R Z544 u91 91) u107 107)⟩,⟨Z1589,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z1589,Z1589⟩,⟨Z2649,(R (R Z5703 u53 53) u100 100),Z2649,Z2649⟩,⟨Z3691,Z6759,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4793 u50 50) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5214 u22 22) u91 91),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2956 121),(R Z5843 u53 53),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3992 u91 91),Z6901,(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4192 u22 22) u90 90),Z7156,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R Z4951 u90 90),Z1064,Z1064⟩,⟨(R Z2210 u44 44),(R (R Z5422 u91 91) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3294 126),Z6374,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4391,(R Z7596 u28 28),(R u71 Z364 71)⟩,⟨Z1361,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z1361,Z1361⟩,⟨Z2481,(R Z5543 u106 106),Z2481,Z2481⟩,⟨Z3522,Z6620,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z589 80),Z4654,(R Z7791 u44 44),(R u80 Z589 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z5147 u20 20) u38 38) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5731 u38 38),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3756,Z6827,Z3756,Z3756⟩⟩,⟨⟨(R u80 Z794 80),(R Z4820 u50 50),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1871,(R (R Z5263 u22 22) u38 38),Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z5992 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4023,Z6965,Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),Z7016,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4875 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R Z5319 u90 90) u91 91),Z1968,Z1968⟩,⟨Z3114,Z6060,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4256 u90 90) u91 91),(R Z7252 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4991 u38 38) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,(R (R (R Z5454 u38 38) u91 91) u106 106),Z2332,Z2332⟩,⟨Z3352,Z6444,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4483 u100 100),Z7703,(R u65 Z431 65)⟩,⟨Z1485,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z5606 u38 38),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z6692 u44 44),Z3609,Z3609⟩⟩,⟨⟨Z646,(R Z4747 u53 53),(R Z7843 u44 44),Z646⟩,⟨(R u1 Z1678 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2872 u103 103) u120 120),(R Z5772 u106 106),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,⟨Z3861,Z6864,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4132 u20 20) u84 84) u91 91),Z7047,Z35⟩,⟨Z897,(R (R (R Z4911 u20 20) u84 84) u106 106),Z897,Z897⟩,⟨Z2030,(R (R Z5361 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z6156 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z295,(R Z4294 u90 90),(R Z7288 u44 44),Z295⟩,⟨(R u71 Z1172 71),(R Z5030 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,(R (R Z5474 u91 91) u107 107),Z2402,Z2402⟩,⟨Z3425,Z6506,Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4554 u106 106) u107 107),(R Z7741 u28 28),(R (R Z492 u90 90) u106 106)⟩,⟨Z1554,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1554,Z1554⟩,⟨Z2620,(R Z5643 u53 53),Z2620,Z2620⟩,⟨Z3647,Z6739,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4764 u20 20) u53 53) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5192 u20 20) u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2939 57),(R (R Z5806 u50 50) u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3939 u107 107),Z6889,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4164 u20 20) u84 84),(R (R Z7133 u28 28) u44 44),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R (R Z4931 u22 22) u50 50),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2126 121),(R (R Z5389 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3247,Z6244,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z330 71),(R Z4342 u91 91),(R Z7557 u44 44),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2443,(R Z5511 u106 106),Z2443,Z2443⟩,⟨Z3489,(R Z6562 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4608 u53 53) u107 107),(R Z7762 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1601 u91 91),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2662,(R (R (R Z5711 u38 38) u50 50) u106 106),Z2662,Z2662⟩,⟨Z3713,Z6772,Z3713,Z3713⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4798 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1819,(R (R Z5225 u22 22) u106 106),Z1819,Z1819⟩,⟨(R u121 Z2961 121),Z5956,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3998,Z6911,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4203 u22 22),(R Z7167 u44 44),(R Z162 u20 20)⟩,⟨Z1073,(R (R Z4956 u91 91) u106 106),Z1073,Z1073⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5427 u53 53) u91 91),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R Z3315 u120 120),Z6394,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4408 u53 53),(R Z7608 u44 44),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2487 80),(R (R Z5553 u50 50) u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3547,Z6634,Z3547,Z3547⟩⟩,⟨⟨Z596,Z4670,(R Z7799 u44 44),Z596⟩,⟨Z1641,(R (R (R (R Z5151 u20 20) u50 50) u84 84) u106 106),Z1641,Z1641⟩,⟨Z2758,(R (R Z5738 u38 38) u50 50),Z2758,Z2758⟩,⟨Z3760,(R Z6835 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u80 Z798 80),Z4837,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1897 u53 53),(R (R Z5269 u22 22) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3034 57),Z6002,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z6972 u28 28),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u50 50),Z7021,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u118 118),(R (R Z5326 u90 90) u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3118,Z6080,Z3118,Z3118⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4267 u90 90) u100 100),Z7258,(R Z268 u22 22)⟩,⟨(R u7 Z1143 7),(R Z5007 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2342,(R (R Z5459 u38 38) u91 91),Z2342,Z2342⟩,⟨Z3372,(R Z6456 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z452,(R Z4510 u100 100),Z7716,Z452⟩,⟨Z1496,(R (R Z5102 u20 20) u84 84),Z1496,Z1496⟩,⟨(R u121 Z2548 121),(R Z5617 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z6710,Z3614,Z3614⟩⟩,⟨⟨Z651,(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7849 u44 44),Z651⟩,⟨(R u65 Z1695 65),(R (R (R Z5174 u20 20) u53 53) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2877 u103 103),(R (R Z5779 u53 53) u106 106),(R Z2877 u103 103),(R Z2877 u103 103)⟩,⟨Z3868,(R Z6870 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7062,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4915 u20 20) u50 50) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 Z2049 56),(R (R Z5368 u38 38) u90 90),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3209 126),Z6192,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4316 u91 91),(R (R Z7358 u28 28) u44 44),(R u7 Z306 7)⟩,⟨Z1182,(R Z5042 u50 50),Z1182,Z1182⟩,⟨Z2407,(R Z5481 u91 91),Z2407,Z2407⟩,⟨Z3433,Z6516,Z3433,Z3433⟩⟩,⟨⟨Z500,(R (R Z4567 u50 50) u106 106),(R Z7748 u28 28),Z500⟩,⟨Z1564,(R (R Z5119 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2633,(R (R Z5658 u38 38) u100 100),Z2633,Z2633⟩,⟨Z3654,Z6743,Z3654,Z3654⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4774 u22 22) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R Z5199 u22 22) u90 90) u107 107),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5824 u50 50) u53 53),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z3978 u20 20) u84 84),Z6893,(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u20 20) u84 84),(R Z7141 u44 44),Z88⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4939 u90 90),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5403 u50 50) u90 90),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3257,Z6272,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4355 u53 53) u91 91),(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5067 u20 20) u22 22) u50 50) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5517 u53 53),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3500,Z6580,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z577 80),(R Z4619 u107 107),(R Z7766 u28 28),(R u80 Z577 80)⟩,⟨(R Z1605 u91 91),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2666,(R (R Z5716 u38 38) u106 106),Z2666,Z2666⟩,⟨Z3719,(R Z6808 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4804 u91 91) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5234 u22 22),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5968,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4010 u106 106),Z6923,(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4216 u22 22) u106 106),Z7208,(R Z166 u20 20)⟩,⟨Z1105,(R (R Z4960 u50 50) u91 91),Z1105,Z1105⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z5433 u91 91) u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3321,Z6406,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),Z4420,(R Z7623 u44 44),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2491,(R Z5560 u50 50),Z2491,Z2491⟩,⟨Z3568,Z6646,Z3568,Z3568⟩⟩,⟨⟨Z620,(R Z4688 u50 50),Z7810,Z620⟩,⟨(R u80 Z1646 80),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2767 u118 118),(R Z5752 u38 38),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3764,(R Z6842 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4853 u38 38) u50 50),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1914,(R (R Z5276 u22 22) u106 106),Z1914,Z1914⟩,⟨(R (R Z3069 u91 91) u107 107),Z6012,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4058 u90 90),Z6979,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34434 ok34434)
