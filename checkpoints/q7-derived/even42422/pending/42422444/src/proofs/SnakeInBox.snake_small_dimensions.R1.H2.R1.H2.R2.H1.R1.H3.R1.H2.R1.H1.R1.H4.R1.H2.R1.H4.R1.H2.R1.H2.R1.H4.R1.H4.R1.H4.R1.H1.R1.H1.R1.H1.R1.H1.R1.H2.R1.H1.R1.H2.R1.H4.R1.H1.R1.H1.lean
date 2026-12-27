import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 6125057705276382412822) (lf 57349)) (node (lf 12819095707) (lf 136348502523988) (lf 936859785516154954) (lf 12819095707)) (node (lf 127007083520195) (lf 14630469686) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 666607514862911496) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 110511187435657) (lf 3359091) (lf 882806692369694746) (lf 110511187435657)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1008916274136924232) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976881) (lf 8191210127429340741640) (lf 7449976881) (lf 7449976881))) (node (node (lf 2214731785) (lf 981870486713761803) (lf 828755800930730020) (lf 2214731785)) (node (lf 532529) (lf 112160655638556) (lf 532529) (lf 532529)) (node (lf 6107603027) (lf 1103466580228128776) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 828752500785184780) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 1138742) (lf 8560289140584953397286) (lf 2214797333)) (node (lf 106115691405471) (lf 981886979388424244) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853149) (lf 91267719888934) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204357) (lf 3195211) (lf 999881586956959766) (lf 1204357)) (node (lf 87046201075363972785569808) (lf 139647305891926) (lf 8560226103384309628990) (lf 87046201075363972785569808)) (node (lf 4899528713) (lf 900822185693216826) (lf 4899528713) (lf 4899528713)) (node (lf 7047274569) (lf 8191047997842755108872) (lf 7047274569) (lf 7047274569))) (node (node (lf 42333143932933) (lf 3473789) (lf 8781650062872800903194) (lf 42333143932933)) (node (lf 26941055131661) (lf 1008889885857841176) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1035940071327039564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 918828887084204043) (lf 909828290805055524) (lf 10134659219)) (node (lf 65425170161687) (lf 9150593952646429409308) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 1103463281961631756) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 8560054939110678544396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897477251082) (lf 1008908580172857402) (lf 7674755355251759988778) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 5772050484) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424664121374) (lf 909820591472197674) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 1044916484389994516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 738675003700281370) (lf 1409359877)) (node (lf 1351717) (lf 15435874315) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 139650460008506) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040878251) (lf 7674584199774221926408) (lf 16040878251) (lf 16040878251))) (node (node (lf 7526974222789667537028) (lf 83572212285464) (lf 104465953177632) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 9371954879332323426328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 1117012562409111636) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 9060384820) (lf 828755801064947750) (lf 46732801122309)) (node (lf 11585104749883086422042) (lf 105564659515436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5704851481) (lf 1103472078725873686) (lf 5704851481) (lf 5704851481)) (node (lf 17249018049) (lf 7674701295563557027852) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 1144019867529101376) (lf 1044939574134423600) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 15435874356) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 134705745166440) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7674611227969055965204) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 6272640667264605274138) (lf 11074183301)) (node (lf 1035923583015338118) (lf 774702704428941336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 9150566950839874437184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735143) (lf 855758700152225800) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 774704900767711243) (lf 936859778536783904) (lf 1695889)) (node (lf 7449600047) (lf 1144000075715215388) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 17046683734) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 7453178237092054122508) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 105557411676171) (lf 7453340380972290916390) (lf 84023517546404981246148614)) (node (lf 12953559213) (lf 119858310889516) (lf 12953559213) (lf 12953559213)) (node (lf 12765696388194831515674) (lf 114357061681184) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 8781695091172493295628) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 1008918473160097803) (lf 891817192172601406) (lf 990895282651873428)) (node (lf 112713432342661) (lf 1116998268757737526) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 1103509466014089296) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 7231862349700968775702) (lf 548869)) (node (lf 14966841503) (lf 119855827861590) (lf 999913478834339920) (lf 14966841503)) (node (lf 1035937878814244998) (lf 1144037459110920246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 8191020976244990836744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 900803497552822404) (lf 3375481) (lf 1044936278955327514) (lf 900803497552822404)) (node (lf 10994520702001000833034) (lf 105563317338136) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130306155323595) (lf 8265123239698251857992) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726385) (lf 8560172030501967134728) (lf 7315726385) (lf 7315726385))) (node (node (lf 5436088337) (lf 10469212171) (lf 7674611236765148987428) (lf 5436088337)) (node (lf 3959873587) (lf 10469670940) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 134699301601288) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 6272640659568023879692) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 139647037456438) (lf 909820588183650346) (lf 101715094462613)) (node (lf 140200551866543) (lf 105558888153140) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008927827197264028) (lf 1103489671985922086) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162391) (lf 8559982885914686996500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3391821) (lf 999900282413105174) (lf 1204359)) (node (lf 3422904355) (lf 14630871130) (lf 8560199085085080240196) (lf 3422904355)) (node (lf 44535120437257) (lf 112162668904506) (lf 44535120437257) (lf 44535120437257)) (node (lf 991337) (lf 101164196823048) (lf 991337) (lf 991337))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 101166075904032) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 1143997876692221976) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 119860458373196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 94567328825388) (lf 1071957877390688292) (lf 10403111059)) (node (lf 136902151184537) (lf 9371981903129110954012) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120885333) (lf 134699570036748) (lf 8120885333) (lf 8120885333)) (node (lf 141304358887615) (lf 936825693676109836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120407194837147) (lf 900825483422728203) (lf 8191291210914331230250) (lf 120407194837147)) (node (lf 1153027620231151800) (lf 136347495596084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862875) (lf 16443179056) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 7305649324896429572116) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 855768595756744730) (lf 2483134469)) (node (lf 94569074278532) (lf 16644137080) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723248810) (lf 747672308155727880) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253969) (lf 83571944095768) (lf 114361557975072) (lf 253969)) (node (lf 8707709974640019669132) (lf 774704901438930972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 15435874388) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7674521151578461880332) (lf 958549) (lf 958549))) (node (node (lf 86321931657363) (lf 5771788299) (lf 909818389160394790) (lf 86321931657363)) (node (lf 103916399648923) (lf 109962706092076) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967193) (lf 1103489670912180246) (lf 8120967193) (lf 8120967193)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 109960223162440) (lf 909835981346619440) (lf 15944730714125)) (node (lf 14161600707) (lf 918836583665713206) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 1103496271069052996) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 1044916484390125588) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3359079) (lf 8560036932408750424090) (lf 188423)) (node (lf 3288653861) (lf 9150359763266782461976) (lf 3288653861) (lf 3288653861)) (node (lf 14698520779) (lf 9371954901322555981888) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 936823494652854280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302663) (lf 85771235524636) (lf 1071971067906097184) (lf 1302663)) (node (lf 12819226791) (lf 1144000075715231772) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 126458467762266) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 711652314142883974) (lf 9060384822) (lf 7305793449980110340134) (lf 711652314142883974)) (node (lf 1564735) (lf 136350985551916) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 134701180649508) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 6124994653782087483412) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1144026463994478603) (lf 1071961177267748926) (lf 1302559)) (node (lf 109964384813188) (lf 5772050486) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 1071978764957499486) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8781559987581718446100) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 7453232285785140805654) (lf 155659)) (node (lf 53328528777233) (lf 123151745466379) (lf 1071978769453793374) (lf 53328528777233)) (node (lf 44535120453701) (lf 1144040757645852726) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 675614714117668872) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 221195) (lf 3473785) (lf 7674737332057157451802) (lf 221195)) (node (lf 102815948431523) (lf 900803494129762328) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 8560181037701221892104) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14026940553) (lf 1144000076588236828) (lf 882795691481890852) (lf 14026940553)) (node (lf 12550824083) (lf 981870486714236956) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1103490769484300296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 8191102043237306908684) (lf 2007261) (lf 2007261))) (node (node (lf 101165338640532) (lf 918836583665713163) (lf 909828291207708714) (lf 101165338640532)) (node (lf 1144019871287689374) (lf 1144019866924613684) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701915) (lf 909818392448942118) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 81367081943060) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3539277) (lf 7453340372176197894166) (lf 1335435)) (node (lf 12013838499) (lf 15033491552) (lf 8560199086184591867974) (lf 12013838499)) (node (lf 7047094345) (lf 1144016568389894202) (lf 7047094345) (lf 7047094345)) (node (lf 16644907238) (lf 1044909887320227848) (lf 16644907238) (lf 16644907238))) (node (node (lf 95118293082253) (lf 3506559) (lf 101166210138144) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 1035911484024733720) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 136353133035596) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 11543085067) (lf 7305793448880598712356) (lf 14161240211)) (node (lf 136352328261784) (lf 864785690750533676) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272537) (lf 1103512759985618956) (lf 6510272537) (lf 6510272537)) (node (lf 1153061708850118878) (lf 882806691430170636) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 102815008776339) (lf 105558888153099) (lf 111063023042608) (lf 102815008776339)) (node (lf 140750441906360) (lf 704564) (lf 140750441906360) (lf 140750441906360)) (node (lf 140202699612367) (lf 134703730999344) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326241) (lf 8560027921910960783380) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 936833390257373210) (lf 4630814725)) (node (lf 94569074278532) (lf 702645110525100056) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560226109437932765320) (lf 12885590080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 7453232278088559411208) (lf 1941613) (lf 1941613))) (node (node (lf 253963) (lf 981868290979348504) (lf 936853181466918944) (lf 253963)) (node (lf 3288719399) (lf 8486276978811053899804) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 14630469718) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 6051225687487578062860) (lf 8523817079) (lf 8523817079))) (node (node (lf 85772108734610) (lf 123154631229492) (lf 855785095410728998) (lf 85772108734610)) (node (lf 102816351084699) (lf 981879282807242796) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449651839000) (lf 765696607303057434) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3350935) (lf 7674755338759085572108) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 13422878792) (lf 999910174259494960) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 12482723894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942032) (lf 1103496271203270726) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 999900282278887444) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7305676349792728727578) (lf 1237127)) (node (lf 7046832167) (lf 1143997876691959832) (lf 7046832167) (lf 7046832167)) (node (lf 8043708269824413548682) (lf 9371981922920320254016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 891813890416492552) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 864776894657298443) (lf 828753601907441700) (lf 1695903)) (node (lf 4362477615) (lf 864776896133988380) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 136354475212896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 101164465258508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 5771804683) (lf 7674737338654227218470) (lf 1253401)) (node (lf 69823216705591) (lf 105557411676212) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1103490771363348516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7453160227091591118868) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 119852807913479) (lf 999906881764573252) (lf 6375612447)) (node (lf 47834057990211) (lf 136347495596086) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273252903) (lf 630578716770140168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 101165136478230) (lf 548883)) (node (lf 87046200935750735069642768) (lf 126452897726550) (lf 8191246185913173721150) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 8265006138411358617658) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 8191029983444245594120) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 3375485) (lf 8781559990880253329434) (lf 1269899)) (node (lf 12550758563) (lf 8265060162915189489688) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 139651399532616) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 8781559980984648679432) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 94567328563244) (lf 999889283538354212) (lf 1812111379)) (node (lf 1387172460461588500) (lf 1116978477548617756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376054807) (lf 999873891919446024) (lf 6376054807) (lf 6376054807)) (node (lf 1810621) (lf 7010528436916257636364) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 102263641784378) (lf 7453340383171314171946) (lf 1269787)) (node (lf 1581121) (lf 13422362676) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 134701583302698) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 891794094777696276) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3260753) (lf 8191246163922941165590) (lf 1597603)) (node (lf 15235080355) (lf 1144037459715145824) (lf 8191291228506517274698) (lf 15235080355)) (node (lf 114912455614661) (lf 123157785346106) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960203) (lf 7010501413119470108680) (lf 16040960203) (lf 16040960203))) (node (node (lf 112710479093893) (lf 774702701744422923) (lf 909820588183601184) (lf 112710479093893)) (node (lf 103915460059277) (lf 9371927857734559154200) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 126450683002964) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 102258474123275) (lf 8560199067492894195748) (lf 29139004497941)) (node (lf 32439015923739) (lf 11543167020) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510256201) (lf 134700106907668) (lf 6510256201) (lf 6510256201)) (node (lf 17249067257) (lf 999900281742016524) (lf 17249067257) (lf 17249067257))) (node (node (lf 6862900449933387776138) (lf 12886007872) (lf 130854232637488) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 14630469684) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 134706147213360) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457321) (lf 7674593213570546450452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 6272631660065350516762) (lf 13221568645)) (node (lf 6912663591) (lf 9150287705672744402968) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 1008911876090413120) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 765686706665242632) (lf 1941709) (lf 1941709))) (node (node (lf 1187979) (lf 1035911486239457304) (lf 909834881834975264) (lf 1187979)) (node (lf 4228243499) (lf 85767678754844) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 1117015860944044118) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 828747003226963980) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 139646432870411) (lf 936849888703545382) (lf 1237015)) (node (lf 846779546229620890) (lf 1116987273641623596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033349713947) (lf 134701180551200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 8191291194421656813580) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 112159514853452) (lf 1044949469739221040) (lf 103914386137229)) (node (lf 11953832472922519257092) (lf 981890277923356726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140752589668560) (lf 936859781019861066) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 8560145015501272629268) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4899151881) (lf 3441009) (lf 8781415875692177211418) (lf 4899151881)) (node (lf 7046733833) (lf 1008889885857595416) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 1008916274136907848) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 1044936277747367944) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1140957193) (lf 85767544340491) (lf 7674593222366639472676) (lf 1140957193)) (node (lf 401453) (lf 7527172387765978988572) (lf 401453) (lf 401453)) (node (lf 1008921229322158224) (lf 139654620758136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284664) (lf 909804095509102604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619768329) (lf 123151745204235) (lf 8560199068592405823526) (lf 18143619768329)) (node (lf 96114251527134608856825886) (lf 442420) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 990912328639266970) (lf 1103509463061299236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 6125012668180596998164) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 123151745449995) (lf 936857586492899398) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 704566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 5682263782215928414216) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 101165136347158) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 6272631657866327261206) (lf 90117)) (node (lf 14966579355) (lf 136348770959444) (lf 999910180299456586) (lf 14966579355)) (node (lf 127007486189767) (lf 1117012562409111606) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 7010429355525432049672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 684626317392527492) (lf 3424627) (lf 909828290133966874) (lf 684626317392527492)) (node (lf 25841543503907) (lf 102264782405656) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124497688531337228) (lf 13422477384) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944145) (lf 8560145008904202862600) (lf 7449944145) (lf 7449944145))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 7010528450110397169700) (lf 3288473609)) (node (lf 1466419) (lf 85767679016988) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 134699301470216) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 7010501415318493364236) (lf 1007675) (lf 1007675))) (node (node (lf 1677893641) (lf 126452897726518) (lf 8781650069469870669862) (lf 1677893641)) (node (lf 140200686117051) (lf 12482723892) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 101166210785318) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335429) (lf 3244363) (lf 855785094336987158) (lf 1335429)) (node (lf 1335331) (lf 1008926169741606923) (lf 8560289153779092930622) (lf 1335331)) (node (lf 57729259986953) (lf 8265042167208377647162) (lf 57729259986953) (lf 57729259986953)) (node (lf 860263) (lf 738665108095631368) (lf 860263) (lf 860263))) (node (node (lf 42334217805837) (lf 3506557) (lf 747687700647411744) (lf 42334217805837)) (node (lf 59926672416811) (lf 10201235480) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 1117004865827668044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 94563637493771) (lf 936849888569327652) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 126454307012636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 666609718919331852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 8781415867995595816972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 12482723851) (lf 8191264189316566958122) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 123151745450036) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424395685918) (lf 1103503965905731626) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473693) (lf 6125057704176870785044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 747682203089240090) (lf 2483101701)) (node (lf 3557072931) (lf 16643981319) (lf 3557072931) (lf 3557072931)) (node (lf 128106595147913) (lf 9371981919621785370682) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040681643) (lf 8191093033839028895752) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046280383705464964) (lf 837753097467133963) (lf 107764488110112) (lf 7527046280383705464964)) (node (lf 1062952877763674276) (lf 126454038577176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448519) (lf 15033172052) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 828744804203675660) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 5637570571) (lf 7453250308979743342630) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 8486367059599694495788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120868889) (lf 1103473178237517846) (lf 8120868889) (lf 8120868889)) (node (lf 17248821441) (lf 8191210129628363997196) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 1144019866924613643) (lf 891820483057057840) (lf 1286173)) (node (lf 14161584323) (lf 16643981364) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 134706147819630) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 101165002260500) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 828753601236353050) (lf 13221666949)) (node (lf 126455045701766) (lf 8264916047727113371672) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893214411) (lf 123158187999296) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 882780298319101960) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 774704907143184412) (lf 1044946171204288544) (lf 1302667)) (node (lf 11745452199) (lf 837755296490635292) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 1144040757645852758) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 7674539165976971395084) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279848181766) (lf 109960223064118) (lf 7674701309857208188966) (lf 84023517546408279848181766)) (node (lf 12953559197) (lf 123156845821996) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825607806998102042) (lf 122053643190304) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 1008918476045942860) (lf 909831590682116158) (lf 990895282651873420)) (node (lf 112163609419970) (lf 13422362678) (lf 112163609419970) (lf 112163609419970)) (node (lf 1892579) (lf 1071971068376105040) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 7674584207470803320854) (lf 155655)) (node (lf 53328528793629) (lf 119852807929867) (lf 1044949475108126800) (lf 53328528793629)) (node (lf 1035941177416278150) (lf 15435874358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 675614713043927048) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900803498022609030) (lf 3408249) (lf 7453340374375221149722) (lf 900803498022609030)) (node (lf 10994520702000933650442) (lf 8486367048604578218008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 119860189937736) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 7453376393276635529224) (lf 7047094321) (lf 7047094321))) (node (node (lf 5436219409) (lf 10470121500) (lf 8560054952304818077732) (lf 5436219409)) (node (lf 3959840803) (lf 1035913683047972892) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 134702523547656) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 828753600296828940) (lf 2105565) (lf 2105565))) (node (node (lf 101715094462601) (lf 139646432886795) (lf 936842186350526506) (lf 101715094462601)) (node (lf 140200551866527) (lf 981890277923356724) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 738671705165398036) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3440973) (lf 1044936278686892054) (lf 1335431)) (node (lf 6644129827) (lf 1144034161180262490) (lf 8191291225207982391364) (lf 6644129827)) (node (lf 7047028805) (lf 9371864826031473524794) (lf 7047028805) (lf 7047028805)) (node (lf 860233) (lf 909801896485847048) (lf 860233) (lf 860233))) (node (node (lf 81000834017453136398098442) (lf 3408255) (lf 909817289648668704) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 981868287690981400) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 981879282806915083) (lf 7453340379872779288612) (lf 12013723795)) (node (lf 12886417560) (lf 864785690750517292) (lf 12886417560) (lf 12886417560)) (node (lf 5839167513) (lf 936825696159399948) (lf 5839167513) (lf 5839167513)) (node (lf 140204310388959) (lf 999876089398820876) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102814874558611) (lf 918839882200645643) (lf 104465953177648) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 139646433132596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025195679) (lf 12349038640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 7453223277486374420500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 882790193923620890) (lf 4630618117)) (node (lf 11544076450) (lf 17046683659) (lf 11544076450) (lf 11544076450)) (node (lf 128107132035209) (lf 112163071557696) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857723052202) (lf 828753600028393480) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385041) (lf 83572212531224) (lf 122058139484192) (lf 385041)) (node (lf 1062952877763625100) (lf 7084324429206577840156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972619) (lf 16643981396) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 8191029985643268849676) (lf 958517) (lf 958517))) (node (node (lf 86321931657349) (lf 9328836660) (lf 936839987327270950) (lf 86321931657349)) (node (lf 105015911276715) (lf 8265060173910305767468) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792315561036808216) (lf 936831193717538838) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3227907) (lf 8191246158425383026700) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 109960223178824) (lf 999907975236206640) (lf 18143888187405)) (node (lf 15235342531) (lf 102260219002934) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 1103509465208782916) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391789) (lf 855785094202769428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3424615) (lf 765696602269892634) (lf 319495)) (node (lf 2617548809) (lf 10200973336) (lf 2617548809) (lf 2617548809)) (node (lf 13893198019) (lf 126456722931776) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291503) (lf 1044909887320358920) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433735) (lf 85765531074571) (lf 1044957166320730144) (lf 1433735)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 136354072559706) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 738667307118886924) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83573018345606) (lf 5637586955) (lf 7453367402570055188518) (lf 83573018345606)) (node (lf 35738356244535) (lf 139649520484396) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 90168208261156) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 6272568606372032331796) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 9060401236) (lf 891820490707484740) (lf 2214846491)) (node (lf 112163408068740) (lf 119852807913526) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273482279) (lf 1103512766159634536) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440955) (lf 8191291198819703324692) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 7674593214670058078230) (lf 286731)) (node (lf 53330676293661) (lf 123154631229526) (lf 7453367415764194721854) (lf 53330676293661)) (node (lf 4899528773) (lf 1144050653250650166) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 828744803935240200) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 352267) (lf 3539321) (lf 8191246166121964421146) (lf 352267)) (node (lf 11611234467) (lf 8265042148516679974936) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 9371954905720602493000) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 7674755336560062316552) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114358941221000) (lf 94561490010123) (lf 891802890870849572) (lf 114358941221000)) (node (lf 102266595197074) (lf 1008892084881113116) (lf 102266595197074) (lf 102266595197074)) (node (lf 5839151175) (lf 1103492968507588616) (lf 5839151175) (lf 5839151175)) (node (lf 2007229) (lf 8560036924712169029644) (lf 2007229) (lf 2007229))) (node (node (lf 828746454143238280) (lf 102263641767994) (lf 936849888971980842) (lf 828746454143238280)) (node (lf 9371810785588751483038) (lf 109956800512052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 101165002129428) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3178833) (lf 8191210135125922136086) (lf 1597579)) (node (lf 15235063971) (lf 15033171979) (lf 8560226107782356140102) (lf 15235063971)) (node (lf 5436416009) (lf 12482953274) (lf 5436416009) (lf 5436416009)) (node (lf 15638249672) (lf 6125057697579801018376) (lf 15638249672) (lf 15638249672))) (node (node (lf 112710479126669) (lf 3539327) (lf 909818389160312864) (lf 112710479126669)) (node (lf 103915460059301) (lf 1116976278525362200) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 139651667968076) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7674728330355460833316) (lf 7748434236364146507923)) (node (lf 1531963) (lf 94563637575724) (lf 1531963) (lf 1531963)) (node (lf 8120885321) (lf 1071933685383413772) (lf 8120885321) (lf 8120885321)) (node (lf 1153061708850118846) (lf 891813890684928012) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 120407194820755) (lf 981890277923356683) (lf 114361557975088) (lf 120407194820755)) (node (lf 1597507) (lf 126450683002932) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 134704133701680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 747678905225494548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 999883785980084250) (lf 9463472261)) (node (lf 11544076420) (lf 8264843990133075312664) (lf 11544076420) (lf 11544076420)) (node (lf 1044945627757707400) (lf 1116998268757901376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893005) (lf 7674593206973476683784) (lf 893005) (lf 893005))) (node (node (lf 385035) (lf 1008889888475185176) (lf 999903577189629984) (lf 385035)) (node (lf 4228259887) (lf 864776894657495068) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1117012562409111638) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 83572884127876) (lf 425995) (lf 882806693175001126) (lf 83572884127876)) (node (lf 855787295844221098) (lf 1008900880974118956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 909811795379175450) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1117002667811340360) (lf 1044946171204288560) (lf 103914386186389)) (node (lf 1613893) (lf 1035930175722176566) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 999907976779907142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 1044936278552674324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3309935) (lf 7453250302382673575962) (lf 1368199)) (node (lf 7046750217) (lf 837753097467379736) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 9372062987713613070400) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 909828288926007304) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 918820090991050763) (lf 7231871364596804927524) (lf 1695919)) (node (lf 401455) (lf 8043645193033766928412) (lf 401455) (lf 401455)) (node (lf 8265082710607389065360) (lf 139653010145376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 855760899175350284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619768341) (lf 9328836662) (lf 8191246172719034187814) (lf 18143619768341)) (node (lf 69823216705567) (lf 112155286749236) (lf 69823216705567) (lf 69823216705567)) (node (lf 999920078253867210) (lf 1103492970386636836) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 119852807913483) (lf 1044942878038360132) (lf 2080595991)) (node (lf 56630151012419) (lf 139646433132598) (lf 56630151012419) (lf 56630151012419)) (node (lf 65428391780423) (lf 7453115184498247565320) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162431) (lf 7453178242589612261398) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 855766396733620246) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820312) (lf 136348502523990) (lf 7674755366246876266558) (lf 87046201075363972919820312)) (node (lf 57729796874311) (lf 105565599039546) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 693629111553441800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 3391869) (lf 8191291202118238208026) (lf 1400971)) (node (lf 6862972516324592599178) (lf 112160387203096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 8191291192222633558024) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1044925280483147812) (lf 1812127763)) (node (lf 34638307680279) (lf 119857237147676) (lf 34638307680279) (lf 34638307680279)) (node (lf 7986667591) (lf 1103503963624030216) (lf 7986667591) (lf 7986667591)) (node (lf 1153055660864929980) (lf 7305676342096147333132) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 50031738724379) (lf 102260353220619) (lf 8191210146121038413866) (lf 50031738724379)) (node (lf 35738356162593) (lf 1035937872303685684) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 1103489672254357546) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293467) (lf 909808493555613716) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7674755344256643710998) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1144037459110920203) (lf 8560289163674697580624) (lf 12013887651)) (node (lf 128106595147973) (lf 9371954898024021098554) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960171) (lf 7231862342004387381256) (lf 16040960171) (lf 16040960171))) (node (node (lf 112711552835717) (lf 83571943833624) (lf 12348424224) (lf 112711552835717)) (node (lf 130303739125901) (lf 123155503644696) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 136347495612500) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 102263909990452) (lf 8560226089090658467876) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 837764094328520748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967253) (lf 134702523645972) (lf 8120967253) (lf 8120967253)) (node (lf 17249067233) (lf 1044936278015803404) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043492070650799079562) (lf 12885426187) (lf 891817184522125360) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 1117012562409111604) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 134703329247300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522857) (lf 8191102047635353419796) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 738675004505620506) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 9371648634557661675544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 12885606464) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941677) (lf 7453250292487068925960) (lf 1941677) (lf 1941677))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 936856480001851424) (lf 1187975)) (node (lf 7449468971) (lf 10469408796) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 1144037459110920278) (lf 5436448841) (lf 5436448841)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 102258474139659) (lf 999900283486847014) (lf 47832447000599)) (node (lf 12953559227) (lf 11543429164) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844703002698) (lf 16442064928) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 8781587004781436207116) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 112155958018059) (lf 1071971067906097200) (lf 121506572181645)) (node (lf 11953868501719538221060) (lf 1008911876090232886) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140752589652176) (lf 999910175803162698) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506485) (lf 7453367392674450538516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 909811792090628122) (lf 79791760533807327459983364)) (node (lf 7046832137) (lf 10200989720) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710733) (lf 13422461000) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 1071957875511640072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731789) (lf 85771235786780) (lf 8191102056431446442020) (lf 2214731789)) (node (lf 35737416605713) (lf 900805693018800156) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229187940496) (lf 1103458883646619656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1121531563521933496) (lf 936825693675978764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214797335) (lf 123154631229494) (lf 8781559997477323096102) (lf 2214797335)) (node (lf 96114251527134608588390430) (lf 139646432886836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 1103512761596231716) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 6272586620770541846548) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1106004) (lf 999907981276201030) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 126450683002934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 666607513789169672) (lf 128108608643271) (lf 128108608643271)) (node (lf 3350935) (lf 909809593067241494) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 738672805482364950) (lf 155653)) (node (lf 12819095703) (lf 139647037456468) (lf 1044946176573243466) (lf 12819095703)) (node (lf 927851487757353094) (lf 15033172022) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805324288199) (lf 7453151213295266594824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7379382255801213173892) (lf 3539315) (lf 936849887898239002) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 9371783742546483036184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1117002666804428872) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 7305793433487435923464) (lf 7449944113) (lf 7449944113))) (node (node (lf 5435957257) (lf 1008892087766876188) (lf 7231889378995314442276) (lf 5435957257)) (node (lf 3691421747) (lf 981870486714220572) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 208915397509228) (lf 7453223273088327909388) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214797321) (lf 126453166161974) (lf 101166478655530) (lf 2214797321)) (node (lf 140200686117039) (lf 1144016568389681204) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304989) (lf 134702523793446) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 7453178241490100633620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3342667) (lf 909828289865531414) (lf 1597573)) (node (lf 2885984291) (lf 1008926172627337306) (lf 7674737355146901635140) (lf 2885984291)) (node (lf 5436416069) (lf 109963645616186) (lf 5436416069) (lf 5436416069)) (node (lf 8121032807) (lf 747672307484590088) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 765702099425329184) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1035911484024717336) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1008918473160179788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007715) (lf 666609712812425228) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 94567328809004) (lf 999900283352629284) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 136349911810076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272597) (lf 1103472078054785036) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544902398014) (lf 101164465389580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87421711769747) (lf 12483387450) (lf 8560199070791429079082) (lf 87421711769747)) (node (lf 141300197744825) (lf 688180) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658223678075989245982) (lf 1103512761998884906) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 738671705970737172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 765696601867157530) (lf 4630585349)) (node (lf 29140078338083) (lf 16644104312) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035269) (lf 9372062984415078187066) (lf 128107132035269) (lf 128107132035269)) (node (lf 15235375275) (lf 8560027915313891016712) (lf 15235375275) (lf 15235375275))) (node (node (lf 7527046286980775231620) (lf 837753102903230488) (lf 108863999754272) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 136349643374616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1117015860944044116) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 7010438364923710062604) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83418980732527781374738436) (lf 9328820276) (lf 101166210220070) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 9150449846254446313516) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967241) (lf 134700241125398) (lf 8120967241) (lf 8120967241)) (node (lf 1157564758855778496) (lf 7453367388276404027404) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236565) (lf 918844280247222279) (lf 909834881834975280) (lf 18143888236565)) (node (lf 15235326147) (lf 17046683700) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 936853183950094398) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 909808493555744788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7453232287984164061210) (lf 13221798021)) (node (lf 126455515504774) (lf 94568200896536) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410282221763) (lf 8486511185782886891584) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523735119) (lf 891787497708060680) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433739) (lf 85770967089180) (lf 999913472794427424) (lf 1433739)) (node (lf 12819226795) (lf 864776894657511452) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 123159932829786) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 8191048000041778364428) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 112155286749195) (lf 8191210143922015158310) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 9150593961442522431532) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 134705744511008) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 675621310113693716) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 13690830859) (lf 936853188446388286) (lf 8117414155484147122316)) (node (lf 918844288368394372) (lf 13690830902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1103512764549021776) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 8191264177221939052564) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 747680004737122326) (lf 286727)) (node (lf 35736342732825) (lf 119856096297046) (lf 1071971072872398928) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 16643981366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 6051207670890045292552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 3424633) (lf 7674701303260138422298) (lf 1138699)) (node (lf 102816082665643) (lf 9371810764144247308312) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 9371927884122838220872) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479568) (lf 7674737322161552801800) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 101166076002340) (lf 9731940489)) (node (lf 3959840787) (lf 1116978477548601372) (lf 3959840787) (lf 3959840787)) (node (lf 119860928987282) (lf 1103486371437723656) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105533) (lf 7305658327697637818380) (lf 2105533) (lf 2105533))) (node (node (lf 101715094446217) (lf 864793387331960843) (lf 1044928579018031146) (lf 101715094446217)) (node (lf 864796144299262110) (lf 12885426228) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034775) (lf 909818392046288934) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 747678904554356756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1071957876451164182) (lf 1597575)) (node (lf 11208532131) (lf 1144034160575987723) (lf 8560226106682844512324) (lf 11208532131)) (node (lf 4899512329) (lf 12482936890) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 936823494652723208) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720901) (lf 3441023) (lf 1044925280483049504) (lf 86321394720901)) (node (lf 11068532859376786292772) (lf 1008889885857857560) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 666609713886167052) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1008900880973791243) (lf 7674701308757696561188) (lf 14161207443)) (node (lf 16644571321) (lf 94563637559340) (lf 16644571321) (lf 16644571321)) (node (lf 6510272585) (lf 999876090942701580) (lf 6510272585) (lf 6510272585)) (node (lf 140204310388927) (lf 1044912086343614476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407060603027) (lf 105558753935371) (lf 107764488110128) (lf 120407060603027)) (node (lf 140750441922748) (lf 119852807929908) (lf 140750441922748) (lf 140750441922748)) (node (lf 140202833862863) (lf 134703328297008) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 7674584206371291693076) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 891797393312579610) (lf 2483200005)) (node (lf 94569074278532) (lf 6346382606463792283672) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 9371864829330008408128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129757540335786) (lf 7231871349203642138632) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647185) (lf 83571944112152) (lf 127555697704992) (lf 647185)) (node (lf 1433647) (lf 774704903452196892) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 17046683732) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 8781325796003048243212) (lf 2040053) (lf 2040053))) (node (node (lf 702645114753925252) (lf 119852807651339) (lf 999890383049981990) (lf 702645114753925252)) (node (lf 105015911276699) (lf 112161729380396) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900401952093700120) (lf 1103509462121775126) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260675) (lf 8560181039900245147660) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 981894675969933323) (lf 1071965570347876400) (lf 1279039888305635340)) (node (lf 14161633475) (lf 102260353220662) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 1103512763743715396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 909828289731313684) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3457383) (lf 828755800259641370) (lf 581639)) (node (lf 7046750245) (lf 1035911484024455192) (lf 7046750245) (lf 7046750245)) (node (lf 14698537163) (lf 136352327729216) (lf 14698537163) (lf 14698537163)) (node (lf 13503584176538181550126) (lf 855785093397463048) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 85771235541020) (lf 6272640672762163413028) (lf 1695879)) (node (lf 16040583343) (lf 102265050841116) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 139652607492186) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 747674506507845644) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86871620378758) (lf 9328820278) (lf 7674728331454972461094) (lf 86871620378758)) (node (lf 69823350956091) (lf 9371981911925203976236) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 134702523777060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 828744804740546580) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 5772050443) (lf 909834889216999492) (lf 2214846487)) (node (lf 112163609419908) (lf 123151745450038) (lf 112163609419908) (lf 112163609419908)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473723) (lf 8560226080294565445652) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 8191102048734865047574) (lf 548875)) (node (lf 53330676293657) (lf 1106006) (lf 7674728344649111994430) (lf 53330676293657)) (node (lf 57729259987013) (lf 7527136375461634375738) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 7453160220494521352200) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 3187075) (lf 7674755346455666966554) (lf 614411)) (node (lf 12550774955) (lf 109961363914776) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 126457259802696) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 8191264170624869285896) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1204243) (lf 94567328546860) (lf 909817289648767012) (lf 1204243)) (node (lf 1387172460461703204) (lf 10469687324) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839151127) (lf 1103496267042521096) (lf 5839151127) (lf 5839151127)) (node (lf 1941725) (lf 8781397853597086302220) (lf 1941725) (lf 1941725))) (node (node (lf 101165338640520) (lf 102260219002891) (lf 999900283755282474) (lf 101165338640520)) (node (lf 1144019871287591070) (lf 109956934729780) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 52232909938767) (lf 1103509463195516966) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 855765297221861396) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7453367393773962166294) (lf 1335443)) (node (lf 11476983971) (lf 15033524320) (lf 8560289158177139441734) (lf 11476983971)) (node (lf 57729796874249) (lf 1144016568389910586) (lf 57729796874249) (lf 57729796874249)) (node (lf 16644907208) (lf 738665108900970504) (lf 16644907208) (lf 16644907208))) (node (node (lf 112711552868493) (lf 702645113813434392) (lf 936839987327189024) (lf 112711552868493)) (node (lf 95119232770189) (lf 1143997876692238360) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 123151745466452) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1144008871808172043) (lf 7674737337554715590692) (lf 1220629)) (node (lf 34638576115739) (lf 94563771793452) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839069209) (lf 1103472078591655956) (lf 5839069209) (lf 5839069209)) (node (lf 1153061708849987774) (lf 909828289194442764) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073901723) (lf 1008911878707740736) (lf 122058139484208) (lf 120409073901723)) (node (lf 4765294659) (lf 136347495612468) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 122053643190320) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 1044919782924877850) (lf 10000343173)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 1144019866924777536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 892973) (lf 8191102041038283653128) (lf 892973) (lf 892973))) (node (node (lf 647199) (lf 1008889888743620632) (lf 1044939574134423584) (lf 647199)) (node (lf 7449485359) (lf 900805692213329948) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 15033172054) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 1138740) (lf 891813892429758502) (lf 85771907383428)) (node (lf 855787295844221082) (lf 11543412780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909905947) (lf 936833392740794394) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 8560199054298754662412) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 1144024265575612488) (lf 1071967769371164720) (lf 103914386186381)) (node (lf 46734412161093) (lf 918839882200645686) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 1103509465343000646) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 1071957876316946452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3375473) (lf 7674611231267590848538) (lf 1630343)) (node (lf 3288637449) (lf 864774695634255896) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921925) (lf 112163608428616) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 936849886690279432) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 918820095219302428) (lf 7305658340891777351716) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 105563585773596) (lf 4362477615) (lf 4362477615)) (node (lf 941365585509941392) (lf 136354877866086) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284712) (lf 882782497342226444) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13745439023113) (lf 119852807667723) (lf 7674755353052736733222) (lf 13745439023113)) (node (lf 69823216672815) (lf 5637586996) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867162) (lf 1103496268921569316) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8191029990041315360788) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 119856096297044) (lf 1071964475802632260) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 119852807929910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 7674539171474529533974) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 909809593067372566) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 139647037456470) (lf 8560199081786545356862) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 8486367067296275890234) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 6051225685288554807304) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3416479) (lf 8560226083593100328986) (lf 1663115)) (node (lf 1417261) (lf 9150503878454858579992) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1008918473160163404) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007735) (lf 8560226073697495678984) (lf 1007735) (lf 1007735))) (node (node (lf 3422740499) (lf 837764098019508268) (lf 855785095276511268) (lf 3422740499)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839052823) (lf 1103509461182251016) (lf 5839052823) (lf 5839052823)) (node (lf 2089087) (lf 7453250294686092181516) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 102263910219834) (lf 7453367404769078444074) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1117002666804314164) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664186958) (lf 1103490771766001706) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3375389) (lf 936830091722489876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8560199059796312801302) (lf 1089541)) (node (lf 15235113123) (lf 1144037459983581280) (lf 8781695136252470034526) (lf 15235113123)) (node (lf 110514274869385) (lf 126456320278586) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906463915) (lf 7305649318299359805448) (lf 15906463915) (lf 15906463915))) (node (node (lf 112711552966797) (lf 83572212269080) (lf 111055640854560) (lf 112711552966797)) (node (lf 103915460010125) (lf 8486511163792654336024) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 139646433149012) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8559955859918876213260) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 105557411659787) (lf 8560289139485441769508) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 102266124582956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510256153) (lf 936830094205911060) (lf 6510256153) (lf 6510256153)) (node (lf 17249067201) (lf 7305766414088694906892) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618172539944263818) (lf 1035933476472012864) (lf 909831583300042800) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 15033172020) (lf 6644359235) (lf 6644359235)) (node (lf 1144037465621381278) (lf 134703463465030) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 8560036929110215540756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 828752501724708890) (lf 11074117765)) (node (lf 127005338427555) (lf 774702702281457688) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 1144019866924793920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7674611221371986198536) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 1143997877296545816) (lf 999906875724562464) (lf 1302673)) (node (lf 4228243495) (lf 1035913683047710748) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 15435874390) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 7231817308207136849932) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 102263909990454) (lf 1044936279760633894) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 1035922479141011500) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002650) (lf 16443179040) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 8560289126291302236172) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 981896874993221643) (lf 1044957166320730160) (lf 846763051944411276)) (node (lf 11953868503918762827780) (lf 12885426230) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1859683) (lf 1103509465611436106) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7674728321559367811092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 936833390257504282) (lf 84122371432581)) (node (lf 1333122667527847972) (lf 1116976278525100056) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388872717) (lf 1117002666804412488) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 7453340364479616499720) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 85767678558219) (lf 8560036937906308562980) (lf 3288473613)) (node (lf 4362477613) (lf 900805693153017884) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1103463281693196296) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 1044912086343483404) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677910025) (lf 1105974) (lf 8191291208715307974694) (lf 1677910025)) (node (lf 96114251522628260181950494) (lf 864793387331960884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305051) (lf 91267317235750) (lf 15101305051) (lf 15101305051)) (node (lf 3424531) (lf 828747003763834900) (lf 3424531) (lf 3424531))) (node (node (lf 6375858207) (lf 688139) (lf 1044943977549987910) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 139646433148982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 6051198663690790535176) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375425) (lf 936831191234117654) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 828752501456273430) (lf 286725)) (node (lf 14966579351) (lf 139646433132555) (lf 1071967774337515594) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1117015860944044086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 7674512142180183867400) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 900799099506311300) (lf 3252619) (lf 999900282681540634) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 8265006119719660945432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 1144024264971305032) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449747505) (lf 7674728314962298044424) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288604689) (lf 10469212167) (lf 7453250307880231714852) (lf 3288604689)) (node (lf 3959857203) (lf 1008892084881096732) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1103473177297993736) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 8560027917512914272268) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 136348770959414) (lf 882798990016774186) (lf 84122774184073)) (node (lf 140200686117023) (lf 918839882200645684) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832738461) (lf 101166210834470) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 7674539170375017906196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138823) (lf 3375437) (lf 936849887629803542) (lf 1138823)) (node (lf 2886000675) (lf 14630469643) (lf 8560181070686570725444) (lf 2886000675)) (node (lf 57729796874309) (lf 9150485882748046737466) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 74770012176392) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 90163174998048) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1116976278525345816) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 13690912844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 94563771711499) (lf 1044936279626416164) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 139648446742556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167561) (lf 1103473177566429196) (lf 5839167561) (lf 5839167561)) (node (lf 141304358887647) (lf 909804095509233676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 102815008792731) (lf 1144016568389681163) (lf 8781559999676346351658) (lf 102815008792731)) (node (lf 106115624304824) (lf 126450682986548) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025195727) (lf 12348989488) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 828752501322055700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 101165404782618) (lf 1409392645)) (node (lf 3557138469) (lf 16643981323) (lf 3557138469) (lf 3557138469)) (node (lf 114912455598217) (lf 109964048269376) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723248842) (lf 6272640657369000624136) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139275) (lf 864774695634010123) (lf 111063023042592) (lf 139275)) (node (lf 1062952877763674252) (lf 774704901304713244) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730831) (lf 1144037459110920276) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 7453160222693544607756) (lf 991349) (lf 991349))) (node (node (lf 83418980840616371656237074) (lf 9060401204) (lf 891803990382477350) (lf 83418980840616371656237074)) (node (lf 105016045559963) (lf 9371810775139363586092) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510157849) (lf 134702523662358) (lf 6510157849) (lf 6510157849)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 109956800512007) (lf 936856480001851440) (lf 18143888236557)) (node (lf 13624729795) (lf 864793387331960886) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1103490773510832196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 936830091722620948) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3514795) (lf 7674593216869081333786) (lf 73735)) (node (lf 1035923583015338118) (lf 8486276976612030644248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 9150593972437638709312) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 909801896485978120) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695883) (lf 85765396856843) (lf 1044949469739221024) (lf 1695883)) (node (lf 16040452267) (lf 10469425180) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 9150593986731289870426) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 8559982881516640485388) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 112159514787894) (lf 8560145025396877279270) (lf 711652314142883974)) (node (lf 864795044787617948) (lf 126455380754476) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610379350171) (lf 1103473179177041956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651824268) (lf 13691347020) (lf 999903583229689918) (lf 990895282651824268)) (node (lf 918844288368394372) (lf 1144026463994478646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1103509466953613406) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 8560199058696801173524) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 828753600967917590) (lf 548871)) (node (lf 53328528777241) (lf 123154362794070) (lf 1044957171689521246) (lf 53328528777241)) (node (lf 1646665) (lf 17046683702) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 6124994647185017716744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 3449251) (lf 7453376403172240179226) (lf 106507)) (node (lf 11745468587) (lf 900803493995544600) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 123158724870216) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657385143260479536) (lf 8191246156226359771144) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14026940557) (lf 1144000075715018763) (lf 855774093315014692) (lf 14026940557)) (node (lf 12550824099) (lf 1144000075715477532) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 1103489669972656136) (lf 5704818709) (lf 5704818709)) (node (lf 2007277) (lf 7453232280287582666764) (lf 2007277) (lf 2007277))) (node (node (lf 84122707067016) (lf 900822184887795723) (lf 891813892698193962) (lf 84122707067016)) (node (lf 1144019871287689390) (lf 1035933474257109044) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690034767) (lf 1103492970520854566) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 765693303332274196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3490125) (lf 7305766419586253045782) (lf 1204363)) (node (lf 11476967587) (lf 1144034161448697946) (lf 7674755370644922777670) (lf 11476967587)) (node (lf 57729259970569) (lf 1035930175722389562) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 999873890375434248) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95117487743109) (lf 3473791) (lf 91262686642208) (lf 95117487743109)) (node (lf 11068532859376786292748) (lf 10201251864) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 828743704692031500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1008900883859898412) (lf 8560145024297365651492) (lf 12013756563)) (node (lf 16644513944) (lf 11543150636) (lf 16644513944) (lf 16644513944)) (node (lf 8120967255) (lf 1071933684980760588) (lf 8120967255) (lf 8120967255)) (node (lf 140203773386943) (lf 855785093665898508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073885339) (lf 105562176667712) (lf 108863999754288) (lf 120409073885339)) (node (lf 140750441922744) (lf 123151745466420) (lf 140750441922744) (lf 140750441922744)) (node (lf 140202833862815) (lf 134703462531120) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 8191093040436098662420) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 909811792090497050) (lf 4630683653)) (node (lf 11074289796) (lf 702645110390882328) (lf 11074289796) (lf 11074289796)) (node (lf 936859236700815496) (lf 1008911876090396736) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857051963562) (lf 7305658325498614562824) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 90119) (lf 83572212547608) (lf 909831583300042784) (lf 90119)) (node (lf 3288719403) (lf 94568469331996) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1144040757645852756) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 693631310576697356) (lf 2023543) (lf 2023543))) (node (node (lf 702645114753925252) (lf 119856096297012) (lf 1044926379994775590) (lf 702645114753925252)) (node (lf 105015911211163) (lf 94563772039212) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449786056728) (lf 765696606900404250) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293443) (lf 8781541968785162420236) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 1008916274136809483) (lf 936859778536783920) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1008908577555300406) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 936857581996605510) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 936849887495585812) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3162479) (lf 7010528444612839030810) (lf 1122439)) (node (lf 3288653833) (lf 1116976278525083672) (lf 3288653833) (lf 3288653833)) (node (lf 14698504387) (lf 139650862661696) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 882806691161735176) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 837755296490422283) (lf 747687701318516772) (lf 1433759)) (node (lf 35737416622125) (lf 7379562406379015110684) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 126458870415456) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956299961) (lf 765688905285763084) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 86871553228934) (lf 9060401206) (lf 7453376409769309945894) (lf 86871553228934)) (node (lf 69823350956087) (lf 102258474139700) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7010438369321756573716) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 9328836692) (lf 936856486981271620) (lf 4228128799)) (node (lf 1630279) (lf 688182) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 5682227753418909384712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506491) (lf 8781587009179482718228) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7453250300183650320406) (lf 286739)) (node (lf 87045020344130017658339344) (lf 1138774) (lf 7453376422963449479230) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 864793388808405050) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 7674521149379438624776) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 3219847) (lf 8560199061995336056858) (lf 1155211)) (node (lf 12550791339) (lf 918817892505059352) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 136352864600136) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 8560199052099731406856) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 94561624227851) (lf 936838887815643172) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1035913683047989276) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376054855) (lf 936823497538797576) (lf 6376054855) (lf 6376054855)) (node (lf 1941693) (lf 828755799320117260) (lf 1941693) (lf 1941693))) (node (node (lf 101165338624136) (lf 102263910203450) (lf 1044936280029069354) (lf 101165338624136)) (node (lf 1144019321196232862) (lf 1008916274136809524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451415) (lf 1103512761730449446) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 882786895388737556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3244369) (lf 7674737329858134196246) (lf 1597587)) (node (lf 12013854883) (lf 1117015861950873696) (lf 8781650087062056714310) (lf 12013854883)) (node (lf 7047028745) (lf 119859250413626) (lf 7047028745) (lf 7047028745)) (node (lf 16040960227) (lf 828752500516749320) (lf 16040960227) (lf 16040960227))) (node (node (lf 95118293049477) (lf 702645114081869848) (lf 1044926379994693664) (lf 95118293049477)) (node (lf 130303739125925) (lf 8265123213309972791320) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 704596) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 3624304651) (lf 8560181053094384680996) (lf 46732801122323)) (node (lf 34638576050203) (lf 1008900880973873196) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885273) (lf 1103473178103300116) (lf 8120885273) (lf 8120885273)) (node (lf 1153061708313116862) (lf 936849886958714892) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073868947) (lf 1008911876090232843) (lf 127555697705008) (lf 120409073868947)) (node (lf 5033730115) (lf 139646433148980) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 134705744511024) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7453232284685629177876) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 6125057707475405668378) (lf 11074084997)) (node (lf 6912598055) (lf 8486204919017992585240) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249731208) (lf 981890277923536960) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 8560036922513145774088) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 10201653272) (lf 1071961172301299744) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 85767544537116) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 1035951066443415638) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 693631311650439180) (lf 8121147447) (lf 8121147447))) (node (node (lf 85772108734596) (lf 136348770959412) (lf 909828290939273254) (lf 85772108734596)) (node (lf 855787295844155546) (lf 1035922479140995116) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 1103509462390210586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 112155823800331) (lf 999913472794427440) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 105558888153142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1103512763877933126) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 7453340371076686266388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3408241) (lf 8191120065332397817882) (lf 1122313)) (node (lf 7046832165) (lf 83568521297944) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921869) (lf 109956934828104) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 999900281473581064) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 85770967351324) (lf 7453232293481722200100) (lf 1187857)) (node (lf 4362477613) (lf 8486367050803601473564) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 139653412798566) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 891789696731185164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910037) (lf 119856096297014) (lf 8191264187117543702566) (lf 1677910037)) (node (lf 96111964126363120197550110) (lf 5771804724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253801626) (lf 1103503965503078436) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 6051225691885624573972) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 123154362794068) (lf 909835988728627270) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 123151745466422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 5534689829625983565832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 747680004065984534) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 936831191234248726) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 139646433148939) (lf 8191291221909447508030) (lf 87046201075363972919787536)) (node (lf 7047028807) (lf 9150449853951027707962) (lf 7047028807) (lf 7047028807)) (node (lf 8121032807) (lf 7453178234893030866952) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 3441021) (lf 8781587012478017601562) (lf 1155085)) (node (lf 26941055131685) (lf 83568655761432) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 13690896460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 8560289124092278980616) (lf 974947) (lf 974947))) (node (node (lf 82814444134824463330082835) (lf 864785690750451723) (lf 891813892295540772) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 8486511165991677591580) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 1103512759717183496) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 8191120057635816423436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 981886979388424203) (lf 7453376411968333201450) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 13690830900) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 1103492970789290026) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 999880487445200916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490133) (lf 8191291199919214952470) (lf 872488965)) (node (lf 8338730055520019054755) (lf 15436144742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 136351925076026) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040878283) (lf 7453223270889304653832) (lf 16040878283) (lf 16040878283))) (node (node (lf 6346382602072256233604) (lf 83571943850008) (lf 114354578391072) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 9150593950447406153752) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 14630469716) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 112155286732811) (lf 765703199339659302) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 864785692227010604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120868937) (lf 1103509461987557396) (lf 8120868937) (lf 8120868937)) (node (lf 17249018081) (lf 7453340366678639755276) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1116998269764829248) (lf 936853181466918960) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 1117015860944044084) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530023070) (lf 134704134553680) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 95668720124038) (lf 7084324427007554584600) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175202411205714526218) (lf 119859653066816) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 101164196954120) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1143997877564981272) (lf 909835981346619424) (lf 1433745)) (node (lf 7449468967) (lf 1116978477548339228) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 16643981398) (lf 6510223433) (lf 6510223433)) (node (lf 7986798647) (lf 7305604284502109274124) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 105562176487478) (lf 1071957877524906022) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 1116987273641639980) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844702937114) (lf 134703328296992) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 8781650055176219508748) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 981896878281670732) (lf 882809992917844030) (lf 990878240020267148)) (node (lf 112713432342723) (lf 1035933474257109046) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913024067) (lf 999913474338046032) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7674737328758622568468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187370117) (lf 3539313) (lf 999883785980215322) (lf 110511187370117)) (node (lf 1333122667527831560) (lf 1143997876691976216) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12249124497688531386436) (lf 981894675970048072) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976937) (lf 7674701293364533772296) (lf 7449976937) (lf 7449976937))) (node (node (lf 5435957261) (lf 85771235803164) (lf 765702099828031524) (lf 5435957261)) (node (lf 4362477585) (lf 109961632350236) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 1103464381204840456) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 6272631652368769122316) (lf 1040507) (lf 1040507))) (node (node (lf 18143619751945) (lf 442379) (lf 8560226090190170095654) (lf 18143619751945)) (node (lf 106115691405487) (lf 102260353220660) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 134701314867238) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 126452897726548) (lf 1071965575314260038) (lf 10671579287)) (node (lf 113812943986883) (lf 1008926169741606966) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726957799) (lf 6124985639985762959368) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408193) (lf 999881586956828694) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ca1d3c3af0e1a0e9a412c7fb10494f2e02a93ca8f2722543c9425f80e600d412f53e1822e05cc0ae53df806e0faa979c07325e54f7601c83eaa7b708b412753d981ba03842df5343a6860a2a9ebc05924cd4f560378057010d4f4e3bb80d6a7a3062c9a053cf898a03d29e6c035005605ba995d32b01514f2e0c380828f0b21c43c253c98736085a9e3c09326754f1640a875aa78701cc21f860908154f0623984f4a77f4db410f53bd87721182410c89710414eee38f85a4a637035c98d815ea77310a427053b7a67a087a9d9c1f501224eca577c39b15dd4ed626285bea767046c18f933aa7630a2c00b819ca75f01cc2f4826284cb01cc13253ad807e02a29d4c4ad00ce0ee49d453ab80ce4ea620e83f68ef71dec06b53a780ce05e40af53a5824205529d1c75f106d0a8e15192548ee31dc406b53a1877e0f929cfc33706ed4e7624a84f2a737149410c539980ce0114217807aa5fb035c97e821ea72f4c743cb5301876a12bc3a4c01b01ae4c043a4539590be1f129c9c121272301c41038168901f221c407538f845e0b1a9c6c121268d05ae038816a903b1fec40e538b8242054a995d32b01ad4e260b8832ea70f01749c2c2b5270708bc12453818ee6035a9bfc06701f2029403d937d8ebe1da29bdc11b02b90a1619b8284a6f3140c2c6855ca6ef1634679537581260a129acc6c726b14dce17b83a0a6e30db41ce536f91561fa644e87e8a6db4c743d6536b90e21f0a9b4c83b0ff61dba202c07509860efc202536780c2054a9b2c7c510be1db29b1c6eb26c31c14445889d11354d7e3ec87b990fa1ee2990c0dd01d24c829aec07126b704840b553598da21baa9abc8ab109f22744275355887e13d29a9c6d70dd60c8c138839ca6a30c041ce488d911e22323bcc77901ad4b763658307062d1f9e1ce92dd0fcd1c9636d85930e494d3e1838314a5cf0c241b8833c914f22a445392e68f031e0444b875ca69b131c07a534b89a616ea9a4c10d26514ce63659338a68f01c41028166a6730c1c99c5345850e4d0e06b93010f7d1ef644a87bca6830434041533f910e1eca99ec7ad0ebf221c3af533b80d2035c98d8164a6730c54967833ca66f22a43f353358d960c5497286ea8ecf225c3b352558d5e1c1492a8880a6671d64392533180ba02fa997c8970f7d4cb60f581c701ae029c995c771112a1d92994c09700a602fa3a8c81d01ae1d443bd47758eea035a993c0d707ee1dd440cc88710314c9608d9318a647015c93c532180aa020a98fc09d098203d298cd31901ad4c76443878ca6371e344438774a6331ddc94c815ca62f11043085315912a1e22989c17101054bde06b92f70eb54c46174930f80e6097a986c8710f314c2e40a87a8a61307cc0ae530780de020a982c8970f294c0e26585be902b225440a5301912e1dca97fc7a904314bf697b87a8837b02640de52fb831a020a3dac78f10e21ed297cc7ab04a7225c3c0424b8496008c12941c1813204a40e052f7912a1dc297ac07305d24bce116825ea5e301bc04452ef915e21ee34787558eaa21ea976c075077e1022975c02500720922935c05924d5492e3918759914e1d6444cc8990e091f9604c81c087231b44925438f872203bc1c747578eae1f92967d2cf0fcd4ba611b82390d894aee1b192baa5cf1b443eb52e591161f5644e87d4a5c708241c992e181e616f2969c7050b964b4c44d52dfa51e00ea96ec7590ff94b6e02e824ca5b31b7439252d78ffa1f7e45487dea5ab0c0492f52d3913a218a3ebc6ff0e491d4e3eb839f0ea62002968c8a7259f22a43e952cd862e4a4638292910fad4b2e0ad8324a5930c1412c8322a58f220c357484d909a22a43ce52c58dc61cca961c85510ce1fba960c8a910994afe42688a911114af644787d6a577161c05981e2a5730d8c38d52b785ca0a6a95ac6590afe11a424f44fb8dfe1c8434688a7115221d2278c4f101c213ea37bc7390ded4ace36e836f06454ac6010803707c949b61e3926c8dfb1cfc37e52afa5423a7420f8e8ca55b053401a824ea5570d741ac52a981ba03842db52a7a5161bea3f9c8950fe54a9639e92a386c21c6a950c43108323a4294fc07508094a760048005000212bc20c851d07ea057c94dc81b253321c43c75297880e18162fd86050d894a56103816ea527039c076803aa523223c44f528f846208cc362528d80ea1324202528b8dc616d2944c0750dea1b94206528789a603d2942c1270a193f862c184a49eeb3dd428e8fe0a5071d0437e52818dca1bea93fc03702a949f62c885ca90b3225442c527b8b0612a293cc06f0896021a93bc6cd0df949d636686e30df149ce26284f8a4e301bc2248086a4df138440a8895106549b604e84c908e149962e785cd0e3516e604e83c124c916d62dc80f10b6949862619260a4d701bc0888447010d49a603784c30882101a933c06f0222111c0425265890a13042385263898611042025261888213e292fc705073a226c44e87fea4bb197435a925b8b0e0d9438d52598b0e1c6a92bc705109a49564548898a4a708d414d42ad855a494638287cd10fa2282927c12702620782926c4e709de03d2925c6eb0e462224924c8a9114d491e32a82fd0d294916381830906d60cea133c23505c6099a921c7010b1a140c2ad447f8ca611fa920c2fd0caa0ab291fc25904f9) (ReplayFast.packedGroup 6 0x1e369fa914286f7179401d43798fb2077e43e87cc8343022415181df03421ecc1bd837903124f8a0d0c2d31ca24194859810303ea0cdc1cd81a11f6e06248ab41df83be1e343d9c26f1c3d1e36038837b26b60de21bdc2d3044e04643c681c504de38aa1bcc26f1c09077e16980711ca24194859810303ea0cdc1cd81a126b63eda0d0c17f038a0de410b416d8e361acc326416780e205b2044c2a300e2059c83d9149231202440fa833705ba089c14587c510be1e6c0d08f2703be42f40e3878d02323f140c3808883bf024408a8121033a07247e241a185fe46c20b3c2a305a60dec0d087b302ce020c8c841dd83be1c640ee416780ae09a48834083831601c4041812101134c840b340839e3a42e40839073012201ac7df804704e2020c04491a50222110c22491a1233e4674257847d26591ece17f91908f1f197416141a180d60b4c0388093044e06843c78ee1209e03f415081ef050e1efc44b877301ae09a4138908320be425c0c58057010602243ccc11108864254257908e8f1f089c16987991e6a431c07e82a1038e1e3a3ccc2d3044e1e64038818b04d2059c06e932101061e5402b878d02323eaa3ccc11502421e343cac795038e071475b47959df207247cd478f81260cdc14587c510be1db43c68005014906860d082ff21050686113809300d60b4c0fa833705161efc3e2889710be1dcc3d5879b0f1e1e340d0811502320bfc16980711f9a431c0c38107073608740b380d7040e163c901478f821a01c417f93cb218e07147e6478d812607d419b93e903390dee169914320ca024c0fa83372166041c3c68f0f0542071c14487c510be1db43cd837a8f1b0bfc8ab437981261ebc3d58871112e1f0c3ca93b085ff014c03893d085470a8c17f9161237a422c8cc903100d60b4404881f3044e433c08383791e7e0a840e382870f7e1f1444b885f0ee61db406b80a5007a012c0238789a4263f5c8f1806f031a0224933843d243612bc90b437980a604348458227023607cc04882d100d601bc1bc82870f82221c3c68271010e4d0490e81710886057c28e921686f30a7414f824b22550bfe17f907b2292462480e809103ea0cdc08d82dd044e0c7c14587c10f7e1f14443889710be1e343fa879b06424e7c0ce820d21790bfe17f878906f241cc80b8f1d01fa42e41cd81c702f607d4190936d042d0de61698093044e0de47f98ec703ea0cdc07e82a105161f1442f876d0f363fec0e3837b814a00140ce4379844e024c03582d303f20c7c3c78ee1209e03f4150839b050e1f043df8887112e1e343d987730fea4f8412d80d706f63e142f484ab0cd21c7402a908321320de406f867c8f1f0c7c0fc822701260b4c19b828b0f821efc44388970f1a1fd4190939f02e20e641cd832b218d1e26169914320ca4044787809303ea0cdc08d82a105121f1442f879b27da06721f9c4bb063745d4220916e85ff01bc086805306360bfc839901726260fca3bbc65d093d0fce0fa809100d6014c08682d300de0c843c4878f112a21c43d487772172041c1cd80d7043e09c426c8087234a112c8d042ff85fe3fcc2aa83f3020e413a2aac053021a01bc98943f3863e07e41138053021a0b4c827839b07e6221c1bc908287e7024c08687ad0f82085c14381c3053a4ca21bcc06b00de1e349f092fb1f090bfe113809305a607d419b828b0f821efc44388970f1a1eac3fa8379020e3fec18f82ff273d0de6029810d00de4c4c0fa8053021a01bc19090251ff60e6c10b81c525f63dc2190c1f500d60c7c9bd431ba0ca0c6c08390b28637014c086806f2626404408d806903ea450c19b80931b1a3644029810d012e0b4c1bc81c326520304998865d0f821efc3e28887112e217c3c687730f364dec0af80d703460c8418d85030b2a156c428888f11061abc2ee864c86f3404408d81f5066e024c0ce8795112e1eac9e490b285474fc41f993e52292450c728906520220b4c049833700ce040c0fa811b0fee0c8418d8799034606742a990b302f20e6c0e28fb7054645dc2aa87bf112e1eac3fa821f06f2170438e85b48aab016c04982d305160a241118225053a092487b42a38236024c6c68d910aaa4b6c145828904560a8a998c093012e0a2c1448225053a4cc487b52db8f821efc44388970f1a1dcc9f9815e8f330cdc04982d30f3221c43e1828b0512088c112829d25b643da3fbc17d03ea019c19b809305a64dec3c7878d10e2221c3e187f705120bdc9cf53e5a7ca4faa9fbc05b02994fae9f582dd00d602440fa93f9066e089c14587c10f7e221c44b878d0fea4e7c9f1839927ee40749bd817106554fe69fa918887e74fc41f993e52292450c72890651e1e0b4c0498337020600fc15082890f8a217c3b680a527db071c85943f3a7da4fc404881f507e645248a18e5120223c3c169833700ce0a8414487c1110e1e340be937a87e707d4048806b05ba4fe47339189203a3c9c19b8227023603e401f828b0f821efc44388970e961ecc3b9801b04b6035c1d983f30bd212ac8e4840d80ea10329fcc2dd03ea02449fa8337044e0a2c3df88970fea4e7c9fbc26f073638aa9fac26f1cb54fce2ca80d6a7e345848de93ef84de39f29f6d06527d7387c137907aa7d34dac14553e786ba0d5a9b5d36b0f314f9618f901d04de38523fcc85f0ff14f8e8d883af84de)) (q (ReplayFast.packedGroup 6 0x4c1a8bac2ed0e6145ae0b38e14a1ef0ed41fb50b389861032808c65b05850b1677c87951f36011c05242c1858a1c5c1604fb7849208cc3264e5185da1ca41c94d91877e10ec1f44d8d90661382357c6590e3508ae39782ed0729035e17680f4801b022485980d71ca2455c006817f0d5d003606b8e5122ae041c6c88d8d059e0da47db8f0f001a0a840e3803f0f8a0294808822b0ec93ede06b8e5104f645e413a90f7020e0b3c950915721ee0da495792d91f6e1f1480881eb1b223634115875b0f5208642e085c90b8a45d48bb810f098a4cb403d804522d611149ce532d821e103c21684f3092a45aa96cd0f7255e046402e81eb25b21ef41438223049d4cae1028166a5b301043ad877f0f5201ec0a2853904314abe02e81c3038a3edc1279281806a0552115d31504564a028b7c3a525b1035e8ab8107059e035c78782a1038e0fcc87b805722de05c498380dd255e3edc3e2817b20214abe0b88173255d45be167810701ae3c3c15081c707e643dc02b81eb012600340c687c525e24c84983901101be044403491750f9a0294003804b050e45ac997843d270212bc8b747cd823607ac3b2876b0f261ebc0ce821706660e641c6400d859e041c78782a1038e0fcc0f580931f6e1f3408c8047014a1da43b2876b0f061e4c3de87af028a050c0cf828704321404895800d0fa61dc4960858f0ab5035e04b810d01ae4662357cfb702f21f148084515892a4e82115c11b262a1ef444e8289050e1b8428a833904560c8c3ab86aea653043c24a80c2a6470efc1f453138cb60b1a1f9c049044a0c6e0529365050d035e0b8810703d60b3c049818b031a40447db8069023607141f990f727aa035c3b887750f524c7410c815f0b92147418d43f3820e0b3c14f8225009a0a1c3e087c30f064c743d781452736057a06bc0d7041245dc25883f2a6130514293815ea5f71c14403839ea5cf0f141e186c4893b017415f849d01854b6e0fb8770a5b31bcc19652c785da1ca41ca52b78e7249d2957c16720214ab619192a78fbe1f4a3acc7590e414a8614e824aa52f01549835295a64205a2946c82f11354a260908168a50704840c48152a50305e48f1527f804a49fa933c08f2655498e37f9332a4c301d494b428581260a12929c1052771487604a93bca43712fc9dd521785ba4eca909c08f26fd0e4637f839091531b3494448a58d9a4a9a451c61d255d228603092ac913f07b49f0489d83da4e9a44bc4af2755225604793ac911f1c0c99c48878e064b9a442c061049121f637f92d890e710cc950487180e24a5203dc06700f5158e38085628abf1c042af455b8e02156a0cec091033902a604780a8850f024c143419f8122067a0d1c09103450fe603683f887ef01b41fb40a5811e029222fc09508bd0fd603683f487fb01b41fe43fb80da0fea12dc06b04b50596034816482bf01a40af416180d205820b1c06902c50576034815c88bb025422e40a7811e029a055c08f015511fe26e847e862f1b2c18b43198d960c62288c6c90a210c5636583148517024c1454461812a1182375c6c70dd51c8637f872086771c0c19d45618e0215822aec7010ab90d0e381834286831c0c1a0433f8e060cfa19ec70306791c8e37f87228513024c144486f80e24f2a436c88f258d047e447811e90d7223c43547e3911e1f8a433c89d110920a644e88288f9722743e5479f913a1e7a3a5c8870e95211e44388468f07221c3c14771912a1dc23a3c8950e8d207e44a886e9013225440f48079012201a3f8c8090fe11f7640487dc8fa320243e847bb90121eea3d3c8090f4d2196433886490ab219c42a483f90ce20fa417c867105d1e9643387a490d321f4436482d90fa20b23a7c8a90e9d218645488688ff71fec430484b8ff6212a41dc7fb1075204e3fd881290bf217c439485d90e22172424c87110911ebe43887ae901b225c4064705914a1c1244dc8a30e09221644d870491032284382477d913e1c12357c8850d5d1d3e44086ae823f1df408f401b8e9e006a3a6c74d00351d2e3a5801a8e8f1d1c00d4377866e07d416c8376a3c7046c0349308834307ac0d05199821a45ee0299306a2c3130c9e1512b8d964d3a867c70126f11c9637f8724a133026c95b46f78d9a1bda37ec6cd0df9422e3669280a0631b349414fd780ca49c27d5c07524c53dc6088926088e3027423840c5812e0312061c0970185098e039826284c301cc130429b81360a6a73ec09b24a51bd636686f4880f01d4203416f80e205ba042c06f0109022e037808a8183025c06040bf812e02fa0b4c07102d1021e03780868df71b3437d46f98d9a1be20ddc099037506e604c81b8837f02640df440980ea1022205c07508151f160c4938c8f7f0f1c946478982224c8a133c07304cd1dce39d871a85470bb49a640d780de12ac07a82ed22f612cc25e831a81130a8c0449161237a422c8cc806b05a2024411390cf03d6041c7b88f3f0542071c14387bf0f8a225c42f87730eda035c052803d007e012c02387891cf93dc68de93ef1ee2062c8f14f7180a601c49a0488383124d723fbc18504311fd60b8935c8f9b024c7878fb7054204640e4828926d60672044c2a3011241ec8a49189012207d419b82dd044e0a2c3e2885f0f3646c485e81a11f8a06240d0935d1f8906860488119038a0672044c0890342) (q (ReplayFast.packedGroup 6 0x3a5c3e2903d089240d274bcfe708923f6a6f9cec703021f1475b479582e2089c168851502f64cac763458f844e07ac048810705a201ac13482710f2a00f42c78e051be60a840e3804700960a1c3e1932f272a1ebc9c0876d043202ac26b8e970f8a063481a93d720753a5e7f18fe71c2b044493c4df3807a3d54763818b0f8a4bc475b8449009e3d122c7c06b05a2089c13482710f2a07ac083858f1be60a840e382870f861ebc18082169be700f40f58f551e0a1e247a88df3031a4bc4221929d1e8d37ce3c48f5103d63adc0278f451fae1124070929d1f6e3d1a3cac1eb0122041c28a8df31eaa3c1402b87891ea21e54763818b268e4bc408a8e148f2b1e247a8805703d6024408d8e1527aa4bc407085c91d2e06343ca82189d2f1eb43d4931d0e961dc40af83b307e24a7c7a34e158892110c7a293011e8d38166f98e15008e1f147024e3f9e8e17c47aa458f823602440838df30542071c2c782868a2b041c0e383e785420c6a06bd04f058a42e2006d065001a450a00dc08906d2025c00d80d7229241ec8c48e6700d6089c16b8091217a07ac0808e971c7e473c087826b04e644548e983e70a2a407403882050f8a3f1408c81c5255e0ce486f87710e8e12ac1d980f505da475425e91c9087e4a7a1f3c05d008a471424a844507ce38ae01c824e8a2b046c74b810103d60244715851500f61d6c98a87710e8e057c25583b307e24a7c8e44515812207ac08d8e971c56145488a50e189864a7a86fc77f0f52050c10b8fe5862a1f543ff839c8a2b10b421091c52392017428a4e9782fe05e47e287c5203938fe08081eb1d2e40743e28fc5008207141358273222a474c02e8e3f00f61d843d78ef98b92086274bc09105ae089c035811b04d609cc88a91d300ba38fc74b8045238a092c127829d00720a1c9979381095612bc8e48e9988764a7a74bc07b0eb61dc43a384ab095e12cc1d991c923aa3a4e300840c9c7f10a420e91c51b224722715c43f088a47248e2851d076a057c70fd2990e991e3626184f281af006c3c6801b0112024c167913900d6089c06b810f04d209bc1388e3f1c3e3a5c02e82c5020e38ac3e28e151d160be4143817b1c3e1f1470a811b00ba344c8b782bd017e070c2c742bd857e0af438d4e8b821e076c24b80c09c573814715817121bd38ae1678e1f1c0a071408c81070126163c96c40d7a272089c035801b0112035c06f80dd01c203dc134826f04e238fc70f8e931c563a5c0f58e991c0a1f1470a817b1d153a561d2871a9d17017416780931d160a1c145829d0666221474a803522e93a2e9978e8b27013a660f582cf038a046495783331d2a05c48704e95859e024c77c828705ee085c3d487711d1712bc25984b11d163a6474a86010e5e19f27dbc3bf253d035e89c822700d60b3c049801b012e02241378e1f1d260b140f5810b01ae4cc27cdc6591f6d223e4478142803704340298fe50036452483d918900d6089c04890bd233205c40c68fc5038a04649358087238a1104027850f1f364722847c80d08e60f6200dcfe500a6043400d9073217207ac9838171031a062c7df9017038a04648478086a157171428c821926da057a847c447088246748cf804f0a1e14740a2815f262a1dfa00dcfe500a6043404982cf227201ac11390ab209e4c1c0b8818d03163e1499c8ff3022e0a1c0f687c1272a4c740af851d211e11047d593d50766417c026801aa15744e4113806b01263f94029810d058a09c48cc926b010e05c40c6844b08823f9c9149231038a42aa89cc00d20c93f96086806f012e02247f2914920f646248e7806b05ae024489c919902e2063485e8fc503d604248d35139896244e410491d0a27312ac25980f505da47527f2c10d00de025c0448fe5228641cc8d0806b05a202440859139233205c40c690b91f7e07ac8d3c1c50b92468e3b892fea27312c489c8209234544e625584b301ea0bb48d34fe580a604347f29065212a01ac1139199010e062c8278ff303da44e499cc29d053e092c82f513982160b3c0498287265e1a2c9c09097095e110c8474fe5859e024c029810d00de025c044800d058a01ac113810704d209c48cc808702e206347f28287053a02fc061858703c21c5c24f824b089244e27f2c1eb0f864cbc98687af1fca4e02999c2ed0cf94cb608382cf01260a1c9979381240212bc34591f70886481291cc50f028945d60e1815481af12ac25884af09663a547458e99041201d406b516b831a4c1a871c15f272e067a2c7c1eb0f864cbc98687af2702067c10c84ab0aa6163c2e08e951fd308242db4ef98f864cbc3d79381042e12c42598ef89fcb07ac7f281c5023208640cf85530b1e3fa410485c924713fa62e084ab0b9216dc91c4fe589563f8c25884b31fca3fa410480d6a1c305cc8b550df82e64cac70a50d9a2ea0e32855c04f0a1e04647cdc3b5028a1e143a64ef99d2a3a641cc872f071d0b160068227059e09a413782711f363be471590ab218e438c15080fd00ae0a1c9ca876d058a063445092f103861124052804b21b13fee1df840c9f3709c41378269044e01ac16780931c5642ac86390e3021a014c8cc8087031a062c3c48fd708863e6c7fd90e121b2437c08c81f326594cc63bc939525b14cb6085804f26014b6617c8286a55f06749b5828aa2f34a3c128517780ae) (ReplayFast.packedGroup 6 0x14042ae540da7e603d404c8358a81711dc23a8eb2a8130bf492f54078d1e1d544485121a2420fd2a02c17d1d41500e9ab855ca803193c32c8470a7ff0cac37c53fd807e11dc05353fb8aae11729b2c2a1014a4d949ba53f98c1e09829fac1f30236067291cc04f24714fce04d82e501e94fc632c86488f0310b4287878100f54fbe08b811b1d451e063c08144a7db126427b53eb825e1f9298dc06926354fa60f9819d272e057a9f2c065049d4f8e1b0865d016a0b1a9f0c2cf044a0a7c14353d1897a17b41fb53cb81e603841308023010d4f0e0ff93bd825205ba9bfc4c926fd4eee100834f05ca0e329dcc36905020d4a9d9d2bd10014ec62c380bd03cd4eb6330915ea75716142ea41578e821c6a0a8c157004205429d3c36907554e861728394a73f1b24440539d89a619f29cdc10f09ed4e363a083290df14dfe1e38406a6f71e9c0e753798cb61c6a1f6c6cb11010f8e1f1802507d94db644087550d294dae08780c2a6b70f041f2534f860a1f7418a534d907e226a2b1c5970ac54d0e1b6833ea683023c0499282a673194c8e253318e861742996c30506de0c923f5c7eb257a4b72990c295255549c62bf9270a61316040d78574a60316442af52ff8d5a0d0296cc2e507254aee26e865309014a86047809305f20aba943c35d0e354a0e17e82aea50304fc0e75279890213542e8527188d215ca918d3370f3948a614a8648a3ab21542b051d391320c1c99b8340a3a30a541a94853905a214a8e4c3070681471604a808f09ba12028e1c091011e084c0e6434386120dc41a151a78a0215828d2c09509721dc28cfc58725760d8c07a809703c546762bf857887e7085c1f980a4a323017c060518980c2093a8bdc767102d45d60e580a4a2df178c323516b81fa11e402580a8a29303f423c804b24cd450e2c281e6a273011420b83f722434f1403d5115884210b48e151079eae17d47a350df8afa160c0dd8021018142f602980c0a17302642d685a901ea00a40dd509783fe04a40dc45d98cba129a2e9c5d90e16174a841c0a507e6086281ec05924e140d607f804b08fa02a2812c1b9037a04c42b9501d80b6054a1bdc5e706f5405e2a985b68c1b13142de460b806e0494093840d0c16183436243cb87960f243624ff381260b6419b93429fcf4b9c1f24fd78986101a436c86d10a2156a7e6c43b080d3f1625887709f7f01c410280f4910b018494088849f0b00fc214847d1eab01ec7a8d37d014d3d1603092829d2f19643264e73a5ae0e72733c6750e61396e01093069c0b4c5497f4df380aa45aa190c7c1263a0c8244fc2db0ee91f36104838c8f870cdc16c87930f7a1f0c00b828a8f870cdc0fa819c87030e0407a47b384120b123ccc67d0edb178c32645958b92138200dc3b507e9003600d800d23611556090816e8547081403882a28a2b00dc94f44d78432029c1f9c7670f55003600d800d23210fc697383e88673134c19c43af899e1032162c2ed250d035e267840a81571e0c3b440838bc6185a006c01b210602ac0b8800d044e0b4404182a1050e4e5407e809300d6006c16281eb038e14543bc80d7007a012c73991ed27ae480425791f7087a4bc2055c01b2106003411382d101060a8414393950eda1f0c3d780fd012601ac00d82c503d6071c28a82190ef2035c055804b0b8212ac23984d723da39cc9008111088e13ca041c01b2106006c79a800d0036020c1d743e7877e0226267929e81071554029810d058a07ac006801b0112020c138808710de4094902844b0886480494e91f686731cbc999408380a60434006801b010609c40278087240a11248f6408980360f9c19c82c5001a006c044829d053e092c89043e780a6043416281eb020e0034113809305a201ac00d808304d209c408c8087224248142258fd7088648048f6930123ed0ce6086917b030e4092044c06b020e024c0f582d1044e0a1c997938109561f0498e811b02be1d2c1f883b323ee3eac996929e81073f3400dc0890036020c8a4907b23123c9c16b8227217a071c07d83f3222a0ce41f38e6686733c9c8a482d720f642f40e380fb07e6445419c87c5031a40740bd8057260e04448e780df25e24c8407d81c703d61f342ca804b238a10f494e91c88b2b029414e8249006a054a19ccf2722920b5c83d90bd038e03ec1f98fc5008e06048a482d703d6089c08c92af06720244035836921be4c543c987470ee2067c2ca815f203a08140c581668b2b154c25583b307e216548e491d11f5608242df91cf0e5e12cc8ea43f3854a0fca1f3d2a101ad0c6e3af8783263a4c2403d40d7807e03e418d408380360224006806b05a2035c083808320e63b84049822705420a1c99783e71f0a1f147f981ed27021ecc16890731dc2089c1f38f8500aa0634138930725e21e6484b43e7820e072c02383e6810709bc041458f860e0cea041c58f010605ec80b87c503023efa041c58f1cb60b4444f901703164d1c0108082913f163c78e8e5b113e00f4023804b1f7e46740c692f1089209c48d2489f8236163c78e81c71cb607ac083806b06d209a41389107234a015c3c491a11be606347df85c904321eb43d58783263a4c140a1889f033a0c1489592cf067537ce0e3930725e2037c06e84490f9a46743cac47d014d163e2c781710f2a00f40bd8e051be6011c025827125e2)))) (q (q (ReplayFast.packedGroup 6 0x164c517493b8b1a165c51e474987721d22497c19b210d24a60b6890a923b00c498749198e8205b447686f892171d0437c48ed81ce038c04e80990d761b8c2de857a9197232c4bd896d0a4a25ca465c00d130e05b448588c511da066c465891892171d040b6809d013225dc2be85790d761be2006c00d12da14a44b948d18b06242a465c09d012e007c04d809920da3b6405182a512ce3e6c82e400d923a003451a455989d2176a006c8d1123a05b4465855912a2242c006871713ce1d0c0b680e501c6025c04c80a31db2066c514894b124b0e5c1d5400d813a026c04c864d0d7e15e4006490b813a025c019801f0cb224a22acc8d1123a05b44658a350b0615f438a890b001b0c2438186d70d8e039404e8097013600c404c864d0bba178c130800d13ce195c05192551db2156451448cb918a25ec18486c70e06039c07280e3004e025c04c81dd233e04d446583170fba1c1432b89e6923b14ec29789ee922b19f432748e38cbe1c8a468c16d124a23444718097005e007c04c891502aa04fc482cf931efa071c75748d1918a14ec49748b78faa4b720b6c8b7149205b44688905123924a625384a509d20fa248ec9250a5224a2482c981288619444a748e9812e026ca1782c091a305b448e8361012e026c98948c1860a0c5a0b6c8b7149205b4460895c918b0d8ca1b48c18dae24ec45ec247060a234418a42499f16071c753416d916e2924460816d00620a7400f8249117a0394018930f0136091c47488c51c8e09d489f48c581362312474c0d91be6251447448fb8d8e0dc41c848f5a6f61c120b6c16d0e321c2c45b8a4901ca00c414e80e3003e0eb41cb89550e161c6446083ad0e2a027404d80990c961934397866f0d7e15ec4828e0311ea160c47d49058dae1b4c4c248fb93ea066c48248c584d609a472c424da52244aa0b6d447116e2924460824d118a05b447d48bd81360be487f416d93b205b436b88bd11d905b604e809b01ce039470188f50cb205b4325873d0f3123d647a819b13bd380e32b88de93b3039c071809d013602642bc85770d7e16f4327873d0e5e0eb24cec88b0faa44aa47dc29d003e00c447d895592aa0924a2548fb853a025c04d80991daa5124a269058918b025c04d809911f62314a278955812e0264152829f1dad23161d188c5287225544a248fb8746231414e801f00620924a2588fb2872255619b8ef2918b0a7400f8031049203949878097013623b447482472896231419b8f030542443a126c8b71492230412688ed12a323a436b8247225623463ee8893119d093614e801f0062093412483a3116e29244609439128a3bcc19b944b048e2552126c743116e2924460816d12a2267414e801f0062196412688d113cd2676328894f11d9265e44688ce92a322dc524874302da194407280e3075a0e5c4a58977129f1b5c46f494b813a02642d48576928b026c7bd8945038e07247c749459ef6025c04d8eab038a3bba47dc09701363bfc0e390a482db027404d816c91bf1c0c46ac6c726c2233a468c097013602640cd80a328963b5c14f8ed4919f18a437548c186c6039c07280e3004e025c04c943703ba467c09a88cb25ba1f744ec87030d8e2302465c9510a76251245bc32928a222da462d10320060c7c87648c18cae1c1245ec19b12ed22de19488b7118a23044b6852b12e522de45b88cf117a04fc46548cf827604e44a248b7916e23a409e88fa918b23140178329003e0534a23809b0132232c4cb894506120c5c3e987df13de1b840ad894b064923160178329003e05340728031261e03649839447118a22dc46781851bee056c47f48cf9f1a37ec1378f90918b00bc194801f029a511c46788c5012e026446a815b1339233e0178329003e05340728031261e511c46788d091ab3d8c75081c71ec9234646883090136026446f83170fa623544a5815b063e28340cd8f7892973dac19b8f6291bf02644a7894b0336056c7b148d586121f7c99b833d0336283437092ca91a30c2404c88bd11a20c5c0cd87d31ec63de499b831f0679233e0178329003e053407280d9260e511c071809d013223542bb88cf0b520e5c70188df06e23bca701c52b14420dc47b7817d1c0523562be88cf919e23542958a12919f149429e88cea8a3025c017801f0132054c0ee544f9daa5136153906aa897025c04d80991da24164150905aa893007c0188248a88f038c017816e8bf317e436250d78426435aa22c8810eaa1a32a21c3612883025c00f809b0062093c164487b90f622027bdc0970136026476a904503963deaa1fca2f06e225daa17c01f0062093a824c8810eaa1a427bfc70310cd3bce04b80991efe50bc7ca81c91de53dfe7bf9048a87b194c44d54318fba50c2482c9050a7623eaa1dc307259950e6017801f02a94df62c8855c93c700fc03d937d112927664f1853b13b127d64fa853b144950de04b80990b0a078a771c1cb038a3b8aa1ac755110150ce38c83b0a863224c3754f7f9efe072c76d542f838a071c758542d847608f4362542b81260b3c3bc5429845a0982a13d36b06ca0302a12c5bd2847037427b4fcd877e3f32a10c4b9077217d41fe541f8bea0feaa0ec11b2635506e13d915ca833170c2d150dd8b86172486e541784020d3c0dc54158db21c8aa09c4d10815504679d80471fa5229e4538888a81f) (ReplayFast.packedGroup 6 0x48d615380a8a397208422f519784de3ab27d1c26f04ea3e8a7d2c26b1f49460e1378fc6a2e709bc7dc51658fba0c628a6c6eb25ca0c5a89fc41f08563a1289cc421086647e2800c42d086e489a72cce590842396421680752002445403a807304de45a288cc029003a0552881c26b2225229e4539358a1ff39c420c8e74a1eb3a442098e889cb3400472c807500de43d471e80731ccb399472750f580e601bc2098e4d1c7609a473150ed8dc61bd2859c17b03da087a706ce3d0a3a3832836c26b224541663518316a09b10cc21b9232a003103c80050219036206494c87750022057a735c4151d0d395e7358e568c331f5418c46158c321ae430a501584d63eb2801c26f23594006016801d07d102ae0e580aa9def400482681c91ded40060e581c51dbd3fde36887209fcb11a43234fa98cba02f42544e1b86be0e4a6fcc3b908b937c60f9941c9bdf37bc6fd8ded038e37e26f7cdef1be2072470d4def839607146f740ab814e02ac0a246f78dc61bda7b5c35f1ed53bfe022807b07b220343ae4e2fa2f6029a18ec07300e205f40c28ff681b701d4039807101b61d0471783292006456c37c91fb20521b947d440db81b6135403a806f063a3bfc22a862d20293ea628e905c9ec70c147f24eff863a036c03a806f003a00ac12789d1083210cc71e8e6584d239924dac30107410c764da831c9c8f1474800454d876a44e218ec0db0dd201cc038806f003a00ac1278eff065605c4723831d1c1e392428e90a4863b391c257831d00e601c40828f63200214742a688491c053d8e039807104ea010c806807b0a3a1d84424854c9c8f01d4039806f1c9e26f687a8275228d0c7603a807300de10642198e4e81b70c747b189fb14323ea439c86f501b626d64de8301136a14944d749bd80ea01cc0389147201a147450a40db803a00ac127807500e2036c135826f2226401488b851d1c8d036e037801d0056093c8108e351c82036c4af8259060226f24afc30112bd408603782691cd2036c80ac97d04b228fa7d4c0ed01d216f27b1d0591d1f0ca47174e8180e601c40378e811c1e060c7b44e8180e601bc0be81771bfd38be50a88d70a6228c24ffc9ff04b225a250cc0ed01d23ea206dc0ed01b618b427c431d863a38bc50c807100e640541379020917f3d8c45f4e2f863a147450c807300ea45cc13791ca943301d4038806f1c321474747431da0b203ac074906d21660c7450c83951d0225ba50cc07100de386419488cd02f638ba18ed05920da42cc03a8073063a0ca4466896f00f209644e58a190dca18b4041431d80e241b450e80eb01d226bc18e839512de0dbc819431d935e416483690b312de251c137826b063e0c747f250b380e2287407580e900e601bc72a901502fa233419489af072a25bc1b79164a0db01c482c807300de41b472a901502fa45344668329214b0c044d7506da0da09bc135801d0056093c88c506d8dc61ce437a806f1d36391e723862d20b94166801807100ea01cc8fd902922b6147482c86e520bb286412c896ea0b301d48fd80712052147437c8741135e0c048da500381da03a480187390b79400e07680e920051ed603887b502fa06147fc50038df23ea637185bc8f6b1ed4038806f1edb05ec70947b580de38a20bac17502f205fc7b641759f2605d47fc416584b61ed40b24e8180e201bc70c831f1d013e6e7cd918122e617b48c14f9b9f3648d42f792369f3717c42fa923c9f2319843904f8f86de21f47bec39d1ef7201c4594e6b84d239aa7b7c36527613dae2c081af03c13d8e12c88d891cb0d6c1d648b591ca22d278bc5810e353c0e87c82731c813bfe039806f1c96451413a90f09de709bc135910c9ddf09ac74e4ed784de46ba72cc01d0056093a723c0ed01b613e2701c761103610741fa800900f537ce097812503c128f61ae8354946b0ed420983f4945f014c0868084904712b423a845d07ae203c4114a2989a2101a512c5e30c9d28862468a13878211c2506c2d501fa1dd24fac56d0fc927be974930e93cf0d7c92c49df8aae068a4ecc2cf26c926961e786c4930f15bc936498580c60faa4c0c12d02dd25ee086808692830d940f1914302461f9247bc8f71282295409e8b08928304e409f8aa291ef29ac56d813b174922ee038806f031d22d645a88c9027e22ea472c94111ca04f447b4941827604e44a049779f5214747b3497380e6098401880f4839b21340e6496d86b61c6a4b3c6e70e6125763a192a292af114c859845692ab015497849518b0a175a4a7c7170e120eb24a5c469094d25162c8855a88ff4a3423f493b86ca197405e82c6925f00849ef491986de0e7a062c05f01891db604e809b0ed90936365824c922b392c8a9841722a9003600689a4922340648a2831f2355232e2c585ca82db465c79d82a1236d00360b688cb0e86003437c890d81ce039404e809b0d721b943718914801b0034524490b86d21cca47fc957027e2432476c2a71e2d232e0068a491222232c47f88ed119605b448c80e701c6026450685b7125d23b60b6893b11da242a49dc8cb02da242c3718a0d142616445104929813a02642c08576924b0b5c3b848cb919624460b6874124ea0d8c0b6874101ca038c49248cb919605b407380e501c6026448c85b712521b8c1cb893b210e479c1b8943f0336244249dc93b144a)) (q (ReplayFast.packedGroup 6 0x14bc581483f860a20fa627cc4f18b153862948baea9570dbca5554df821e030241fc24106291a9e3ed87dd107e1c143538510a9bb149466e54db889a016422a5487a90e1cd2a6cc5291625535e1a982010375535605d82c6a9a71b9430d54d18426083455d547da8fa2bd2a67c0f107291a8635087d6a57f4afc2b054cd8b263342a65c36102ad532645988e2a98f1ce4a2a49d59cb227524e9ce5913a5531617294c384020e4aa60c111010d47260cc91c8a97f00d43f254bd89d603d2a5dc6cd0e7e1c6aa5cc52f196d52de36e836f0e4552d639e8730a8771c0c365943aa5cb4b749729358a967495c8d354b18dce186aa57c61f1f22523ea4788aca95b07fc09481baa9571d4c460546187065182a44c6ff29114166433877d11164af482c86eaa69b4d342884f918db23e42a54c6e50c21529e95e831894b704fc09e8a5a952314f454854a58a5e151463b48a3827e5292439c8a310e5529610988c129474ecc1d054a18b2e479aa4fc025049d5276a398194a8c31cf4a3041578d9a055aa4dd1c9259e44aaa4cc36d187d525e30d86130c5a4a7aa4ac4e90ba1524e31686129fab0f842544fcb9f963f5438f8fd0a91f22349ac522b8dba0dbc915548d8d8e1b245d454158cc25052a45d2bd11815226433888b26b15216180936ca8ff149450d547d841e2a225cac5390a4a2e52a30c6430e6d51563718734990b14e429d852519092a4629c8525152148ae12c86aaa3a714bc54f50dd845e093a86dc70323a523d6364813f11e93e7e86d85c30b9243742878f9ea1b7515491585c521b5516629c853b173951562878feb0b8a3e724a0c5851281509e03283eaa10703ec84150ab83e242aa7f9c1f51fe51d4625d875089af03ec26b4e03820a380a411c3b71045276607e89d8941b023c50647f782021fdaa12c4c5284950662589418a173080c85c460b89a2182a826c4d520990b1604b82c4a83f196ca2a5235809248d2735c4231cd54006210900093bf07dc4ef494b8afe252a9f6c10f27d94fe625e941e8f2b03fc3ca53e982364fa286fc58521bd45d602391748ac7140c2b14f8581fe3e129a0c18d06550a1616c8284a43707f490d5213807e484a1c8c6c70721229637e88a491c3160447052c5846e098a946c4ad28c149e61019458a4b3080ca1f51c5808e49627d4c5871f5143b617593f89d170dbc43e422b841208aa73ec10f284d225607c889493eb080c4fa4da18e7243b24bdc05312f5354e02d8e8a9aa31ce4962493385c639f2470c1af0aed20c60d785750d860d62415c091012647222afc4d305ce03d2240c8310e02289c4a9882b106235442af87170e120254049856f1b421204499834f075920c64a986cb0ca24a34240c6510e121c54a3f808f012a4714519848109aa176a2afc6cb0ca226ec2af87050fa2354a2afc65128fe26ec2af865b10621bfc380947d149520c68e288310f4e1f448e1934111c1157e4dd86510abe354e9a094828abf162ca3f86cb0ca2024404a87c90f9e1f440ef92c1105e1c14a46855f238a1bfc5198d51144e16a40d789a69aa3024404a80931aa618f46a851a18dfe2202415c953290a20aa499c82d291520aea3f87150e12194404a808f234249e432d86cb0e12194404a8093105620c4416888d0fa226ec440948f268224cc39886390c7636828d0c65b28fe11cc3848651011e024c51984dd238a20ac418882d111a1f44a4791a129121cc2a48c6ff0e0228b28d0c63b012a023c04986390cea46849cd8f1ca91324cc15782fd137552164a9947f0ca2521451991c5105a5222a47c6cb11021bfc525548d8d961c0c440548b8d96194444087031345522636587170e12194444086ff0e06268c52583830e6e1cd431d94878d7a0d4aa42c7150e121752a41c65b126124ce36786e70dc6290449994818c3e1baaa3ed47d146551fe32c89e4a8fb16a4513547b806a00841275479845a098aa00d4010c9151de3ad807aa8eb0ed41fc547382ce15540cb547189a6082439785baa8df1cec39a546d80c205520bac1751c2605d40bd8e28a8d718843138cf4a09b10742174c9b8c52188c64d48a3a09a228a439d04d10e63a72a34cb9918f604fc57f504d88424132a33c62b0c52325a4fac13113e90b16037810d05895196029844b12f542f608690bca8c701540908187029d51861db847508b9517e1cb839506b60d62514c6011451517609885710fc9440e10093bc937b26f41379102a8b7180c1325459899615bc2dd4c678cb21794233864698a72b3c1238ada989f314c627852918cd314e292852f18a5515e1028394a8ab0a5416146ab8cc21c8c45687e310d60c8c35585f6a8a70d8c39e83aaa72f4e5c0d1545180be02faa27c52b0a6214dc6624751812201b428b81f70ea228d2a26c05908920212507c08b25e20384012929e93ef283c4fb852f13d5283e29d8529141d4956182925491a7234c29288cca897161c0f354498eca202422f44d7808e135aa23c301043d50fe2b781baa87307b4083931aa83b4dd49ca942aa7bf072c1f9c0fb07e54ec613790bea6f71cfc2ed5365890a13d29b0c1fb259714840af442fa59610a42179232a597489421a9226a54710bc6e352918afe129293ac70d0bb549660e580fb014d48f63c1879689af072c26b523788f2029a055c04701f602aa735c41b1cd5) (q (ReplayFast.packedGroup 6 0x1604ad052558d96495218dc17706354c663639352a04301a498c44a380d24082250c4a30e2a1282afbc1ed2b814486214804500f522760bc8e03083a4a6444e8019000a4482afac05725bd528ea5192dc8baf1cec2be85d6abe71ffc9a854558dc61cc41769454abe30154042467b8dce19ec39955ef827e4b72af6c06307c954ee39982e72a760d5c09781baabd70e1c1c280f4929f0e144a745d78b52175aaf4c59110f9579e05882caabcb016497855e38d761af40994c8586be038c07283951909578608680c2abbf4c143ae55dd86c6450a539c36d14e5576e1048392abb34b6410081e298e7079c0f1812326cd304e6098c72abaf00ec0d59544993b152464e55d58b161752ae9c3072b954cb6123932caba30a7c1ce51858e3e4472880c09901360d62476d18511da4402a5fd4bf0535573e8ef91f10e3e47d2ae6c20906a9572e1b6833cab9318342bb4b7b86d62deaad0c1ad2b411e560258794ab8f07fc0948168ab8b08043f255c382be00443b855c1822e057aadfc3cd08e11d4e3a98314a91b1b2ca46550f85d209826f8c1d1032d31162908df0982731141b58c12a9370db41cf532d972e4ecc8954cd3aa1e334c66052a7a9d64a9c9965499835215d25f0d49917c13bce020807a9c6f091ca4d49a1934238dc77990f0ab7b091c13e55bb825a1b12adcc0df01ba0e4a994c05f265156d6103819493432684ada55b7898a13ca60fc2eb04c12f8660f837117c128e61b687d726de0cfa515d15b236a09bc73b49a184ea09a47254999947228ac2c68a1c9327264c4d0852513312e56502852514392e4e5ca8ba10a5a2e4a86dce79236e09bc8ae4ab98d96436a55bc36d06de2f32555c36d06752a161b58a84953f2aac55b859715592a465488a9e956b2ae42c68ab4ab6b45147798e5eab670c4c97355b18fc622b2ad7c585297556b609281270d895676ace914504e6397a4cec99d26b14b4696894b6ab570c047c755a9844e3fcaad3c36d282956963298704ab4702c40f1494181ea02c44a055a18a1615d230cc61910ed567e329936caa3b1bac9ac951cab3b09c413d8e4a96fb2dc41b88b7cab37194c46a559986de2ed2acbc30110f556565c4836f16ed523ea478ff6ab271ef43d4438186fe0e02ac8c65b0b0a2572ac7c36501620b1a016c01d005a01bc03a83eb08a5563626784548913122438d54db88aa536c983558b835e15e2ac4c0df01ba0e524ecc04b13b1561e1b7839caa97552c44c5585904220d2ac1c6e50e7e560631686f4a8071b6c2cb850328061c82abfc73f0ab155f64558722969f14045a7550f8a02543aa9dc3892a760d4a272c4ed09ca03d2abdcc0d026a4df29dcd3b907392fae29d8bea97eb1b5436b8bf4aaf31f2c3ff4bb58b222ed49ab887caaef4da4270541d859e5072abac5430a522ab2ab9d54b0fa555c636d85030b2e500c3eb556f8172512aab6c62d1b4155ae0cc81e0aad34e04410928caacf3a2c968d2d129d52aae2c885931555554eaa98694aacb0bf49239563aaa60e72ab0c2fd281253ee433836910ee53ec6a8555f85ce3542aaec2590bed556e26585b6a97b138ca5e55598c3a3682aabc13d26f9555695e9526a7ff1b8c9ff55498796103280ec2f90d2531de0f0901d03c52a7e54f8c770a622a3a549d549190214ac54955538eaa200aaa8c6e70e652e8e32a861f0cc22e8aa7ad4f50e09553e17c868eaa9b094c40b504985fa4122aa5d2c10ab95526293854115592a7e2968547153d3e462c98f90a7430d649d08354a4af00d401c850c90eb1b2c92b48618d7615e217dc5f710c221d2177c2fb05de4f4aa79c2f70d1d529617b8f8ea8b303842de537d860a4b3292bc3050efa4af4a964c91a4ae503a5dac50126f92e8e17c94068d571b743554b9d860a1b5c1914b9785ee0e722a2c545173a2ed45df4545972e51642a28b92972f2e5c29f8ba2990b0264013954498fb324464294a518f93316aa1835299233314a798c90998b32d4662853318f13246648852719b131f665d852d18f92ed62968bb4aa8f132c26694eeaa8b0d541ab809b2a85487e04c809b06ad434eaa2921f0b92434aaa2c5c50b864342aa1c30f062200eaaa0c099012e0792a9fc6d70daa2f5a966c6cb259954f608784f8a7ff1ce49ff553b85ce1ccaa9cc7090e6554de32086c4aa6b051497c8218aa671cf41c18734a64b01a4992553186060c52a97cf7d0e45501ea039358aa5b091c18a552b89a24a7aa94d4b706de3df2a93c24729d553ee32f868ea9df1ce4a77546186b6518439e94faaa4b016c05f55238a06156aa66c591299954861b78724aa3f45641378e74aa3b1b4c36a8ce2aa3710c4215841f244954663608352aa2f04d446055158f7e18529a7c6cb269d544e1b7925e969f140c5a7551186de3d8aa87c5031975543638c858503760d62669c4ff19a5542e3648866aa13075c16455018fba5402a83c6c924ad541603283e8aa07165c66a55018d460c52a7fc52919b552ae10994aa94e304ec53854fd8d621acc30854fb8706521aa7cc2691d5153de2c98720a97352e466154f5900e4dcaa79c5290a7e3202a78c5710d8953be3718730a9db14a45fc54eb860a0c52418c58106be20c24d2c3cd134945968b28704a9d314a429d8cd4a9cf1ad438d534fa69e1c124b1ce5912c5539602e80c0a9c7) (ReplayFast.packedGroup 6 0x37046e5818b24d635342ed8de12bee07b42e4931d0f5a2ad477c4bafad5a5b1c65b850f1abe05c438887072d9a11242258dbb1b92176c0c585c91a9257dc0f68baf263a04fc3d68ef8ad9b1b3431a4d5f8e221c1c3668d651abe112493585db18f95b2e02b824f045e092c389870f12f60b1ab64c81510855b1e3668aaf03020cbc6ae53c5a78a28dab62c76723895b0e42587b0ad83205440556bf891a0faab5ec49523215aee21c843f1b9538be07f8a3708ee38bab5ccd1d0876343ab5bc10522415abeb578bb0ad6b194c65356b38e221c1cb58c2090ba9550602c932295bf2c3409e8ade9407187c66448ff826a1c4438986cd2a8223fc50156af827e2c52b56c6cd0c52337ab55c543155d5aa627785da9327013c4c94ab5975e04fc65a4a9f953e2ad456056a78cb65a962f18648aabb1b7caae55bda6be56f2b51c5e30cde1922b50c12324b15a7e381925e92170e7432f890aaadb55b4550569d93de186aab6ca932aea55b455f569b85224aaab4cce41084244d24f7c2e913dd5a5e380877cad2b19bca7748e188d22382b49c4d3099645baae6c2032b99453e373866f0c25395e8a78e571c89453e8a7826f04d6446a8a7d0fd04ea453ab48c1f303d607dc7ff568f8206041c0858e2ca39b12bc25991ccad1b041408090bead17019c08182cf27a55a2638a871703c500ae01c80310056008c1af8cc4ad0f08b48c44ff78b223fdaa9ac11703da54d2b42c57d0b0a06eab41c7150e320b1aaf0c0532bc15a0602e936aacff0dc4184833aa9e353c41ac56798dae233a7d0c65b052a0d5c1a986c1025e49643264ed9acf23e8476c567d8cc21b6427d567b8e261c440f0567983963b62638c1cb038a3b4a60ecc71183a0dc45ef56778a3a57dab3ac1ef02121deab39c6df04b257e2b38c4c3081559be922836b0fcd412e8259127236e09a48ae504ba09609dc1369144a097443413890f09deb1cf4af5873492333dec48c4edd9dba07240e28ef49dbb3b740e5904a9f073e0c75a4f799ef23aa2041c0830cf93e668708f97804a021a7c0cf81038e3e5a7c1cf99038e3e0a7bccf79038e3e3276ccef1038a3b62b36c03702dd3e860e490469f133e8475e81c71f11599e3149666a0ab072c0e49054acd7091c5e1566996f2091c59c517980ae45e2b33c62319e9247648e80f4accb010c03d4f6d830a3db2b31c0350299598601f80a4acbf046c0af565da51e4622b2dc11b033d59661b181e2acaf50b414d5655899615bc509565384020d3c81256518996284ab27c1ed02f2581ab26c2350c060982b25c55303755926a169098a5fb0b4c97e56478bfa1b12b22c4390809590e1dc84b507ed590601f807aac7f19545a4563d81ba03c427a563b840e260219ec309067958e610181b8ac6f081c0b356358126024476a55b3807200dcad953bf83da4efc0ae5633a4d6176ab18c8130edd58be02b824eac5b0d9432d95ae95ef2c7c52b821515ed3be60848ef8ac5708d4171930ea52b048494a562981be4c1ab13c05502a5589626483c70819588e22080869efb50541808f7c8b2b10642ca561f8e6a51bc39e8c629c3f12fc3364327864e587c0348e1eac430bac132542985d650a2128c06527ba0942b0fc323064e07e40af4b65899611c25a9cb5314c614ec5304a6996b22d9429e8a6896a715242a18b5290b7167c0cf930510b523ee330861f11f5055e32c8156ac3b30e41b88c0490d321a4457561b88de15caa44c6c729114e6e245939aac331cfc37a561780e25514094803aa54f1b7495356058aae418ab01c6510c8d580632c89e6abbf4ba413155c18dfa13e29e7c6091f994c260208119038a04040cf95df00f54466206803904c542960fd85192b813e5625d8a349eab12bc28e8a34972b04440378209279d28de25a83b907e9286e21c83e6943304640f5819e937f10b423c8f54847b0a6c11e8646935f17140f887f6933304a492c478180821e024c9c3b5082625be28783d6928f043c260848b0182009423848d38bc648a206dc9f71462264c46985930a4a036c50048d39462264c45a80eb01d201bc4a38a1b01b617144f5853d11a64e344cc89af12de0e54b0b8801060a1d4c85287e3256609ac7304999a71a26bcb0b839e88ff194c23f4993972a28c245aca370dc6036c4cc86bb143222d42c0857503324c2451896010b8a580c37489bf172a264c44387e90ffe526a45aca370dc603ac0749603072a036c51885c500e201bc88c818f2c0a2e5445a85312c2e3e5251bc9f7146d27067bd949a937f28c44df80db0dc627042c989aeac2f26bc1b7896eac2b47a42fa91e0ac270d7c1aa561188b2191ab01c9f72c05583e234919cac1b066c867560b827e2302b04c3070679580eb018a37946e286ab03c101042e4cf403d56039462580c06d4a09882e48b24ccca311332164c2c88a08ac0b23742c988ccac071b8cb0189eb2c0a14f4466560581d201bc194949cac07164c5ca560192de164c4c455ff8fd20ceaafed4b72b624acaafdce4b0bea39c2afcc30906d60c8a8e8c35d23a1546691482952a3148a632d9228946f27dc5008525146d52562c194949c0712bc70155f782e657daabfc5832afd562e2c0958a92a31d0c4a842c584120b12a0fc35d283d48d607e9234929719644a555a18e7e4eaa8bac0fb22e9515639c9454a6a7))))) (q (q (q (ReplayFast.packedGroup 6 0x21743ba8819040e3aec07880ef081e145ca0c83fb27f21c742f4867d1d7d21ee752851d2df23ae420c84af080e3aa403581e91a4604242e4817b25961e4498e881d1076212c1fa83fb27f213842a780150ca61dd4168887aadf35d1c75652cb82f6101c75496f925965c82ba3d7471d7a101c1388ea8ae9305c40455747880e3aa4b9d8ded0f123a9c1348eacae8b062c045574384de3aa2ba0c5191d755cee20391971d515c8618f8eb0ae3f041c75252cb83d2081410082091d424fbc9658eba880f037407784071d425d0498780232e335c0c983440781ba03bc9878023080e05c4983973f1bd9101e077930f0072008c13280dd2e82021cb8f84070c1e110475e97191d7d5c7e077930f045a3a9c13297210c065c7c75e57219d6a03bc987802301ba5d04043840f2c563aac049823904ca17a40f48ebf2e4212f416d8eb12e861844373851d07f6206c94c815f27de5cec6705743881e3a942258eb90a3a042477b57419bda03bc987822d1d4e09d4756475181ba03bc0b8973f1bda4c1c0118751261e3aa23a8d73f1bda3a940bd8ea103fe3a8c0b880dd260e015c75382dd0ea209b475e544d90ba206a3a8c1851bda05c4a268eb30116110c2258eb51d7204243a8573f830a3a92b9ec52107f55cee38f82031d755c86116973b1d6a1824b908ebcae77008c043840f260e08d47558ebf05b600d42f484bd2e760fecb9e97351d415cf60b88ea503da128c0838eacae7700d4b9a9736ae7315aca0057378a3a3a82b9ac20502dd5cce2569731876e117aa15d42b1d7d49a62208f9724d15c663418eb8a8571a1475642e38bd20b8c75580931d5a0bac75f8069059a50ac3b8885f0f5219b407980ef0e3a1c7c75d85bd0b823a941cd817b043d059675682eb2e31004e0fc8069063e004c3ba933b267e005c12d40138022004c0b25715ae2a3ae2addc12b2b755cbe75b96251d695b7e104872f0c865b7c2df572782223ae475684432e4d570e41b8833263a570a203c4430c124f2c203572d83de0b4c3b8572b81260b643ba5729878e3eaab93c68b1d795c961af9142ac9b0b3416782d105aa3aac754964d1d7d5c8e0f6816f1d415c86753971f84ee3ab2b8ed29f01c2021a5cac4bb172a3aeab8dc44b01155c663438ebeae2f1a1c75c57158d163ab2b89c43d2dc55c463428ebcae1f09c4134826f1d7a3a9c6f686870f123ae25cac4b5095e3adc75c809d17295c362b5850cae170d7ca25570984ea3a9ab83c18b084237b2b82cea503d64f0c751570383163abab80c5f5076a12f41fe4fff8fd658227b2c34506ca42622fcc5ff0bf13b6621d8a2898870d9405881e6983b2e5c9d9952c920b3b644824c1998a20db46164c11983a310c1b58c109827303c637836b18812f6e5a98bdd06e2306a5a9c36f06da2f42546cc1d06de0db45e94a8594e22a145464a7f9ffa170c7ff4a7194e229fa596ce2902fa3fe2570cbe118252b1e5ed837118312aa60be8183030a3d92534c35d15c129865a98a6894bb296c5544a4d949a2974566813d158d297609c813b165929365308a4d027e2972a4cc58129315bfe2c3849ea817502c7ee56fdadfa3f8c23c8eb8adfb11f423a8eb69a8335046b896f11a695bee1da93d0a1db1344876860f00721032b7cc1ed0a3a058ab7bc11720415bd601180c0ade737ac6ea85f51b295bc628e8ab493c703e44f156ef80b60552b5fc05f2d7d472e8e58834addb018c0aa56bf87825afa9eec02327b95bae36696eb198614a467856eb8d9a14942978ccaadd3134420656e7adce17bc2f88dd6adcf365c2f68d8aabe314a464150db8d9a0cb46e04ef7a636128c72bc01907e92b86955820106a529d6adf84712c721b1252bca57161604f456e4a73ab3a436a538ca7314e9296e52d8a7115c1392685182731c4538ce13c826d1c492f3e1b6836f179d317609781b898ab395c7248ef71c66395c7248ef71c6930d608895f094a3293c2938a5097e72fcc618836b18a92ff661a8bfd06d63172724ce5704ee09e41368e489c6709c471956e5883a104474456e380b2021ab70c02300720fa29c5c06327155b6e1b6969e944b04fc96649198b0a1dca013c629004d1e6648c8e8a804f292401380e70066103430e8a250dca039c072809d0136368437a87090f31502632d876ca4b7197492d50efa5861582512c09d01362892820c6bd0d8218427c1c65528113dde3cc864a885f1874211842e849309247bb4eeb9dd641040e48f8a9def09cc13d827921dd1d2625a87489ddb140c2ae491d83923bb2486c7d529d5020e77b8f82801b0394071800c804f009c524400d801a0e32013c61d1b42039c07280e3004e036448e890d0c3a039c072809d0136020cb6d56df8b7a15f42bc56dd86e2498ab6dc64b0e121bd2b6cc82508c15b5e0e38218a7cf026c04c93e6adab0d6c1ab5639807200dc1894573806e14248ce96390ae506de1ae81b7052233120dbc03b036e551243dc6c70c3e21eab69cdad1b2236bab57cd1d2d5e3782b68c4cd26655b3e2318646ad8f1adc389870f0136025c88082c700195abe20e8dd4acf7187c5e05431820a040c6d94161822e0582715c6d7286253aa6afc0651c560fa255ad6c7026a2ad40c78d5f278659eab56c24716c5357eb578cb6975f0eb41964ab5ad8e05c4b5687110e0e32dc2878d5f175e) (ReplayFast.packedGroup 6 0x4a7a303c037081a095c7509537022a12ac26784c909863aec75b8eb903f6025443d866d2636181c750466d84ae3a84267974082bb095c7509537022a057425584cf0992130c75d8eb71d7207ec04a887b0a324cea0aec037253e095c0ae92990ec219b46f6879b1d523ab4b8f87f91d725014b8f912104f63acc9e78ebc8ff310fc21c94051d7a4e64759479ba32e19b60ae87911076103c220843d1d4a3ae475985c9267e28d4756415d84ae3a840ae81ed1d49057612b8ea1022a0574303c17b1d490dde3cd87f9272a089c18f828505ee0dda12bc02104ae037c3038ebf1d5a0bac754826f2e3237b2303cead2e1e3aa43368ded006a04ac0968d2104f63af413186072c8d19b612b80df00425c6212bc85f04be3aa4096812b006e348412b8ebd0cda3ad49308443232f465c6f6466d84be3aa4a26825f1d52217c12b8ebd0cda3ac4096812b1a4217e490d8eab0cfa04ac096950aa43700dc094812b025a217c0178029002603d4690825f1d52095c75e85f9243603dc3368eb100d63a8c0489537050256a436296930e5e3aec0fb877b104a487431f8eb6ad27004ca2f55a98e5a517aa10c3b92db21dea42fd42104be3aa442f944ca8435c14255825f1d5201ac0948ea3012254dc3bd8825284251366918ebea84312ac26884d3099a3ad475d921d1d6d19b612f8ea900d604a475180912a6e07d4336885f284212ac26884d3099a1dec75a8ebb1d6e209490ec55724395086336825f1d5204b40958d21284217e412b8ebca84319b442f81291d46097c754812d025600dc90d94212b523adaa10c0370cda5084b748eb510be04a475180912a6e07d412f8ea900d604ac096921b0ef620941dc806b0026348423085532d261b14320944cad271cac2df54218cda217c0948ea3012254dc0fa825f1d5201ac01b812b025a486c3bd88251d765a4c75b855708c20ee4a1056939d4656a60358643289b56a4755521ba4363aec25d9421add23ad290dcd212dd23ad490d84b51d6d4b2e1378deca43719f431f872b0d89217e014802f002603dc43d80f5098e3ae2336c1291d46097c7548029005e004c75f866d01ee21ec07a8eb9098613142608eb51d763adc2ab85172842513490d466d9d7e19b40948ea3012254dc0fa825f1d5201acb49877b104a1de442f803725963aecb6f85f50bde3ad475e962508124fbc75b843b1d72155c9468eb2adbf1c7ca9b8e1ea5975a4c01b83af1d6a3abc12f8ea90bea01ac0948ea3012254dc0fa87750ebe2064b1b817103165c1c9658decad2712f425c972e8cdb3afc12f8ea900d604a401b8029005e004cb6f86b90dce059c33684ab097e12cc25e8ebb1d723ad42de924d21c119b62f48ebf1d4607d41b480912a6e00dc0108029006a1de49e9885f261a1ebc336871f1d765be426596930c9e1c5c32d954505355be60b881f5022a004c2df85bd0aa617040d18ea506da087ab6fc12d025634842f186c4aa6f0b3401a930f2a6d277e4ef8eb6aafb1cbcb6f850b0b7d54de75482d11d59542e3969536a9f31cc4a0cc6b90c8d4fbe21f90e0946b2074759840f0b9221ec9f78eb500da12bc1da8f55146a1a1c1fb8ea10a2e3afc2f48ebb0c860ce47558eb1012607bc1cd972d0f52087c0b89636a7df1a2c3438ebd1d7e4efe3009624a67f21ec26a8eb72dfa12b42704fcd84d209c475387891d793e5e1da84bd082617a41fb881d0ec601144e28ea49a475c3c75649c58202101e0c2807a85b70b6c143425b82221314037801304b63af401380f510960bac203484b9d5a3af43428ebe880f095c754425b9d5a49ac3c48111098a096c75a806f00263acc1da8413080e3adc04e80f51d5e593475281071d4e5d1475081ed0a3a1d4425e8ebf05d653e23a8c4a307e9101e12d8eb51d66104cb268ea5020e044404a84b51d5e5d1475081ed0a3a3bda12dc089004a096c75e8e1505bf3ab4b268ea5020e0f1c75b8095077e3acc01b80131d721284b7e84ad0b92109427089c510665c8c3b8425bae2a02240888f9684af09c47564013ae7637b4009840f2df23ae406e96e3084a3aca009c4071d525be475c801309623aec1048eb1040e3a8418f8ea504064fbc43d85c902f63f349df4013adf23ae443d84071d5207a469182571d4a004c12d8eb1040a08041048ea127de3aec2e3817b0a324c6c0af82df0f2220ec42587fb09c2153c2a594190ca6542c368957c84b75be475c887b04ae004c75284071d5201ac0f482dd27a61ebc12d8ea1040e3aec2e38fcd0ea2087a8e5c02501093f361cd8eac8ea3081c3a88eba84b7101c754806b2df23ae443d801303d20b743ba933f063e096c00b817b2041004eb7c8eb910f6101c754809101a63a8c0ff820104063a847588ebb0a32004a43dc1091d49095e2f4887b1d6a5be475c82571bda3a947e6843d1d66172443d8eb52c4a5be475c8eb72dfa0edc8e584e09f9b21ec75a80f10815095e7e6840704ae3aa27e6c5e910f63ad42038ea901e25cfc7598fcd2e415cfeb9f96f91d72101c754806b03d244843ad8259262a1dc404880111d4605740ff8ea0ae4309cc75e52cb80f600241fb487ba59621ea9fcc411003521eeb7c8eb910f63a8475282071d76171c2e984190a2e3202965d6f91d7212bc43d8ea103fe3a8c04881e9080e3aa40358ea50212081475882dd27a6)) (q (ReplayFast.packedGroup 6 0xa0419d4ea186ca07826f6c06100ae064a347d5630d1d348e3299444829b00dc012814c957f513c55f85430a9232d2152cd2305420a94888847d222d348e69182a7230e11f48c54d23a20a11f4884479b8f363cb4783829f1e413366384871707512afea278abf19b132ee274927a957f513c29e8cba9567194c6544a9995322afc553852515653486101955a95332a64aba8aa0953314ec8e94a97952e2a6429d8a9c87571d0c1b183aa99230d8c1ad81b8972b197427a4b2d9eda2cb21bcc2ab06f20c52542c3250a3221f2540c11b21c529c61b78b96946b2fdc2948bec945308242de49df8cb60a54326497388d23a5a43dc10f017d217e38086c91921097e083825e909729c4542836f06e22a023fcc36307591e6e3cd918d054a446a3cdc2a70542442a3a8c1091f891cae33e84cd0c991ca604b835f0172575a308c65922dd16960c7832a8b47037c98744a38b8e168a1bbc40f0f7d0596260837680273ab40b28ea900264b2a0b2cead02ca0bac75f971702ca0bac75f8ead2e22128c8b08eb48947004c6f684a31d5a51e4b8444a382ca0bac75f8ead04ba004c6f682751d4e4f947cb8eb282cb3ab400981651bd90ff632e895c86ef11149b2433780b24c1a16fc11124d1097e16a87748027004c75e8ead04e209dc7548ea702bb08b4b17401382ba0cdc75f80131d6a110c16f8a2880273ab4b26815d1d7221ec75280131d42005625781ed02f6106428e825f002a3bda19bcead02ba5c5a12fc17b08320cda12dc4430c124f2c205415d9d5a057422581111f310576b26971f0c3a097c75f844b00263a8475281112e92096c75d84bf03da3ad470a8521004601642518eb32e020ed475493af07f9004e0ae80132e0605a219bc1ed0a3a1d42171c4af082243da145c4bd08260ed43a8425f84be04446f68ead1d7a5d0c06f945a84bf3ab412f8ebc834707bc0d1425f898e004c12f8ea904de3f346f6425f85d6180c4b94257877e3b62115c4f50b0613e20d1c39b043d0596979970882bb004c690802f005200dc12b8ea102ba3ad40b28ea3025e04c40d184ab097a12ec25a84af1d7e3aec75b8eb90ade11c431f86c50e5649e475284e509d20bac0bd8ea91d5a096c96541a39d4a0ddc12f8ebf03460a2c75d833705c6095c7509537022a07b4115425f9d5a097cb878ea886ef097c75487f9289a0b8c12f8ea904ae3a84a9b811505da0b9c7588eab03f20c7c9e342e382ba3ad412b973684bf097c3038ead2e3e095c75082e91d6207e41714337805200bc00980f710f603d42628eb8851700d41458ea926223ac41458ea91d5a5c7c12b8ea103f600d413182e3261d0a2e75682571d4207ec0ae8eb50a4254dc08a971f1d4a5c3c75f81a3045705ec98d41a3812602545ca8eaa82cb057475a82571d4201a4a9b809103e605947548ead04565c7c2f481a31d76148425d8c450ef605c440e973d07fa103c1da8eb304de57946f641a386ee3ac40178ead066e00a4009879b1d7e06640ae8eb5006e008439781a3096a217c75b41a38f363afc1bb8eb10e5e00bc75683370052004cb8f828b01ea095c75081f3012201a4a9b811527024c141cb83330346154c9ec437786ee3ab2145c79b1d7e095c75081f30122057475a80692a6e12ac26684d3098e1dec75b8ebb1d722074145422b8f363afc12b8ea103e602440ae8eb500d254dc756971f146a1dec40e822b099a134c2638eb71d763ae4145c3b90a4210641fa422b9d5a5c7c12b8ea103e654dc0488069146a1dec3fd9381265e059475486111d5e0c7c75883370f363afc0cc8037004200a4017801304563aec4ef8eab10960594754822702ba3ad412b8ea10a421e6c75f81f32a6e00dc0098d210e3a1ca42d285a30aa6155c75b84710c720a2c199838d07463a9438d85c7090e3ae24efc15d1d6a095c750801303321e6c75f8ead066e18440b28ea9063e3ac4757822b1d761484b8f81f32a6e02440348a350ef61fec9c09305022a277c38e85a50aae2e563218eb693bf004c1cb86430666277a115c02f005200dc010872f04560e5c1d195432afa0d6251ac2571d4205947548611063e3ac475683370f363afc0cc815d1d6a00dc0108029005e004c25d84b51d763adc397885f8c86212e1cb954328bd1846756833702ca3aa40ae8eb506ee3ac43088b952595184675683771d625c7c3cd8ebf04ae3a840f9809102ba3ad4a9b81152676148419c8eba86ef0cdcb8f81651d52095c750815d1d6a0ddc28e921686ef057475a8029005e004c25584af01ea3ae408892ca866f5c7c3cd8ebf02ca3aa412b8ea103e6057475a8115002603cc17682e71d623aac18f833706ee18440d184bb0aa63aec33b85be8ff35c7c756479b82ca348c754416582ca181e01a826282cb00d498881648bfb1cbc9ec41659d62059475e86030bfa181a308c15d1d6a095c750809103e60454a9b851d2675181e0ae8eb51d7e12f412b8ea103e602440349537022a00dc01a8ead2e3e4c3cb15938101e63aac98283370346154ca00416584ae05740cc861d02ca0bac12f4165abc6410430886bf026505760b28ea91d5a057496541658c0e183c304884a82bb057412b8ea1006a1fe4758831f1d521e6c987844102ca3ae23fcc79b0c0e00a401780130806110cb938ebd01ea0bb4a15479b806e0084b8e466d81c2) (q (ReplayFast.packedGroup 6 0x5c760cd9570ae3712f41fd571986ba0d4a9b4c4ad08ee13849b480a8a37714748dd5717876a4c9a54ccabf153131160488c44ae2b146428e9218ae2314748bd532780da12f49935707ae0e16dab84d0272e1240621edc50f009e0f6ab87c58b0b8a29fab48c50b2d215c26343902cad23142401d4cbb8cba32ea829c15903da5a440fd9052ae0f16fc39d8732ae0b46bc28e9018aab314748fc46958ca61374aac8694ae07049ca365701aaba2a82b7dc73b0ba95be64ef84cd24515b9602e824eadbf089c16b8286adbb1c9c2de56d98cb6179c1498648adaf0d7414a9312ad931b2c09f9164a2f74fe48bd90348abf026c2af52db81224b6ab5ec51927955a4e100834d18b95a3606e80f109f1540ea818cf2990f16442c68c86ad170d6c1a956738dfe4d3ab31c5c50b86439a2d1c5a3010d2ede02c83ea97572edc2948baaacc3039c23685770af21ecc35f864eacbf0e3c8f2529ba5364f2ab26c093059e1dd278dc093011e3c6a9afc73d07061fe213fd35f04fd40be28b8519205d51462529451093d591e658865716d1175e26a85d6ac830d945925635899a284ab18c653113157d62348610847f0a4c2f3823eabcf44141cf4b818e021c0c5c055e386d639ccb3952c3a5864c02967c8c1259e5432aebc6d7229941663639058a0ab19bc8b74efda0aa3bf40e28ee6a9031b4ca4055a9865a064298cc4cd08e10c261b58309062e1f4c3ee87d50fbe224c3ff93189bef05ec6fb559f812e0b02ac2c2ed072555f685e82c094bb194c6594a5b94b629745878139175522de45b87feaaeb3df45d355738ca630a2ab5c111260d558e5fa914caabb19cc8b74bcb833655cc96e4b6faaba1eb2571cb6f15c604fc5e54d9180ca3642aaed31d27952b7e95896ec954f0444b8d4a5994b22b7c09d8139175129665538a59027e29ba5c2c36f06da2dba5bdcb7b170954ee1b686ff1132498c99b86a32b9554de07d80a8aa1b0dac19e4c9d8a863272a7bcbbd15b6084c5c6548ba9161e82a4dc6450d890b7616e82d92281304e0e2949a97b72f6c60954f382565cd2392c3710e49537e1b8887ca79f07ac9e754d58caa53ca8c3c5e3230d3f160f58fc49d7f011475f401582120052a4bc6db29ed106e20d96e48ae711942b94fa186ba3e82a4ac0932d1551c61b195e6a83709bca0d4df9896a37e2a35c4752e654eae3a193aa87fb160c1fe53f9895e4fe28a7c5e3229d517e081968ca73703e4b205295830e4a52852c4c127353e560bb90a4990b145c7ca4a19838a2862019c0331909516e39f94948cf31cec33c544f811e58d20e0c1ff0381513608796bca8570e24a9d542380de57d218dc117063550161af95d6988b12ec62250498caa4122353c6c90d4d50063729496991b15f4a864c85803e32122acc5830ab1322663f8c8d0b263222202c7bf080a12929fdc24b049e08bcb414d218ade348296fc06125bd4f3e07d96d6a79707ccb2f53c7896e11d42e3928d2b0a494a61ac18d18694ebe2c185db0e12127a9ccc2a12cc11de603481f90ef14d9610093f2a15705ec8555363882a5bea9a2d345084210642098e86a68b4d1421684251d194d1691284331d093ea622584491f514cfe1748264a67b46041a0533b8fc60c8a3ccc5930f314c6e32e89e6a61319741a894d52a854be62c996dca597115c7fd8454a4e749cc26280dd0b791e6610987989ef71b6c1b693711ef61f5a934c74306c60ec23b9c5830ee548760cd954aa43704d4ab551d38cba4a1a8cbc6550ef94636316908a8b6708cc8c445b18b6203d42d98ef48b6316c433a94b4a317028c92882b0a30f19bc8b7864f0cb624ca65ac6c918f52a86326864715270b9c33e4a9195222a4c63c8aa10a6a32d28c0c0932689458603183e8a24358e41e5486986021ffc9b845f78cc2505443485f6a21758ac13282e906a544262c285da82f342c480781791c95441696b8322a1f71b5c87bc6c726c5438e26e959ea1b3092c6b550b796aa14945ad486b90d65572471c04b07ae58c4053469f8bba1a7c4718648a15f25cc35f960ea0830db43924e1b85da082439790411c361cbc10482ed09a642b62df81af072d2276257889ca14707b410c4e1b83c6596470d50418b021614a384fe583023be27e6c18124713f160bf93089f2f180cb1046798dce16b433c87309edb12e4b9848ed813e0a844764f2d87964a7a783c0232cc529b617487cc87e3018c1f84a5794ae3c1c09d813f14d93c1e5528139174d03362a58843108e20543d683f501aa033410c4f038976171428b83f52d92152a77bd0d90e693bbe936844f1db313042384ebf885a3af64d7933d13893aee0c08ef925f248e275cc1190f013ade25b93fa9d6b03c4a114eb383c6016c0f04749812a1d22190c22706420a12758c65b29953abe09181ba9d5b016ca6f4eab80b60302754c3cb08112f5e55b8bd6993751ac64d4ea78b565262713c6591fc90ff635883fc9c47388c7538e2704d642ba753c27504d23892711d0a71c4609bc8514e9f869e27d272ac05725e1392632d829506ba0b22721c653291138ce365925e9c6338c47198e491c86171c7814e43a1f609cc7214e339c6609e41368e550b8e394a718ce31215a44f42e3913a9c633a9c718826b216e171c8c04e319c62171c74f4ea79dde45fa752c70b09513a8e3ff96a70fd2) (ReplayFast.packedGroup 6 0x742724941803a2502733c01d2979396600e95429c030074aa24de7803a4fca6eec01d281931fe00e919e8f6700743d940f5803a03d257ec01d249900ee00e803a93d731ec62389eb15f9309e10989b493d7309c4f587390d9a00a45cc946918fe1944329963f250e160c63a4c7f996a22fc3be92bd11822f8a613c9eb184e1b3401487392c0232d445f8c8f18ea194c43388770d29309e4f5802906be32d4ad786510b0a22fc9bd8da109aa1874a424c2386f648a22ebc5d7248d2b5639d85da94eb1efc30d402995aa00a453a84690cb2415403a4afd991e14946414a7595fa2b5453a86e3271a2a42610d0250aed2bf656a8029196a311c45f8c750ca6219c43b80eb191e1a56180869495f354349228199050242ba575c28112752b5663e8a7581d600a2522d5f118f5280632e94ca805331ec01489f714021b8c9c64a319aa219bc03a415786c6161c0ab4a01952a14ac641402993ee00a461286cd0e7232d46458a0124b622fc6238b4917c60dac7c14a01988e51a45cc8aff03364b3c5f143cf86d23e0a11ec65d017a0b22014c02913ee01d437186cd2d2a178c4fa820327d61b12014c23d0d6a1aec35f86c313ee1ce41e78a012d2a19bc82a918700520f2c2679400940301d44fb43cf8d7656fcb8f8e66847b08f438a83cf1402178c82a926d1461280603a83cf847a1c44385871514021b9c2f1866f20aa1ccc936969c847b08f44fb86e32a8e0f3a518c6cd0dc619bca6989ef1aa10f3e23883cf0d9a29d211ec23d13ee281403a4a1d8cea53ba502c5e30cde193a500cc750ca6326c45f8c97140a325211ec281047a27dc36687390dc63544a1686770c760a6c38d836518ea322c5008afe940b1b4c87b423d850208f463a8c8b1403194c6128eeb173127fe08784f4847b0b9411e870f0cb6595c37189f798f627ae6418529192d15162ab8c7e847b0b942a2829b047a08ec397866f2a161b344f5454586d20a0465a88bf0526151436687390e363d945758af915aa163c99b96308a8b151435986470e5e19bc4f5cc9b0c5e37746ab8de70aae322a2a2c29306d20a044f5873b18ea32d445f85450ca6226499b858f1842308c29d8c2693d71c6c7b2964115f614a457e49d386ba3a4245fc6ff117e32624e5c9cb069e583a4e5c65908d225cc32585e30671237693888e10d7e23724e4c73f0ba925b626985bc917f22fc0758c8f12d3320c2928c7a92cf1ce437186f52d2a18ca4afc35f1e2d23762bf846912e6594c2bb48db803a5a44b0d803a81d715f407547378c761cda1bdc01d06f52366342839c91af19bc469468f86021a3a357c57f0d5d23361c486770e6522fe3808c8a916b0ca454847b58cb225b2076c66f12cd03ae2d496fa81d3178c33786490e12259a03ac6331b4101ce1a781bc80df14848bd402dab7605a2014c5e30cb6193c49994d2803b00b403a80730652235c07580731cb201d40168329005200740a98e8101d214ac037862d139103a6074802d1396560c82e40eb80ea00b403983290e8200a400e86f50dca054c037852b20ba3a02039c7b5005a01d43a086f90dca03ac95b80ed0cfa257c03988dd11b222fc9d640e980ea00b43a080e9116a1be2074c02d1d1e01d2016c02d01d123261348d068d57096431186aa805b2324500802d28fe28c2464c02d13ed22ee6b3826f1ad1088632d864884371c0487b40c99f663e9470040718442032410d402d80ea1d0c2ac80712e6600b237bc2952e320c7636089de80e301c418e858b065e01d49d589d2863b01c41978a4511760074014815500ea0d8c3a18629063a229c1b483ac863b28142948a1c805b18c4016407191b6257c37b88cd0a522322037c9ff13d625a4039807100de056c18e8e0ea01b09ac8065033823627ea51fc4af07e928562a9847093f7154c0cf49d186d6574492249b983c239f40ee407580ea39644e84983ae2a40ca4bec3052bad01d603a89fa81b70d9406d4075937201d206dc0bd0cba0b2a03aca1512fa036c03a807300e20cb44c19583147e0964806851d228d26e618089b893ab1cecaa849d380e201bc014801d131305540c749838a4a28c206dc7b501b6257c464496383e2086206dc7b501b6257c29488cc92bf01c4037819481b7036c46dc7b500e201bc0ca88da8def150c29b89ea81d3274c074853f0a6627aa074c9cb0a52272206dc95f01d603a495b839501b626e437b89d492bf036c4b149118dca1be206dd2b701d626e4074807300e20e5448880db0c5a03ac076867d1312260c330895f237126264dc80eb01d20e5437bc36f0ded24464c4830112211bde18091aa81b71bf437b80daae6701d403997318bc619bca58534d9c4e1afc93852c78d865a44826c29906b13a4632d829526420d5c35b86c104121c6c963922894131b141a896568837106c74e8a0924651a9e323864d05ce595a20dd04d08363a4218bc6a7062e1aa4356934cad5b01540434ed1ad5a2ef2124ced104913bee77d81c9038e3e7277dc013038a3bea775c19b15713b4677581cb038a3b42b97d4671b815c9e79d81cb219948ee3838713076143ae87585c924755c8e21e92ecae430e34a5a83968cdb0efc21e866ca45f11f40258411076a0b8c912d6c107b13d267a4922f08f24892868c1ed03f24342770c08f012a3b82992c09126495c7e2b584cb2b7d)))) (q (q (ReplayFast.packedGroup 6 0x1b9c49980e90c9229b4a9c57778c3e302abbac65516c51cde39b835297fb19643b94bcf8caa2d02563cbfd179e2b1a9a6c58b0cbe4d32bb3d5c7274208141aa54cf86a60e5499dc35304020d62812c0f304c131a632a8b689877149c5864c158e321c34b5446378bce18da5ead5b529392f265e4837106de30525e4cbc906da2f5231bc37b0c6e026cba84929925240942ba4c17835e1604284846f0af1302607994ce97fb30ec634836b18112f5e06f80e10cf918de1bd86410c6e0394bb34ab7956e2ff2456c6dd0e464cec4564ab797ae0dc455b8c168eb31bfc3ac551b852e5d92913d51b2eea48b420c9226a3170bf48c55775884a104c91943ff878e0ffc550576daeda332abb9cb550cae327abb8d0fb181d2fce60c8bf2aedf196474b97530c8d5db61ea8cb0a4f713a432c927aaed7194c6584a8b841a2a2abb4c40d089d4dde9bb8cecaecf1794ba892930cf95d962338e96aec71c0c62057618caa194c5a6575da04e479418f9158a81703741cb513f898a13d287ad75d1bdd3a267448437085610c47435001a00244fc87a4fdbadfa502c7ed4dfd9bfa09a46ff4e899d1210b42128e9c9d133a24219922c87d300dc1f4575f89a252d2baec24904d62472babd12f22ce09ac7414e4faeae392a488c7411221393672784131c995d6ebad85ef0be247fabadd1550bda457abacd20b23e611f479d5757a2aa10748ac57558e561922ba9c2e705355d46324864b013a0deaba7c25912395d3698883ac9913322472984191c9d3226210843322e1321e8f39029063e456a640cc811912321c64944278202087a20dc427083543d680090f4a22b10b4210911504ea44c2ba5c4c50ba944e666f8ceb0b2e33e287fd13921fd5d26088808aae8f035ca0994eeaba731442948c5a9827574c60992dcae8b0bac39948bd8dae22f2ba1c58b0ba55d064bd82caae7f026c04b82c8ae7b25ec725573b999a14a4670573986d64d42b8ad71514894c0e2b7820326055cde1809370967f0be459f5733945e25540f3572d84b22e3aa68c26f217551f613791aa937f04249b24215842a5344a3e8c62836303e44df402f805e06c28bdc73b22f500361c1800cab470d84ad1539981f24e62251c4b1094557c626595f08b2b04242ca489d82022272b90c743221101ce10080729deb16149bd45738afe15ca64cc02919313b860488ee0950b1b6c542434986923bd23a4c06d0e91570e03495c2a85703bca1549bf809626fa42dc1f710b50c6e020831a9d73060c75c5617820e5cb23a8c1f10ea1128e0f884a2abe30f34b9c4595895e16523c0c1830f014f9e90f9616849b1c0c12641b7a7ce06da662d21f1989085657a8a55042a2c72a71d1f323fa10449054b07960e14eca7152e7a5ce2612a6ac6eb1217224c40388910eaa0bf448594d4aa07176c54c54ff87160e246ee54ed8b0a57740919658a9d30d7c0f354e18e121c34161521d8a06165c90e4bed8c3e2c8a53bc7430ab115265f6853b0a9229da51aca3517d314ec2978be8a97314eca705043898a131cb904f79a9da2fba778c6d50dae2fe2742c19702420652037d0cb21923bc486190c500de3fe2700d4cd2a0532f689594eb17a131c665e853b29fd30460da8c110aee1b0cae64c11836a15e20d8c35d006e00846628e01051a06c407a4a8d951a304248ecf7918e224748214c4da9d252e2369c6d31d092fb653c854317d930ae626836b18553a1636a86d717f539aeaf882c2885f22649248e8b06de171497d4427885e39ac74284271d1957feaff88aaae3f0544009519d86b64e9a0d9d02503664672b8ac5330a7e32da249c49307c55aae2d680f4ad3b5ba41d78730ad23099c16144a5816a1292b30c05d2ca701840f354d98e023e0a95cc5850e864ae274ac0df01e613da1d1c3a31d29331e06f80c098631c0c6184cbd998e14bc65e4b07a9b22c1ab0dd6250941083657b820d04262af2ac2c2012b0957c6a7282c6a81b5034b558cb6abd715f438d55d799ba33bcae8c5251991540ea818ce4ab7f189467b54c18322065402a94c0ab7706440ca814b010d516606e9458aa570efca9555518b7a080c2bc554585865b9416355438b262d6aa9acfbf0329546610480f4837f048c0df54d387be127a8c5c657231552f639d917b28ff2bf42ed45ab8afa176c2ea85ab15f9503629b852915454ece89593b326e150163299696a8030ee49934ad58e76161456a917b15f9492e37f924aa7e70d74a8c53ad8246053a344c6890cfe54a29b2c1732a694c7e2c185daa61311bc3234c81991216442cb8c80a5bf0d9405e858703c549360cd924ca59f0c04ac352c78e861fe2926c899266e221a900c5832c7919c6338867301e929d653a916ea33f0b1c94796e4a2f716bc2ea41cd839a158263ac65318e93cd63438e7a9e6345ec79a847708ea3cc279ad1ed08fa3cd28bdcf37240211e48f7400d801a3a3a8a3d5c50fca16bca3750af8fca596282ed36b0bb525062d685af070a250211ec365047928c6b1c8f2c93d708040f04029805227ac1c18a3113ed2b562c28ad4803b0074963455f803a157a812c01d2d213ece00e92de9f4b0074b304f65803a4d922d8c01d0b613bd600e93088e5300743944eeb803a4c7a0dbc01d036d3a4600e8ef4998b00746624e8f803a57aa740c01d28090e0600e838089cb) (q (ReplayFast.packedGroup 6 0x4d4c2355059835610060a481e087ff10041ff4fb3993a3eca740cc6727e20a6401d472986c61b0488085e70bca1ca4740905900c6512a82cc5e70bca1b0432c85872d161ca432284a69fef11a4ac5496d8b0e11a471388e1182225b264ec039293d2a5e3748c9d152d250646293ab258e03ac9af89409e9b4b7490d9608894b12947404f13849604ca733c6591fd25b3a6c6cf130bea3d32231caf91c4e1fc432f954a816b19641ae82951c9202ec05a88df012e3964662933b29fe3fa4231864a8ae752dc9a68e8a894b0a6466240e38bc619642bf841b150a11a42b9955d0c2225cc149803b01c619c473384a4912319742c188d112ba1adc359889097db20246c64a8581760f844a549458cbe234a45ecff72f26251220dc46913be1bdc35f841a91230a548e896f927c60e022ebc29511a619cca6745a9806e06ea29dc459128903b60268ca70a52327a026c04d01da14a42978cc281db013466a853b196d0136314969f009a2fb454280ed0ca614a45f790fb0e0232fcb4f8653009a2a145f680ed0a522fbc8a690fb0e063bc437588910eaa222c3ea88bd283e175cbce40ed82661b1c670873b20b2187c66e944301da27545ad85a906d2536466850598ca6416497dc13f196d2fb654281332d3e3bc432986c716f22f1439d8bed2cf6510c07689d5165e16a41b494d917712fb687d86eb0e021c0c4488bb917061d54a0f85d7165d2a16b4f86530d8e1bfc44c92fb17da561c182836f1509561e2948bee97db1b1c37f886711561ffca448bed17f14bee36386ff10ce22ac3ff948916f22fb6ac38685296d0136b4f8adb15ce0c1458a8ef10266170432986c72ec62c9c39d804d15da4bec5f6944301da275456785a906d2536458d52fba1f61bac380889116361d54a0f85d7159d013618286c70e0609341b58e330a52219c9be804d25f6041c3f0936506495d8e36386ff06de2a1444c569f8266574a542d2490fbe2a12af8c259178157bea449770aa9722cca5b551b8dfe5d8a8a6d489199a45345e254f986d25a7aa5ac65f2d4d51c62a9926ca887235cbc0532584d24aca97cc6ff0ef94a9685e9191089d453609f9059a0b21a74354914ca49b194c5cf4fa5822213d2494c5811251038e01080e297571794a8d49cb8d7e57c246fc5e52ec910be37f842e91bb1c0c92648db8e02552a436c70110d916c636d92f8836716140f040e381c606ca106c399041911aebca88da8837272c46e439783e64c921bdc0e11f490d2604c8348826757bc1cb81330c522eac46f88e90706106c1bd83871fd1106e1c285b0826757bc1cb86291756237ca2186e911d20e0c1bd8e8f02665ea4581863086f70d8ca3880b10e2a5a240edc1e702465712099c3630dd223a439e865b28e20b2c74780b70836132c26786470d7e1b0435985e506f64a941f581d703b60ec4099832f03165dea20dc0b70cb65b641b186e911d21cf4a5a94f90d761af4358846b254a00ec1f581d703b60ec420d813303160cbabd4d5910b5a1ac4a5a5443872e57bc1c288df0c522eac2d8c5810cb651c495294430d6216c2bd2cef111a957be1cb862917561cf43fc4bab872e237c5d597a31de21bac44587d50d8e57bc7bf88bcaf470d8439e83831c870a547d0948697571b1c5bc8b9f2cf2194c4458f7f17562e0a46fce432ec23de436b88df1179390e5d5839693ab19bc4ea4bab87060d6c39e83ac917b30b42948c32872f18a41cb8c71072e2eac45e8a5d1c8631043818307199a289429492cd164e2ad4ac84397af4a22f41cb97a2af4f277cb7c8470af4b1b4437f90f71946194c29d8c9eaf472eac721935911161f54a4495ef8ca62c0461495ef193d390ea0f88bc9757390c5d5540b81be502ab59d5cd0b79502ea0583ac872f564432d8361258e507c16182e52d660e5abcfc3690cbe4fca721c6291c862e7a45ec6292f3e2f1460788bd16d55e8617c82b0af3f5d84a44579d96aa2cbc567960b16715e6e59c88fb16795e6699f8c54af2f13bc0408112af2b026404e8576a6d303fc9b4574bae96176abc9c65f2c2153b64de8e651c7942be2c294ed215d3a1622481971d0a5bb2bc8c6530caa2d2a5d6cbad03362b62610c4691c4e15fc4ef8aa109a603c4610578f8e320b2abc6c20301e9447688e915104d246aaa28c4691c4e2a845eb84c728a14c263389308abd71d0caf552e9a4ae4ba2acfc09b2b3d2c865908954a96346641634f0588fa11d47824e65937a399253ac5e314e92d161808b44a30f5894b74864a883749b476c841b08a229127f4c6770cea03d2656c3bd264d100e373866f01da1ccc2018fe89947194c6554a9d995a328c29e8a9c968b0be45a24b058ca6312a581c73d0dce196c337905501da1ccc26583870b6d13fe27f8b030a062c12201c66f0bc6100c265918729612c46234857f2c1e15dc35f87271c4d13fe28084ff16215aa632b8ca696435aa49834b1996422c342928b18af1713a476c57818e7619bcb5380ed13aa0a3cbc040e981d2453aac6c0df09f14b2eac692caaf135db464b578799be332c2928cf0af0b2d6465180a316193e0676e8f8100255d16130950f2e895e0e75685daaf0316bc1c6577f8c92192c2f28470aefb4cacb1b8734aef7114c8008028a6135d4404d837b261200eabbcc4d3154154e62ad95230a0232da074c5e30cde) (ReplayFast.packedGroup 6 0x4512691c2f5043d029607b810f02223c2c725803f014a457ca398d23086e01ea691c0a522be04447258d23086f10b421b842122a6457412b9154a2d7070c0e39063024650fa691d145021e3c2c0888e4b014a457ca39916b2b62360c6c38a7309aa187469155b193c6553e15095198c8645028b5d1572a3245ac8aa55198eb62054052915f0222392c033810f1e16023c8589145096a28dcb2196170a2e17a48a8833922b545ae8ab875d0ece02948af81111c96043c78591452836095c8b59152a8e70444a0bce4b21620374a0b516b85f245aaa30d39b282f05c4a3040a5a8e6454c8a282d50222392c033810f1e1600fc04790b101ee10b44e2875b014a456c25f81f10ee1029607b8111021e3c2c858947322a6392c01f842d138a26843ae8767228a505c83181c72732029475c9141053a3ed40309382a82f1d743b3875b28e6454c8a282d50222392c033810f1e1600fc04790b101ee5464b0b877122a207b48078129282e11e48ab856f133207040e19399069e4502a0bc0a9014e0a840e194172281546606e80df01b212f425c915522ae261c2b784e5255151ce8a282d50222392c033810f1e1600fc04790b101ee59148aa84bd084227143ad877103da403c08880dd28e5544e9e1900eaa0342c4725946182f205fc9448fb48f9b1ce437194ef0f9a1cca9f1c7a902061724a234d3f9a7e1c6a57cc6cd0e7258023f3c36b0fce2be28e4c1e505024722418c1af052a20c2285c1ad0a16583a96ec65b06ca0b2c80880b727c52a2e125911a841b083454549d39bce157cb83483193a620c246fc6cb0e06194cb188705266e237a575c3690e6a1ccc2c5865f25a60e6c348458f9ede04d496e87d3266e2bac2c74bbf8caa2efaa2dc36520210c5e364831691bf1f747a6434986c2474414a88df06920d5aa28c3610cb60a549f986f71f4251845eb8e6aa8531954a9382470fb2077cbd054138dfe544aa05c10123454006800940b09e919c63b68670a823180ca1442ef8a2e0bba9dad20b282248149b48f3a88f718d4b9742ef8826321440d88490a9d0a0e2b78b64848b1dac23d84b7012a03ec8ba93d3042e091414182ef05594dde2629518a4df516c27492ca913f024c44f4e1b858a386a918c7ab260a046c0cf91bb8aa616d28b2c1c71e75458e6348758a22759ac5b4510fa4624a02817c2091bcd406e39f86f8a01b1954aa750058e0a540487b50018b0a5c849d584c52c7a4ed46328381035e043cb2c486d8a06165c4364ff78b26320a191c6dd064656c443e4fe185ee091ca884fd784b2549c17b95bc938327048204ec38c460be412c95bd2a4d38f63658f7e94eb196cb53962b14e938d61809510980f0c046034c13ad3210cc20c8e3c980f0be45a04bf19c6a10848894b19900e1f743f88c12960f164c7bd4a7d960e2c622a4ca7d0a922fc429e8c06863f3b0c18f8f0a9d4b1da440c82e30bd218c2741d12d02ba458a73ec7091d49396e72d81e69ccb2e341238b409cb7078c091962698cb1d043fc4af788925792106c17115ee08341078c649caf059c0b580dd1cb529b67cb8a6c9c032d541238ba4891312247008ce098433a247eb9000982315fc32c8c2128a10c7618e932091c30c049d946b586be160432c84691fee238460886b50d7e49947f04bbf848e0932518ca31253d2ea6365916494df29bc5df853d175129f62a48a7c857f017473e9681057e4992723c47d24de0b8a45ec88b1112213c92488bc9c231804a094e0f895a11d49294e0d869a4faa492c0931249382e98a88150a4212ec72b93609bf7011403d96b7020242d26fbd257251d2b066598be506de312a244ce0126ed121e243848894bf0be41808a5e937b38444de8e0d04d2399428e8e0e937b26f413a826f1c8d2aa65548ac102ee06047054ac1955237dc6fd4a87958229e41b78a8687970f2cb4e4e11aeca1474802900d1c2139868dd901a930740bc4c14e399c7244bc8e082751d0538e671c8e6104f2443a565c30115952cfe1808b3e94db354453694ee9c7309dc13d8e389cc74454bb284131cc52b4612c8ad0af0358ac16043e980420fa2bbdc9a508e15de68cc82caaee3022cbb7c1110bb53aa674493450de23aa2bb4c4191cd15d967329112aec74cfcb108d50adff09640ad8f689bdf37bc771841d0105472e205840901c2472ab7cc06700da39c2398c4bf097a47ea06bc0d728261cc2b67c4c729dd5a7e263867ca8671c2ca194f87a2aa12ec8ad4efb80d6089c16b91809dc73bec8288efb1dc63e1a60fd50f183e3542b45cf810826020ab04c57f140117de36c85f6abff1b3439c925aab1757fc3914c7f8ad616da352c19918fd0beea22868d0d4a1a7417d54358caa188c3309434ab0f1954a1ad4352a9d557664c85911915552e26d8c8ea9ff2c9c5e2813f1999539e36486cb1749536632d846f220211aaa4fc4590c994ad63848717076130c637f8c3092971efc20284a690f711a495a894b2ede008c43d44eb81c213acbb453e3852611aa9afc11109514d367b884a0997702ec1f08cbaa67751eca364401835a100290dc65908ce0f7cb7f4fd58faa1fa47a640b98b0e02e47ea4fe18cb23f843238e970166157a8a6c1ab06b14406bbc86469623119c01d496d96220d7c7fb86bf12d92c4632c858706be2c44a738ff6962306bc588446b8b02))) (q (ReplayFast.packedGroup 6 0x1b0cb0780a522b203dc06f8d85003a392ca0b80671bf63e143af8f0b0b4202c405991451412261c8a09157095a593200ec1c30002454c00190b125121b0435e80a522b203dc06e8d85021a4514785804b08fa1e5400e876b0f5e1a1c8af8e1b22a20e6c169821d042e05c426c802d2b7a499a003d145216245441d38aee80030a84725810d1e16451400190b12512583c052915901ee03742e481a30386071c336906322ae007462e84ad26d20ccc1a88001000e50748a041a3913a0a84725810d1e16000c8589289014a456477c87b11076068c72883bf078245548ab84770b29068e0529159113a42c400192891df21eac3b385c90542392c0868f0b228a03dc84180a7034611dc1e09156a51307bc0f6915129e6403a728c10d1e16000c35e86c301b23614024804721e23ed40929422913b42c400186c10d7a03746c2817102f600b480742a1a16202948ac80e100ee0a8480785f922aa0efc94f8897887629ca336c1cb251117e628e889c8adb3f1483142a180060374095816e8347000c06f80d9053a0a9c15090f1228208c40328e59053501ce2a98072803b000c36086bd0d86037c6c2829d05420072039d28d22ad00765049140801f17240c293b71389000e0529159228a19b4052915900e6455425793851e1651cc8a9805f112e392c8589145001e583c6c281a3138a000ca0d856d003a45422b6c18500ce07bcb0b93e2834702948ac93851e1651cc8a9805f112e392c85881850b92451400780f71b0a1d843d7868b22ba00740d19150803b038406e80d90e5e17f451493330afa176c2fc870d0e8639442b6801c80e751cc8a980a522b2451407083bf253e10ec0395473912e392c9c28f0b2162061405291590b924514007960f07a616846fd876310761a1c707915f22ae0f1c3df83af0c02115aa35d46b22ad51862569156a70b42c444b8e4b007e003cb0780a522b217244e281850eba1d843b187670f5e20ec9e7906328c2454ca39847308ee4e12a39d60f014a456407b80dd238a029c2708fb5095a51caa30c8971c9600fcb0789c50ec620ec3ae8767014a45642e4800f01ba11f43ca8e0f238a56c2944d16b1f692fb68ab8553095a2fb49464897814a456444b9155228a1a1c345915f22ba110c7084897821a3c2c04790b1228a003c052915901ee51848a9889708e611dc8ab83c12ca20a0c2a99063038e07ac9448a19033e3ed408a811b201e061c9c85289895e01b42e4930d0f264f4c3d482f50439225e0529159095e42c40868f0b001e583c06e8595106e20d440c88210ece47147da889700120fd428e900f030e4a2244bc10d1e1642c48e28fb501ee03740538897038654660e385531d5e418aa30d0b1021a3c2c052915901ee11f40258595106e20d440c880f0ece3d544c980a7201e3ed40e19462a77f418c9c2d65522ad225e07b80dd238a029c6fc95b08b4342c48a2810d1c9602948ac9155095e01b4b0780f7008a153403d85e90eb61d7c404868722be0ce48a881ef2e5651ac9c29140801f02948ac915b0b86003a039c68b22b9003e8ad800f22aa01cc78590b1011e01b405291590962583c07b81f10b421d443ba8833112e1384725847308ee11f48ab9153228a0164345915d08924d6a2d0c5a1014a4564258960f228a0b4c167915122824efc41b8835103220843219157077211dc51b8eb708ba14848318553201e0d3c0e053bfac1e02948ac80f709c211dc9c2c64322ad225e03b960f01ba225a2d0d15f0b42451244bc75f28c11686052868722b101ce007915522b601cc2d0466d8d0e457a2d0d157021a392c052915922b619b42d091528cdb383c41a882128d516868ab83b9216207c48a2806d014a4564258960f01ee16848a0964d1032145c1fa45a180be04349c289a080e742c40f8914500da02948ac84b101ee01cc3af964d0d0e19b2039d0b103e2451403680a522b212c407b80730d0e457c32191412c9a225c40c85a0912f42c40868e4b2c1e00244e245a1ac1e02948ac91450d0e457c25880f709c211cc85881f1021a392c07080dd07ea225c29085e9201e190c5eb91410e3a525442e85a10aa659b42384073a1620434725806d014a4564258960f01ee20cc9df966a801f456c007807322ae4efe8a282d5059e19b6a8c915e880f071c8314073814a45642588407106a20843b39145014a456416982d5059e45448af9141277e3c2c039915304ae506c3368e4a80e74a343ca85530aae070c0399062a77f0434539915f014a456412b946b22a5101eb0780a522b203dc270847522a6451416a8406801f02948ac915b001e3c2c0868e4b228a5a04343868b277e457c8ae915704ae383c8a956819c96019c85880a522b212c4b0780f7106659aeb1392db02e205e4ae39062ac4f019c41b88330ebe1d44001807aa77f02948ac86870d16457c9df915c801f02948ac915b0962583c07b808f001e403c03481fb0ee21dec41987fb09c211cc23b915724da154c28c859e801f003c85844078d16457c12b915c801f023c052915922b612c420388090ea2003cb13915708ee117ab13c0671c961efc0408e56880f583c052915901ee1d6c41984e108fa11dc8a991570f7e10f4725803f080d583e052915901c2103c212841922a63edc8aa55bd80d2403aad8cfb528e745ac8ab4e0583963814afb543f8d0e) (q (ReplayFast.packedGroup 6 0xfd400c815e801f45648588109001e456c039915300c6144420780031c960dd422f8f0b033a4e6c20381950ec6081c41d916b22ae12b4052445f821200047558473091a455c25684e1106e20d43af8821138a109e004845e86eb392c8ac90b1001e456c03991530a22103c00181c3080e3c2c0e8906303d63be41ba900f032a17e491891552ada0efc1d744078212000c01f939b0eba1d843b387af014e4ff49e78473277d0dd6090800f10e2456a007c07322a645642888001001e070c1ba900f10de392c85884070a2e225c8aa44078b86103c00189af0f5a1ebc4238e030a9e4554314842686eb003c0e1915900e6454c288840f000607ec28c84071c960dd498a815f2162001475e4407801e070c8ac807322a614442078003087a45544e790b0801f003c85843758a32103c001840706ea4554213c43b22b90dd62e18374880f04140fd929d1c1651da007d1590b8601cc8a985110006003c8078519155a403c28c85c3081e000c0ca843d089245548ae8e0b06eb210c314854e833b000c9d6840714a5003e0f89159021212c42e1807322a614442078003000221bc7258067033a138423991911e16023c01f939b001e1d6c28d8750833b07c408480031072589c3d7851b084d01ce8ac8511081e000c000807322b6170c25890b1033a403c4378e4b2d6e3afc3b181c3107620f4929419d83e2042425885c3000614640ce84a30b3e154c1ba906302365af48558791038620ec41e84e086eb000c0918555107a06ec2708201106e570c8a8931d06ea058a2aac1c303a2056c785419d8212000c42e87fb10721ec42708c81214501ce8588073201e081c2aa4073a2b217240848511081e067441e807320c6048c101925917da06ea039c00323c645642e493cf1e160424859819d107a14446498e4b081e4a3441b84e10966457c1628072a51b000400191e322b217249e78f0b012e04248598c931c96144440c8f5522aa110c8ae80730f6605e2039c07322a1478e8ac85111926392c3d688191eaa45542218c4fa2ba1a2c8a2419d83da45642e4800303863be43d687ab10324c7498287671eaa1e548aa8f0b099e0744831811b2462478c0ce965b256e154c2db820922a2514c1b58c4e992707b48ac81090a22103c022800f06024512640c1c3107931e694d93f8939f04242e38e0b0f52428a41ec00108e611f47558f0a8f1b45543df946a8a370bd48a2451198fa14448a98001256e146c548929722b25ab42da85530006392cb5b875b10124a348ab84cb2b6a16f228dc51b22b51b06b568e4a8a374adc37490b10a22454c00180010b8a0bbc8aa87bf22ae0edc25b851b1c960114216810100f632043ad855310124f1c22e915908e61e3228dca910a22454c0c38f71201e456428c84251905144600080631f664554288915b0a2e1b02288cc7d256e2a447d9915507a604d42c5929722b210646418c5d0a3a146c2898e4b201e041410390b10b7a172426584d318f2273c649915722be14441dc883d2492198433387d703de4c9a94bd2b70c1a081ca605289800612542428f0b0bfa455a819d30b146d1b0664184210d813ece03193229f0b018c0918f852b76054a7c2c063029e5b8c0ca4e518a3202248ad4aef80065adc3b1883b1c1e2bba6fdc001084a10cc8a98e4b00c6021a62ec51d18ba061c807477789421ddc9a44c5d8a2e14748ad9393201d2bc62e490b095df1efc8ab48e38882392a44ec0010feb130427b46c1810e392a336c18727ad17f621084d88b434f2c83144d9a78a4e6a1a8c51d1905000e00190b0854359148aa41a390325c6a0bcc68322bd05cea178fb2800705c400080031c9605e48078173252e3ed20bfc47d11c505e60bc81811f6905e60018e4b000221ba052c47709c1000e03b817f1f6a1fd40bc400181ba4e14785810d03464e14785810d1c964514000915b216202948ac80f70542450400182b513410a860f885c7096252543d7944680074e14785810d1c96019c8a2800122b642c40f880a522b2171c25880030d821af436180f701be361411d829b14120d2c831915101220e6c97e421d838e42c20d1c1712a01056e23e95770f2901ce1cd9144803b04ac0b4400780da4552000c0032c1e029407b90b1251200048a980071c96505c6fd80450eb61d843c987af00e6418c00e81a32c0d00760ad8f0b216201cc83181c51f6a000c092801d2ddd01ce00091532c1e029400394171c9637ec3ad8809003a000c8ac80dd025e06ec92c807282b700048a9960f014a001ca0b8e4b1bf61d6c404801d2162000c8ac80dd038e19b48319157025e06ec2a9928c800f00748588003021a3c2c00381c70396418c7da812f005b01540aa40078002454c0529159021a3c2c8a2801d000642c494487950eca1e4c343915f000e53ccb4985fd201e40cc8314007814a45640868f0b0002454c3ca876b0f5e451400e800321624a2436086bd2c1e03dc06e8d8522a20e9c003839b01022bc410b802d201e056c572401d8002454c00190b1251202948ac80f70386007408691451e161e543b587af0d0e457c70d91510736172410e401d803a418c0e1800122a6000c85892892c1e029407b8e4b282e37ec022875b0ec2581c3c987af034708648a285c107364aa48a8855329e6067c08d900e803b070c0009153000642c494486c10d7a) (ReplayFast.packedGroup 6 0x16e0028f0b03a2418c0ec805b0386003c00082bf098611040428187201e13d408d85c11b0a122c24c915724ca456c2ab8519096e216a15fc14d22a6001478581d120c6076400785851b0a455420982bf091613a424c915724ca456c2bb85170a890afe0a69153000a3c2c85881d120c607ac0e1800f0b82000c0008d85228a041c10c87ad103232148ad82bf098a13d4225904a829b001478590b103a2418c0f581c3001e0534b2282f3080f49ac72542f3a2aa1704001810104321eb43d7875f05e643c4210966485e74ca424a8d85056a0afc8a291411f0e52520a6c0051e1642c40e8906303d602440e1800f0b82000c8ac8109029a455403684af23460bcc8a2414d80020534b898e4a829b001478590b103a2418c0f5800f0b82000c0e19159021208643d6875f03b216140008077029a5994878849d297629cc21d8634880b11cc246946109c105362199158800b003c2c281c30b82027c0a69153000a392c85885f922b2101c20791091c9e1c241df84052bd9101e07c80032736101c3b0915b0f5e258a2fcc5f920c642c40028e4b029a454c00780f90386170400180012c8a4554210939b0eba1d843b387af043226bc0f7915b22a213147b291410cdb4e648a245f9a1620014725803f01f2027c007858503861704001800103324f3c0f187ad0f561c343af87672736029c2078473221244fc2ea45cf83e600fc00184350aaa4e6c23984770eb6455c3c9965b0aa658d40bc4005a16200148ac800f029a454c2fc80010386170400185d30946455420c84af0a221686437900e8a2307b4851851d014a1ea2251c43d07cd0016007814d22a617e400081c30b82000c223866d201e42c485187ad263a00148aa83bf1f0a39442d04005829a454c336900f0386000c00785c10bf2111c85890a30f561d9c3d6931d0f5207b40348001011e14740af8005014e11ccaf683c122ae13d425a84c70ee206768af82d5228905362fc814c829f130c9aa414d80020534807814f033a121e831800f0b82000c216939b0ec21ebc1fad3cf216106764378e4a829f544c0a6c04b0386003c2e08003029a147428c915522b6053c85890a30f561d9c053847308f2261c8ab414f8096070c00785c100060674239814e833b003c02581c30b82000c0ce814f814e053c3b5419d82b249a4025809f0386000c6c28d831b0e11f423c915922ae5ca42e7926d0f7e392c85880eb2d1206544af840f2426593c4258f82829b003c02581c30006067440d876b029a1e54053915522b211cc23c915724da154c1fa906303e62a021fac4c3038600044c3915b21623afc47184f4833b070c00785c10006053e3d790a3216105361da84130096170400183f5146e035425e915722be42c4841954f2289003e00180011b0a1444207800f029e454c0a6819d0386128c239848b1e16012c2aa8e4b08961104437915d22aa403c1da851d0fea029c3b4876510324c7470593d12796456c8af906303a649e439384868feb003c251814d09163c2c2fcc0fb216115569cd80f91ea1128e007889d029906760a6800f000206742458eaa833b0674725800121621444007844122aa21bc807851d089645743148cdf231a40c462d862319ae084c58b43758f52348a0cec5111e16003c0a684c1033a14442078003001e0534260800109ee11cc4f1829d110906762078f0b00064e6c3ae8767000243c427b8473246a45120a6c14f22a600040a6886f1c960114288840f033a128c7858001029a21bc725814f22a6455c1db875b0ec220243d78375040e07fc8ad90b120c626bc75b81c308e63aaa1bac75b09463c2c0a684d906ea45740138001001e0534437814f0a22114c26180f5059a128c78593ed1aa6392c033915722a636140e181d903a242c438d906302023afc0f591a522b65b748af44d982425bba251c001029a21bc0a785111c96454c8ab83b7081e000c07c84791dfd0dd6000814d10de392c0a7915322ae0edc0078511081e000c21f9155096a0dd4785939b08f213643ad85171012456c22e84c5040e405a1bad1570a22003c21f9155096a053c8a98001029a21bc725804500ce0254207809706ea070c0e890b120c604044e28ebf03d61d6c8ad8771098a081c1ecc2cd01e90dd602d93a5029b455c0a79153001e1444207900f029a10fc22591551c9614740228a37103a1d8c0cec9c521610536807800f0a22067428c851d22b64554262844106ea06540a68a99211610321bace4b22ae053c8a9800f0006070c0d88f0b1aa607440ca8a99114a218437d419da01e455c0a79153001e1444207800314e611048aa8a37102e206c3b392992796418c0ce81c303a242c4785804b01f648da0cec0030a22103c007844122aa28dc40d9299029e454c85881ed02be00140ce847308f242f4785419d8a22103c51b8817101a053c8a983b707b1053e0078511081e000c22384391c9645540a7900f0a3a06748ab84d9146e3c2c40d944d253207442d0419d9c964554807851d251222720a7c00f0002053c24287f4829f455c288800f024210e48aa84471c96018c2078003033a51340a78f0b09b2145c1ba419d8a22003c858843922aa455c2238e4b081e070c9c5819d06eb2f548ad419d8a2e40cc4d7400fa2b22bc4007407388ee3c2a007c07322a64564288800f0892313a052c815262a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c2c0e0414383da00147da811700d2072c07d8047012a000c0008d831b0e57dc702878b263a4a642e0876704a61eb48e2814308e611e48a98059088e0f94adb83b322b609143a6415f800a3ed40e2811900060bcc91c815f1c950d468a280051f6a04640f58797033e154c00181070432170426085c50b6e456a18dc00305da45140bc915085e700147da81eb1fca456408089af1d72456c8a98a1b0b7245542a984211f890afe0f580051f6a046480782bf1c96040418d8eb90f2e454c0cf85530b710afe0028191201e3ed408c800327ae454c91c877f262a59dc0d8d72922a905e608393c882bf454c090c3c1090a2eda042cc852a9a48e2007c00f077e021494f84cf0ba502168ac80738876313a016d6b72746383a007c0051f6a454c02791590002143c212800f201e045c85885d303da133c75d81cb038a3c2c831820321be176c39d802c801f454c8ac8425000a3ed4287804f0ba6133c103800f0b0a176c386873b03c200b62df85530ade208c8ab400f8ba642c48a99159084a00147da850f001e065c0168afb0886457437e8629161900b610380051f6a00040e581c51e16418c02980c121be26643bb400f800a3ed400195c7149e07148314005800a01cc8a9802d201e04840079159107a518c72582f30361003e007802d201e04840399153000a518c725842d057d003e04291550986003c94f800524fd003e0008005001e13a47558f0b0ec21ebc016900f0b82000c85893cf00b74f0c831402d810a45546c2802d006e0494093815f00b6456453984c3087e498202dc15f1c9600b4042915500e6454c6c2805b0966182c8af415f805a02148aa8d8502be45641a8844322ba182c0bc4351810a455400785d3099e14520afc02d006e02147d59154805b01cc8a98001005a103c21686c0805b0564002815f20c60d440168e4a86a342c40399153000a003c2e0800300ee05340ca87610f5e4f3c9fb8f0a857f0014001939b03635bbc785415f82be05640429155000a003c00085d3036206540a841b180aa588a0afc09902b201a4042915500e6454c0028001099e080c92c8eaf01ea455c2a982cd012a0544858819503da0154043844122b212b40849568829b01144e24085800a0214785814d09b2403a0a6c15f000200140428f0b2a4a1974007858300e6454c20980030a3a320c2749159093e31e4831812324b2174a042c15f00e6454c209800f029a4564274808502be003c039809f0b060afc32c84a682bf01cc8a98413000a000c0008eab1e16057c8ab847906a2403ca318e4b03624e6c2fe875b0a2e20248ad8df92162081ca8c435182be455c25a8001000a3aac785807322a611e402583b508261474912801a82bf00040028eab1e160fbc00785c100060afc807851d02be3e1c85883512d42418a1a8cb6f279d0afe03991530826001400194631c964e6c3ad8815190a456c4cc848682bf001403991530826003c2e080030a3a006c40d929910924f2c2a7906301da048ca36414d80e6454c2098005001e170400084af107a03fc02d84e11c9620dc43788191eaa403a042c351201d01ce0399159010a45549358e4b084201cc8ac926b1c960014a268f0b010a4554031800327361d6c98a81550242048c80790630a3a4f2a039c08522aa00140018001095e1064039883710661d7c0a6915702be3c2c9cd8e4b10de403c858851d03da02920afc48d1d5501ce042915500e610642578063001e17040af8e4b020a138423983ea82bf02148aa8419095e003c2e08003000221bc80790b10a3a00540f68109014a1ea428d90b280e71064257800500020f048ab814d106e057c72596e307be42c48c880730b29057e00785c1020a0afc03984e0829b1064002800f0b82000c40c875f146e3174725939b2162117c785408580c600041df814d1c9610f40428187201e39440af91591bf6320a0afc14d1c960efc7d5414d829a59148ac414d82be3c2c0a683bf05e611dc8ab84c907ea457c3418e9922b90fd612b8c4e85e7000c219939b0ec620ec3b087af01f2001400785c109c212c4256915b22ae49641fa906282bf001400180011d565134246847322b2455c256815f1c96041421982bf106e20d43af8821084e01ea0afc063000210f4043414d877e000c00081150242048c807906303e60534785821d1ca2057c3c8883b057e5b8c72542bf800a51348ac80011d56003c2e081050866101210ec43d087656748ae414d8242403c0919063077e053421e843b0872392c8ae9159043a173a0a6c121201e048c83181f3022a003c2e080031ca2057c98e87ad07e9016e002800f0b82000c41e96b72746494a002c00f000a3c2c1798003029a454c02d91592162074483181eb0b82070c08482190f5a1d7cb5b8e4b0f6220ec40c87a9084a174c24e82bf22aa31749fc42bf857e49b4270847522ad1276001814d22a6016c8ac80051e1642c40e8906303d6003c2e081c3021208643d6875f2d6e392c3d593050002154cb2d85a0857f12cc256915f057e455a179c003029a454c02d9159000a3c2c85881d120c607ac00785c10386042410c87ad0ebe5adc72587b110761ea423985d3275e109427084b322be0afe162864322a21f0c8a0405b829a454c0028f0b2162074483181eb001e070c2e0800300b6392c022810104321eb43af842d00f5) (ReplayFast.packedGroup 6 0x403c0949390819b00147da80c322a6143c8ad800722ae000c00080cd22be0b143d98f0b013211e4055811920c50336061915b0412000404284c51bce001c8ab914122a600048a280cd08961e2487893e10f8e20949e08f6c819b4514342915c8187021420380850186108415040c3800a3ed4020915b0412000404284c51bce45044e2875d0ece030c78581cb0cd9030e3ae82530eb61ef43af8101000a3ed40208067041200042628de722820da40018097265251343d99377053a070c8af82cd228a0b6c44f828927c2005c0f5888e810b006c785915922b6000404b87b3287e457a039c40f084a10648a9805b87ce455200dc0051f6a072c02d4011aaa216d2007d3610a421e4440e801a800f057c78580c300a602140039153091a10f49ad4007801e070c04283c70992001c831801122b607dc0028fb50232057c785800324721dfc3c9819f0aa611c424591591d7642c2007c08502be3c2c06180530022456c0039063000a3ed400180010182122c246915922a610942e1850f019a1544374800f00e629f2066c0051f6a0464001884504a601cc91c408582be3c2c06180530022456c0028fb50002455428b8085018211cc245848d22b2454c9fc96c113250216008915b22aa145c7c380c3000a3ed400390630232057c7858003038602148a9848d024245641bb85c31906216c224855322ba58d4bad86150ba6335a061c01122b611641d940118022057c78580051f6a12348a9850f009e122c8ac842508e6001c83181190006030c91c878710260f72061c0051f6a01ce0e290b0802300147da801122a6132c003906302be3c2c039802500a611c47258553085a3f1485840738022454c0af8f0b000203040e190b1000a3ed400390630232000c91c878303d63aec8ac81b1040e0afa008c15f1e16017c1e083ea800f057c785809d0002001c8ad84cb0ade080c07a8011038649640de80350042030405f8491051a0d74aa24011818645640af8f0b000e456c265856f1442454c0028fb50a1e013c008900f216217244df4011800e456c0948870800f030c8ac815f1e1611640028fb50006170c0398165216207c4066810904321eb43d4931d108e3e5480781ff025200448a9848d06ee091426480070775091604e8001048a03d2008c1090b86000c0f882190f5a211c3c187a9013a11640028fb5000210947e6800b00220eec1ec875082cb057c78584590186456403985c3096200147da81c3217a11cc2469153009e143c212816509c220dc40783dc82cb030c8ac8109216101ce725810500e5030e0af8f0b08b200046c2848b0186456c0b281c3077905960b285711b0a00040af8f0b0186456c2458351293242f4a2690b11c963afc8a943519b0a00040af8f0b0186456c24584591dd60d441ded0bd0767392c039810322890d460b28d850002057c78580c322b6122c04e845926a642c40f880cd048a392c0808072848b0b3402995e100760a7414782232db245041439593063503362e280051f6a000c1d983c1078e454c8aa850f0826145c06641659b0a00040af8f0b0186456c24584c1000a3ed40018a2124da11c48a99155076642c428784131e05030e245809d0ade080c1418947006e00942f281d50fca030c32d922924ca3fa49a5415f800a3ed4000809f008e42c407d81cb02ca016c8ad815f20c615bc10185b91dd6454c2878245201e4d942e08d20848b15bc4cc824503820d7c8a18e9482bf42c40b2915b000a3ed40e5805b023207ac15f820703621e0c7e6815f22a61eac2dc930513f506c63d6835082cb11640b280051f6a000c07d81f10396171402d821902421eb48a98819190a06c20b2ce4b01f201ce8ab809d000a3ed4725804100ce000c000816522b210cc2e184b100f61d6c3b08763102a4c5440f884910763e54270900f08e60eec03991530a1e32142a5915524da2bbcb12855308ae17a430083f522be03d41668e1f0b36003c4fc87708777216440a84b10b86455c00184c9099a45548af85170d065c6c2f98661147e153c33186eb0b3a0eec96d92be80e705948ac85c31c9610cc2588003000a3ed4020807b0ec620ec27084731426154c1f18e4b22b210cc0028fb50006010403d875b10b220542e184b100e6455422a85170c3a28fc1fd859f0b3a0ef40fe85f687eb00147da81ff0ada42c20b2ce4b000213040b284f7000a3ed4020800308e6122c2428f0b22a610b42aa81cb21610bce216850f032e2a3a0b2ce4b00020bcc0b28a7285e717040028fb50082000c8a9842d0a1e01ec3ad8761102a2124642855122aa0f1c9f7862922b909460028fb50082000c26084c322ae45542108517278a01ea0bfd0f1054e451202dc0051f6a05fc08b900f0232016a0bfc0051f6a011c001915902fe0bcc1bb83f51c96484c14e855508e609444d043f582fe0004b8983f508e605fc17983c1176d0fd68ac915501fe00147da8047014e1dbc41d859521610dde20c837722a90bce0bf915901fe00147da8047000600048ab8477014e1da43c1814505e6392c1fa840f2dc50fd60bf8003000a3ed4023915922ae11dc1798e4b01fe029c3b7883b095a000427085251c5e5c4c8aa42f3886615520bfd15922a61e543b2880902fe103c208878c82ff45648a98003000a3ed400cc7950ed21e0c07f850f247200640bf4245a95a)) (q (ReplayFast.packedGroup 6 0x16b3190ea800701540c68152800342c4007801b1e1601cc00080672e790006005800f22b2171c084800722ae12dc0f88095000a3ed4001805b0eea4e048d1931d265e070c0e29063013200b48a9800b000a3ed41df80011f2a403a000c001001e006c785802d22a6017c05f829d012e04a4a569097007606dc199834f04464dd48a0405b805a454c039805b013254ac0ce4099801e45648aa8419000e455c1dc8819001e45640558a3e810b08c4189405b801e002c8ac85c7021207c400187ad00b500b6039800f00363c2c00591590b8e001c8ab8003005a5cf2039c00b001e45642e38109000e455c25b80051f6a103c0399153009e0edc23a84e1106e203c4b7407380e608748aa4073881e003c00d8f0b001645642e3810903e2001c8ab800300020ee403991530a2e28fc40d88190f5e20dc0af8ef880e7001c8ab83b90016003c8ac85c7021212dc23a84e1106e02ac40c8a3e808312645ca936a801f01048a9800722ae00147da800b010a418c039800722ae02540209153001612dc0f8800f0186392c0028fb50a1e0edc001840f08823c0c8aa4073812a12dc0f8800f0186392c9e18072810b04640e285571f9a48f450c400f8016000400780851c9602640558f9922a902ae28b800a813311040654085801e0b340058085013202ac065c51722a902ae20780051f6a0004261843f22ba3e54013900f015603d204cc04100ee0262055c00722ae07fcb0283f48133392c8a980051f6a000c179400f801e403c8a2800105a60b3c16a91512282457c04d82a2801f001c8ab804122a600147da800b2bee021472581431e1625ec0028fb5022e001c8ab84b70006103c220800f22a9021694c8761263a1eb406580051f6a01048a9804f001607c4001800100ee01ec48a840f098613e42e0805b8a36087a020c00b03e200147da80030082021480780992bee4c743d680ab0196016a055c00b010a403c04c80051f6a045c0039157096e025400194392289026629082a0810b01049358e4b010a418c04c81ff0202019c0039157001612dc0f88095000600042e2825107b2502a042ce4b020200147da80670082001c8ab800b096e07c404a80030aae2864986879327a61ea402dc51b042d01060028fb50386072ca268f0a8017001c8ab915b001612d4256915522b2010450d91528083456c0039157001612d48aa84b922be016c0028fb5010a392c02089c50ec21ebc3ae880d0eb61ef406a84ab0002143c1db83d708e611e422d8f0b1f8a025c83182030abe03d48a0831b228a070c9f094e521e102168ad800722ae002c25a9155095a456422083e722a601cc103966d21c101ce0028fb50a1e001c8ab8003201e064408b8a2f01563c2a02dc40f07ce454c21580848017456c005805b00e6456202dc05b22be002c21b8e4b019a49ac8a940cd80b6457c005840f082610ac8aa80859c224572005c08522a207bc0039157012a00147da800b1c960104080817905a64512005c05b22be02148a8915b000e455c0028fb50002059400580cd05ba157c101820720c6064408c81c5028a4f5c8a983b71f9a0f6c4098786828b00147da915b00b6457c000808522a2059400580cd05ba157c1019063038a0464103900f03de000c8ac85c91d7614448a984a322a9002e8ad800722ae00147da8069001601b4807915502fe456425191530a1e11d40a2417f80da45540028fb5143611048a9850f138d059608391448243143c55140cd810a45440f7800722ae02540028fb5000600043ba8771101e1ea40908f0b00a603340e180c108e645141cd821f0b82172404391591ee2111c8aa899322a503360f7800722ae02543b887a900060332090c1ef000a3ed400181cb0199016e042915103de001c8ab8095000a3ed4170812122a60594785804701f6006c02d840702f3019c0cf405b8242454c8ad840f02f2392c210805a82f30594785801b000a3ed407d812122a602148a882e103de456c0039157012a286c8aa806d083e4e048ae87670f1205fc8ba41658242454c8ad80011b0a0594207807322b21314994944d092a05e20b2c08522a20b840f7800722ae02540028fb502ca392c03380410202067e97b89c482cb04848a9808522a20b848ad80011b0a128c8aa806d02ca45642629329289a1254223817986ca2e5493284f282cb07bc0039157012a000c00081090b9259d48d1883b02bf070c2029190824302148a882e103de001c8ab8095000a3ed4001850f0186392c0908069001601b4807915501563c2c0af814508ea456422089c6828b001c8ab83b7000a3ed4027800307ae202c40888090f0a11740a2855303860714a569062815711e40554121800e455c04a808522a207bc17080c31c9600147da812102be3c2c07d84792d8a4e020afc40f12f504860039157012a02148a881ef05c2030c72580051f6a143c090810901f64564785946522ba057c405881526c645542208c7a82bf001c8ab83b7000a0f6c7da4121800e455c04a81ef05c2030c72583b7000a3ed4287804f00061dd48d2880f0f520f5c23984791e1642f40e180cd82f24512061c067085a040497b814c810b456c0039157000a3ed40008209010a13146f391410186454c027850f076e0334725819700ce10b4080814d0eba1d7c40683d708f23c2c04b87b322be227c0f581ed20c6) (q (ReplayFast.packedGroup 6 0x11fa08fc507061a047a08ec1c306660ee405181c72136425c81f80178ef240849ca8017023a0a1c1a043b988e6120c7ac80c3217a3a6a0dcc47303860ccca129459077216f426584cf0372071c24183d301865c5c7a490bd1d1906e60dc8439212e4254a009090887340eca009036837314748109091022a06e21dcc4730406081c1dc8ff500d25bdc81081cf002e0474051933c8773070c0e281c7072e3dcc7558ec884170abc239865309ba109c33386650b821c741dc85b5284a154c21c820f0422082c27d8a290b7a3714101820706e235541cb8d4a89f7132c2678dd91b9e0254036942088731c742e083b9055e11cca1284dd1ac10ee615784730ca6137421386670cca19842c98ddf1ac61704278840f041e08441058439098613046e98ddb07720254993443989e2103c27b8111021e36d468c8d2d00ce4e6c3af8a0c884f164c36d871d0b82525c3ac84fb115e22c43aa88650d22172c2138de91bbe131c27b811104f63462213c1c3284a51646f184d30b7a080c6aa81c5038e34f47558d2a855f0abc2dc95d0855f109c2e785a10c5a1b942cf86590eda178c0e183330be611a407195f512e624cc43d865f0502185c21c94970dea4a444558741013e1f2c5e78b41180e0aba2f9c5cf0b4218b42cf85e30b261c7437f85c10b6a17cc0cd960d2806215c960865f0fe24fc414083410d362264340867f23b917ce31686e50dea1d0462f45cf8b8231f42cf85b90a5e33d40e185930db6173c2f988ab29be30322f9c52f109e583467545cf8cb21db4afa80e30cbe52348b145b98b3e14bc2f486611f2222ac427960d0a6214946658333197e070c38e85c10afe11a46088aa30d7e1ae49388011271a134c9718c1921ae31422d0c52d0755167e2928c9e8b3b14c45de459b89ba194c364939f24be1d54575459986ca1c54a84456d860a4ab446045558dca56022a8c36526f1152e36b8996882f1bfc3be87e3082e504a0a2c36502891516ac1926e8a3701ac4924515a8f25e02288c35f20b1118e078846289e703ac8a3414d885a0532270c6b512d913661008e0c89471d0ca3f449d80aa2c8224cc7170e6d1246380921c89172a5c54e44878caa4a0a1ffc5e507fd118e079904288bf178c31b445b8e7e10ee37e937b0baa2f542258e152982008443844378d8e4012213c2131381101e3659197048e529a1ecc30f2a890eae5f18a45192e0f646238b99060a22fc63d8437080e30941d58aff28d228947ff963f18ea066cb048c8a87570eac64c84271fee323a213c3ab0b162914ad08c96880f31ec1d5858b148a325c5cc8305117e101c5128aff084e5684647443798f60eac2c583d9188e2e641828c99117e0dc46128407144a2bfc21393ab191d109e7fb8c98880f0f64623835b0756291464b963f18ea101cb04955d191d0eae5cc830519321b7445f83ab15fe31ecb058a250fa658fc92494df10fa1c84bcf8c24875725a464783d9188e0d8c5228c97173222fc63d842706d20eac1948a95080e555a213cc7b12d2323c2c283d9188e0d8c5cc8c9910fa22ac3ea884f1faa3094a8b8f6b03c2322c0cc940e87b30f646478be319323fdcad543d9948a325c64c8be306de0f6445f8cb51f062d241ae92d5080f19440a18c7487b330941ec8c8f190632641808b0687b330944fb8be307b2101c64c836d2c321b947be8c9487b3326463a843715fe109c64a85e308c6322c0cd83d9190510de63a963f193258b464783012b561f9caae442799320db47be4417860a4c94b39440799320db42038b49265a2e62203c6352c5a2bfc45f8b99060e289463d44058c3a38aa1a4c34928a10fee0cd90ef26850fd633796a311ae0a3c3e643dda5de52da114c7010e0a1fc4a9d95cb26861664114918087b71b2c32a889a87b30dc4ab843d7ab1e1c54ad143bd945e022caf2935e84ff0be4123827f2a590eee09f8cc28767198430f940686ef36347b043679a3a375420b8dca86a73fa4611435186c24de2026c47300990c6e267975e862f0c04b6d42fb8b06474a179c2590d1a0bec43c869710d50b76b1592f505850b6e99583ac857f1cfc3718ef724021752150cae306310a5e09f831685131cd4a7986c484a742248b290cc84a346148924245a37244a413a8e7a847b0a5c1b3421fa8fa39b210ecb6b048e2f1210cc71b0d6e0d4a10bc35d0596538405d8291007507fe36486cb16e907de52c971e83d7078c7598041821e01020dbc209215906c6af08e5a833f5dfc60493f2833b3ebc7dd826b1c1105fe7bc9715189a13a40b295d3263e174c39d858b2e760dbc34488a682cb5c5453b8c4c82bf161c1b280bd239208f20a9d67b1785051605b82c68287160ca5d41299cf609bc8dc4109abf639ea080c65510e903562c08830819b12bc72340cb88764bb2039c073065a301c85d409994ca091c5354073813218d42078631180e01cc065832d0bd2092c8868e5f00862714135875b000220543018609237246bc066971a8197026431a840f0c6217a4603824b0892112c221832d221a46b48d991af00a248bc17183b51e4a205c84795e08133301c04c80ca819b14a470040cb865a46da055c5830b0a03b204cc62900e72d141259113065a443202fc63500b73474016cd79003709d46db400f9c3a415c137905a801732dc557853d19a9001eb7496392a91) (ReplayFast.packedGroup 6 0x1e603c83e18a4a2a8a003c483061619747588007063658240ab813d06521b341f086f10c5a37dc64e942f28f651e4127816b27ca017427584fb089e138c24d8e910b6e2aa4101811c89370f8431680072c121b3409e86f11bee51ec9f2824f00ba13ec194816b0616055c24d44fb887e586a24dc00b0b6a04f4194850511ee3dd21f0c65d1d62001c18d87410dea3274372895709360f849fd431b86c204f4194919907f9001e32e8361027a0ca4bbc83610cba5cfcb048157061604f419487410d9a001cb1b85b525164aa4244800b0e820eb44de831b1d1d1226974974c833b58ac1614007801604f419487410d9a0674371977d2a662c0ca7797630cea001c4de419d827a0ca43a088f709f61bd4244819d15223e5c31696d904c513ee372836109f5141654f83b98a560ee2250c6cd0dc60f2a21cc4cf075e18b4454430b827a0ca40ab815085b705440f5d1991cb505f63df90e1094104e62988a7a80f32af47618a628017002c3a086e50dea04f41948aaf0c5a320c2a08cb68017337409c8bf904b20b6c0f59479001605f40c1807882fb04f41948aae8017337409e8329001604e45fc825905b607aca3d816b28f222846ff8f6902fa2aba0f5c24b00ae4fec7584139827a002c194815119ba2ec409e832900160b6c557843903d604e458a41eb83d60c2c28a8bf904b23e340bd8f6888730ca49e1888302d6395c01a826321ea2c5216dc13d0652466400582db001604f4194815108710b6e09e83290e8205ac0b3802101ba02fc1b082da89fb091c5a644fb8192099c13182650a2a1e3c0118cc6892f099c962933f2e3111fe1c38afc84ff043c02e94e5017e125ca6541eb9f1605ec7b3407983023892020c5e30c0249b4323400b80161d0402080790aaa2eca03cc041001601e413f862d027a0ca4558962d03d509fe00587410dea1b9466e41eb997214f466b407980161d0403c86f51b421b946718bfb16ba1bfc08040798082002c3168cdc8083002c09e83290e82320c02086f50dca2ecc5588bfb08fe0c14315807904fe2d72020c157008106de1858bb0808304f437883630e82120c2c293ab2e425d2ca5d81eb008213d4632812301be06dc1c184f2890722d409e447f86c604f419487410d9a368492d847f09e21614462974b200111fe23095e52396489a230c87325da3a22056d33f0ff101061b185852e4252ecaee84f5015a0102005cbb100162d6c7618bf888b71bfca1a400b8e82002c5fc87f906d21aaa005c363027a0ca4366865b19c22464005443b993a509c4ab443995522aba213d19922ee0b2a1fec2cb00ae4fea1ddc53d17410dcea13844e827b04f41b98b78866b51ec9b3413da56e0dcc60783350cc21bfc1b986cb0e8249dc30e813d06c2109a09ec3730e820cd45fc86610d9604f493b861d0df20ff418c87d90eaa40341dd8b3887fb1d041b98bf90d961be4b3483bb87fa0cd433087410df21b3c1dd43fd8ca62f941fe8bef0a4a3012213d58716710eee9d3924a86e70dcc19a43979c9a10b4210916886831024205803920490cd619a89112bad0cd648887410df20cd43298655072e32bc48887410df20ff45ae83410a56299a1cbcca107fa2d5a19ac911256e0cd467b43418b06116a19ac6ff066a04f4488937d18150cd619a8911174d0cd64888bb3066a1d041a0943308750d062958a6a827b0d0409e43238b3a29aa09ec3230e8204d4488813d174e0e5c93b8a5715ba0eec5cd85250a1e2ef453b8191032e42f474293c31db90eee1918911027a2e9c2938396827b0c8c48892b7027a0d0421c413d884e1b2c1cb83230e821be43678911027a0eec6618ca10b260d045858653002e30bc8ce9262877704f41cb832312220d0429283ba827b04f4a19845a884f04f4191874112220d0421383bb0b0610ea21ccb29027e333a1ddc3bb163d109e1cb852512220c8c664413d8646244452b9269072e04f45528525157904f609e83b98a62330a1cbc323122232e44888323176604fc1a08b1686470c8c1b9c74124ee244412c80011f2e099c99f8263004600d466c975086470d041918bee86830d8c3a083b0866b14945de432396f204fc573430d8f660eb2185c24716b50abe0f089b924e908465018cca84170cbc47b8fd2839f0c0454441c786022bd2064c0c91f4637f20dcc601011253ba0bcc275223d047e8368e74823b2b0c52a974f14f5028e1348e3a81430c14ab3836f1f1e09a419140178b261b6c38e86ff0b820abc239865309ba109c33086650cce082c24892631efe226444d85b125a61494298852d06e6210499b87a5105e084499c81b9002e066419a81c7072e0c3495d84fd0a0a11640508460802f164c157865309ba170436d8473084e199433386ff0416498c2d892d30a620dcc44c9337113620bc10893390e3a198429687a5037204747bf88410a4a12440e18333002e4aec24181cf08b2030cb8b83b72dee148c1a0846109fa425c050c8250af627c43bd40178b260abc32984dd0b821b6c23984270cca199c37f820b24c616c4969853106e6226499b889b105e084499c871d0cc214b43d281b9023a3dfc420836d0efa070c19980a101464f7c0bc8017023e0c2c18685130682425c7108f7121250d0681c8f711c310c362918cad0e9d0c2e37f85930a5a199c33086db0d5a0c2c29197170e92)))) (q (q (ReplayFast.packedGroup 6 0x11bcba8928f0ce21bb43778a41230e4f0c00281910c42536c1d5431b9466122439c89bb149602444bf89fd2b32289a097d41f1466023424481d101620d9418d812f0e72429438483ff08de0f040e0844d0de60644213844e8637122439c9279214a1c241b284e30bca0f1ca708643063625ecb4886331c610c6ea5486f312f60c6a271c08d091204bea7081d7016e0d9436682930c8a00ec927812f0d8a1bb437286ef04ce412a244c1d70d9a15421d8c4810e35074eb1681d283b33c447af85f51e95074e1f0848109c60ec4ac185850e7e56bc1af8ef509ce17540ec81d304064ef4244844b0dea36842df86b90ade2a820ecc5850e7e17541af95830a0a0764af0936b004221c4244c18f1552122453545059482024404780931daa3b8449986431da63ba42fa85ef1dbe10fc77344fb8e3e24d417e89c289c71cfc2ac83b192a6138c1d844eb811e024c24344e386be56842c584e309d626544c78527133513ae27589b11352149c4d644eb811e024c24144e381220254049891f1246249c48d891710561b843f78a3910aa24d48d380eb1255128e48b86dd147112764c6895b294a269a24dc08f0126122e243865524a112260478093118e22e44618483905611fe3f6843983be121a1f9c4872af24dca1f0c007148d0ec624095ae8753541c8d343a7a34e21349404377ab221adc8e843738fd620aa1adc091012a469c92189ec86a32904047809306a20d6c7848f0d0c8617b478a435194820d4404780931e42190c1bb435b811e17bc2f88f4f0c863c6a1a8c095011e38fc787433b905e50f219bc92115f2246a194c4811e2d039e1b2858125ba598423540e58136027407280e71eed0c8e0a7824e863743fc1d5430ba33e0b0a152cc13191209a4135976929d9097666285a906ad082e9c782ca829f00e40a741f78e0a43dc3ee977729d659ea0a7c65b0bce0a4c0a741b180763964b4d4169813a2c420a7c6492632193209ec26b226503660328057089d011e0b48047029e04f40ae80072c5646643c781b104ba0cdc57b80d901be0374a19944b0946082c31481f684bb04f48cc83a728664ad498884a9004655aa0d8d1992bca5d2473e83b082d30574b1591990582001c09e813302d2011c0a782a5004600c412e930725e20374a1981b1094607da152c00702ba04f4b159199058204cc023930f2622037c1d483370e8629842a4848b14de3a54152942883ef23dc0fb8fc31f4e0a9c530427f9a761c6a0b4c26304ca008cb14404786c20d6c49983632692053c09e815d073209fc0118035260e03746488169120a314c8868fa71e02401c85488ed02ee011c0f683f284ff04f498883a6829f04f41d3814f06c63c1c988414f827a50cc16d413d800e0cba09ccea52069002e11696e4800f001c00583b9027a0ca4003800b07c2330c2958aba823b3a6c8be826f23ad02b6765851d1e9501e621c8088800f04f4194800b000e01e41d58535001501e61d585271545001e005813d0652560c03c87150e3216140a880ad2332395c08e80071b425d8c221813911ee053c13f83fd013109feb7f852b17dd053e561852b199104e60a88138800f01e4005813d065202b48cc85850afa001c0a785cd27b20cdc983802516ca054413f8a9b11ee3f6a13fc15111ee3f6c2958c9e829f04f419480ad029e2a9c2e9414f8e8201e438a813d065202b42be9583000e1bd435c814f01de037498385d3004a5a7c76c8646829f1d0437a86b900f21c5409e8329015a15f400385d309ce13bc983801f004a2bf476c9700823b02b403c87150636092a056c0792b06001c3a080ad0dc6047413f8c9d285e509ca6394552d3a11fc227411d8e8202b4371958300f21c64366811d2d3a44841c183ac823b04f419480ad0e82002c371977d2b065d8c4de40ad827a01e4194858502a215f438c87152b06001c3a086cd015a58dc2e693d915524b2c3788489029e4a94227892f023a080cb42414f87fe0eba056c0ad00f21c64ac18007001604f419485d309de0c2c995933f137a053c62a430b8e820eb2056c74100f21c6405683ac84ff173464e94270872113a056c13d048201e4194858502a21c540038369265650bc5548a6b015a174c27384ef04fe0e04541912b060e1f4c99b833b05025a0c12540ad8afa173410485bf099e32741b940798e821b3403c8351049501e6241830b0e82002c09e832900f2560c05689bd027a0ca43a0849b064502b63a085db09de560c003849d015a5bd4131449d827a120c185874100160ca403c89bc893702b4783826289070c2c3a085db09de04f4194800b00f21b348cc849d22ee57741a8848302710c8e3a0813d065201e455495dd001604f419487410d9a0c8c09c430b8e82176c2779583000e0c2c0ab814f0882327462a432386a20262185d5830e8210e420684e72661055e13280f3223104e647b8976800f04f419487410272160c00391992c6649ecbb84007861604f4194800714d61d0409c858300f22aa209cc00b027a0ca41918007800e160c50080072afe001c24d813d06525d2409c815704961d04005858300f2054424189770756293417c8bf08937001c3a0931e890702642958e008273001c2c187410bb6001c3a085830d9a59c487086e50f6a448203cd6370ba9001e3a084830aaa001c09e832900160ee403c813914f1) (ReplayFast.packedGroup 6 0x589419441e39482517432294c512661b340478e950536282401a816f2c4a19841a889c3126a287c4c586f105fa0c7c7304177800a04c4063808d015a039ca6285c3011e3ca427d8f40800b04c4322863d011a190c06380ad0d9a07540eb90a50e36039c2e281770b8642fc0f186f30d0a00120f1c1d11be20644af08e27038105de0e885c31f3a42fc0f181772b8e29fa0f1c8b905fa231a0d6c0df1c4e52fa098c08f011a02b40738643026234cc69781ad09aa078c2c98927209226c20f1c9c3209224d20d6c643011e170c7ad4131811a02b40738643214a17142e190e8818f031c3218091011e04c477290a1214a426c343907e826304c4048808f214a3b3c2e281ac8263024409881ad0b8a41420d6c0ad011a039a098c0c70c8a023405680e70b8e13740d68131138626ac2c88e27136506b649089351c4e16444954131811e024c1f940c7815a0234048808f0126513c83b90a520ea170c06340e78122023c04980c7936e28ec61c892d08fe4d0a056c08d0122024c05680c701ce53bc3219077208a513c0488093214a41d483585c7136e0bf449640e7818e02b404680e70262024c048906f208a41ac1cd891f131a069671b893c826302b404680c701ce1cbc049809120f204c424086488263024404985e30bce2904b1290710bea543c83040e7aa8e1b8c36686431aa2082463f9648818f02b469094c728aa08041c640ad8e72023436680ad018e0254048809320e602340739099045e417c499813120c9039e0468091012a024c6a880e720e624ccba99065045e417c098c26920f5039e04680ad0e721b34063c1d503ae0ec2056c6e30d9a025404780931e3a3b8405694c71aa227d431d86410d4d02b639c86e3011e02540498f1d1dc21b3484c964904763a7c7a996950796440c7a38ec70a422cfc793408d8d9a02540478093018e039c13081e3011a3c7477080ad298e53bcae284d90262542a056c0ad018e0234770808f012a024c78e8261034a3cfcadc8f64834b0254046808f018e06947ab80e704c2078c1648f52834b031c0478095011a098477095851e7e039c0e08ec703c63d4c28c81a8815b039c13080c7011a078c50e808f012a03cc77081c11d8e3d4ca618f3f015a13440d68f46815b02540478f5305923d5a046c1e304c2039c06386cd011e023407980f12a8e13342648393034a02b40e093eb28ba191436286e506522904133833b03b102360f1826101ce031c366808d289e06940f286e32bfe531c26c977a83cb513c04780932b0a3c6449d8093011e513c0e08ec11e3e49b478d81ad8a4206a20d2c1e304c253bc1c7808f018e024c79181e329de3c7c13080e705923c62046c1e304c2039c063808f0c8653bc04686e5071e2904b128267015a07640e0831a811b078c13080e70c8653bc366808d25b202b49f5945d293502b60f194ef04c2039c0638091011e3b9477482c91db502360f182610c8653bc06383650122023c05685872bb202347728ee903ca3b6c38f8135035902361b28c672db2031c04681a5289600ec03080da86370cec19440ad83c653bc13080e7018e023c9368471006e0c6c0e095c5065206a4056833b8352023c1648f4f0a423b32194c08f1e863cf476285211422287c2c88a0a8637078ca77826101ce031c048808f1dca3ba4164838f1db50b2638f81a91476163451641e381ce031c048808f0126078c10182091dc23b543218d510b69078e0738261018e556c94586cd1dc21f949f589f5006a1b142db808f012a03cc26984cf0bc6078c5204261818e5b5a0f1d10704c23c3a0d6c9a706e62562073c3650d9a039c097c7390651039e2c080c706ca078c09794590b02196c0d680c706360b2414980e685930d94164936703cd0c6e32d858106ca079c0a5820b08d506a64d88a1f06da266a097c08d018e16040d48365025e052c0f341a98cb606b41b281a90577082c01d41a98cb606b422f81a900724c24a6c412f835a1604063836503ce4d9c32d82ca818f0d9436680c70e720ca40978091012a268c513895310561fbc42a82b5a34e27f2114c33b2671034e990829506220d5c1c5835281a320b48d040cf90562562063c0bd053a031c06780d101a6024404a8093056a0aec097831b136e27845118c390ca64d0c11487ef0d32475218dc091012a023c0498427104e4aec27189aa857728ec1e089e8825f0d9409780b1016e28cc046809101264c8432d831d052a0c44852975120ea0d5c3d990450b8e41da15ac12f017a160418d84e7017a024404980d509120aec2829075211a0ad417295db25b91416048809309ba27a44c893430fe222cc82089da857702f415d84dd13d20db44c842bb86ca1b3404880950126425483a82bb0c863c5c83e909f0d0a4214379909c89cf429475a95c88913024404989ab131a194c55c893c863704bc05b80bd13c2194c06a8a3b0dfe26dc048809318724d0c3f888b3063624a42c594df12f10c6e04880930526353c382412f89121c2439c812f063606a40d680b1016e117c323864d0526157c23544e3932227749619342884f02440499337084e26cc5169343133d109e99b92c10122025404993010ac24bfc4d343ff88be277a1e0c091012a023c5168a1f2576214c867412f825e0ad4244873924f2429438481d1016202dc3668a3306364d4c0d4857108d6)) (q (ReplayFast.packedGroup 6 0x27ca056c00507c2024404788f1026224f2046c0051212024404a82b513fa215c3f892c10e0202342408a470d9a024404780930d924a0449b924512720d743b99631127d023600b800501220254047808d145a243c50391a710ae1e9c0bb408d811a031c05680171986288c0488095011e469c42b87a725022ef2063c0ad002e0f840488095011e031c4d980d1234e215c3d39281127903461f089ac818f02b400b9491025e039c4f6812f01ce024404a80930d92469c280885725820fec3d380c72c620342097ca470cb61cfc00b8091011e27cc097858313ba194c47a894c825f005c52386cd250e267c4a6813f06e5039e04880950ac6215445885970a06024c1fd8e8b2ae2500c1b4865f27e6256a068c65b148e0244047814301a24a0449f40d18cb6291c0a189d6818f0d744cd40ad815a215406340ad802e00140568900818f0014475865b011a240c1f088f1002e291c3f788b1018e52dc1ae82950cbe050c0cf40ad812202542b188fc811b005c00283e1011a23c44878901025e23aa046c3e1002e024404a808f011a28b44e18213039a140c50f408d802e024404a808d23861e749609301129a27cc09f94ab12e9023600b83e101220254047893d13664c0442b87a70261005e00b808d12b2023407580d1177902361f08091011e06a40d6808d135a4a0409f948a811b06a40738481148e02b439c81ad011a1b3404880952386084c3d087a5257a2014b05839f06d2531c4ca92870ace159482740e7815a03ac0d681a90122023c0e087db0f4a039a0e0c0eb2c16330a056c1ad0352005c1f089c3038202b451d41c1a3861e8495e960b140d06b600b81ad015a28ec5038525143d02b60468017134e0d740568a46835b03ac4bc896b0a4a25c20d4c005002e243c07580cf9206033c47c408d802e0014046890f01d6240c47c8005019f149447e408d811a024404780cf01d62ef40d68cc2819f005c048808f140e033c3f787a502ef4a044ac40cf802e033a046c08d23861e7499b882b01a3250c2928948811b00141f08091011e05dc4784017800a0f8406881a911e2023420d898d002e26c2046c1a907c2034437f89ab2672194c416808c835b443c41541a98122024c06881a523861e7499b934324921e8c4168095011e4aec4f2841b0ae6256a0d2c0051211034632d8a470d9a00141f08091011e034447889b70e7e15f4943898d02ef24f441587ef0f4a04c694089ac81a3196c52380d106ba28cc2be94ba81a303444d140e7a502330a068c09101264d0c3f48868818f00141f08091012623bc9a188f0815b15f424094ba811b0fb449e4005948e0f840e9808d01a202b439c8005144624ac4ba894d13e614e44e685551d862902002c005015a2be40468091012a1c0407386cb018e245c4b2813112d5039e3808091012a244c49f89430cae0ea2063c005015a023457c8701018e248c4eb865710e9031e36587010666024404a91a710a2215495e889b2a4e194c19b40ad818e02340568a3b125a25e47f08bbc815b023406380d101ce524405641318cae52ca073c92b12ea25340738305183902b60478093015a04bc49a89590d96122a056c091012a262c48b80ad126d04be1b78091012a4c049ab95e881cf25d41b78a2c81a300141af86cd025e001404684e1018e03446618a3b125a25e4364979105fa504a068c0d1126a244c49086ff0d9608a2068c095011e024c0688655090e1f3c41792bb13d224fc36591a081a3023c0498438818f023400286cd123e26dc06389b309c226ac32b893d09021b2c4af87391386034499c40c792c2023448f8091012a24f44d691a72aaa2142056c3db10aa4c02002c005015a023404a838f018e039c48d89a712b60dbc17e91bc81cf023405680c70122023c04980e7126a262c1b5847f0679039e04680ad018e024404993430fe222cc0738979208225c2073c09101264d0c3f888b30fda077c275892d2a42249a063c091131a270c4db8961110e1fc445987251361001604880050b16031c073898d12c2221c9b794de81cf0234002858b018e039c05681770939039e04880930946246a063c08d015a031a002c0ad011a031c049800501ce02b4098898d071e256c1b7919a8263023405680e7012604c404881a90db628e40d241a9936202b404680e7026205de1b681a882630244049891f1236128c49a40e7815a02340bb813101ce24b42c9892681cf023405681770262039c61c85931335039e056808d01ce02340568177026216440488093067e1fb441681a9136611a499c89aa83530244049833f0fda077c0478486826302440478093138624d409889a682ef02b404681a902ee164c0734177926a269c04880931c6e2562098c47f067d031e0478093138624d44d3848312b1001605680c7011a190c4998645000a04c40738177035a07040f18a412c4a3e6a0e0d51514824dfc7cd41ad83aa18f436681d70e361bcc86585c9241105de32180050262023c7af8f590d0e3caa098c0050c8a190c06384c1214a023c7af808d1266079479586851eba04c427881ad09f104c604781e3087e076452040058c8a02343218933018e02b4098800502ee07040f2c0ad2d1a078c52086611495078e372949283831304322864312661b34a2e81c10dca184c316958d2cad070632294c50c86078c71381c10592) (q (ReplayFast.packedGroup 6 0x103c03886e30dce02ac3588a7706a2599c3188cf50e7603ac52482591d862da40a7808d0686098c61f8b25033604fc83481bf1f790d463718c0c86931b8c66f40c39c56030c32a8b3281571b8c0558cca868716142a840ab867e0cdc39d80eb0d622fbc5d28cbf0e020d0c71590fb04825dcc055855101d90d0e37386e304210cfe19b833d8e761564b8a423d9fd203d49f8828f04790cee35c86bd23a21cb491443378dc60c9e626978683ef4ba4ba241db81e2399a0e0c10f038102ce0598c4c83830d8c0ed965882cb020419740b382ca25040b288c5064e3c4c0e081f7070a0e0c27290af12a202ccb5541f7a58e05920e0c73d070e1fe20b2c16501da090439e83272e2a0cdc0e084030e3a103c03887010dd21b1c369966703ee4934715831e83835034b8a832714ee03b4125865b029e3274127942700fe3bbc82a81c108750cdebd181651e250ca6b348c532c163802193c0eb18990c7e3298be48637515c9f342f7a9a238a217ac36f060a201c3ee8757073a4c94a7542e586be1292164d2230b8a435215ad72d16e10aae2cb8b3e818710dc34e86a92669001600280c2853700148d14261800a585a12fc00504bd0976002875084a70014193423b800a50e2114c0050e990866002874683cb00149c041e3800a1dc20ecc0050ee9075e002874a83ab134c3978a2883a70be41808b46839b16b44e941c1800e18c20d6cc09145106a61008203298d06962d785d2833f01c46688527197d05dea21863282db001c9ff4143997e2c6c09f956280e301c465f852919a102361c1808d11ae0d22038cced00e233aa052ce731739022e1ae8e4280e32ee4014807100a901f6674958319c901c639c85551b421874bb186cb0d9a0c0465f8ce918023b0c12c95e30dbe2d8461b835d26f201c42c2931b19ca32a4871825906023602038c35d1c862c6c1b4813f0ad901560038c5e809b0d7cad7403d8caa084ca7a401981de05ba004c97b1e76006406e80e101ee044490591b700aa01c40b8807d009a061c01e8005219a40ac0f680690b923cec04581c304a63abc3df8553240a12b423b80090f564e0417a90b2801320843b3845d001254da045c1ed2106012c7db91f2809b0064038807d00aa4334088897b1fa60134b938f3b1fa645d43b587af241617247f281f1241e0f9c3df91f3084a4ed2038ca0f00ab006408891fd00aa5794a7183aa80ab0064088920b095e43348db80f712f605c403e85c9083201540c3902b0a3a00540f680a506e9015686685c9236e3cec7e9804d2e4e45d43b587af060201c2026d1b71e7600f614e82a702da4e0c89340198116021cb71805523e63f4c0a1920f003247f41da81710a1e104c78190cc8033050c907808700aa00f4b7193d5011625ec00c817123e63f4c2878f3b219a5c9c0f885c509ae420c2399759009a0a7426195c12f090066043802500324a7a0a1c087004a050c04491fc82875b8c8f9813188260eaa00cc08700aa25ec0ee81c301e6021c02a8fd32dc647cc00f897b1e7604c48fe8019241602b4260920f240a11e40a18769238a43320a1c81919090066b7191f3010e01547e9808b02e225ec79d8411003104c625591f31e761324261920524165d641db94490f2904be105962e81370b9404d953481cf58acb10822081a31b9c04740cf99de096460240c7a41e17c48fd40b5852a02d42cc8588815b1314bc6409399f203ac6784091837a06ec010825c811f3b0c67a408d87060d8c39e96d7052a521c9f980b106ae080c7f440178d921c12002c017000a024444586292cf24d644c54017811a0014048888b29022904056808f0126235c1809679119e24dc48b86a3002d02b6048888b000a02b4b3c895a815b024444587e1000a023404980ad0dae57e4b3782710dd502b6048888b000a02b406786ea815b18a400240959cb2413401d409193fa031c068884f012202548d380e7144e106c3f480ac81cf0254048884f234e1fa43cf808d0732023c4ee893f10564a044c880d511e503463e5808d011e024c06840c78f9602340478093018e03462438930818f0254048884f13fa469c23987e901a2090406340d1811a0e6400280ed144e035405640c78faa031a046c005011a233c00286d7019f1b544b840c792fe53ac4a940ad92a620ac4d1408d91161fa44dd808d015a1cf414e948306c2254c41589a307065b5c14a8e432daa075c10c40ad911602340028889249220a43f48095011e25fc52586d7019e268c14a80c7015a0da4b6b8377017a28cc95d89e4815b1c8ca0a80ac819f02440498342818f2424445879f0122023c4a9928113f902b632f96a714810236498865511161f2c9504005811a0f8449e8961000a247c0479428811b02340028930811b02341238952811b02340d282f7011e024c15587cf0f4a470c0ef88030f924b040488095177a24dc538895901d625348d38942811b1b2c17e808f01260de4354849a802f091c1bc4005811a005c00283e10122025404780ad129a24f44738bbd1286140410981cc815b02b4046801707c2031c4f98cc3135a0d6c42691c2818f02440479281018e1e844ba92bd2c15031e0488095011e0e9a056c08d000a033a046c091012a02343d0879d257a4b0415a8017000a24044a689f3027e23044ba408d802e0014048808f015a0234480894d2502) (ReplayFast.packedGroup 6 0xce4b7d425f8bd20c2202fc1211a0a342446480490242341438986cd0e1e09442748d0b2c560b0c19b832c80930484366805e80370cec2f4812100b60124207801b1ad234146bc8d71088a01446b783b502061d6c40a83f7097a35ec301825584de359a081cd6902061b3403d817104a9006e024840f00b60cec2f4801b1a1234746868d11088a01b468783b504d2341c3018d1f097a0fdc40c8d0906a6097c681401b80b60cfc02482d3088a006a169c33b00b6012422982d304ea36b2169c043081e17a41da827504d635fc3018db9097a0fdc40e8763138a356a024c05b02420eac19e83ab069234246868d1105a601b42098d0f07c6121424a84731a2633ec25a804901fa0a9c933835383de340a1a4c3ab08420cfe13a8dae867b34142108d7080b7048402d86cd087e18d219dc12100b60c26366863080a30c2468780511a090b7613a8d7882430cf4090423dadce5bca090c7130e1e0db4090823d050709cc1388d08847b35fc13d8d0682b31c4438382ed041251fc0ea412185061c4438987070e1e056421f8d1d1b6e04841a98d3e824304841418159067610fcb5d81351a3a36dc08182dd0f02063c9e1823d1ac90b7608b83491a9904861418159087e34740c181212d75056619f81591b6e0b74389870f06db08b4b158367aa8a092a1adc2dd1b6d0d4eb4382dd84de36520acc33b0d9a18c416e832f06760d4c0ac818e86a751ec125942f0e221acc35887130e0e1b343879687231251b430d820b045e24ec263810f09ee17541a8c7b3175d0b7619d82dd2d0e3d146a1826f1a890b76366833b04961c4c383870f06a234e419683ad04de0b7469b43518d9a0ceca3d87130e0e0d441988353268e0eb21a9cd490a1e060c55143518676063c1a4d47b0e261c1c366832d2e6a0eb219fc283081e0cec3668d111a1e34741da947b0c6217a419f8cff1e8a33f455a851710e2346a19fd47b04961c4c387851d156a0fe467e881b066a4624a36929902e2082c9e581d11a010a0e1d596cd0506130c64e929e86770cec6dd833d80ca1c4c387824b193a093c1f5849504150cee3668da91a160cec6e086350c6210fc2f48dbd067a09bc000433d9b52040c38887130e0e1c3ca0896871b8609fc25e81830a990cee13d8da8866f3c4c8894309808a010c6b7428386ce0a0c9518d10850710542118d0e84ab0cbc6b642538c2e599a128cc4d0d9a5e1a11ec1c51aad08a67158bc4843719846074211a22634d20edc28f262506fe2c0865d017a11941ef84a6835756842c580a083431ffc613419ba9f6497a0bfc6552ac105de997937482a7094489440d386da3d3205ac6cb082d00a605a80a519962e940a98b5501a600a4ac18cc91d862fba0a9cbef016a02946658ba5011a054c628830102ee00a4ac18cc901d2578c1b48c2d2c5a3e84a374177816a0294665808d02a65864207817682a702940038cca826f001c19540b5814a332c39c86cd174a001c62880d3005215546648bef06023b0caf18b55185a196c1ae8295250e03a41b494c70dee390c1ab85652c0202d464e828281d31b7c9a892d72591034e0528ccb000e314439c8ba5011a103c37a863317de0c143378d5106d230745aa80c38cb60fd205bc30f209902aeb6b835f012e02c405b80d30356069c1a940a5989a02cc05580a506ca50dc074873b0b0a1544a2186e9018618bc86d40e98166510c3748c9b0187196c2c2873b01d652f42ac80f30cee0a3cbbf40a581d61c7406180710a7e0292061c153016604dc38080c318a2235432a8b331676152c40097388187054c09b87010a5203a406190f681d302cc30e861f01d233720a9c13701661b1c36a86d72a7e1b4c59a8bcd13aa195417e94f8826f029439d808d119a02ac2948a1715aa5c52061c17f2ec1029639d80b3011a314465b86d517de2d545d282fd29aa1ba430e8211229e275412a8369014902ae061873b0ab23bc40618a450c4e05fc10d80eb0e3a2fd403886270dd614fc075871d00e2189c055873b01660234628890b16a1030e05580eb018603b412080b30d8e2ee45978b8d15b62e7c380918a8187030c07682411ef203ac09b85290e02334209bc6c729d61f7429496b50e09030e0768241015618a406140ab81661ba4a218f792cce1b4c07586e90d8e1bac44680ab1772501409b8b9e815703ac36983051c56050c120870101da05fc87b408d8d621b8ca46833701d61cec055808d02a6066c05981a106760d0c9268b8111324cdc2948b7717122dfc5d6950c8343066c19b80eb011a054c37386cf2cf65d8487b87011771066e371808d1785054e046833f0dc62f0a09bd48d02a605fc3758bb9111a5a5a046c337026e0cf40464137811a02ac19b80eb0dc6523437386cf0e3a14fc294807119ba1c04280819b0a52150c5ad8bf92d52495418290fb26fa22642ef85e10bd6050409b87df04a5066e04680ab0a5202cc19b873b0d620cec1a18b152ba62fe4619813f061102361a4808d0052149c055408d8dc6303404680ab066e03ac38e840f00e20d243718cd30dce33d439d86cf0d721ac40cd858311a22ff4274917b182a44240ed823c83370c14380948d2ed6290c6369255002e4b3444d8a250bbe178440387dd0fe2050409b8855164a08a4a7585850aa24c342ea8b690b164dcc4e881a11dd9023619b80eb0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x519c02d801b009230d41d587110e261c1c366870f1b9634fc20981391baa5db44bd894a80930eac3668049013a5b34a338dcb084a3782024c02707561b34b6694fd1936375420c8de0804f009c38387110baa0942013c01b00be1c3c38980270496015c127822f296206340ac80a8804f040c054802700361b340908049088610f40828dca8093040c09a802700be1b340248a591532006c36691992bba0cc2024c103156a009c47f81350152017c00d87110e261c1c366870f031602046a091132dd60b2c16185db09d217541738049217904860a881030152009c02f801b02ca111c09081838316395a090cab50242371c28e8d4882cb054430e80a9089a006c38887072c6609420a8c1030152009c00d8441087a04846d6868b1b91048636681058a1e332a081c0a90036040c225802d04a1040e00d87110e26040c16d870f0e26041416580270d9a0842082c1032332006a081c05f00361c4438987070e1e063469a8d3904ee34fa054c01b0e261c3c08197410151040eb65801a8153006c4bd801b00be02a40c683ab004e1c4438986cd03ce040c08281211ab234940e58c3b1569048601386cd2225041669a8d39054e004a081c3ab0d9a2d642938b5e8153009c02f801b0e221c4c366870f1caa28bcb9982cb14b2040c1084027814a197c054858b0242009ca478151020a296a0a8c0a9024204d40a881598036020402f818b0e261c1c36695a92d8e0c32013c1510152017c00d87130e0e1b34013816506a1054609083ab027314cc55a412180be006c38887130e0e1b343878121075604e40c686270c6a34fa09cc01b0e221c4c3878e552e660ef40764121a81a017c09081030152006c38987070d9a062c0408139004e1ecc1d695a88273017c09081030152162c052865f00361c4438987070e1e34fca47844b0bb631c2090c0a900be006c38987070d9a386c1d6810503160634ad4410580361c4438981ea815302a46264103803602b60c6815081531c4438385d480bf017c128409f8d9a2a6400d84491b76110c6de844b1b7e36a438887130e0e1c3c6ae923b0b92330c287827f030e351c00a851d05e2316204ed5410035017e016801b0d661ac4366805b089611046e082530036016c2258dc11b52057413b8d6c80b71b3423d4051884a0eaa022c4d11d2500b638887070bb5006e02f805b0bd2014400d87130d9a1c3c016824b058e011404e8d151a0e0a0c68e8635013e02a41e983ef089d027e2078c9d1a1e5ae4b5f94271a22344c2399643103220dc2ca8d02813b1c3c389824b2a8a008c1638c9d28f61b34a18827b04de364c6ca8635013a05c419a81831a6d02762078d950bd202746c496b70eb620541718d8b0c021a1c6cb409d9b225afca138d8b1b1e02f49d48155103a027469b404580be1c3c3898051005a092caa28023058e3274a3d805b0bd2006c3668db31a1236646bf8da928620a0c6db8635081e01146d696d32d7e509c6d880bd013e4ea40aa881d1a7202763b18ef2808b17a43668045015a36bc257809c815b103ca3d86011b7212cc04f807b0eb6146c0f4816f1a8a07b46ad409f82e2060c19a8d3880bf006c02f824b045e4e1c14e824f00ca018404f8db31a1234a46d680ad1a71027e02f822f049e0184032824b053a4e1c028801b013e09bc6c98d271b1234dc056c47d0852060c4f1409f8036017c9c3822f049e0194125829d00b601443668d151a0e33ec6878283013d02a668886870c02347a04fc687206a347468f8ea50c02344202fc051005b00b402f82551a09017e13a88c8805b34240168d6880b7014436686312cce0d6c68e40518d9a0144318966704ce34746db82dd0e261c3c116836680a3016c028801b01520144056805f00b6006c125809f0c060b7204fc24b013d02b602d8051003618243078de10d0e37aa02fc05b00a2006c02f80a99a3a345430186871a3d017e02d80510036017c6e88dd50c061a1c6eb405f80b6014400d80a90c065abc1d5845100be0b72054c29d00b617a400d80a9015a040c6e682e3102e1d9c81a82751a62002c6bd41038d0e016a056d4310d9a37946e484bd0a9a05c41978dbe8153017c04fc09f04ea35d204fc68704ea35ea02dc01b0bd201446848db70c1236bc3018db91b66016c69491cd0d661c3c6d4809f1b5a5afc323409f820a1b3404ed3890a99016e6db8db3020a016c6b48043083a1c4c366870f013e0b2c0399113014a04cc10e8473013a0aa4a44409d8152278c3b485370345016e366805f0016092c6d68d29053a04e2028c05b1a12006c6d98435075618743418db90c1e114402f805080b709ec02d405f80ca4f6a02dc01b0d163452024c4c5015a06cc27b401b8092048400d827b00a309e46b440498036342409082771a09006e359870f0036130426386468037017c090801b117609d4016c26b1afd006e09080490036017c11e805b005a1114028809d046a4c4204ec40f013a1d6c081840f138a09d46ad409d85d21114207881502b208646cd8d9d190a0ed4b218da307ee367c10484bd013a2bf40ea8da482b3103c6b88d6f076a590c64283f71ae635dc25e809d02b235ea10cc81500ce103c11282751b5e36b41da94750432147408a97351a8908f602f8049024208f421f802c847b012412f84530bd2006c388825109d24f74a87823d2666) (ReplayFast.packedGroup 6 0x1cfc98f95e1256e069404b80eb00aa1b8cb42816f0006006c01c80cd09fe314c1518459066e156c1818851257a0c5456d40cd8e7e025c02085c12d163b8c7c0824901060eac2aa8c1f0199006e95b937b0006174c00381a502de5a142c280410e7e4c7caf0809701d61b8c2e08b650432103c2aa82a31dc63e04124808300360336b34891d019a004c2878028819b03fc12c80cc8547314c17882a3222e44d4152900a85e344448989009054b147459f42a398a63c145804219a6f61cfc98f92b7034a5a142c280412bc2025c1d5810f2d16314c089c1132266104c89a411388321094898410f831a255204bc0410495011617c8ad11591010639f8041000e4adc0228113012e043c0d94113808a01046d080eb0e7e044c6a894ef25ea173464e81cd2e62196c178863305665e2c325412daaa64d42089c04128f6327407586e302264a140b9411380824adc09685af28f605bc08980070b4904b602284c70226010495b80070dc61cfca3794550baa1c5438c820b288246244b384ef1f7e1692022c12d0082368464e81cd008a53ba0e6c73f00f104b608981250082019412780eb0dc60bea092d345089e0eaa089c04101d61b8c02b82fb049d037e1b28c7280eb0eac9bd873f263e4d149588adf2d0a05bc6f7818f15522942020c041067e1b8c16080752df603ac2d781cc80eb010419f873f2ede001ca2180df09de01d206fc11300834adc00380df0e2a1c64161959f021e069402082a30b5a174a020c007256e567c06f810f034a1c542c187190586161485e80410dc602bc09282191aa20a940b7812b025a19040cf42a5ab3e037c38a85830b0a42f40208007256e043c05781250b49086695b8007054a1692092c5d3256e069485e86e32dde49fc09283af04310a9695b81a50dc61cfca7984a104330cec1d5821906110a8e07a8de72abd043e2c28583217a1b8c0878ead0b9a51bca7782a30b490106ac1867907c627fcac183ab1b4203ac020934481bf1cfc19c959f01d61b8cb7d85af0b5a0d0c06f873f06920a941d5873f2afe5e0c2d792b7000e42f40608021069705bc2d2434986ba50aa1a1c0f5021e4dea152c40f12f65bec2d68da1000e1b8c53682f50686513415243438dc6103cb7d85ad05ea36840038a6d12f6028e1cb94ed1cc6445420980a2867f1c54bc7433d8e7e4c7c1f141b9ae8e49fc0dc41bd841203ac0de838921710cee003844f125e05bcb7685a483ef0d74178401b803607da19cc01b06850c2e00d830a866f006cbbd433180364482186c01b0aa10a2600d82888613006c75442fb803637da17ac01b146105ce00d817285e3006c9bc42e7803657aa171c01b25cd0b7600d89a485b7006c30242d380363c5a163c01b12310af600d83a28557006c95c42a980361aba153c01b2c010a6e00d931a8533006c796428380360fc213fc01b29e1097e00d965c84ab006cad94253803645e2128c01b13dd08f600d925a844b006caef421980363f9a108c01b2b5907ae00d954883d3006c4f341d5803625720e5c01b285906ce00d82bc8357006c94741a380361c6a0cfc01b0d8905960168a3482bf39dc0c290ca82b3252c261953c82a315fc02a41438556074a044c01b0f7e02241e486050696281209cc4bf0535048600d959080e314e41d5405b8a820eaa02ac05b00aa01c202dcbb900b633940cf94cd180202840cf405b9802067c03881ab00b5041631083aa82070c141b787528153151c1d5409d860246ca038c07100e6300467596791126201c0388c5f013a5ce461b409d80b630040388c5f015633b417a8bb880e301c46008b6119d602cc67686d1119e222c3ea9527177101c60388c3718022ee467580b319da1b44467888b0faa20fca0f4071977233ac0598ced00e22d841238629133901c667580b319da18a4675805b26b24b944ce888b026a09043f4815f156638f202fc4db0755016e600805f033e2ee402d80b480bf067c04e8bd917160c14579805b0dfe2894628405b80b619545b0405b80be016c038873f19d501f63ea95f280e3016c038809f156501c604e8c5f00be33ac02d85c1013a2ee458d8c01186e0dac66886e100e201f467486e5288633b458c94c914e901c6600836b01d22ee202dcce5013a016c628852518ad016e02d8b1b1802084c5dc80710faa582c65f40718ffe218c1cf836906de33b403894c709be232a02dc05b17fe2fac601405b80b6027458d8c611776339c18088a31981027e00d82fa813b017c0038cea80bf300402dc62917720c140a140498dfe566a016c02d2ba5011e2f3803505320c3c05b897329ad00b6052802d008e17a436b805b1116012202dc02d178a1f54a7f88c0809356fc37540478c52011c052897d005a53fa023c6d70dd6224c403802d06022f145e0839d07420da44ea94f6805b18a436b86eb1126201c96740278fa61f5492487ff11b21c8a00dc01b005a1c4438982db004e1c1c3669502805b006c02f87110e0e063401385db04a1009e0168049004e006c38887130e0e1b34387844b088253f4b338dd51a9a5bc469f402d8092006c3888707005a112c023818b0bb6027a023c01b0d66009c024802d08861ac4366870f0c62186c0ae871323320b2c0238072805b006c72b80270092006c35986b10d9a062c6e082512cce4c5c01640498036012493586cd2d9a)) (q (ReplayFast.packedGroup 6 0x194c18b40b18bc6196c323846d08de0884075828f014a5024b8a840f0dd2070c2c082d30e8a17047538afd01ea03dc0588c43130a0cb48ef91e523d23cbc259815a82db178c32d8647044258ac07596d9014a2f6cb8a86130c36187421f8ef10dd6224c4038c4d0afa05b42e9856b05b637cc189416da6a2024a09bc6c72ae65a5a096cbc5171a5cdc5c141138dd23c4c03940eb85660d9407640d786ba277c14a827e81ab30841d540d1ac22548a023c65d06ba0a540239544818b06fc149850b0075028e274858308ce534a04bcbc91855024e0168bdc81230da48e88bda811b18ac1d5408987aa0eaa03ac229181d010629383aa801b5e1c0448585008231b403a8c3f001a33e4606837117860d8c7ea88ab29be01040448c6d011a003489c4089964a2f0c665813f011201d4051408997862c9403a8c3f001a332c09f808900aa140489c8bca81135e1c328804118da0b9c1b08c6880eb303403a8b69178631a40068cf90dfe21d203acbc3291a337c0208c6d001a33e437f8c0d060a01d4044801b0242024a044c0550cb60a540068cf90db633c4044865f0c96116491485dd10d902262819497280622ac0cc884f0a760c7203ac00d00e901065e18041073201ca020c00d19f202440068cf919be1b6c04491390fae22ac3ea8041283e0904a758c0c80830034044839919f230fc570830719be44e436d8f7b0fae22ac45987d50fd22c648958aab164a0904140829f28b62da2006d787012e00345928bc301d60154665813f0e025dac9be8c0c801b010438e800d187d025ebc3873b19be15641d585271995024e592976b144a332a03ad787149203140448c6d0e8601d4592809316d2006c04b85ab06fe239204bcccb2f120a5c5e14093981a523467c86ff01a2465a044c08919f101d6049807519f1024e046808918d90236bc383630e860aa404b80d70126023204bc0d706c6160452480d5187e06bc60b80b7012e1004759803a81af0484bc3409799e2025c56240c598d2106cbb5409397865234090976b16d23034a9392bd25f2010467c408d987e2da45df8bc2801b33e466585c10126023419980c518da0484155894f0ca2015439d800d0b1616b42d7885f0d4a035a006c5850b822544b0f84630382003206bc3630b0a217c0cc96591d664172062ccf9291a0e640628bc30e7616140e180d72c8208f446f8cb081af31b43818f8316d10356b238bc322260932068d2bd2a4e2f0a066cf6b00a903263ff87fd109e4924350855c818b31b41b58c0c814750ec61f40978b822afa047c1af0b020a5406a96d507ae0dec1c04089811252341cc8073011e02461b78c0c811f1bfc9a888072b4a106c6584089873230fc5f0808907322f849a840898e061ff440392492b4e33d42f1808f08d25dac044408f99be1b6c391865f2c06022600b8cca8083010402a807581d60c9a020c0ab16d2010439d978680831c04a46804118da0f3c66f82a71962195c5e1870106be5234b1892c1064e0b1c2c280750b163bb40cc957b03c101d6a3786bd093101066068bc301a21cf4606838317861ccc337808e803719742c181d4801f47c48f685572101000e371873f000e4adc001800f006e0f0c1e2801b24d601042c285cd2dda0a242d240419b42000c00d816d24d6003c3718255006e45ec0b7818f088a5bb4249804c8037003c01b92b7000e000c0d2816f1dea3684b7685a508920cf2007c00f0006010439f801b01123bd40d2931f07ca031402c80748113006c00180890b5e02441f4816e8123000c0b6926b003645840c74089800649ac00d92b7000e1b8c39f946f057e17541c58583256257b41a5401b8006368422281a5000636842228ef50892003c95b957f0675003e0018da104ae0efc0e694ee80074adc09b801b1b42003c21f8ef50dc61cfc2aa969d004a0694001803702de2622007c73f003615540208da100061874075812509aa13a4bb080890cbe35441b480910082001c00d873f0aaa5d8c00180eb024a025c27480890cbe53bc95b8e230b9a16bc7328c5b137a06249e1816f0192314400780210a1e07141579111008a43ca048c3010259022602a9761024a13540038da10c3a1c04044901d10ee1f54048824729d6007c5ee409197820bcc5bc4089aec22d043808b2f003f1b2cacb401b8006025c6d083ab003635447cb8e110145006e00f8da1011238442618da10dc61cfca77801b01ad02261d58097000603ac371808901464c3c92b825081130eac001809705d2028a00fc0031b4206942e98ef5024a073401b81b902de063a001cda10dc61cfc00184431c22035c6a894ef0cf2006e04482f480074adc6d080eb0006112c70a8c3502220eac4bd801f0042006c04881dd022645ec06641138b9a5b3c11540cd8082001c26a8da10c3a1cfcba580f50c6619ec1b48acf2aca2bd2048c0eb0dc606a4b4284f329d206ea00dc1c32d1606a40dd4003812e000c04881130755000e95b8da10082001c732937b29ce1cfc98f85850ba6162c00180eb006e2d9400d80352bc2187402a87012ec2024408780cd033205fca738b4f11b5024695b800706561cfc98f937b0e3216142e9800301d600dc5b2801b006a16b402095e1256e0694371818d2f2e03344e981bd0121006e02095e1256e001c04b81830545000e00380410ba616b42c5937b0b0a) (q (ReplayFast.packedGroup 6 0x6047e7935d204e05ec86441818302432216cce5905225c62169c1db06ba3964a6742c783b6074c88642bf9c8a06fc89b42bd83b6092c10e81d31ad50aee65b82af0052076c6288cc30f322fba159ccb7055e0ac62d08cc2855f00a45d28cb717de076c0068c510142165c07a858b13910a260468653051106d63658ec308b62ba2041cf81010606d4156cefd1f1109562c5859102260952155c6c302b50aa62cb859116250a9609696128547099413180ef27990a8666e8bf70d56336a002c00521890a7e38f91b48527384c7388109051f147466e40938002024c8018e6e81270a3c1378e77012639c2147d1af012646d2003c00d000e0e3c55b90d319a9050e88d814322790a2602f948484ff168459f4215801a001c10a806e83df003437a86e501a9077e10481a0828f1e0c0a34165903259320a0c0ef25c103eeb588164814f1b2c38287dd22564d3c0f7888103be2ea415682b102820b6407d80a706fa1fcc3b2417382e6051212bc659028a178c308864d0cbe0a04ac54159841205b209cc145154104de2928c5a81cb551411694e08177056427840af852a5c64187831127e61bdc266835d06ae196c07280af026e04e412b80bb02d1095e0608025142904de14a971906221bdc1ae83570cb6592c0a28e6a815f0a54b8c831106ba0d5c37b80dd015e592c09b8e58803b0074bb34255825a0152124c151028a127a0e4cf37210a07247e7422b964e2b9c7c78af484530694738421985fa201c3e8821882cb05942ea4219a77249020b2d74b03410486090813702b503fe096811302c903f607f80fd1f8d076e003800c83ab188c605408f8b8a26bcb61808e839b3fc42ab902880f7103c03d408f881e023a0e0c419075506fe21083aa837b10b41d541bb88620eaa0dcc41f075506d620a83aa835f137c1d541a988560eaa0d2c433075506862a985be82e7154c286416d8aa616ea02ac57500a905962bb805482b715e402a414f8af601520a2c46900a904e60da8054826f11bc02a41338b4e0152097c56700a904b60d780548243142402a41138b02015207ac57d00a900a60148ccc81630d7c05840ed95ce096459140eb889a489c1d540d7977a30e4768824c81ab11841d540c592ae0352059cbbd1ffe30e2058c311229902961ae83d8803742f41fe400d80360032049c01b05dd023e00d854e80e7582c3ea81a080930d3ca62402d820e0b5409c402b82061714ab3401b814a00aca8d801b005a012436386292a3a222c44987d50fd2201c047812d00e6024c02a80b114ba219a058c02b009202c461e957318360c041d940b1803616040168365009244ac069824118d652bc2c592dc8127029402486292a3a2224924888d00561b1c09b9405196632bcad38c4a80e70d942c380bd01b601ccb29824e811f006c058802c80e7196c2f396d90526076c395402d814a00aca8d802d0caa5e92016c0a5005601245b5979b16cd00ae0528049003600ac3748631005a5c54039824b02261964153858701ca412c62a832f074a01fc28882e501261ca47408bab2d3d00aeb158263267e00aa039c6e900e600b614a865b00360394047941f12760514191401b8166012400d8cdd17f2189406b897c80375c54062802d06c20124059865b189a006c17380ed0646090402b8529087610145f7402d805a3de2071c97b025d02ce0718b79178a02cc01640e38e3a038c07680c50cb601245e08b7928f623ec5c196d7052a539402e8bd72ea1038e0628b79005a2e9400d94b881af4bec58a40d1a9d644ac15040c5814a012406280d1165e2e8c5e040d1818a18a4024951d11161f541948629009238ac6058ba31671031631480492a3a222c3ea8bc529fe087418c40b985f20c045a140a386022cc2024c0a30092044a051c0a3189902de27485d281475c5402486e914ee01ca049c6590172486c1724075980a2ef40808b6280931ba403a80490126224419340938bc6502405280750092277c233835d2e2a507c2eb947b0d861af472c817319763dbc0b2404980ea234c33985e306ba0a5480892f31de20294a048c9d2f4e023c049802d181e01245f24093a812178c64e97a7011e0a5446989df06ba196cb6b9545217a017411880b7198a035c2b482bd0bfe29ca03ac09300ea006c6264075814a024c1b0865b0266028c17380c50c52090403a865b06c20b9c12080d10b2630147158bbc81a309045fc8e2b1761031663880c501d603441b88be881a314bc61940c58c52587445340a3814a546c051862914ba57ba051cef100aa196c2f180a3018a038c2cb86290dd6523c445865f109e0342075c629114d038e3638c33162a5ad446e40c5812602c60908c4c81473bc4049865b0bc61b1c5e88be517f2194c4678503092222f457381211809024e05280a30126053c0628bdb01d63bc402a865b0bc60884323828108b249b430a861d0dd6222c3f4884f2a72038c2cb80b117f1038e4498807188231bcb9c8c0e818b178cb15930f0ce60882051c093014a5c5437480c5047a1d141b280bd2812196c65d80a31ede4b7c09182ba818b01545ed802d17a2303c573971d17f1024ea0497150bc6024c4b98a85018a038a049c0a517b6024c075c65f01d618a41c840eb98de18a452e868e8163316c9228c32812702940b686bb071e2f6c36380b1005a024c5e88c0f17ca) (ReplayFast.packedGroup 6 0x18247dc8095017e381c1df9505202902fe81e80e11f6d0256006803b00aa3fb47ee81311fbe06f4703825b1f723f1c168897b002603f403586f1012a4bc40c58f9d1ee607b405f83c9078e3f8c7ed80c91c223fba064d1a509721d948a49235053a094c7d640bf9fba06f4703808701c204c494f8fde812b3f1c02a8fed1fba06f470381311fbe096c7dc8057010b09a47d64055810a01547e3408583723f7a02ac05503523f7202ad52b0d0a3fba015c1db180d0076006801d19863bd4024401d83b6007462886cb0dfe2fbc015836f085e09047c1865316aa327c06d804985762c2200ec163023200340b1801d1726012431681fb0a4a2ec2024d221033a46fc13882771d0500ce0ed8136803b00cc0b18049003a03e429293c303b61c74ac4838f181208146f3820502de2b64a7980211dc64aac05f401d83b600ec024871d2b12515c1748c09040a379c1c7803302c617041af801d031601541ac81e10d86044c12a81ea80ab170438e823a8093058c0198055010a01240ed819906d21c741c7812d2ae22e82024c1db04021c74024819906d21704292809502e20e3c6048395066604b416682e90b2205645da80c91fd640fc8be91a916e205845cb822702ee1e2a04ac53d14d5021602a803302c603e4292808514d6025456c408583b61c74100839505d21704038818f15b206b462d8f9f0426112485f90b504e2439a02ac16300aa03e4042852503b61c741c7833302e20da40eb8ad904260e7c8288ffd100a07cc432927c810b01540428162812b083c09d8f9c810b29ac29e80f880ab058c02a8a6b0a620eec535405583b6070c01981630b821c740b8838f18120ccc02a859102b23fac81f909b022e4fa49fa8525028e1e5a02ac1db0e3a0e3c1af85c1022627ac9d086c3030100ce0ed81630b821c74042817b14d60e3c091816d044205240a5835f0066044c12480ff00aa0f3404a424983b606b2110c1db02da048c042871d007605ec535838f066606343e2816301f21494110820904921714b8781f320a108860ed871d072a0ba456c8c5b0426061a0f9c1f3044105b60ed8123010a1c7401d817b071e0ccc60487c502c617042c8816d01f214940ac824983b640fc872909b27d2084c62d416d83b6058c2c880850e3a3024ac4816d2c5609246f3416d83b6021438e803b071e0d7c0e181630b22048c1998c090f8a17041ac86c30d7a0944124839502da0b3481f9053213645f48d4811b044e4aba124c085007605ec535818d04120472091c1db0e3a021401d817b14d63024ac4838f031a058c2e08347069a08046ee82e9024608ee096859103d705b408e4123801a076c042803b02f629ac38e8123071e0d34604818d02c603e4b768071024a115c378862d03d508869e5811b272d05ee0ed817a83f7076caba8c5083af076c62d408583b602140bdc171065600ea042c17b0109073e0ed94f682f7058c08cc1190a4a076caca408594d6021401d818d02f601841258c9d049e50bc16c40858076058c09c90d3031a0674910817b00f3003437986f10b660844042800d042201840aa819f03920494198807883930b8c92e824a833b39fc13d91be830f42d49d88e2c82f739fc8968275237d058e5de8b79001a058c77a80f90d921b740bd924d2e86498a0bdc00d0e7e4c7a0b1cb7902720dbc00681db02c63bd407c804118b5058e00681db00760cac39f8555056a3bd407c8ad30d92316c0b18187202605ec28c917c830f076c5c7849708b62caa0bdc00d202614748b884cf00f23fec93f916d0a1e3ee20b1c03b03120a8c9e190b51f720714833413983b62e145be411983b631441b78b7481f30aec56b40a98cb204e204ec6590491013e07a85d0807700340ed92b700760274637404b8c5a098a01dc03b001a076c90680a9009618b4330809d18d500ee00680a9009618b401d9123236609a4b1080008097482c025803b801a02a48c6800d256e00ec9e181cf28f2092c01d8ded049e08bc119804f24124c0c32d9100809f464c0009027053a05ec0fd85190442196cb6f872b0f820bb498e975d02c500ee00680a9231a00ec905804f28f2000413891b2809f00ec905804ba24609dc8d9403b83b600ec891804b013a3992025c03b2246012c16d8000809700340ed803b01524adc8c6865b033a0d7499f8263054609948f28039204e03cc55b840d2ab100eea178c9d28f603e401d822d0392076c00680a9285e51ec64e80f9007608b4000806b045e464c111824b03620a740e792b7210a0204224844323de47e41da81190096075c3e082852cbd012e84280a9039e020408c82d7053a05ec025804f1e6e3f3c0c391b3204e4324083851d0642311411d91e5241212f4162920c8233046c08c902710de3f3a0e4d51f236503e605481cf210a01fc032805d00c239d48f78f3703923f3c07c8eb8839f076c0bd81cf2365060602a815b099628a208fd2b70019038e1b2811318ed02a600680a90dca1be4384870d023e25ec07182cb001a076c054811f0dca1be4384870d01c6448c80d8ed104fe46ca071c0e30495047e00680a9211639d40df91f90c1200040de91ef1b22047a054c18105ce02a473a42e783020d0400082e705b6448a173c181081603849ea42db84d246ca0c0d1f9037218cc90540a9837a4bb48f7405b80b602a4661417b82e2)))) (q (q (ReplayFast.packedGroup 6 0x5f47388179235d05f60df8e771cbe052628b82c0827b01448fa41398b92432a08dc26b03bd043e0a0939c8197043c0e080cb0451043e02881a51cdd03e68ff871f23c1035e06b8e71037a47aa06bc131037e39ba059c17705762c3c7be8b0a815b00ec0d28e5e813304e45bd8148812f07048624031807200c401182e4811f010415840798316175203bc6c90d9603e2030c1a5038239c202cc4ed041d015604b825317cd010ebba80d6803b057412d89830541004e00e803b0086004c087805503de0494030805904a200ec0878125030e180430481eb011e097c03c81bd1a2e030c03a4061802600ec021810f024a01540f780610c1201dc743916d04de471a03bc01d008600ec009810f0ca22ef40de8c051a2e4df200ec0770039023e26786c3053101de021807080c3010c01d8013021e1c2431981ee80b3016401d80130086043c030815d00ee4854110807104b501de0ae8239037a39fa030c0130076010c087805503de061c02c81250c6617ec10886090c02018493f96ef28da01e40be8077011e007600e8028811f02246598cab17ca2e7ca558b0080ef01dc0bb40799d0e04f48b640778112058a030c05503d20d7c0d1811328e2191a02cc03b0086004c087805503de061c8b083e32dc20fa4141831303d249fa02ac043002600ec0cc808d0076043c74e81bf037a48cc7d9922c808701dc009803b008606340569199066a0d7c72d833f0b0a0262021c077011e004c0218e53066600ec02a8e6904d239040309189193a51eca17824b00b251b40d88223045e3a1c0e181d11cba27646fa4077808601dc03c815d047239fa03cc04300ee00ec009808f03b638b40c48e171ca6000c0428e692d1e09a4720947b00f251b474d81e3038617148558369023602ca0edce53066a39041348e6880ef01dc00940998076063419a809907720b040db911681330a1c04c9116811f004c01d80670026010c047414383b6050a006c1db0455000e001800c8147076c05140b983b602e204bc1db012d02460ed8090859b076c56542c583b60c6a0bfc17f00190136026800c8337066c006420d83b60832160c1db167d0ad62aa800c838f076c0e341d383b6074a145d6190019030e00681db01850a1e0ed8a5e850b1a54006427f8a8a003213dd5ff001909e60ed8a8684ef076c560427583b62c12139c1db179d09ae0ed8c0884b7076c563425583b62ada129c1db17910946ba3800c84773bd4006423983b62f6a11ac1db151908b60ed884a844b076c732422183b62fca10dd62d0019083e9bd800c840b076cac441fbaafe00320f9c1db183107b60ed93a083d753bc00641e5a97600320f1d4c7001907860ed93ba8393568400641ad9aa200320d5c6fd001906a6845800c833b49dc00641998de600320c7c7390019062e39f800c830f1bc400641838dda00320c0c6e5001905ee0ed8ae482ef076c628416d83b631220b2c1db170d058e0ed8c4a82c3076c57a415d83b60e3a0acc1db18c505360ed83948297076c5c6414983b62e420a3c1db18d504ee316800c826f076c5ef412383b62f7208ec6fb0019046637c800c822f076c59540fd83b62d0206cc1db18dd03260ed8bc6812b076c60d408f801a5a1c7208e6904ee3a7431680950c0e003431682670582516cb7740778076019e0ed934080ab3a7472982711cd1012e0ed832a80870154021804b23b209cc8a540558086012c03b91d900aa0034372962b0dea1c2422a90ed2d490156a3c8279222d010e025801300aa076c01d832b02e206248a5800d0c5a00ec37880672d0e099c7cb8225267e099488b901f28be476c166804321a201ec3ad81e3234a12fc8e789cb23ad015602a800d0c5a018eaf88b7880ab09ac0258619001a076c316805518d609645ee4055801a1874349865f0c5a491c18c87d50ffe4d441b48d5100aa33dc5b393b327e630f202ac2590435012e137801300aa023c031804b007209ec13a913b21f208e411a8f9727e20faa025c00d00aa09ec13a913b009643e2047c00d00aa01dc22b81250c5a09d40ab90f880ab0154009405980b2003202ac00d007609ec02a968722fe016637886f32312097c11881c92e05015603b8457001a018401d80770de216cc316812504220cd4b438c9d075e05540b88189202604740e181870a32023a009c00d00aa016431680fd00263f8c064824f2c4a0362064c00d00263f8c7e380fd00aa016401d86f1006a00e40d5822d045e3ee47e0806b0192381c22184492e1a3f7c7ee8f9d1fd6321408381f109760592064c0fd045a460c7dc40139f8e03f408b8e07002608b48b9401381fa045c703845901920a7412793e500ba3f7400996fd112a1da43af814d1f39045e07e8057049e015402c84431fbe12d408c932f1f8e03f40ae8fb905a2045a08ccfc701fa05747dc82d100763e74083805500b2110c7ef806d03ca07b40c18f72822f088c064829d045e0a1c7e040fd81fa3f1a07fd763001903f60068fad0192015402c862d007609d41348e071f72110c22482671fbe3f747e082c1059e466417f8f9d02e23dcc083962103da14741458fee81933f1c1258fad012b076c1808e64810b368400640599fda3f1c138827b04ee3ee4703815d1f59015602a8fdf037e381c04a8fc700b23ee46af808480b30164b7085a280ab025497680551fda) (q (ReplayFast.packedGroup 6 0x14c88480c0800b01b4028844b00761124221811f00ae007400a800508b201bc8cc810d00a603040408007001e46ec089815a801f11640a7800f039a11d4035400780da0144037919900a6007408680c101020d94221801508b2112c01d84490022017c01f811f252a3a8438a870b02260b0c08c91bb001e11d4a0c8a93283e09ac02a94a1000d01be01f806d00a2047c00e8443002a116402b844b00761124008833f00de4a549e181dd02b624148dd8b1d055204e2037c01508b23cc4002805f053a047c03d810f283e01ba03dd70900d71474653401d80da0144224844b0022007419f808e803b01b4028844b0076112422180110016000402f806b00f6507c01d811f003a46ec04e401d823e057401f8153003a170c13491b480f7017c08f810f283e00742e485c3219501ae029805700da0144225803b0892110c008800b007e047c94a93c300f61af40c180972556057488e825b00d607ca04bc6b90d7a4f0c32e811f0076017c005803f0572068c247815107a246ec00794190cbe2a4ca0f823f04d64a4c00381150b2e500c86591e71fa207d40e28eba80f7197408c870b29c2127c0e5807b0c8a067a03dc12b02d1015e036805108961124008959f00be00fc08f86bb0d7e1b0c08c87090e161c34a7082cb2332014c02b849f1f520b74321809702ba02b40c8963b00f502b61088154812f53843868709051a085c14882c5024e064202bc01100da014422584490886002c02f941f00ad02069e181d10321015e00a84590d76046438486bf0076047c0ae8aa1220203c44c0801d0b8647c4643847517c90146008800b2095004602f8011033a04740d587090e1a1ae402882df2c5e08bc1058081214a3a5a028c011033a1c3408e86b90e12015c0288097049e08bc105848d1d2d025e02f801100a25c8c02b90dd010306ac00a8459023a1ae40ce87090c99014608e86b9033a1c2402f80eb2c5e5894117864c8023015c03684430896112464e947b049e08cc11780110e121c2c386818b03060c2c0288173093d01ee04095ce80a3527c00a401180ae01b4127822f0892112c221807b0022442402887150e32160c735405180da112c02b84430892176c008c24f045e08cc01d947b193a23a414e811f002203cc078826b05a605bc02881b3011e005400284591e62015479791df2e22408a028c11f01e6017c38a97548023093c117823300225a0c028848f1d2d02067e5850f044202ca028c715023e017c00a84591541004608c86bb049e08bc118947b023e06cc047801508b20044798808102ba01548d5805123cd02065348080811f1974254406f8076047c03785c90039020608f803b0016000402f829d02de16f403785c9019d01ee036844900ae51ec2258443053a047c06e80e1021a02040b793fb01be176c2de821480db017c0308008801701b4b15807b0302046400594e080f7098cb1096d880db58ac28a818102321c2438680e480d71724861850f1f25018631981aa807f00fc02fc181035204ec08c818b001100fe08f8cf700be018417480f300d6047c8d58263046e00e4133803f2e321034151970504a901ae030826305d6047cb6c81d280c3099402fc11f00020964607405b800204a408485f51dad00fe08f824b043a0b1a00ac00500da002402d811f00be018400a94251d2a3ad490180bb1dd6429439880f702223ce40af8e7700d600fc03d875b04c205348f34015823e002402d800500be018401d810b095e023c04b800105a202b405d810f240e132c03585bd002a081c81640bba422480c31c863f0c861caa056c11f0012016c030809700020b4403681412422480c32196d1232a479c1138ff3210e4f0c81481f905f2460204bc11f012e05041759210812f016c132408f8076047c004805b000a017c343806080d7047c86590c70282132c93c8a290b7a411c86082071ff2099428e9217000101868d891b5099650940878a290b7a00ec85d91b92356081c17080152031017e002800900b6047c28b8cdd00a236ac02f803b1d2a5a7c8dc90bb0b8a198466d405f83ae170c5de8ca519b6194c3118661003d0146002851701590016004805b023e46bc028803b284a3a5475a91fb2d3e47fc39882d5000a47dc8528eeb1e6603dc08896f91ce2431401f81f1030a01ec3af81d8800b047ca1291fb000a016e09d81a8800b3a5408f969f23fe0b54002868523f9001625b844b088a39c48f5800503e24312028d1af0012047c085868b0d0e47f48ff813b1f2e2f5c087800123f601ac16884b10b86023c17c805123ee11dc23a8f3323d643148c8903d03e209740e18e710f521fda028c6432da2463c8f081fd1df5002602d806109e200ec0dd81c10012014405f8097235e172402f808f860205b2028c05b00c213c401d81bb0012070402891eb235a3844343813c80c3016c4bd811f00c2032c04781c1017649cc01d40cb8f7e4d3205dc97b038204c40dc803b23e647c48d681110f12145c27c82c109820cfc2ec408fa35e023c056c30103ad018693596e3007603847db80970b92023c66a405b80c2016c01d80cb01a9016eb3884f101ae121424a808f00b633740828633240a3cec8fe85fd1cf101860c081190e161c240d480610c0202ec01d80ad034a3cd2030c18102321c34384811f01ae357c030803b2d1a183427884950596) (ReplayFast.packedGroup 6 0x7203bc08502ba0a2c35c86bd0302062c2ed974b00f204449998209205e07b4981864e80db00ac8e04053810a05741a3834506be0ab43cd82cd00c900f6bcc8e388013002403b83050d9601b401886dd010a1bfc01e80b525f2219c44c87e311564cdc32d807b24c60c94029941f0e9e1a7c140967f012900f603b806d001200f401880db04ea328c05085932d6901de036803d00ee036c926407780ee539c5de806d0062002436e808524c6162ca0f815d059101de0368085283e0262036c031001201b40378225022e0be488d406fa9ce1bfc1b78f83165d01b6004803100da1954bba82732a860282036c6cb001200c497c80b5257a0894a75400980da59a4004911a80db00c400b81ff007a1bfc06d831f2b2e048a003c007177900f601e8031180a2c746618bbd2c161f543ff92cf02b100f6024803d006201b40378ae7003a38d2037c031007a0584036c033027e1494a558bf8807b00f4035c301029500f603b80310dfe01ac5458065044a00f4597406b810a507c04c815d039e4352018c085178a021403680d9010a00c415e88e90e061c04035830100de33cc62088a306ba0a540478b2680df1c04618806f06ba0a54047c12d022602c40908eb3036100c60188028810319747b780bd04164622018c081010a01b4035810119e603645b583011ec64d3c45183690472297459380311ede462406d4081810a01b40358241043a33cc06c830111462c9c06d8a5d1c6601eea0f823880e70964311890d0f6e09f418080d880db01ac042828b030201cc0e9824b043a446c0368ec319ed01ce10d828b00d602140148b272c161f543ff86bd01b202449a8406f85762c3a036c62316d901ae0428c0e80d32f047be814a80cf0214110821b016501966298a8a80c313140d0405f8b2e337200bc0170cc21c7432f8c0b02462de411c8bd1265a4d441838ea31671005e33086ff0cbe302c0918b7911a659a459c8bef0caa5b24573835f002e1f74a98821880b75b6432d835d052a551202bc24b2cd20afa02ac5910289014e28f81d680a3019486e400180ce0002027c18d0001012e0cc8000807f061c000403b85762b3201bc0711da100be089830c805b13740b2401d82c2314c14e824104862b9c48386dd060a0dbc050801d01da2c8caf388ad256619a433581f10fc21f8c3f48801073a041ca0f918115562bb200ec16115ce314c00e8b010cba071ca94865f2d4a234c140966f15d9007657381610ca602d200cc0771602058437f8288802b040cab392a725a254440f88069005900460018b26801f4c848e8829528f60804646400b80960002004c2f90145001e26e8b72800b149403981d6800301b400081ab000e539c00284e92ec2187426a803f0dfe002ca22400180da001c00280010c3a112c12580091f2e0914005c05f000e1354002803f0dfe198405c8da726da19545b34009800a01b4000824b000e112c4d0400180be001c08f819d023a1c3435e800900160fbc28b80110002005426282490c1a043cb598207001d005602f8005018e02e48da40118012002c28b851d00be047c13282a3028240a2005c11d0d7a0674386805f007e047c0058265267e055cb10910b028203e411c921880170044000800b04e247f2005c05f0016001a008c05f0022001a004c05f000e001466e82c1236e0024008d1af02ae002e16f8a728013017c2f885ed000258848dc400780be001c0048061000f00fc00380150016004200ac005049606dc160910c8017062c2c58597009d001e01d800b000e0046002824b007e00ac88696692b560892005c00502ae002c20692eb2096110c4d0400b89a2133c08f826b000a00fc12581532cd20894768836f0b86479a003c0050496170c768911f02924432002c00b000a001c00880f102de51ec4d040118022001c9e180050016017c08f801502d6059c01b812b01de103451e867d005d005600e8011000e0014005805f023e268400a840d005e51ec00c867c805f000410f805b04690076008800727860014005835d06aa1b0c35e819704be2682008c0072786001408f826b040a53cc995815d01364aaa003c00500be002c08f800704d64ccc0008015081a016c1498cdd04de5c12003c0050016000402f811f000e0044087801d165a28ac17b821f0b8a09e200ec00503290046002800b0002062c10d81190d7a4744008819304360014005933b13410046008817511422682008c11f045a087a003c00700be004420680050016005664e89a08023001c002800b01e2130c267803b0022000408f949d165a28ac10f85c304f1004626784c30ba5001e002800b0002017c003801500220a4a00ac01d01e2002c02f800f000a047c26284cb024a00bc8dd8015054a04b408982aa802b0004a4e801505ed00be1ae818b013e046435e971906aa00bc02881e4805f002c02a401d8016017c036800f06ba487c002811f003a062c04f81190d7a5c641aa828d005e2bf40928053034204bc0f28055856e2682029c07900a324bcb42402f8316046435e81ab0b8257342e98b2d088a024a00ec00b00be003c0008007000a047c149801128b246ec2de802f0406065417b80e3002b016c1064011807e04a4137829e801f000408f8239000f408cb0a828f23c10016036800503f600140c5806d00a2112c0088007067e176a003c18b021a))) (q (ReplayFast.packedGroup 6 0x22ac3ea87e901a62f44026865103aa59f200fc0090006009a004c0250042006c00385e9001203b45738305003e2c9c0e380e92bc60da40458aec803f1984afe40098036001c00480250cc21c7437f80010c3a48ac7be801f04720a6c18f4009800e00246028cf30602578c0558c3880130094014801b000e000401f802704f600ac5f283010012166a015c02504f6000430e86cb005e1c04055830121c6578c61440278036001c607807301d2090403d4021804a070c15d801b027e001c013802b004200c436f82592c1615b43ea836906d61ffc0458c27187100c615d813f180a0c041098c2729461ffc5e887d506320904a0f402b800218740e1800700361bfc330922b1efa007c5a98047063d009e01280010c3a001c00d800300421bfc330922b1efa007c5a9809f063d00860e1801b000e303c03980e904820da411c80af1c91001e010801b004e00ac0038ec302f5001e01380010c3a006c7eb80270056008400d8007036900ae013801b048e1b2c15d813f06324af4125802b1ad6465a016c04103ad009e010803b0002187400d802b159e03f459c88a324562d8c0018b6a8043006c01380211d86001e00d8001048e1b2c00381228043009c0018021216e2cda010c5e9004e03fc00080fd004a0964001861d0602578c0108653216e2d2c1538c38804f009c00d8b6b1d86303a013c01b004e1b2c22d8b38804f198400d830504b257f476180fc804b012c00040238c66000200dc14b0036063c0018085177a187418080251782008c85b8b792bc62e0ca0f8241247e1eec3dc887f10060a145cf827b039e26d2012c2b51725008e00d80850caa052c180861d0bd203fc03180219afa36040cd401b8036000430e804b178a2de436e814b06de2e941808069056a01c45de8021170659bca978281296900860a5809f128a49341ee401b82962f140378b78801f04ec00040098e0200ba003c61d02fe0bf486c4001801e0024042824b28f6000432d829500b65b5c052805d2e325b441ff4001801e002412589450002001c00482410062006c71a8159000e00241208031003638d4a7587d32492525c0eb401b80020092007c0070d9600c400482410dfe008c0078705049a201c3ee94eb26a20322007c0230002001c01880090482194c65e801b0fa6003c36e83051c6a49240b18159012a57a412b401b8036008c0108007063e163c5e84023810a08e2010c08504720024120800701a200c437f86cb0fba1c143ea87ff0fa64924042815d00421c8c33f86812381008636e93510245003e3e992490062505400380090482003c39186dd17a6238409b400f8fa6492401894150dfe001c36587dd0e0a1f543ff8681073a051a000c0070062002412080850516060436780010b0a03d4007823901a21f4c92487d7282a017a007c00100360a2c35e800f0011000600d818b000e00c40048241010a00040fb828b0d9e08e401040018516062c0d98181047a0d9464e81e7284e00040624021831603443e992492baa1f5a00dc24b0011001e0048085000e2ef400d836901320a2c35e818104963274b8c822f00a258bc062401b800e00845de40078062001c0a580230069001e00d8031000e4934004824b29ce1bfca2280270cbe016a003d4e700621bfc2e0801b249a219c3ff802d259e001a00dc031010a006c04c8027006b052c18094e70dfe497c33f952916f1009e042809902ba01ac8e0401b8012092c1ae80810012011c1254009806a00e4018801b001201a40ea86dd060a009c18a935104da441201ac0390062006c00486ff29ce0c04046925f056a19fca948034807300e40c0828b02ee00ce01981588073006c01881230d56051a00dc0310072006c37f80850472048c080941f01f900e6018836f0012023401c82b503a900e6018836f006b062c012cc0517de14945fc401b8062008c0a540098036052c00d80090062008e1b78b788013006c00480218516060403480308037006c042823900360da4004828b0d7a06040c580850042567c04f8a3d2e32125c14680250046315485e833f00f1008e101802302661314267964b125e03aa011c28b0302062c04281a101ea51fc2ed8fa50045009611d81c9054a069c03040218036002c004828b0302014c011804f2bc25c94010402398aa098c011803907d60312010c0090036014c005828b0d7a0604027802100fe0094b15962104c6442c01a87172ea100961458181007a01141574021851606041f1802101c2044420580ea80430f8caf0800b009e0a2c0c0818b010e008c010802504c6102401e80eb010658f427a96852e95014e005828b030200c42c18057009e07ec02c80870046098c0328053057600f2032c35f2add015e62a827f02ae015c15f836f0449014e2c1800b0516060402781fb00b2021c0118263007a011609f8fbd1f6209a47e4403d80620074032804521f9006e004828b0d7206040c580850036160c01e826b01f602a201ec00b05161ae40c0818b006244bc036809f047a039c033801d2eae04fc0278fd88037002414586b90302014c00d912f01ce459c13491c08037002c1458181031602140ae820504d60d7401e804f003601e407d902f019a55f200dc7150b0a006a029c00b05161ae40c08031010a00f402795e100da014c03b826b2666450c38a80f50c92046c0f08143055a) (q (ReplayFast.packedGroup 4 0x70c00d80070d960c0414480110496000410e8b6b214e19540538f828003001c180801b0d96006400080a1016a54a42c586510cbe0724005916f00aa010a000c0010c3a2ce400b95868033001c00d84fd2a222f92008c007026a006c7b78cb317ca086c00980a10b2232aa006c0150566002400d80070d960c0414484070022003410d8071195500465b58b4d00222cf445b9370802b000c00a82b30046030c0388074802b000c01182b3002a030c01b40158186001c18090d8802700940174011804a0a9a006c0250479002e01281e88013012400480070036002c00680110112194c14b401197ca09dc03e960a801b04fc1f1800309e2004c00681af19550036038954a8017012400c801100e22c72004c0250012001c180804900e22c7400185830baa162c0064009804a001c0118049003601c402080090006160c2ea858b19c256ac5fc4009980a582c3ea87ff26a20da41b78cf30cde06b2003c005028e05dc000813b005900160038009000a05dc10d8032800b002c00d800902ee058400a80d9000600140ac40158012006c005817702c204fc00386df04b215b4b0592bd0d961c7497c8239008e09d2005c1230013002c0b88021000e006c00485c1003e009c573801d0029009e33086d90bd20d940e4823b0b0a162c26a87210142) (ReplayFast.packedGroup 2 0x800f000a00240038cf7000633ba003c0010012001c00d94e7000a003c00086ff19de302c050836f0b164d4405b88072b4a32ba004c007003600140048001001e537401440098002003c66e85250b2602845f740018012005400086ff0e02004c15e4001801a005401182b30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36978 : (runProg 6 (evenMask 217) (s36978,get4 s36978 0) p36978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h88 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7202,(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z4582 u106 106),(R Z7754 u28 28),(R u71 Z745 71)⟩,⟨Z1794,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1794,Z1794⟩,⟨Z2645,(R Z6737 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z185,Z3833,(R Z7354 u28 28),Z185⟩,⟨Z1023,Z4813,Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z5673 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2882 56),Z6853,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4091,(R Z7502 u28 28),(R u7 Z339 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5006 u50 50) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2089 57),Z5966,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4348 u50 50) u91 91) u114 114),Z7630,(R u44 Z559 44)⟩,⟨Z1582,(R Z5332 u90 90),Z1582,Z1582⟩,⟨(R u126 Z2384 126),(R Z6407 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7245 u88 88),(R u65 Z21 65)⟩,⟨Z784,(R Z4620 u107 107),Z7789,Z784⟩,⟨(R u44 Z1827 44),(R Z5522 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2672 56),Z6776,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z265,Z3877,Z7396,Z265⟩,⟨Z1079,(R Z4861 u106 106),Z1079,Z1079⟩,⟨Z1972,(R Z5712 u106 106),Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4211,(R Z7525 u28 28),(R u65 Z415 65)⟩,⟨Z1360,Z5040,Z1360,Z1360⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨(R Z3232 u64 64),Z6980,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z623,Z4394,Z7673,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6471,Z2425,Z2425⟩,⟨Z3454,(R Z7080 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z7293 u80 80),(R u1 Z37 1)⟩,⟨Z864,(R (R Z4675 u50 50) u114 114),Z864,Z864⟩,⟨Z1851,(R (R Z5576 u50 50) u114 114),Z1851,Z1851⟩,⟨(R u117 Z2758 117),Z6801,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z295,(R Z3992 u91 91),(R (R Z7444 u28 28) u80 80),Z295⟩,⟨(R Z1123 u88 88),Z4888,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2007 71),(R Z5766 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R (R Z4274 u90 90) u106 106),(R Z7568 u28 28),Z460⟩,⟨(R Z1472 u30 30),(R (R Z5241 u50 50) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2257 44),Z6178,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3303 126),Z7004,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,Z4466,(R Z7703 u88 88),Z651⟩,⟨(R u65 Z1692 65),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6562 u28 28),Z2454,Z2454⟩,⟨Z3521,Z7113,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7320,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4774 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z5630,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2830 56),(R Z6830 u88 88),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,(R Z7474 u80 80),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4951 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R (R (R Z5806 u50 50) u107 107) u114 114),Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z6926,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z517,(R Z4319 u91 91),Z7599,Z517⟩,⟨(R u126 Z1541 126),(R (R Z5286 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2320 u46 46),(R Z6329 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,Z7036,Z3355,Z3355⟩⟩,⟨⟨(R Z701 u80 80),Z4527,(R Z7734 u28 28),(R Z701 u80 80)⟩,⟨Z1751,(R Z5441 u91 91),Z1751,Z1751⟩,⟨(R u57 Z2522 57),Z6682,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7207,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4590 u107 107),(R Z7760 u28 28),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),(R Z5493 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2649,Z6745,Z2649,Z2649⟩⟩,⟨⟨(R Z191 u84 84),Z3858,(R Z7360 u28 28),(R Z191 u84 84)⟩,⟨(R Z1047 u53 53),(R (R Z4832 u50 50) u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1953,Z5680,Z1953,Z1953⟩,⟨(R u56 Z2891 56),Z6861,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4099 u50 50) u114 114),Z7507,(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5986 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z6959,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,(R Z4366 u91 91),(R Z7637 u88 88),Z575⟩,⟨Z1594,(R (R Z5343 u90 90) u107 107),Z1594,Z1594⟩,⟨(R Z2396 u106 106),Z6418,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3422,Z7066,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,(R Z7254 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R (R Z4628 u50 50) u114 114),Z7806,(R u1 Z828 1)⟩,⟨Z1831,(R (R Z5536 u50 50) u114 114),Z1831,Z1831⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6783 u28 28) u80 80),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z270,Z3881,(R (R Z7401 u28 28) u80 80),Z270⟩,⟨Z1095,(R Z4867 u106 106),Z1095,Z1095⟩,⟨Z1976,(R (R Z5726 u50 50) u114 114),Z1976,Z1976⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4220 u107 107),(R Z7530 u28 28),(R u65 Z424 65)⟩,⟨Z1439,Z5050,Z1439,Z1439⟩,⟨(R u44 Z2245 44),(R Z6058 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3246,(R Z6987 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z629,Z4423,Z7679,Z629⟩,⟨(R Z1654 u88 88),(R (R Z5380 u90 90) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2430,(R (R Z6494 u28 28) u88 88),Z2430,Z2430⟩,⟨Z3469,Z7088,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7298 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4688 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6807 u88 88),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4010 u106 106),(R (R Z7448 u28 28) u80 80),(R u7 Z304 7)⟩,⟨Z1127,(R Z4922 u91 91),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R (R (R Z5774 u50 50) u106 106) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6912,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z467,(R (R Z4279 u90 90) u107 107),(R Z7582 u88 88),Z467⟩,⟨Z1479,(R (R Z5252 u50 50) u114 114),Z1479,Z1479⟩,⟨(R u44 Z2261 44),Z6202,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4474 u106 106),(R Z7712 u88 88),Z657⟩,⟨(R u65 Z1700 65),(R Z5420 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u44 Z2472 44),Z6610,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3527,(R Z7126 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,Z7330,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),Z4782,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1905 117),Z5637,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,(R Z6834 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z327 71),(R Z4060 u90 90),(R Z7482 u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z4965 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R (R Z5823 u50 50) u114 114),Z2067,Z2067⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4330 u91 91) u106 106),Z7605,(R Z541 u107 107)⟩,⟨Z1553,(R (R Z5301 u50 50) u114 114),Z1553,Z1553⟩,⟨Z2330,(R Z6358 u88 88),Z2330,Z2330⟩,⟨Z3375,Z7040,Z3375,Z3375⟩⟩,⟨⟨Z705,Z4551,(R Z7740 u28 28),Z705⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2613,Z6705,Z2613,Z2613⟩,⟨Z3591,Z7162,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7221,(R u1 Z12 1)⟩,⟨Z773,(R Z4595 u107 107),(R Z7767 u28 28),Z773⟩,⟨Z1819,(R Z5502 u91 91),Z1819,Z1819⟩,⟨Z2660,(R Z6753 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,Z7378,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z4840 u107 107),Z1054,Z1054⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R (R u56 Z2902 56) u64 64),Z6867,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4120,(R Z7514 u88 88),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5021 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6002,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),Z6968,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4379,(R Z7646 u28 28),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1602 u91 91),(R Z5351 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2404,Z6427,Z2404,Z2404⟩,⟨Z3430,(R (R Z7071 u80 80) u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,Z7259,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z4650 u50 50) u114 114),Z7821,(R u65 Z845 65)⟩,⟨(R u44 Z1835 44),(R Z5550 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6791 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z287,Z3885,(R (R Z7413 u28 28) u80 80),Z287⟩,⟨(R Z1102 u30 30),(R Z4871 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5741 u50 50) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4231 u50 50) u114 114),Z7539,(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5209 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2249 44),Z6098,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3258 u125 125),(R Z6993 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z637,(R Z4435 u107 107),(R (R Z7691 u28 28) u88 88),Z637⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2441,(R Z6510 u88 88),Z2441,Z2441⟩,⟨Z3475,Z7093,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7302 u80 80),(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4742 u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1867,(R (R (R Z5611 u50 50) u106 106) u114 114),Z1867,Z1867⟩,⟨Z2772,Z6812,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z308 7),Z4020,(R Z7456 u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z4932,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6918,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4288 u90 90),(R Z7588 u28 28),(R (R Z489 u90 90) u106 106)⟩,⟨Z1490,(R Z5269 u106 106),Z1490,Z1490⟩,⟨(R u44 Z2268 44),Z6247,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3328,Z7022,Z3328,Z3328⟩⟩,⟨⟨Z683,(R (R Z4490 u50 50) u114 114),(R Z7720 u88 88),Z683⟩,⟨Z1706,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1706,Z1706⟩,⟨(R Z2501 u108 108),Z6634,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3534,(R Z7134 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z7336,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),(R Z4798 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1919,Z5646,Z1919,Z1919⟩,⟨(R u117 Z2863 117),(R Z6841 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4071,(R Z7491 u28 28),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R Z4982 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2077 u120 120),(R (R Z5841 u50 50) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3106,(R (R Z6936 u28 28) u80 80),Z3106,Z3106⟩⟩,⟨⟨Z546,(R (R Z4335 u91 91) u107 107),Z7613,Z546⟩,⟨Z1566,(R (R Z5314 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3382,Z7047,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R Z4557 u106 106),(R Z7745 u28 28),(R u7 Z714 7)⟩,⟨Z1776,(R (R Z5471 u91 91) u106 106),Z1776,Z1776⟩,⟨Z2623,(R Z6716 u80 80),Z2623,Z2623⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7238 u28 28) u88 88),(R u1 Z16 1)⟩,⟨Z780,(R Z4602 u107 107),Z7779,Z780⟩,⟨(R u44 Z1823 44),Z5514,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2664,Z6761,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,Z7387,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),Z4852,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R (R Z5697 u50 50) u114 114),Z1966,Z1966⟩,⟨(R u57 Z2936 57),Z6873,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R Z7519 u88 88),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5027 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2196 44),Z6017,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3209 126),Z6973,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4386 u107 107),Z7654,Z599⟩,⟨Z1606,(R (R (R Z5357 u50 50) u90 90) u114 114),Z1606,Z1606⟩,⟨Z2415,(R Z6450 u88 88),Z2415,Z2415⟩,⟨Z3446,(R Z7075 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,Z7275,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4670,Z7834,(R u65 Z853 65)⟩,⟨Z1845,(R (R Z5566 u50 50) u114 114),Z1845,Z1845⟩,⟨(R u117 Z2748 117),Z6797,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z3983,(R Z7428 u80 80),Z291⟩,⟨Z1110,Z4882,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6896,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,(R Z4259 u90 90),Z7555,Z452⟩,⟨Z1464,(R (R (R Z5216 u50 50) u91 91) u114 114),Z1464,Z1464⟩,⟨(R u44 Z2253 44),(R Z6126 u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3291 126),(R Z6998 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z646,(R (R Z4446 u50 50) u114 114),(R (R Z7696 u28 28) u88 88),Z646⟩,⟨(R u1 Z1672 1),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),(R Z6530 u88 88),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3512,Z7102,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,Z7308,(R u65 Z65 65)⟩,⟨(R u20 Z926 20),Z4749,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z5618 u107 107),Z1871,Z1871⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6818 u88 88),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4030,(R Z7462 u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2038 56),(R Z5800 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3029 57),(R Z6922 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,(R Z4311 u90 90),(R Z7592 u28 28),Z493⟩,⟨(R Z1498 u125 125),(R Z5275 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2313,(R Z6294 u80 80),Z2313,Z2313⟩,⟨Z3341,Z7028,Z3341,Z3341⟩⟩,⟨⟨Z695,(R Z4516 u106 106),(R Z7725 u88 88),Z695⟩,⟨(R Z1735 u50 50),(R Z5435 u91 91),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6653,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3568,Z7143,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3828,Z7342,(R u20 Z161 20)⟩,⟨(R u20 Z986 20),(R Z4806 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,(R Z5665 u106 106),Z1931,Z1931⟩,⟨Z2868,(R Z6846 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z335 7),(R Z4083 u106 106),Z7496,(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4991,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2081 u120 120),(R (R Z5862 u50 50) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3120 u108 108),(R Z6940 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z551,(R Z4343 u91 91),Z7621,Z551⟩,⟨Z1577,(R (R (R (R Z5321 u50 50) u90 90) u91 91) u114 114),Z1577,Z1577⟩,⟨(R Z2346 u125 125),Z6394,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7055,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4563 u106 106),(R Z7749 u28 28),(R u7 Z722 7)⟩,⟨Z1789,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),Z1789,Z1789⟩,⟨Z2640,Z6732,Z2640,Z2640⟩,⟨Z3611,(R (R Z7192 u28 28) u80 80),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7203,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4584 u106 106),(R Z7756 u28 28),(R u71 Z746 71)⟩,⟨Z1797,(R Z5486 u91 91),Z1797,Z1797⟩,⟨Z2646,Z6739,Z2646,Z2646⟩⟩,⟨⟨(R Z188 u84 84),Z3837,(R Z7356 u28 28),(R Z188 u84 84)⟩,⟨Z1024,(R (R Z4820 u50 50) u114 114),Z1024,Z1024⟩,⟨(R Z1950 u46 46),(R (R (R Z5674 u50 50) u107 107) u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2884 56),Z6854,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,Z7503,(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5012 u106 106) u107 107),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5970 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6950,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4350 u91 91),Z7631,(R u44 Z561 44)⟩,⟨Z1583,(R (R (R Z5334 u50 50) u90 90) u114 114),Z1583,Z1583⟩,⟨(R u126 Z2388 126),(R Z6409 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7248 u28 28),(R u65 Z22 65)⟩,⟨Z811,Z4623,Z7794,Z811⟩,⟨Z1828,Z5525,Z1828,Z1828⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6779 u80 80),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z267,Z3878,(R Z7398 u80 80),Z267⟩,⟨Z1080,(R (R (R Z4862 u50 50) u106 106) u114 114),Z1080,Z1080⟩,⟨Z1973,(R Z5715 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4215 u106 106),(R Z7526 u28 28),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5042 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,Z6031,Z2215,Z2215⟩,⟨(R Z3233 u64 64),Z6981,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,(R (R Z4399 u50 50) u114 114),Z7675,Z625⟩,⟨Z1633,(R (R Z5375 u90 90) u106 106),Z1633,Z1633⟩,⟨Z2426,Z6482,Z2426,Z2426⟩,⟨Z3455,Z7082,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7294 u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z866 20),(R (R Z4685 u50 50) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1854,Z5580,Z1854,Z1854⟩,⟨(R u117 Z2761 117),Z6803,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z296,Z3995,(R (R Z7445 u28 28) u80 80),Z296⟩,⟨(R Z1124 u88 88),(R (R Z4889 u50 50) u114 114),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2010 71),(R (R (R Z5768 u50 50) u106 106) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z6907 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z461,(R (R Z4275 u90 90) u106 106),Z7572,Z461⟩,⟨Z1473,Z5242,Z1473,Z1473⟩,⟨(R u44 Z2258 44),Z6182,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3306 126),Z7006,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4467,(R Z7705 u88 88),Z652⟩,⟨(R u65 Z1694 65),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2459 44),(R Z6566 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3522,(R (R Z7118 u28 28) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4777,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u117 Z1900 117),(R (R Z5632 u50 50) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2832 56),(R Z6831 u88 88),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4056,(R Z7477 u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z4952 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z5810 u107 107),Z2057,Z2057⟩,⟨(R u121 Z3045 121),Z6927,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z518,(R Z4322 u91 91),Z7600,Z518⟩,⟨(R u126 Z1542 126),(R (R Z5292 u50 50) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2321,(R Z6337 u80 80),Z2321,Z2321⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u80 80),Z4528,(R Z7735 u28 28),(R Z702 u80 80)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R (R Z5448 u50 50) u91 91) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6685,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7210,(R u1 Z9 1)⟩,⟨Z762,(R Z4591 u107 107),(R Z7761 u28 28),Z762⟩,⟨(R Z1816 u107 107),(R (R (R Z5494 u50 50) u91 91) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,(R Z6749 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z192 u84 84),Z3859,Z7364,(R Z192 u84 84)⟩,⟨(R Z1049 u53 53),Z4833,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,(R (R Z5681 u50 50) u114 114),Z1954,Z1954⟩,⟨(R u56 Z2897 56),Z6863,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4100 u50 50) u114 114),Z7510,(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5016 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z5990 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z6961 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z580,(R Z4367 u91 91),(R Z7638 u88 88),Z580⟩,⟨Z1595,(R Z5344 u90 90),Z1595,Z1595⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3424,(R Z7068 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R Z7255 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),Z4646,Z7809,(R u1 Z830 1)⟩,⟨(R u44 Z1832 44),Z5541,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6787 u80 80),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z271,Z3882,(R Z7405 u80 80),Z271⟩,⟨(R Z1097 u30 30),(R Z4868 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R (R Z5732 u50 50) u114 114),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4223,Z7533,(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5195 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2246 44),Z6081,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3254,(R Z6989 u88 88),Z3254,Z3254⟩⟩,⟨⟨Z631,Z4427,(R (R Z7688 u28 28) u88 88),Z631⟩,⟨(R Z1655 u80 80),(R (R Z5381 u90 90) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2431,(R (R Z6495 u28 28) u88 88),Z2431,Z2431⟩,⟨Z3470,Z7089,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z7299 u80 80),(R u1 Z42 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4691 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1863,(R (R Z5602 u50 50) u114 114),Z1863,Z1863⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6808 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4012 u106 106),(R (R Z7450 u28 28) u80 80),(R u7 Z305 7)⟩,⟨(R Z1128 u88 88),Z4924,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2018 71),(R (R (R Z5777 u50 50) u106 106) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6914,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z477,(R (R Z4280 u90 90) u107 107),(R Z7583 u88 88),Z477⟩,⟨Z1484,Z5261,Z1484,Z1484⟩,⟨(R u44 Z2264 44),Z6213,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3321,Z7019,Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z4478 u107 107),(R Z7715 u88 88),Z663⟩,⟨(R u65 Z1701 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6622,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3528,(R Z7128 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R Z7332 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R (R (R Z4793 u50 50) u90 90) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1909 117),(R (R Z5638 u50 50) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2843,(R Z6837 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z328 71),(R Z4063 u91 91),(R Z7486 u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4967,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R (R Z5826 u50 50) u114 114),Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6932 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4331 u91 91) u106 106),Z7606,(R (R Z543 u91 91) u107 107)⟩,⟨Z1554,(R (R Z5302 u50 50) u114 114),Z1554,Z1554⟩,⟨Z2332,(R Z6359 u88 88),Z2332,Z2332⟩,⟨Z3376,Z7041,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4554 u106 106) u107 107),(R Z7741 u28 28),(R u7 Z707 7)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5465 u91 91) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2617,Z6710,Z2617,Z2617⟩,⟨Z3593,Z7164,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7222,(R u1 Z13 1)⟩,⟨Z774,(R Z4596 u107 107),Z7770,Z774⟩,⟨(R u44 Z1820 44),(R Z5508 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2661,(R Z6754 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,Z7380,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),Z4842,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z5692,Z1962,Z1962⟩,⟨(R (R u56 Z2903 56) u64 64),Z6869,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4191 u90 90),(R Z7515 u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5022 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2191 44),Z6006,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3206 126),Z6969,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4382 u106 106),(R Z7647 u28 28),(R Z596 u108 108)⟩,⟨Z1603,(R (R Z5353 u90 90) u106 106),Z1603,Z1603⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨Z3441,(R (R Z7072 u28 28) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7262,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4651 u50 50) u114 114),Z7825,(R u65 Z847 65)⟩,⟨(R u44 Z1836 44),(R (R (R Z5553 u50 50) u107 107) u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6793,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z288,Z3886,(R Z7417 u80 80),Z288⟩,⟨Z1107,(R Z4874 u107 107),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R (R Z5742 u50 50) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4247,Z7541,Z436⟩,⟨Z1447,(R (R Z5212 u91 91) u106 106),Z1447,Z1447⟩,⟨(R u44 Z2250 44),Z6099,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3259 u125 125),(R Z6994 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z638,Z4439,(R (R Z7692 u28 28) u88 88),Z638⟩,⟨Z1659,(R (R Z5385 u90 90) u107 107),Z1659,Z1659⟩,⟨Z2443,(R Z6514 u88 88),Z2443,Z2443⟩,⟨Z3501,(R Z7096 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R Z7304 u80 80),(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4744,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),(R Z5615 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6813,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4022,(R Z7458 u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z4939 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5794 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4291 u50 50) u90 90) u114 114),(R Z7589 u28 28),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5270 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z6271,Z2295,Z2295⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨Z684,Z4506,(R Z7721 u88 88),Z684⟩,⟨Z1712,(R Z5426 u91 91),Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u108 108),Z6641,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3563,(R Z7135 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7337,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R Z4799 u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R Z6842 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4079,Z7493,(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4983,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2078,(R (R Z5842 u50 50) u114 114),Z2078,Z2078⟩,⟨Z3115,(R Z6937 u80 80),Z3115,Z3115⟩⟩,⟨⟨Z547,(R (R Z4336 u91 91) u107 107),Z7615,Z547⟩,⟨Z1569,(R (R Z5316 u90 90) u91 91),Z1569,Z1569⟩,⟨(R Z2342 u125 125),Z6378,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7048,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4559 u106 106),(R Z7746 u28 28),(R u7 Z716 7)⟩,⟨Z1777,(R (R Z5472 u91 91) u106 106),Z1777,Z1777⟩,⟨Z2630,Z6725,Z2630,Z2630⟩,⟨Z3606,Z7182,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7239 u88 88),(R u1 Z18 1)⟩,⟨Z781,(R Z4614 u107 107),Z7782,Z781⟩,⟨Z1824,(R (R Z5515 u50 50) u114 114),Z1824,Z1824⟩,⟨Z2665,(R Z6764 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7389,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R Z4853 u50 50) u114 114),Z1070,Z1070⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u57 Z2937 57),Z6875,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R Z7520 u88 88),(R u1 Z398 1)⟩,⟨Z1353,(R (R Z5030 u50 50) u114 114),Z1353,Z1353⟩,⟨(R u44 Z2197 44),Z6018,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6975,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z609,(R Z4387 u107 107),Z7657,Z609⟩,⟨Z1614,(R Z5358 u90 90),Z1614,Z1614⟩,⟨Z2420,Z6462,Z2420,Z2420⟩,⟨Z3447,(R Z7076 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7278,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4671,Z7846,(R u65 Z854 65)⟩,⟨Z1847,Z5571,Z1847,Z1847⟩,⟨(R u117 Z2749 117),Z6798,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z292,(R Z3986 u90 90),(R (R (R Z7434 u28 28) u80 80) u88 88),Z292⟩,⟨Z1112,(R (R Z4883 u50 50) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,(R Z4260 u90 90),Z7559,Z453⟩,⟨(R Z1469 u30 30),(R Z5225 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2254 44),(R Z6130 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3293 126),(R Z6999 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z647,(R (R Z4447 u50 50) u114 114),(R Z7698 u88 88),Z647⟩,⟨(R u1 Z1674 1),(R Z5395 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,(R Z6538 u28 28),Z2451,Z2451⟩,⟨Z3515,Z7104,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R Z7309 u88 88),(R u65 Z66 65)⟩,⟨Z943,Z4750,Z943,Z943⟩,⟨Z1873,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1873,Z1873⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6823,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R Z7463 u80 80),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),(R Z5801 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3030 57),Z6923,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,(R Z4315 u91 91),(R Z7594 u28 28),Z503⟩,⟨(R u126 Z1530 126),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2316 u46 46),(R (R Z6306 u80 80) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,Z7030,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4519 u107 107),(R Z7726 u88 88),Z696⟩,⟨(R Z1736 u50 50),(R Z5436 u91 91),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6661,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3829,(R Z7347 u88 88),Z163⟩,⟨(R u20 Z989 20),(R (R (R Z4807 u50 50) u91 91) u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1934,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1934,Z1934⟩,⟨Z2869,(R Z6847 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z336 7),(R Z4084 u106 106),Z7498,(R u7 Z336 7)⟩,⟨Z1196,(R Z4992 u106 106),Z1196,Z1196⟩,⟨(R Z2082 u120 120),Z5954,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3121 u108 108),(R Z6941 u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4344 u91 91),Z7622,(R u44 Z553 44)⟩,⟨Z1578,(R (R Z5326 u90 90) u91 91),Z1578,Z1578⟩,⟨(R Z2347 u125 125),Z6398,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7056,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4566 u50 50) u106 106) u114 114),(R Z7751 u28 28),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5476 u91 91) u107 107),Z1790,Z1790⟩,⟨Z2642,(R Z6733 u80 80),Z2642,Z2642⟩,⟨Z3613,(R Z7196 u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R Z7204 u88 88),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4586 u106 106),(R Z7757 u28 28),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z5488 u50 50) u91 91) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2647,Z6742,Z2647,Z2647⟩⟩,⟨⟨Z189,Z3841,(R Z7357 u28 28),Z189⟩,⟨Z1044,Z4825,Z1044,Z1044⟩,⟨Z1951,(R Z5678 u107 107),Z1951,Z1951⟩,⟨(R u56 Z2885 56),Z6856,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4096,Z7504,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5013 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6953,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4352 u91 91),(R (R Z7633 u28 28) u88 88),(R u44 Z564 44)⟩,⟨Z1588,(R Z5339 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2390 126),(R Z6410 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3417,Z7062,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7251 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4624,Z7798,(R u1 Z817 1)⟩,⟨(R u44 Z1829 44),(R (R Z5526 u50 50) u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u20 Z2675 20),(R Z6780 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z268,Z3879,(R Z7399 u80 80),Z268⟩,⟨Z1082,(R Z4863 u106 106),Z1082,Z1082⟩,⟨Z1974,(R Z5718 u107 107),Z1974,Z1974⟩,⟨(R u57 Z2942 57),(R Z6886 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4216 u106 106),(R Z7528 u28 28),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5045 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2243 44),Z6046,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3234 u64 64),(R (R Z6982 u28 28) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z626,(R (R Z4400 u50 50) u114 114),Z7676,Z626⟩,⟨Z1639,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114),Z1639,Z1639⟩,⟨Z2427,Z6490,Z2427,Z2427⟩,⟨Z3456,(R Z7084 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R Z7295 u80 80),(R u1 Z39 1)⟩,⟨Z869,(R (R Z4686 u50 50) u114 114),Z869,Z869⟩,⟨Z1856,Z5586,Z1856,Z1856⟩,⟨(R u117 Z2764 117),Z6804,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z298,Z3996,(R (R Z7446 u28 28) u80 80),Z298⟩,⟨(R Z1125 u88 88),(R (R Z4892 u50 50) u114 114),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2012 71),(R Z5772 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6908,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z462,(R (R Z4276 u90 90) u106 106),(R (R Z7578 u28 28) u88 88),Z462⟩,⟨Z1475,Z5245,Z1475,Z1475⟩,⟨(R u44 Z2259 44),(R Z6190 u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3315 u120 120),Z7010,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z653,Z4469,(R Z7706 u88 88),Z653⟩,⟨(R u65 Z1695 65),(R (R (R Z5407 u50 50) u90 90) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u44 Z2461 44),Z6581,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3524,(R Z7122 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7326,(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4778 u50 50) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1902,Z5633,Z1902,Z1902⟩,⟨(R u56 Z2833 56),(R Z6832 u88 88),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4058 u90 90),(R Z7480 u80 80),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z4953 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R (R Z5817 u50 50) u114 114),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6929,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4327 u91 91),Z7602,Z519⟩,⟨(R u126 Z1546 126),Z5296,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,(R Z6342 u80 80),Z2323,Z2323⟩,⟨Z3372,(R Z7038 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z703,(R (R Z4531 u50 50) u114 114),(R Z7736 u28 28),Z703⟩,⟨(R Z1760 u106 106),(R (R (R Z5458 u50 50) u91 91) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6686,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,Z7160,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7216 u88 88),(R u1 Z10 1)⟩,⟨Z770,(R Z4592 u107 107),(R Z7762 u28 28),Z770⟩,⟨(R Z1817 u107 107),(R (R (R Z5497 u50 50) u91 91) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,Z6750,Z2656,Z2656⟩⟩,⟨⟨Z194,Z3860,Z7365,Z194⟩,⟨Z1051,Z4837,Z1051,Z1051⟩,⟨Z1957,Z5686,Z1957,Z1957⟩,⟨(R (R u56 Z2899 56) u64 64),Z6864,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4116,(R (R Z7512 u28 28) u88 88),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5019 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5994,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6964,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z586,Z4371,(R Z7641 u88 88),Z586⟩,⟨(R Z1600 u91 91),(R (R (R Z5346 u50 50) u90 90) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2402,Z6425,Z2402,Z2402⟩,⟨Z3425,(R Z7069 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7256 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4647,Z7810,(R u65 Z840 65)⟩,⟨(R u44 Z1833 44),(R (R (R Z5545 u50 50) u106 106) u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2700,(R Z6788 u80 80),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3883,(R Z7409 u80 80),Z284⟩,⟨(R Z1098 u30 30),(R Z4869 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6890 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4227,Z7534,(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2247 44),Z6089,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3255,(R Z6990 u88 88),Z3255,Z3255⟩⟩,⟨⟨Z632,(R Z4431 u106 106),(R (R Z7689 u28 28) u88 88),Z632⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5382 u90 90) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,(R Z6502 u88 88),Z2435,Z2435⟩,⟨Z3471,Z7090,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7300 u80 80),(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4734,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1865 u108 108),Z5607,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6810,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4014 u107 107),(R (R Z7451 u28 28) u80 80),(R u7 Z306 7)⟩,⟨Z1129,(R Z4927 u106 106),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R (R Z5778 u50 50) u106 106) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6916,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4283 u90 90),(R Z7585 u88 88),(R Z487 u90 90)⟩,⟨Z1485,(R (R Z5262 u50 50) u114 114),Z1485,Z1485⟩,⟨(R u44 Z2266 44),Z6226,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3323,Z7020,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4483,(R Z7717 u88 88),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6626,Z2482,Z2482⟩,⟨Z3531,(R Z7131 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R Z7333 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),(R Z4794 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1911 117),(R (R Z5641 u50 50) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2851 u53 53),(R Z6839 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4064 u91 91),Z7489,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z4973 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R (R Z5827 u50 50) u114 114),Z2071,Z2071⟩,⟨Z3102,(R Z6933 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4332 u91 91) u106 106),Z7607,(R (R Z544 u91 91) u107 107)⟩,⟨Z1557,Z5306,Z1557,Z1557⟩,⟨Z2334,(R Z6362 u28 28),Z2334,Z2334⟩,⟨Z3378,(R Z7043 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4555 u106 106) u107 107),(R Z7742 u28 28),(R u7 Z710 7)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5466 u91 91) u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2619,Z6713,Z2619,Z2619⟩,⟨Z3594,Z7165,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7224,(R u1 Z14 1)⟩,⟨Z777,(R (R (R Z4598 u50 50) u107 107) u114 114),Z7771,Z777⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨Z2662,Z6758,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7383,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4843 u50 50) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R (R Z5693 u50 50) u114 114),Z1963,Z1963⟩,⟨(R (R u56 Z2904 56) u64 64),Z6871,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4192 u90 90),(R Z7516 u88 88),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5023 u50 50) u107 107) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2193 44),Z6010,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3207 126),Z6970,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4383 u106 106),(R Z7649 u28 28),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1604 u91 91),(R (R Z5354 u90 90) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2412,Z6442,Z2412,Z2412⟩,⟨Z3443,(R Z7073 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7266,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4652 u50 50) u114 114),Z7830,(R u65 Z849 65)⟩,⟨Z1837,(R Z5558 u107 107),Z1837,Z1837⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6795 u88 88),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z289,Z3974,(R Z7418 u80 80),Z289⟩,⟨Z1108,(R Z4875 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4251,Z7547,Z440⟩,⟨Z1459,(R (R Z5213 u91 91) u107 107),Z1459,Z1459⟩,⟨(R u44 Z2251 44),Z6114,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3260 u125 125),(R Z6995 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z641,Z4442,(R (R Z7694 u28 28) u88 88),Z641⟩,⟨(R u1 Z1663 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),(R Z6521 u88 88),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7305 u80 80),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4745 u50 50) u114 114),Z917,Z917⟩,⟨(R Z1869 u108 108),(R Z5616 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6815,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4024,(R Z7459 u80 80),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4940 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R (R (R Z5796 u50 50) u107 107) u114 114),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4292 u50 50) u90 90) u114 114),(R Z7590 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R (R (R Z5271 u50 50) u106 106) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2308,Z6273,Z2308,Z2308⟩,⟨Z3335,Z7025,Z3335,Z3335⟩⟩,⟨⟨Z686,Z4510,(R Z7722 u88 88),Z686⟩,⟨Z1723,(R Z5432 u91 91),Z1723,Z1723⟩,⟨(R (R Z2503 u80 80) u108 108),Z6646,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3564,(R Z7136 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,Z7338,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R Z4800 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1925,(R (R Z5657 u50 50) u114 114),Z1925,Z1925⟩,⟨(R u117 Z2865 117),(R Z6843 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4080,Z7494,(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),(R (R Z4985 u50 50) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2079 u120 120),(R (R Z5855 u50 50) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6938 u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z548,(R Z4339 u91 91),Z7618,Z548⟩,⟨Z1571,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1571,Z1571⟩,⟨(R Z2344 u125 125),Z6382,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7050,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4560 u106 106),(R Z7747 u28 28),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z5473 u91 91) u107 107),Z1787,Z1787⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,⟨Z3608,Z7183,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7242 u88 88),(R u65 Z19 65)⟩,⟨Z782,(R Z4618 u107 107),Z7785,Z782⟩,⟨Z1825,Z5516,Z1825,Z1825⟩,⟨Z2666,Z6765,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,Z7390,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z1969,(R Z5710 u106 106),Z1969,Z1969⟩,⟨(R u57 Z2938 57),Z6876,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4200,(R Z7522 u28 28),(R u1 Z401 1)⟩,⟨Z1355,(R (R Z5036 u50 50) u114 114),Z1355,Z1355⟩,⟨(R u44 Z2198 44),Z6022,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩,⟨⟨Z620,(R Z4388 u107 107),Z7661,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2422,Z6466,Z2422,Z2422⟩,⟨Z3451,(R Z7077 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7281,Z35⟩,⟨(R u65 Z856 65),Z4672,Z7852,(R u65 Z856 65)⟩,⟨Z1848,(R (R Z5572 u50 50) u114 114),Z1848,Z1848⟩,⟨(R u117 Z2755 117),Z6799,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z293,(R Z3988 u90 90),(R (R Z7438 u80 80) u88 88),Z293⟩,⟨Z1119,Z4884,Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6899,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R Z4263 u90 90),Z7564,Z456⟩,⟨(R Z1470 u30 30),(R (R Z5229 u50 50) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2255 44),Z6149,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3294 126),Z7002,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z649,Z4450,(R Z7699 u88 88),Z649⟩,⟨(R u1 Z1675 1),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u107 107),(R Z6542 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z7105,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7310 u28 28),(R u65 Z67 65)⟩,⟨Z956,(R Z4768 u90 90),Z956,Z956⟩,⟨Z1893,(R Z5624 u107 107),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6824,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4046,(R Z7465 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4947 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3031 57),Z6924,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,(R Z4316 u91 91),(R Z7595 u28 28),Z514⟩,⟨(R u126 Z1535 126),(R Z5280 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2318 u46 46),(R (R Z6310 u28 28) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,Z7034,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u80 80),Z4523,(R Z7730 u88 88),(R Z699 u80 80)⟩,⟨(R Z1738 u50 50),(R (R (R Z5437 u50 50) u91 91) u114 114),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2507,Z6666,Z2507,Z2507⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z178,Z3830,(R Z7348 u88 88),Z178⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4811 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1937,(R Z5670 u106 106),Z1937,Z1937⟩,⟨(R Z2876 u120 120),Z6850,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),Z7499,(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R Z4993 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R Z3123 u108 108),(R Z6944 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4346 u50 50) u91 91) u114 114),Z7624,(R u44 Z555 44)⟩,⟨Z1579,(R Z5327 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2377 126),(R Z6405 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3405,(R Z7058 u28 28),Z3405,Z3405⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4567 u50 50) u106 106) u114 114),(R Z7752 u28 28),(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5480 u91 91) u107 107),Z1791,Z1791⟩,⟨Z2643,Z6734,Z2643,Z2643⟩,⟨Z3614,(R Z7197 u80 80),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7205 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4587 u106 106),(R Z7758 u28 28),(R u71 Z749 71)⟩,⟨Z1814,(R Z5492 u91 91),Z1814,Z1814⟩,⟨Z2648,Z6743,Z2648,Z2648⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7359 u28 28),(R Z190 u84 84)⟩,⟨(R Z1046 u53 53),Z4831,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,(R Z5679 u107 107),Z1952,Z1952⟩,⟨(R u56 Z2888 56),Z6858,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4097 u50 50) u114 114),Z7506,(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5014 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),Z6957,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,(R Z4364 u91 91),(R Z7635 u88 88),Z574⟩,⟨Z1589,(R Z5341 u90 90),Z1589,Z1589⟩,⟨(R u126 Z2394 126),(R Z6411 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3420,Z7063,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7252 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z4627 u50 50) u114 114),Z7801,(R u1 Z823 1)⟩,⟨Z1830,Z5530,Z1830,Z1830⟩,⟨(R u56 Z2683 56),(R (R Z6782 u80 80) u88 88),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z269,Z3880,(R (R Z7400 u80 80) u88 88),Z269⟩,⟨Z1088,(R Z4866 u106 106),Z1088,Z1088⟩,⟨Z1975,(R (R (R Z5719 u50 50) u107 107) u114 114),Z1975,Z1975⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4219 u107 107),(R Z7529 u28 28),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5046 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2244 44),Z6050,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3245,(R Z6986 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z628,Z4419,Z7677,Z628⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5377 u90 90) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2429,(R (R Z6493 u28 28) u88 88),Z2429,Z2429⟩,⟨Z3458,(R Z7085 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,(R (R Z7297 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R (R Z4687 u50 50) u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1857,(R (R Z5592 u50 50) u114 114),Z1857,Z1857⟩,⟨(R (R u117 Z2766 117) u125 125),Z6806,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3999,(R (R Z7447 u28 28) u80 80),(R u7 Z302 7)⟩,⟨(R Z1126 u88 88),(R Z4921 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2013 71),(R Z5773 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6911,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z463,(R (R Z4278 u90 90) u107 107),(R Z7581 u88 88),Z463⟩,⟨Z1476,Z5246,Z1476,Z1476⟩,⟨(R u44 Z2260 44),(R Z6194 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨Z654,(R Z4473 u106 106),(R Z7707 u88 88),Z654⟩,⟨(R u65 Z1698 65),(R Z5418 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6602,Z2463,Z2463⟩,⟨Z3525,(R Z7123 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,Z7327,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),Z4779,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1903 117),Z5636,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2834 56),(R Z6833 u88 88),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4059 u90 90),(R Z7481 u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z5821,Z2061,Z2061⟩,⟨(R u121 Z3055 121),Z6930,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4328 u91 91),Z7603,(R Z540 u91 91)⟩,⟨(R Z1547 u90 90),(R (R Z5298 u50 50) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4532 u50 50) u114 114),(R Z7738 u28 28),(R Z704 u80 80)⟩,⟨(R Z1761 u114 114),(R Z5463 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6702,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,Z7161,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7217 u28 28),(R u1 Z11 1)⟩,⟨Z771,(R Z4594 u107 107),(R Z7766 u28 28),Z771⟩,⟨Z1818,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1818,Z1818⟩,⟨Z2658,Z6751,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7377,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4839 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R (R Z5687 u50 50) u114 114),Z1959,Z1959⟩,⟨(R (R u56 Z2900 56) u64 64),Z6866,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4119,(R Z7513 u88 88),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5020 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2151 44),Z5998,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3204 126),Z6965,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4375,(R Z7645 u28 28),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1601 u91 91),(R Z5347 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2403,Z6426,Z2403,Z2403⟩,⟨Z3427,(R Z7070 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7258,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4648,Z7818,(R u65 Z843 65)⟩,⟨Z1834,(R Z5546 u106 106),Z1834,Z1834⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6790 u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z285,Z3884,(R (R Z7412 u80 80) u88 88),Z285⟩,⟨(R Z1100 u30 30),(R (R (R Z4870 u50 50) u107 107) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5738 u50 50) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z6891 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4228,Z7537,(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5202 u50 50) u90 90) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2248 44),Z6097,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3257,(R Z6992 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z635,(R Z4434 u107 107),(R (R Z7690 u28 28) u88 88),Z635⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5383 u90 90) u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2437,(R Z6506 u88 88),Z2437,Z2437⟩,⟨Z3472,Z7092,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7301 u80 80),(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4741 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u108 108),(R Z5610 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6811,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4016 u107 107),(R Z7455 u80 80),(R u7 Z307 7)⟩,⟨(R u7 Z1132 7),(R (R Z4931 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5782 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6917 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z488 u106 106),(R Z4284 u90 90),(R Z7586 u88 88),(R Z488 u106 106)⟩,⟨Z1487,(R (R Z5268 u106 106) u107 107),Z1487,Z1487⟩,⟨(R u44 Z2267 44),Z6245,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3325,Z7021,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4487,(R Z7718 u88 88),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5424 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z6633,Z2488,Z2488⟩,⟨Z3533,(R Z7132 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,Z7334,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),(R Z4797 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1914 117),(R (R Z5642 u50 50) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2862 117),(R Z6840 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,(R Z7490 u88 88),(R u71 Z330 71)⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨Z2074,(R (R Z5838 u50 50) u114 114),Z2074,Z2074⟩,⟨Z3104,(R Z6934 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4334 u91 91) u107 107),Z7612,(R (R Z545 u91 91) u107 107)⟩,⟨Z1560,(R (R Z5313 u90 90) u91 91),Z1560,Z1560⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3380,Z7044,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4556 u106 106) u107 107),(R Z7743 u28 28),(R u7 Z713 7)⟩,⟨Z1765,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1765,Z1765⟩,⟨Z2620,Z6715,Z2620,Z2620⟩,⟨Z3595,Z7166,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7232,(R u1 Z15 1)⟩,⟨Z779,(R (R (R Z4600 u50 50) u107 107) u114 114),Z7776,Z779⟩,⟨Z1822,(R Z5512 u107 107),Z1822,Z1822⟩,⟨Z2663,Z6759,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7386,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R Z4849 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R Z5696 u50 50) u114 114),Z1965,Z1965⟩,⟨(R u57 Z2935 57),Z6872,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4195 u91 91),(R Z7517 u88 88),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5024 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2194 44),Z6011,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3208 126),(R Z6972 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4384 u106 106),(R Z7650 u28 28),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1605 u91 91),(R Z5356 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2413,Z6446,Z2413,Z2413⟩,⟨Z3445,(R Z7074 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7273,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4666,Z7831,(R u65 Z851 65)⟩,⟨(R u44 Z1838 44),(R (R Z5560 u50 50) u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u117 Z2746 117),(R Z6796 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z290,Z3976,(R Z7421 u80 80),Z290⟩,⟨Z1109,Z4876,Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R (R Z4255 u90 90) u91 91),Z7550,Z450⟩,⟨Z1461,(R Z5215 u91 91),Z1461,Z1461⟩,⟨(R u44 Z2252 44),Z6118,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3261 u125 125),(R Z6996 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z644,Z4443,(R (R Z7695 u28 28) u88 88),Z644⟩,⟨(R u1 Z1666 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),(R Z6526 u88 88),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3509,Z7101,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7307,(R u65 Z64 65)⟩,⟨(R u20 Z924 20),Z4746,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1870 u108 108),(R Z5617 u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2792 62),Z6816,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4026 u50 50) u114 114),(R Z7460 u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,(R Z5797 u107 107),Z2032,Z2032⟩,⟨(R u57 Z3022 57),(R Z6921 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4308 u90 90),(R Z7591 u28 28),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R Z5272 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,Z6286,Z2310,Z2310⟩,⟨Z3339,Z7026,Z3339,Z3339⟩⟩,⟨⟨Z687,(R Z4515 u106 106),(R Z7724 u88 88),Z687⟩,⟨Z1734,(R (R Z5434 u91 91) u107 107),Z1734,Z1734⟩,⟨(R Z2504 u80 80),Z6650,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,Z7139,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7340,Z141⟩,⟨(R u20 Z983 20),(R (R Z4803 u91 91) u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1928,(R (R Z5663 u106 106) u107 107),Z1928,Z1928⟩,⟨(R u117 Z2866 117),(R Z6845 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z334,(R Z4082 u106 106),Z7495,Z334⟩,⟨(R u20 Z1193 20),Z4986,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2080 u120 120),(R (R Z5856 u50 50) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,(R Z6939 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u44 Z550 44),(R Z4340 u91 91),Z7620,(R u44 Z550 44)⟩,⟨Z1574,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1574,Z1574⟩,⟨(R Z2345 u125 125),Z6390,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4562 u106 106),(R Z7748 u28 28),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z5474 u91 91) u107 107),Z1788,Z1788⟩,⟨Z2635,Z6731,Z2635,Z2635⟩,⟨Z3609,(R Z7189 u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7243 u88 88),(R u65 Z20 65)⟩,⟨Z783,(R Z4619 u107 107),Z7788,Z783⟩,⟨(R u44 Z1826 44),Z5519,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2671 56),Z6773,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z247,Z3876,Z7391,Z247⟩,⟨Z1077,(R (R Z4859 u106 106) u107 107),Z1077,Z1077⟩,⟨Z1971,(R (R (R Z5711 u50 50) u106 106) u114 114),Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z6881,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z410,Z4203,(R Z7524 u28 28),Z410⟩,⟨Z1358,Z5037,Z1358,Z1358⟩,⟨Z2202,Z6026,Z2202,Z2202⟩,⟨Z3231,Z6979,Z3231,Z3231⟩⟩,⟨⟨Z621,Z4391,Z7667,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5367 u50 50) u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6470,Z2423,Z2423⟩,⟨Z3452,(R Z7079 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7284,(R u1 Z36 1)⟩,⟨Z859,(R (R Z4674 u50 50) u114 114),Z859,Z859⟩,⟨Z1850,(R (R Z5575 u50 50) u114 114),Z1850,Z1850⟩,⟨(R u117 Z2757 117),Z6800,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z294,(R Z3990 u91 91),(R (R Z7439 u80 80) u88 88),Z294⟩,⟨Z1121,Z4887,Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R (R (R Z5762 u50 50) u106 106) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4271 u90 90),(R Z7567 u88 88),Z459⟩,⟨(R Z1471 u30 30),(R Z5238 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2256 44),Z6162,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3302 126),Z7003,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,Z4462,(R Z7700 u88 88),Z650⟩,⟨(R u65 Z1689 65),(R Z5401 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u107 107),(R Z6550 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7314,(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4771,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1894 u53 53),(R (R Z5626 u50 50) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,(R (R Z6829 u28 28) u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4048,(R Z7468 u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4950 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3033 57),Z6925,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z515,(R Z4318 u91 91),(R Z7596 u28 28),Z515⟩,⟨(R u126 Z1536 126),(R Z5283 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2319 u46 46),(R Z6318 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,Z7035,Z3353,Z3353⟩⟩,⟨⟨(R Z700 u80 80),Z4524,(R Z7733 u28 28),(R Z700 u80 80)⟩,⟨Z1739,(R Z5438 u91 91),Z1739,Z1739⟩,⟨(R u57 Z2521 57),Z6677,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7153,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z182,Z3832,(R Z7350 u88 88),Z182⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4812 u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1945 u46 46),(R Z5672 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2879 56),Z6851,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4088 u107 107),(R Z7501 u88 88),(R u7 Z338 7)⟩,⟨(R u20 Z1199 20),(R (R Z4996 u50 50) u114 114),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6947,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z557,(R (R (R Z4347 u50 50) u91 91) u114 114),Z7625,Z557⟩,⟨Z1581,(R (R Z5331 u90 90) u107 107),Z1581,Z1581⟩,⟨(R u126 Z2382 126),(R Z6406 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z742 71),(R Z4570 u106 106),(R Z7753 u28 28),(R u71 Z742 71)⟩,⟨Z1792,(R Z5481 u91 91),Z1792,Z1792⟩,⟨Z2644,Z6735,Z2644,Z2644⟩,⟨Z3615,(R Z7199 u80 80),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36978 ok36978)
