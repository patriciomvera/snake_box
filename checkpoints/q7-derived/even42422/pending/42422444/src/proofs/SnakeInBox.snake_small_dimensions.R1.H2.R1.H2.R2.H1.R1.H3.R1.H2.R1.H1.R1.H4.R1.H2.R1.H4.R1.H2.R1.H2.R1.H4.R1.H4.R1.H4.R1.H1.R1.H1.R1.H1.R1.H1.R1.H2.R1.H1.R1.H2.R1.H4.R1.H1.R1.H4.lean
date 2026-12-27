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
private def s34905 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 747682203089240090) (lf 155653)) (node (lf 999903581552459926) (lf 8486276976612030644248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 102260353220662) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114718439) (lf 1103492970789290026) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803497552822404) (lf 1116978477548142603) (lf 7231916400593078714404) (lf 900803497552822404)) (node (lf 102815948431523) (lf 774704901438930972) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738445) (lf 102260353433658) (lf 14832738445) (lf 14832738445)) (node (lf 2105581) (lf 6125057697579801018376) (lf 2105581) (lf 2105581))) (node (node (lf 9731940489) (lf 123154362794038) (lf 999910180299456586) (lf 9731940489)) (node (lf 4362477613) (lf 9150620974244193681436) (lf 4362477613) (lf 4362477613)) (node (lf 6510256153) (lf 8265123239698251857992) (lf 6510256153) (lf 6510256153)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 9328836692) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211743) (lf 119852807667764) (lf 35738356211743) (lf 35738356211743)) (node (lf 811075) (lf 1103478674856214536) (lf 811075) (lf 811075)) (node (lf 3522881) (lf 6272586620770541846548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3441023) (lf 828753601236353050) (lf 1204359)) (node (lf 3422904355) (lf 918817891968008216) (lf 3422904355) (lf 3422904355)) (node (lf 927851487757353094) (lf 109956934729782) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 134706147819630) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 981879282806915083) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 1035913683047710748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 9150620990736868098106) (lf 14966972619) (lf 14966972619)) (node (lf 141304358887647) (lf 7231916385199915925512) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403111059) (lf 102263910203450) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 94563637575724) (lf 3959840787) (lf 3959840787)) (node (lf 12765696388194831515674) (lf 9150566957436944203852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 891789696731185164) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 123151745466379) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866527) (lf 918839882200645684) (lf 140200551866527) (lf 140200551866527)) (node (lf 13208400242012121219110) (lf 1103473178103300116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391821) (lf 6493992585651732906004) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 83571944095768) (lf 882795691481792544) (lf 2483134469)) (node (lf 434213) (lf 8043645190834743672856) (lf 434213) (lf 434213)) (node (lf 15638012101) (lf 123151745466422) (lf 15638012101) (lf 15638012101)) (node (lf 1859763) (lf 5534689829625983565832) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 9060384820) (lf 1044957170481479718) (lf 253969)) (node (lf 8707655931444491223180) (lf 8264979100320919928860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159128375440) (lf 1144019866924777536) (lf 123159128375440) (lf 123159128375440)) (node (lf 17249018049) (lf 8191246156226359771144) (lf 17249018049) (lf 17249018049))) (node (node (lf 86321931657363) (lf 105562176651328) (lf 86321931657363) (lf 86321931657363)) (node (lf 16644571321) (lf 9371810775139363586092) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 1144037459110920276) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 7305703363693911605260) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 1144034160575987723) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744817) (lf 112155823800372) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 765696607303057434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 1044957169273520148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 85765396856843) (lf 15570763808) (lf 73735)) (node (lf 1035923583015338118) (lf 1116976278525345816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 8043645209526441345082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 136348770959412) (lf 7305793455477668479024) (lf 1433739)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 8043699260418551283784) (lf 5839052823) (lf 5839052823)) (node (lf 3326217) (lf 1044916486805815308) (lf 3326217) (lf 3326217))) (node (node (lf 83573018345606) (lf 109960223178824) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276699) (lf 1116987273641623596) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 9372063002007264231514) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473719) (lf 1044946173620207628) (lf 3473719) (lf 3473719))) (node (node (lf 2214846491) (lf 1144050653250650123) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 136347495612468) (lf 13624713411) (lf 13624713411)) (node (lf 15235375275) (lf 1103486373316771876) (lf 15235375275) (lf 15235375275)) (node (lf 3457383) (lf 7305658333195195957270) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 882790193923620890) (lf 286731)) (node (lf 53330676293661) (lf 864774695634239512) (lf 53330676293661) (lf 53330676293661)) (node (lf 109964384813188) (lf 1144016568389681206) (lf 109964384813188) (lf 109964384813188)) (node (lf 17114718383) (lf 1103512761998884906) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 94561490010123) (lf 8781442902787499622436) (lf 221195)) (node (lf 11745452195) (lf 8486276978811053899804) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1116994970223018042) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 7231862342004387381256) (lf 2007261) (lf 2007261))) (node (node (lf 1187977) (lf 126453166161974) (lf 1044957172092092478) (lf 1187977)) (node (lf 106114751766673) (lf 837764092583641132) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967241) (lf 9150593976835685220424) (lf 8120967241) (lf 8120967241)) (node (lf 3293463) (lf 7231817308207136849932) (lf 3293463) (lf 3293463))) (node (node (lf 101165338640532) (lf 123151745449995) (lf 101165338640532) (lf 101165338640532)) (node (lf 34638576148511) (lf 139646432886836) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859779) (lf 1103490769484300296) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 7305604288900155785236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 828755800259641370) (lf 1335435)) (node (lf 15235063971) (lf 1035911484024471576) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1144024264971190326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 134705745281094) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 1116987273641295883) (lf 1044931881713664038) (lf 112710479126669)) (node (lf 97318390292621) (lf 864776894657511452) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 900825484228100160) (lf 16040845519) (lf 16040845519)) (node (lf 140204310388927) (lf 855785093397463048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 981886979388424203) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1144008871808253996) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 9372062994310682837068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 1044925282898968588) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 136348502523990) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 1008911876090232884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608643239) (lf 134705744871444) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539277) (lf 1044925283435839508) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630814725) (lf 981868290710913048) (lf 792724797103849504) (lf 4630814725)) (node (lf 11544076450) (lf 9371810764144247308312) (lf 11544076450) (lf 11544076450)) (node (lf 1044945627757707400) (lf 1008926169741606966) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 5771788299) (lf 7453340383171314171946) (lf 253963)) (node (lf 1433647) (lf 8043645193033766928412) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1144019866924793920) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 85772108734610) (lf 981890280943468608) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 8043681230626878980140) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1035947767908483158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 999900281742016524) (lf 3440941) (lf 3440941))) (node (node (lf 103914386186389) (lf 1117015861950873696) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 1035940071326974004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16644907238) (lf 134701180551200) (lf 16644907238) (lf 16644907238)) (node (lf 3342687) (lf 738672804677025814) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 837755296490422283) (lf 6272640672762163413028) (lf 1122439)) (node (lf 3288637449) (lf 1035911484024733720) (lf 3288637449) (lf 3288637449)) (node (lf 182524098199564) (lf 7527172404258653405242) (lf 182524098199564) (lf 182524098199564)) (node (lf 136905775456441) (lf 693629111553441800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695879) (lf 105562176487478) (lf 882809992917844030) (lf 1695879)) (node (lf 12819226795) (lf 1035913683047972892) (lf 12819226795) (lf 12819226795)) (node (lf 6510272597) (lf 9371864833728054919240) (lf 6510272597) (lf 6510272597)) (node (lf 3260685) (lf 6051207673089068548108) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 1144024265575612488) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221082) (lf 1144008871808516140) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479582) (lf 9372063008604333998182) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440955) (lf 1071984264059142156) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 702645108377616408) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 129757540335786) (lf 1103503965503078436) (lf 129757540335786) (lf 129757540335786)) (node (lf 3408241) (lf 7010555464011580047382) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 6125057707475405668378) (lf 548899)) (node (lf 87046201075363972919820312) (lf 83568655499288) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 98530627489893313900199942) (lf 105558888153142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3014766) (lf 1103490772168654896) (lf 3014766) (lf 3014766))) (node (node (lf 1269899) (lf 837764098019508268) (lf 127555698196516) (lf 1269899)) (node (lf 1417261) (lf 837755296490618908) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1116994970223034426) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 828753600028393480) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 139647037456438) (lf 1044946177378304068) (lf 1812111379)) (node (lf 864788446912544912) (lf 94563637559340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792315561036808216) (lf 112155958083660) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244315) (lf 1044919785340747788) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 136347495596043) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 102260219002932) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719646969892) (lf 1103512759717183496) (lf 195719646969892) (lf 195719646969892)) (node (lf 3293511) (lf 765693303332274196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 83571943833624) (lf 8781415875692177211418) (lf 1597603)) (node (lf 12013887651) (lf 7379535382582227583000) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1144026463994478646) (lf 4899528713) (lf 4899528713)) (node (lf 2023669) (lf 5460866824533992112136) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 3624304651) (lf 909828290939273254) (lf 112711552835717)) (node (lf 103915728511141) (lf 981870486713974812) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101173961) (lf 9371846814931498893376) (lf 15101173961) (lf 15101173961)) (node (lf 1153061708850118846) (lf 127555697967112) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46731190542357) (lf 1116994971229945914) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 9150422824656682041388) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867210) (lf 136347495612500) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 8191102043237306908684) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539944263818) (lf 139646433148939) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 918844280247222324) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288199) (lf 1103478675795738646) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 8191102047635353419796) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 1035911486239457304) (lf 891806189405683744) (lf 13221568645)) (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 1117015860944044086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 123154362794036) (lf 882806693846089776) (lf 647215)) (node (lf 7449485359) (lf 7527172387765978988572) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8486511185782886891584) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1035933476472012864) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9371846803936382615596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 1144037459110920278) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 7453340366678639755276) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 1144037459110920203) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620096901296) (lf 119852807913524) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16644907208) (lf 134702925594656) (lf 16644907208) (lf 16644907208)) (node (lf 3391845) (lf 891795194289324054) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 85770967351324) (lf 7231871364596804927524) (lf 1122313)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 8265042167208377647162) (lf 14832738507) (lf 14832738507)) (node (lf 1153058410315284664) (lf 747672307484590088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842271574581133446) (lf 9060384822) (lf 891820490707484740) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1008892084881113116) (lf 16040583343) (lf 16040583343)) (node (lf 6510272585) (lf 1035937872303784008) (lf 6510272585) (lf 6510272585)) (node (lf 3244303) (lf 7010438364923710062604) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 1008918473160097803) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 9150620983040286703660) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1103458883646619656) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 6124994653782087483412) (lf 3162431) (lf 3162431))) (node (node (lf 6375596055) (lf 9150287705672744402968) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1144037459110920244) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 792724802137096230) (lf 15906480301) (lf 15906480301)) (node (lf 3506545) (lf 891813891356016662) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 7305649328194964455450) (lf 1204357)) (node (lf 2617548835) (lf 1116976278525083672) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1116998268757737526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3014704) (lf 134703329247300) (lf 3014704) (lf 3014704))) (node (node (lf 42333143932933) (lf 94567328809004) (lf 1044942876695887908) (lf 42333143932933)) (node (lf 26941055082509) (lf 85767544537116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 9371927876426256826426) (lf 1695943) (lf 1695943)) (node (lf 14093884496544902529118) (lf 1044926382142177288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 900822184887795723) (lf 8781560015069509140550) (lf 10134659219)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1117004865827668044) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 765688905285763084) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 119855827861590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 1035930175722176564) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808365639) (lf 882782501033508876) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 882786895388737556) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 837753097467133963) (lf 8191246166121964421146) (lf 1409359877)) (node (lf 29140078338083) (lf 8264979098121896673304) (lf 29140078338083) (lf 29140078338083)) (node (lf 110514274869385) (lf 126450682986550) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 6272523563778688778248) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 105557411659787) (lf 8191210143922015158310) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 7084387479601361141788) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159128408264) (lf 105558888316992) (lf 123159128408264) (lf 123159128408264)) (node (lf 17249067257) (lf 1044939576281907208) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801122309) (lf 900825487650652224) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 864785692227010604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 1117012562409111636) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 1035947767908483083) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 1008916274136809524) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394310) (lf 1103490770423824406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 999900282278887444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 1143997877296545816) (lf 104465953177632) (lf 11074183301)) (node (lf 95668720124038) (lf 83568655761432) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698520779) (lf 1144050653250650166) (lf 14698520779) (lf 14698520779)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 126453166161972) (lf 1071957878195994672) (lf 1302673)) (node (lf 4228243495) (lf 8265042150715703230492) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 9371981922920320254016) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 1144019867529101376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105016045559979) (lf 94563772039212) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862875) (lf 8486511200076538052698) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506485) (lf 8191246158425383026700) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873420) (lf 1117019159478976523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033746499) (lf 139646433132596) (lf 5033746499) (lf 5033746499)) (node (lf 15906463915) (lf 1103478676735262756) (lf 15906463915) (lf 15906463915)) (node (lf 3539301) (lf 7231862349700968775702) (lf 3539301) (lf 3539301)))) (node (node (node (lf 110511187435657) (lf 85771235803164) (lf 7010528450110397169700) (lf 110511187435657)) (node (lf 10994520702001000833034) (lf 9371954879332323426328) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793849485) (lf 918836584202731578) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007707) (lf 882780298318970888) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 5771804683) (lf 909835988728627270) (lf 3288473613)) (node (lf 4362477615) (lf 9150566931048665137180) (lf 4362477615) (lf 4362477615)) (node (lf 5839069209) (lf 1008916274136924232) (lf 5839069209) (lf 5839069209)) (node (lf 3424531) (lf 8781325796003048243212) (lf 3424531) (lf 3424531))) (node (node (lf 1677893641) (lf 1117004867103031372) (lf 1677893641) (lf 1677893641)) (node (lf 12684992669) (lf 109955995058228) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 1103466580228128776) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 7305586274501646270484) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 7379472332187444281368) (lf 14966579355) (lf 14966579355)) (node (lf 5704851525) (lf 864793387331960886) (lf 5704851525) (lf 5704851525)) (node (lf 8523735119) (lf 127554489901094) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 7305793441184017317910) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 765696601867157530) (lf 548869)) (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 112163609419970) (lf 1008908577555300406) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040911055) (lf 909820591472197674) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803498022609030) (lf 1116978478823964700) (lf 7305703376888051138596) (lf 900803498022609030)) (node (lf 11611234467) (lf 7084324429206577840156) (lf 11611234467) (lf 11611234467)) (node (lf 15906480269) (lf 981886979388637242) (lf 15906480269) (lf 15906480269)) (node (lf 2105565) (lf 6272631650169745866760) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 123151745204235) (lf 127556906319946) (lf 11879456909)) (node (lf 532529) (lf 9371981903129110954012) (lf 532529) (lf 532529)) (node (lf 8120868937) (lf 8486484168583169130568) (lf 8120868937) (lf 8120868937)) (node (lf 3211543) (lf 6493947545257412608012) (lf 3211543) (lf 3211543))) (node (node (lf 101715094446217) (lf 119852807913479) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 123151745204276) (lf 69823350956087) (lf 69823350956087)) (node (lf 811043) (lf 134702523547656) (lf 811043) (lf 811043)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3473791) (lf 7305658335394219212826) (lf 1335431)) (node (lf 11208532131) (lf 83568521297944) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 981894675969933366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007715) (lf 134705745215550) (lf 1007715) (lf 1007715))) (node (node (lf 86321394720901) (lf 1008900883591462956) (lf 828759099599880230) (lf 86321394720901)) (node (lf 1351104630041640972) (lf 1116978477548339228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 9371981919621785370682) (lf 16040714443) (lf 16040714443)) (node (lf 141304358887615) (lf 7305703361494888349704) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013723795) (lf 102263641784378) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 94563771793452) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 8486511192379956658252) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 127552744325132) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 123154631229526) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299262110) (lf 105558753935412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13208400238163494748198) (lf 1103475377126588436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440973) (lf 7010501419716539875348) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 83572212531224) (lf 891802890870751264) (lf 4630618117)) (node (lf 3557138469) (lf 8265006119719660945432) (lf 3557138469) (lf 3557138469)) (node (lf 13490495625) (lf 126450683002934) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 5682263782215928414216) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 5637570571) (lf 1071984265803972646) (lf 385041)) (node (lf 8707709976289488486540) (lf 9150422815860589019164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123158994157712) (lf 981890277923536960) (lf 123158994157712) (lf 123158994157712)) (node (lf 17248821441) (lf 1044943974328483848) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321931657349) (lf 105558753935371) (lf 86321931657349) (lf 86321931657349)) (node (lf 16644513944) (lf 7527172396562072010796) (lf 16644513944) (lf 16644513944)) (node (lf 15101304989) (lf 1117019159478976596) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 7453277316283856453644) (lf 3326251) (lf 3326251))) (node (node (lf 1279038238836817932) (lf 1144034161448697946) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 112155958018100) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 101165405528090) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 693636808134836246) (lf 3211615) (lf 3211615)))) (node (node (node (lf 188423) (lf 85771235524636) (lf 891817184522125344) (lf 188423)) (node (lf 3288653861) (lf 1143997876692221976) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 8265006138411358617658) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 7231799291609604079624) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 139646432870411) (lf 8191246178216592326704) (lf 1695883)) (node (lf 12819243183) (lf 85767679016988) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 8265060189303468556360) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 86871620378758) (lf 981894675969933323) (lf 86871620378758) (lf 86871620378758)) (node (lf 105015911211163) (lf 1144008871808499756) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 9150621011627589025888) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 8781559983183671934988) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 139646433148980) (lf 14161584323) (lf 14161584323)) (node (lf 130857723248842) (lf 1103489671851704356) (lf 130857723248842) (lf 130857723248842)) (node (lf 3285391) (lf 8191102048734865047574) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 891797393312579610) (lf 548875)) (node (lf 53330676293657) (lf 900803493190074392) (lf 53330676293657) (lf 53330676293657)) (node (lf 112163408068740) (lf 900825483422728246) (lf 112163408068740) (lf 112163408068740)) (node (lf 140203773452495) (lf 134702523875376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 94561624227851) (lf 855785095276511268) (lf 352267)) (node (lf 12550791339) (lf 9150359765465805717532) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 1144016568389894202) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 7305649318299359805448) (lf 2007229) (lf 2007229))) (node (node (lf 1450129) (lf 136348502523958) (lf 1071984267414585406) (lf 1450129)) (node (lf 864788446912544912) (lf 864785690750517292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510157849) (lf 9371954905720602493000) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 7305604284502109274124) (lf 3326231) (lf 3326231))) (node (node (lf 828746454143238280) (lf 126452897726548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705591) (lf 864793387331960884) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1103492968507588616) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 1044919785877618708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 702645113813434392) (lf 7010528444612839030810) (lf 1597579)) (node (lf 11476983971) (lf 1116976278525100056) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 112155823800374) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 134705745313866) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 855785095410728998) (lf 112711552868493)) (node (lf 130304007577771) (lf 900805692213346332) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214409) (lf 900825484362317888) (lf 13893214409) (lf 13893214409)) (node (lf 140204310257855) (lf 882806691161735176) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 1008908580172857402) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 7084387488397454164012) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 119852807929940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 828753600296828940) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 136347495612427) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287591070) (lf 1035933474257109044) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 135805726957799) (lf 134700240994326) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 6494001592850987663380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 981868290979348504) (lf 101166210138144) (lf 9463472261)) (node (lf 94569074278532) (lf 900803493995544600) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1117012562409111606) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 6493920521460625080328) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 9328836660) (lf 8191210146121038413866) (lf 385035)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8265123235300205346880) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 666609712812425228) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 981890277923356683) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115739) (lf 8265042159511796252716) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 1117012562409111638) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 127555697999884) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186381) (lf 1117015860944044043) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1117004865827602484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638249672) (lf 134701314785312) (lf 15638249672) (lf 15638249672)) (node (lf 3408225) (lf 747680004065984534) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 837755301926486044) (lf 6494001601647080685604) (lf 1237127)) (node (lf 162730942447652) (lf 1116976278525362200) (lf 162730942447652) (lf 162730942447652)) (node (lf 1495237412451287052) (lf 900822185693216826) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 141303956185273) (lf 6051225685288554807304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433759) (lf 105557411676171) (lf 891817192172601406) (lf 1433759)) (node (lf 16040452267) (lf 1116978477548601372) (lf 16040452267) (lf 16040452267)) (node (lf 5839167561) (lf 109956934828104) (lf 5839167561) (lf 5839167561)) (node (lf 3293453) (lf 6272568601973985820684) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1144024265844047944) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844155546) (lf 9150566939844758159404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9371954918371161129118) (lf 134701583917098) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473723) (lf 5682272796012252938260) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 7379400274593406222360) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1144034160575987764) (lf 15235342531) (lf 15235342531)) (node (lf 130857051963562) (lf 134705745002532) (lf 130857051963562) (lf 130857051963562)) (node (lf 3441009) (lf 8191147084731138834454) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 6272631660065350516762) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 981868287690702872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 981890277923356726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963120) (lf 134705745100848) (lf 24696963120) (lf 24696963120))) (node (node (lf 1400971) (lf 864785690750451723) (lf 1071957877390688292) (lf 1400971)) (node (lf 26941055131685) (lf 864776894657495068) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1144016568389910586) (lf 7449731143) (lf 7449731143)) (node (lf 1153055660864929980) (lf 7231871349203642138632) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1812127763) (lf 139646432886795) (lf 1044957172494745668) (lf 1812127763)) (node (lf 105564995960976) (lf 94563771777068) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900401952093700120) (lf 981896874993287244) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 136348770959444) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 102260353220660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 195719646969892) (lf 1103463281961631756) (lf 195719646969892) (lf 195719646969892)) (node (lf 3342663) (lf 792714901499150356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 83572212269080) (lf 7453277323980437848090) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 837753099212242968) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 5772050486) (lf 4899512329) (lf 4899512329)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 102258474123275) (lf 999900283486847014) (lf 112711552966797)) (node (lf 97318390243469) (lf 1035913683047727132) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758963857) (lf 918839882871832640) (lf 13758963857) (lf 13758963857)) (node (lf 1153061708849987774) (lf 1071957875511640072) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 46732801155093) (lf 1116994970222805003) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 9371783753541599313964) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867162) (lf 139646433149012) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 1044926382410612748) (lf 3408169) (lf 3408169))) (node (node (lf 8043618172539877081226) (lf 139647305891926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 109956800512052) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288167) (lf 134702523662358) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227993) (lf 1044926382947483668) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 101166881308704) (lf 10000375941)) (node (lf 6912663591) (lf 9371846792941266337816) (lf 6912663591) (lf 6912663591)) (node (lf 12175256455500754599946) (lf 1144037459110920246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800679) (lf 8191020976244990836744) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 123154631229492) (lf 891813893100847152) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 900805693018800156) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9150593972437638709312) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 1035933474257109003) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957909018) (lf 918828887621337132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 1117019159478976598) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 8191210129628363997196) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 1144037459983581280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 123151745450036) (lf 1597507) (lf 1597507)) (node (lf 16040960227) (lf 134703462531104) (lf 16040960227) (lf 16040960227)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899151881) (lf 85767544340491) (lf 7305658340891777351716) (lf 4899151881)) (node (lf 25841543503907) (lf 9371927857734559154200) (lf 25841543503907) (lf 25841543503907)) (node (lf 15906480331) (lf 8486403096093294919738) (lf 15906480331) (lf 15906480331)) (node (lf 1121531563521933496) (lf 792708304429383688) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187857) (lf 5637586955) (lf 999906881764573252) (lf 1187857)) (node (lf 1450033) (lf 1035913683047989276) (lf 1450033) (lf 1450033)) (node (lf 8120967255) (lf 1117002666804412488) (lf 8120967255) (lf 8120967255)) (node (lf 3260687) (lf 7305586270103599759372) (lf 3260687) (lf 3260687))) (node (node (lf 1677910025) (lf 1035940073541779532) (lf 1677910025) (lf 1677910025)) (node (lf 12685107357) (lf 9372062976718496792620) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 1103463281693196296) (lf 6510338081) (lf 6510338081)) (node (lf 3309887) (lf 6272568606372032331796) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 9371648634557661675544) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1117019159478976564) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 999900282413105174) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 7453223280784909303834) (lf 1335429)) (node (lf 2885984291) (lf 1143997876691959832) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1144019866924613686) (lf 113812943986883) (lf 113812943986883)) (node (lf 1007735) (lf 134703463465030) (lf 1007735) (lf 1007735))) (node (node (lf 42334217805837) (lf 94567060389932) (lf 1044943976207532068) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 85767678754844) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827023) (lf 8486511182484352008250) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529086) (lf 6494019600652427411464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 918836583665713163) (lf 1044957172628963398) (lf 10403094675)) (node (lf 3959857203) (lf 1144008871808237612) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 1144026463994544204) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 101164465258508) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 119852807929867) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117039) (lf 1116994970222805044) (lf 140200686117039) (lf 140200686117039)) (node (lf 65428391780423) (lf 1103490769752735756) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 891794094777696276) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 837753102903230488) (lf 747687700647411744) (lf 2483101701)) (node (lf 3557072931) (lf 8486340027006813945880) (lf 3557072931) (lf 3557072931)) (node (lf 15638012103) (lf 136347495596086) (lf 15638012103) (lf 15638012103)) (node (lf 2023635) (lf 6493884492663606050824) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 109960223064116) (lf 1044939578295173158) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 7379535384781250838556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008919579920498832) (lf 1008911876090396736) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17249067233) (lf 7305793433487435923464) (lf 17249067233) (lf 17249067233))) (node (node (lf 83417800140907063963435012) (lf 900825483422728203) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1144034160575987796) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 8191120057635816423436) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 1035937872303685684) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 134705744887830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 1071957876316946452) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1143997877564981272) (lf 108863999754272) (lf 13221666949)) (node (lf 1035923583015338118) (lf 981868287690965016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 7527136375461634375738) (lf 13893198019) (lf 13893198019)) (node (lf 7986798647) (lf 6124994647185017716744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 136347495333895) (lf 7305766433879904206896) (lf 1433745)) (node (lf 7449468967) (lf 8486403079600620503068) (lf 7449468967) (lf 7449468967)) (node (lf 5839151175) (lf 9372062987713613070400) (lf 5839151175) (lf 5839151175)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 981879282807242796) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 9150593986731289870426) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 1044943974596919308) (lf 3522869) (lf 3522869))) (node (node (lf 8117414155484147122316) (lf 1117019160754192486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644359235) (lf 119852807929908) (lf 6644359235) (lf 6644359235)) (node (lf 16040878283) (lf 792723702625468452) (lf 16040878283) (lf 16040878283)) (node (lf 3359079) (lf 1044925283570057238) (lf 3359079) (lf 3359079)))) (node (node (node (lf 684626317392527492) (lf 981870486713761803) (lf 1044928583044513828) (lf 684626317392527492)) (node (lf 10994520702000933650442) (lf 9371981900930087698456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832738501) (lf 8043699252721969889338) (lf 14832738501) (lf 14832738501)) (node (lf 1007675) (lf 891787497707929608) (lf 1007675) (lf 1007675))) (node (node (lf 2214731785) (lf 9328836662) (lf 999907981276201030) (lf 2214731785)) (node (lf 4362477613) (lf 8486511165991677591580) (lf 4362477613) (lf 4362477613)) (node (lf 8120885273) (lf 1035937872303800392) (lf 8120885273) (lf 8120885273)) (node (lf 3178773) (lf 693631310576697356) (lf 3178773) (lf 3178773))) (node (node (lf 2214797321) (lf 1144026463994478603) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 112155286749236) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 134699301470216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440961) (lf 8191029990041315360788) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 774702704428941336) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 900822184887795766) (lf 5704884293) (lf 5704884293)) (node (lf 8523735087) (lf 101166479269930) (lf 8523735087) (lf 8523735087)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 101165404782618) (lf 155655)) (node (lf 53328528777241) (lf 83566508015640) (lf 53328528777241) (lf 53328528777241)) (node (lf 918844288368394372) (lf 1035930175722176566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911023) (lf 1103503965905731626) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 1144000075715018763) (lf 8191147092427720228900) (lf 1138699)) (node (lf 12550774955) (lf 774704903452196892) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1008908577555513402) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105533) (lf 6493992579054663139336) (lf 2105533) (lf 2105533))) (node (node (lf 1187981) (lf 123154631229494) (lf 1071978769453793374) (lf 1187981)) (node (lf 401425) (lf 9372062967922403770396) (lf 401425) (lf 401425)) (node (lf 5704851481) (lf 9150566955237920948296) (lf 5704851481) (lf 5704851481)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 828746454143238280) (lf 119852807913483) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956063) (lf 126450682740788) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892579) (lf 1103486371437723656) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 7010456383720266088468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3539327) (lf 7453232287984164061210) (lf 1597575)) (node (lf 11476967587) (lf 83568655515672) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 1008916274136809526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007699) (lf 1103490773510832196) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 1008900880973791243) (lf 7305703377987562766374) (lf 95117487743109)) (node (lf 1351106279510409228) (lf 1144000075715215388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 9372062984415078187066) (lf 14966972615) (lf 14966972615)) (node (lf 141304358756543) (lf 8191147077034557440008) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161207443) (lf 102260353220619) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 981879282806997036) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 9150621000632472748108) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 6272631652368769122316) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019871287689390) (lf 105558888153140) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407277777123) (lf 1103478675661520916) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 7305649324896429572116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 83571944112152) (lf 909817289648668704) (lf 2483200005)) (node (lf 3557072901) (lf 8486367048604578218008) (lf 3557072901) (lf 3557072901)) (node (lf 128106595131529) (lf 136347495612470) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108019663920054450) (lf 666607513789169672) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647185) (lf 9328820276) (lf 1044931881982099498) (lf 647185)) (node (lf 8707709974640019669132) (lf 9371783744745506291740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1008911876090413120) (lf 1728595) (lf 1728595)) (node (lf 1157564758855778496) (lf 1071984263790706696) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 702645114753925252) (lf 105562176667712) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136352328261784) (lf 900814489111822380) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832738461) (lf 1144040757645852756) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 1044931879968833548) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305586188) (lf 1035951068658057312) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197695665) (lf 981896874993221684) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 909811795379175450) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277151) (lf 6051225692985136201750) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 85765531074567) (lf 127556100014112) (lf 319495)) (node (lf 2617548809) (lf 981868287690981400) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 8486367067296275890234) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 7305586267904576503816) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 102258474139659) (lf 8781541988576371720240) (lf 1302663)) (node (lf 16040468655) (lf 981870486714220572) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8486421118188385828936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 5682272791614206427148) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 1008916276754251848) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 1035922479141011500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479630) (lf 9371981940512506298464) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359035) (lf 1044957168736649228) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 6346382606463792283672) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1008926169741606964) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248810) (lf 1103490771363348516) (lf 130857723248810) (lf 130857723248810)) (node (lf 3309935) (lf 6494019608349008805910) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 909811792090497050) (lf 286739)) (node (lf 87045020344130017658339344) (lf 918817891967991832) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112163609419908) (lf 918839882200645686) (lf 112163609419908) (lf 112163609419908)) (node (lf 140203773452463) (lf 101166881923120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 94567328563244) (lf 891813892295540772) (lf 614411)) (node (lf 12550758563) (lf 9371720694350722990108) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 1008908577555529786) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 8191093033839028895752) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 136347495350283) (lf 8191246189211708604484) (lf 1204243)) (node (lf 105564995961004) (lf 900814488306352172) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967193) (lf 9150620998433449492552) (lf 8120967193) (lf 8120967193)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395))) (node (node (lf 101165338640520) (lf 126450682986507) (lf 101165338640520) (lf 101165338640520)) (node (lf 69823216705567) (lf 900822184887795764) (lf 69823216705567) (lf 69823216705567)) (node (lf 23891558468) (lf 1103503963624030216) (lf 23891558468) (lf 23891558468)) (node (lf 3227975) (lf 738671705165398036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 702645114081869848) (lf 7305676349792728727578) (lf 1335443)) (node (lf 12013854883) (lf 1143997876691976216) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1008918473160097846) (lf 4899528773) (lf 4899528773)) (node (lf 679987) (lf 134705745477726) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 1144008871808172043) (lf 882806693175001126) (lf 95118293049477)) (node (lf 103915460059301) (lf 85767544553500) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190349) (lf 8043681241621995257920) (lf 15101190349) (lf 15101190349)) (node (lf 140203773386943) (lf 891813890416492552) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 1008908580441292858) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 7379535393577343860780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 123151745466452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7305658327697637818380) (lf 3227943) (lf 3227943))) (node (node (lf 6862900449933387776138) (lf 136348770959446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019321196232862) (lf 1116998268757737524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777095) (lf 1103472078725873686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 828753600833699860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 1008889888475185176) (lf 891803990382395424) (lf 10000343173)) (node (lf 11074289796) (lf 900803494129762328) (lf 11074289796) (lf 11074289796)) (node (lf 50033081294923) (lf 1144034160575987766) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 7010429355525432049672) (lf 8121147495) (lf 8121147495))) (node (node (lf 385031) (lf 119852807651339) (lf 1044942877098541098) (lf 385031)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8486484164185122619456) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 1008911878707740736) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 8486403088396713525292) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 1035951066443415638) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506477) (lf 7231979437793722482700) (lf 3506477) (lf 3506477))) (node (node (lf 121506572230797) (lf 1117015862219309152) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151792) (lf 1144026463994478644) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 136355080093896) (lf 134701985955872) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 101165136347158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 864776894657298443) (lf 828753601907441700) (lf 1368199)) (node (lf 162730271342600) (lf 1143997876692238360) (lf 162730271342600) (lf 162730271342600)) (node (lf 182524098150412) (lf 900822185827434554) (lf 182524098150412) (lf 182524098150412)) (node (lf 1153058410315284712) (lf 8191047997842755108872) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1695903) (lf 109960223064118) (lf 999903583229689918) (lf 1695903)) (node (lf 12819226791) (lf 1144000075715477532) (lf 12819226791) (lf 12819226791)) (node (lf 8120885333) (lf 981894675970031688) (lf 8120885333) (lf 8120885333)) (node (lf 3162383) (lf 6493929530858903093260) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 112155823800331) (lf 1677910037) (lf 1677910037)) (node (lf 846779546229620890) (lf 8486511174787770613804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621381278) (lf 134703328747588) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506491) (lf 675621310113693716) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 702645110525100056) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1035951066443415604) (lf 14161633475) (lf 14161633475)) (node (lf 1941709) (lf 1103512761596231716) (lf 1941709) (lf 1941709)) (node (lf 3457393) (lf 8781442895090918227990) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 6493992588950267789338) (lf 1106053)) (node (lf 87046201075363972785569808) (lf 1008889885857579032) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821732469624815622) (lf 1008911876090232886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 24696963120) (lf 127555160989744) (lf 24696963120) (lf 24696963120))) (node (node (lf 1663115) (lf 918828887084204043) (lf 1044939578160955428) (lf 1663115)) (node (lf 26941055131661) (lf 900805692213329948) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8265123232001670463546) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 7305658325498614562824) (lf 2089087) (lf 2089087))) (node (node (lf 3422740499) (lf 139647305891894) (lf 1071984267817238596) (lf 3422740499)) (node (lf 105564995944592) (lf 981879282806980652) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691900407449786056728) (lf 1008918473160163404) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293467) (lf 738667307118886924) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 139647037456468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 981886979388424244) (lf 106115691405487) (lf 106115691405487)) (node (lf 23891312676) (lf 1103472078054785036) (lf 23891312676) (lf 23891312676)) (node (lf 3162443) (lf 101165002129428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 83571943850008) (lf 999900282681540634) (lf 1089541)) (node (lf 8338730055520019054755) (lf 837753099346460696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 119852807913526) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 630578716770140168) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 102263909990452) (lf 127555698212902) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1116978477548355612) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101173905) (lf 9150503900445091135552) (lf 15101173905) (lf 15101173905)) (node (lf 1153061708313116862) (lf 7305766411889671651336) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 46731190509573) (lf 1116994971498381370) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 1008926169741606996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 7010528436916257636364) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 109956934729780) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608413863) (lf 101165137092630) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 1044931880505704468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 1116976279800709144) (lf 891809487940616224) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 918817892505059352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 1117019159478976566) (lf 13893214411) (lf 13893214411)) (node (lf 8523800663) (lf 1044916486537379848) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 126452897726516) (lf 999900284157935664) (lf 1187979)) (node (lf 4228243499) (lf 900805693153017884) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 9371954901322555981888) (lf 119860928987282) (lf 119860928987282)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 1116998269764829248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 918828887755554860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658223678075989245982) (lf 1144040757645852758) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424565) (lf 7305793435686459179020) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 1117019159478976519) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 126450682986548) (lf 4765294659) (lf 4765294659)) (node (lf 16040960203) (lf 16443572256) (lf 16040960203) (lf 16040960203)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235786780) (lf 8191102056431446442020) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8486511163792654336024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 9150485882748046737466) (lf 13758980237) (lf 13758980237)) (node (lf 1153058410180968632) (lf 101164196823048) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1140957193) (lf 9328820278) (lf 127556503666756) (lf 1140957193)) (node (lf 35737416622125) (lf 1116978477548617756) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272537) (lf 1144024264971288648) (lf 6510272537) (lf 6510272537)) (node (lf 3293455) (lf 7453160222693544607756) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 1035940071326973963) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 102258474139700) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 666607519896076296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 774702702281457688) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1144040757645852724) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735143) (lf 101166210834470) (lf 8523735143) (lf 8523735143)) (node (lf 3359091) (lf 7305766419586253045782) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1044925283838492698) (lf 1597573)) (node (lf 6644080675) (lf 837753097467379736) (lf 6644080675) (lf 6644080675)) (node (lf 127007083520195) (lf 918844280247222326) (lf 127007083520195) (lf 127007083520195)) (node (lf 974947) (lf 16443572408) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 94563771711499) (lf 1044957170347261988) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 981870486713958428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1958095) (lf 9150593969139103825978) (lf 1958095) (lf 1958095)) (node (lf 14093884496544902398014) (lf 828759097586614280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 102263641767994) (lf 8781650087062056714310) (lf 12013707411)) (node (lf 3959873587) (lf 837764092583657516) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 1008918473160179788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 855760899175350284) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 119856096297046) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 1144016568389681204) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808136231) (lf 909804098797781004) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 127553281196052) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 864774695634010123) (lf 765702099425329184) (lf 4630585349)) (node (lf 3557138469) (lf 9150422813661565763608) (lf 3557138469) (lf 3557138469)) (node (lf 13490512009) (lf 139646433132598) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 7231754255613330292744) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 112155286732811) (lf 7305793449980110340134) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 837755298369716252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113263389507728) (lf 1035933474257272896) (lf 113263389507728) (lf 113263389507728)) (node (lf 17249067201) (lf 8191237149027105013768) (lf 17249067201) (lf 17249067201))) (node (node (lf 83418980732527781374738436) (lf 900825487919087680) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184537) (lf 8486367059599694495788) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853197) (lf 1035951066443415636) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 1044928581433901068) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1117002666804314164) (lf 106115691389105) (lf 106115691389105)) (node (lf 8781695141208057757862) (lf 134700509429786) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 7305793440084505690132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 111063023042592) (lf 13221798021)) (node (lf 126455045701766) (lf 1008889885857841176) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698537163) (lf 864793388674187322) (lf 14698537163) (lf 14698537163)) (node (lf 7986667575) (lf 6493929528659879837704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 136348502523956) (lf 7453340386469849055280) (lf 1695889)) (node (lf 7449600047) (lf 9150485866255372320796) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 918844280784126024) (lf 6376054855) (lf 6376054855)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 109956800512007) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399648923) (lf 1008900880974118956) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862863) (lf 9150621008329054142554) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359031) (lf 8781541968785162420236) (lf 3359031) (lf 3359031))) (node (node (lf 990895282651824268) (lf 1144040757645852683) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6644392003) (lf 123151745466420) (lf 6644392003) (lf 6644392003)) (node (lf 16040878251) (lf 134702523777060) (lf 16040878251) (lf 16040878251)) (node (lf 3408231) (lf 6494001593950499291158) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7379382255801213173892) (lf 1008892084880637963) (lf 828759099465662500) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 9372062965723380514840) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480325) (lf 9150503897146556252218) (lf 15906480325) (lf 15906480325)) (node (lf 3113082) (lf 999873890375434248) (lf 3113082) (lf 3113082))) (node (node (lf 3288473609) (lf 119852807667723) (lf 127556637884486) (lf 3288473609)) (node (lf 401453) (lf 9150593952646429409308) (lf 401453) (lf 401453)) (node (lf 6510256201) (lf 1117002666804428872) (lf 6510256201) (lf 6510256201)) (node (lf 3195157) (lf 6051225687487578062860) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 9060401236) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 5637586996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 6051225691885624573972) (lf 3473729) (lf 3473729))) (node (node (lf 14966579351) (lf 774702704563159064) (lf 14966579351) (lf 14966579351)) (node (lf 5704818693) (lf 918836583665713206) (lf 5704818693) (lf 5704818693)) (node (lf 69826438291535) (lf 1103489672254357546) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 8781541974282720559126) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 855768595756744730) (lf 155659)) (node (lf 53328528777233) (lf 837753097467363352) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 1116994970222805046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114718415) (lf 134705745051690) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 1144000076588236828) (lf 1044931881579446308) (lf 106507)) (node (lf 102816082649251) (lf 8043555121041219354652) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 1035930175722389562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 126452897726518) (lf 1044942878440718398) (lf 11879456905)) (node (lf 106114751783085) (lf 94561624293420) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868889) (lf 9371927884122838220872) (lf 8120868889) (lf 8120868889)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 84122707067016) (lf 123154362794068) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576148527) (lf 136347495350324) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1103489669972656136) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7231817312605183361044) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 85771235328007) (lf 6494019610548032061466) (lf 1204363)) (node (lf 12013838499) (lf 1008889885857595416) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 1117002666804314166) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007667) (lf 134705745264708) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 8191147093527231856678) (lf 95118293082253)) (node (lf 97318390292645) (lf 837755296490635292) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7527172407557188288576) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388959) (lf 1044931879700398088) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013756563) (lf 102263910219834) (lf 12013756563) (lf 12013756563)) (node (lf 102266595197074) (lf 1116987273641377836) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733373595) (lf 9371981929517390020684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 7010501415318493364236) (lf 3211553) (lf 3211553))) (node (node (lf 102815008776339) (lf 126450683002891) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019871287689374) (lf 981890277923356724) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 128108608643271) (lf 134702523645972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 8191093040436098662420) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 83572212547608) (lf 127554354970656) (lf 4630683653)) (node (lf 94569074278532) (lf 9150449835259330035736) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 139646433148982) (lf 15638012041) (lf 15638012041)) (node (lf 2040053) (lf 6051198663690790535176) (lf 2040053) (lf 2040053))) (node (node (lf 90119) (lf 9060401204) (lf 127555698245674) (lf 90119)) (node (lf 8707709976289488437388) (lf 7379562406379015110684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1035933474257289280) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 702645114753925252) (lf 105558888153099) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136352328261784) (lf 900814489246040108) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 1144050653250650196) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 891813890684928012) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 1035951066443415563) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 1008918473160097844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136355080093896) (lf 134705744920602) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 7305604289999667413014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 85771235541020) (lf 891820483057057824) (lf 581639)) (node (lf 3288653833) (lf 1008889885857857560) (lf 3288653833) (lf 3288653833)) (node (lf 182524098199620) (lf 9150449853951027707962) (lf 182524098199620) (lf 182524098199620)) (node (lf 25233924214) (lf 8191029983444245594120) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 102263909990454) (lf 1071984266475061296) (lf 1433735)) (node (lf 11745452199) (lf 1008892084881096732) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 9150503904843137646664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244301) (lf 675616912067182604) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 1117002667811340360) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 1116987273641639980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008928926708908190) (lf 9372063005305799114848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 8781650055176219508748) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 702645108243398680) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 130857723052202) (lf 1103492970386636836) (lf 130857723052202) (lf 130857723052202)) (node (lf 3375473) (lf 828759098526138390) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 127553683849242) (lf 548883)) (node (lf 87046200935750735069642768) (lf 83568521281560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 105558753935414) (lf 1630279) (lf 1630279)) (node (lf 1144045712428351662) (lf 1103489672657010736) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 837764092583575563) (lf 999900283352629284) (lf 1155211)) (node (lf 6862972516324592599178) (lf 85765531271196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1035930175722405946) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 1044925282630533128) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 136348770959414) (lf 1044943978355015748) (lf 1543675923)) (node (lf 97318457409680) (lf 918828887084269612) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120770585) (lf 9372062992111659581512) (lf 8120770585) (lf 8120770585)) (node (lf 3195163) (lf 8191048000041778364428) (lf 3195163) (lf 3195163))) (node (node (lf 101165338624136) (lf 136348502523988) (lf 101165338624136) (lf 101165338624136)) (node (lf 96111964126363120197550110) (lf 918836583665713204) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 23891558436) (lf 134705744773128) (lf 23891558436) (lf 23891558436)) (node (lf 3260743) (lf 747678904554356756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 774702701744422923) (lf 7453250302382673575962) (lf 1597587)) (node (lf 15235080355) (lf 7084387477402337886232) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1035940071326974006) (lf 40136939708425) (lf 40136939708425)) (node (lf 13651140118577370775602) (lf 134706148212846) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 112710479093893) (lf 9060139060) (lf 891813892429758502) (lf 112710479093893)) (node (lf 95119232770189) (lf 85767678771228) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101190345) (lf 8265042170506912530496) (lf 15101190345) (lf 15101190345)) (node (lf 1153061708850118878) (lf 999900281473581064) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 29139004497941) (lf 1035930175722176523) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347742228) (lf 8043618180232095678508) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 126450683002964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7453232280287582666764) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 139647037456470) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1144019866924613684) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 1103473178237517846) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 7010510426915794632724) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 1008889888743620632) (lf 127554489204768) (lf 11074084997)) (node (lf 11544076420) (lf 8043681219631762702360) (lf 11544076420) (lf 11544076420)) (node (lf 99739700883462732043010058) (lf 1035951066443415606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 119856096297012) (lf 855785096081817648) (lf 647199)) (node (lf 4228259887) (lf 9371810766343270563868) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 9150566950839874437184) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 85772108734596) (lf 1008911876090232843) (lf 85772108734596) (lf 85772108734596)) (node (lf 32439015923739) (lf 9150485875051465343020) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 1117015860944044118) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 7305766414088694906892) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 1144037459715145824) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119024) (lf 5772050484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136355080093896) (lf 16443179040) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375461) (lf 855766396733489174) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 918820090991050763) (lf 7010510435711887654948) (lf 1630343)) (node (lf 162730942431240) (lf 8265123213309972791320) (lf 162730942431240) (lf 162730942431240)) (node (lf 13758980293) (lf 8043681238323460374586) (lf 13758980293) (lf 13758980293)) (node (lf 9445854497302812360888) (lf 738665108095631368) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695919) (lf 112159514787894) (lf 1071961177267748926) (lf 1695919)) (node (lf 16040452263) (lf 981870486714236956) (lf 16040452263) (lf 16040452263)) (node (lf 5839167513) (lf 1008916274136907848) (lf 5839167513) (lf 5839167513)) (node (lf 3211535) (lf 828744804203675660) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 981896874993221643) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559227) (lf 9150593961442522431532) (lf 12953559227) (lf 12953559227)) (node (lf 1144036915530023070) (lf 16443572347) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522875) (lf 6051207677487115059220) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 8486204919017992585240) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1117015860944044084) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 1103478676869480486) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 828752501724708890) (lf 1138821)) (node (lf 1335331) (lf 1035911484024455192) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1035933474257109046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963120) (lf 1103512762401538096) (lf 24696963120) (lf 24696963120))) (node (node (lf 1155085) (lf 94563637493771) (lf 7305793448880598712356) (lf 1155085)) (node (lf 24741897609229) (lf 918820090991247388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 9150566947541339553850) (lf 1695947) (lf 1695947)) (node (lf 69826438225983) (lf 8191102041038283653128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 82814444134824463330082835) (lf 864793387331960843) (lf 8191264204709729747014) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 1008900880973856812) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1035940071327039564) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 747674506507845644) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 139646433132555) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 1008908577555300404) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 1103475376589717516) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 855765297221861396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 83572212285464) (lf 1044942876024799258) (lf 872488965)) (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 123151745450038) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007219) (lf 6051162634893771505672) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 105562176487476) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1144000075715231772) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141137) (lf 9371864829330008408128) (lf 15101141137) (lf 15101141137)) (node (lf 1148553160883421374) (lf 8191210127429340741640) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801187861) (lf 1144016568389681163) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 864785692092792876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 1035947767908483156) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522857) (lf 7305676342096147333132) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 981894675969933364) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 1103489670912180246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 855785094202769428) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1143997876691730439) (lf 127555160375328) (lf 13221601413)) (node (lf 127005338427555) (lf 9150503878454858579992) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1144040757645852726) (lf 13758980291) (lf 13758980291)) (node (lf 8523800631) (lf 675614713043927048) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 126450682724363) (lf 127555698294832) (lf 1187975)) (node (lf 7449468971) (lf 8043681221830785957916) (lf 7449468971) (lf 7449468971)) (node (lf 5704818709) (lf 9150620994035402981440) (lf 5704818709) (lf 5704818709)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 1116998268757737483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 9150503889449974857772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 1144050653250650198) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 7453376395475658784780) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873428) (lf 1117019160485757030) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033730115) (lf 136347495596084) (lf 5033730115) (lf 5033730115)) (node (lf 16040960171) (lf 1103473179177041956) (lf 16040960171) (lf 16040960171)) (node (lf 3506533) (lf 6493992586751244533782) (lf 3506533) (lf 3506533)))) (node (node (node (lf 110511187370117) (lf 85767678558219) (lf 1044926384021225508) (lf 110511187370117)) (node (lf 10994466657705893576714) (lf 9150593950447406153752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 9371846811632964010042) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 855758700152094728) (lf 1040507) (lf 1040507))) (node (node (lf 2214731789) (lf 9060401206) (lf 1071964475802632260) (lf 2214731789)) (node (lf 4362477615) (lf 1144000075715493916) (lf 4362477615) (lf 4362477615)) (node (lf 8120885321) (lf 981894675970048072) (lf 8120885321) (lf 8120885321)) (node (lf 3326223) (lf 8191029985643268849676) (lf 3326223) (lf 3326223))) (node (node (lf 2214797333) (lf 1117004865827602443) (lf 2214797333) (lf 2214797333)) (node (lf 12953559197) (lf 105557411676212) (lf 12953559197) (lf 12953559197)) (node (lf 15101321437) (lf 1103464381204840456) (lf 15101321437) (lf 15101321437)) (node (lf 3375425) (lf 7010438369321756573716) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 774702702415675416) (lf 12819095707) (lf 12819095707)) (node (lf 5167980613) (lf 1144050653250650164) (lf 5167980613) (lf 5167980613)) (node (lf 7449927759) (lf 134705745018918) (lf 7449927759) (lf 7449927759)) (node (lf 3391859) (lf 8191210135125922136086) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 6272640667264605274138) (lf 1138823)) (node (lf 2886000675) (lf 864774695634255896) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 109956800512054) (lf 127007486189767) (lf 127007486189767)) (node (lf 974931) (lf 15570763899) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 94567328825388) (lf 1071984265669754916) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 1008892084880834588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 9371954898024021098554) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544365527102) (lf 7010555456314998652936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 102260219002891) (lf 1071984269562069086) (lf 14161191059)) (node (lf 3959840803) (lf 864785690750533676) (lf 3959840803) (lf 3959840803)) (node (lf 12765696389844702937114) (lf 1035940071327055948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473693) (lf 882782497342226444) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 123154362794070) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866543) (lf 900825483422728244) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400242012121219142) (lf 1071933685383413772) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375437) (lf 6125057704176870785044) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 900803497418096664) (lf 792723697592205344) (lf 1409392645)) (node (lf 368677) (lf 9371783742546483036184) (lf 368677) (lf 368677)) (node (lf 128106595147913) (lf 119852807929910) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 1044912088490803208) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 5637570567) (lf 8191246172719034187814) (lf 139275)) (node (lf 8707709976289488486564) (lf 8043618171436002656284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159128408208) (lf 1116998268757901376) (lf 123159128408208) (lf 123159128408208)) (node (lf 17249018081) (lf 1044942874816839688) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980840614172431630340) (lf 918839882200645643) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886417560) (lf 9150449846254446313516) (lf 12886417560) (lf 12886417560)) (node (lf 14832853149) (lf 1117015860944044116) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 8781415867995595816972) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 1144034161180262490) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744825) (lf 1144024264971190324) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 1103472078994309146) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 8191246162823429537812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 85770967089180) (lf 122058139484192) (lf 1105927)) (node (lf 126455515504774) (lf 1035911484024717336) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698504387) (lf 864793388808405050) (lf 14698504387) (lf 14698504387)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 136347495333899) (lf 1044939578966261808) (lf 1302667)) (node (lf 11879702699) (lf 9371846795140289593372) (lf 11879702699) (lf 11879702699)) (node (lf 6376054807) (lf 918844280918343752) (lf 6376054807) (lf 6376054807)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 711652314142883974) (lf 109960223162440) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276715) (lf 1035922479140995116) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862815) (lf 9371981937213971415130) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424567) (lf 8191264172823892541452) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1144050653854679160) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 126450683002932) (lf 13356277955) (lf 13356277955)) (node (lf 16040681643) (lf 101166076616740) (lf 16040681643) (lf 16040681643)) (node (lf 3424615) (lf 828753600967917590) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900799099506311300) (lf 1035913683047514123) (lf 7010555471708161441828) (lf 900799099506311300)) (node (lf 11745468587) (lf 774704901304713244) (lf 11745468587) (lf 11745468587)) (node (lf 13758931085) (lf 9371864826031473524794) (lf 13758931085) (lf 13758931085)) (node (lf 2105589) (lf 127552475889672) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 119856096297014) (lf 1071965575314260038) (lf 3288604689)) (node (lf 35737416605713) (lf 9371954881531346681884) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967253) (lf 1144024264971305032) (lf 8120967253) (lf 8120967253)) (node (lf 3227925) (lf 6125012663782550487052) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 5772050443) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956091) (lf 5771804724) (lf 69823350956091) (lf 69823350956091)) (node (lf 843875) (lf 1103473177297993736) (lf 843875) (lf 843875)) (node (lf 3506497) (lf 6125012668180596998164) (lf 3506497) (lf 3506497))) (node (node (lf 14966841503) (lf 8264916047727113371672) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 102260219002934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503584176538181550126) (lf 1103490771766001706) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 738675003700281370) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p34905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1e1e78685078d1e763ba879ca327013c8c9407b809a01ea386c8090e190966036802d04b14a8e16292a182060c4a94fc02f08154a7604881f925254a6e1209138a39701b48e552998062102a94bc0d901ba15ba39dc73b04f5455602891548de701a4027807e81a71bcc069529582161264078529382164a4624d80f0a51f00b40118164a3f747ec0504ab9954e0e0c55c407b82fa01ea946c2e506254a2e17183aca5130ec4106528781164832942c7890db11fce3f987830f020eda941c70f0f154a06036843b0b6a109a93fc463097949f691c8212a4f70f642295279821649da3cbc78b10161e5a93bc09305be03c293ac6970aa947ae06991eb02ad49ce081927180da0b84078526983d60224934526f81ba49b6077830ea4d7126c2b7526982260cd4906526780da165c12e425f80da097a932c0370141498e06e83128def1bdc06952618232053292fc0d901d60c3a92ec34b22791bb637680d28fef20443fb862ea3ab034c8ea8212a4b70a4418552598e0a1c428ecc01301a6476436447418f8e1d0292bc06b03fa057a3c3c7fb0f0d495611282c2a4a704640ae416180d605823c9c7750f2549461de8312a49f04640a551fba3f6034a926c225048d1bbe37780d2a497040c185524980c203d404e8075248f1b7437352458226055213ac34d04e9490e26585490a39488e0369222a4830b8c1d4523781d648da91fc08b04e948f617d83b6a477207c3b3c8110ecd48e638287288e7f1f8c39f523781b20c4a210c06f09320f7c210523580b2052a919c7410f8e1baa918c2e106254806047810305664802917c8010ef548b61708258a457199c914c67d0ffe204440752278eae1cd63f78734a44b01ac08c8160a4470b848e552218c96199a90fc81f0f7320443dc521d887612f290dc3030765200640188008deb1bd4069521986360caa34ec6550a9a1a7290bc31b0651485618e838b06a51bf637e880b0db5484e24e80f0a41712a42b551f9820247e20aec06b03f60572397c31b241517f603286f30e5e034c2fe8254a42309dc39dc0d323b21cea39cc8090e711cb63fd872ca41f1ca436ec7fb0db9483603180d323d6056a905c32923660d4a3b2c81d0ec948261949207a382199a372c80b0dc944f6317867d227a1fd2902c6d70d39470e36b91c2a40744a43e746cf8c5e1b3c3e7520180aa02d28ffc80b0e7547f60f081b901a6027c8fdc6ed10121b8a8fcc08f009602d2378c6f101a547de06984130de21e363fd878ca3eb0f642728418a3e7044c8f451f1809e45aa8f7c095092e03c28f6d1eb01a547a68f480d28e0b1fec38251eb8e0a1fec37851e98de616c40aa470190121c028e7c0d3239e1b628f3c2ed23cb01b412c51e38fc61c4a8f0c7890e49477e17683aca3bb01a403d470f90161c3a8edc4a10add1e264048788a3b3202c37751d78e4a083a8ead1cf0e4906c604881b08e0f1c1c3f1872ea3a71c0440486d8a3a31c9c398c80b0df91b3e40e87f4849f1b3c39842498492006c12741b3812204840d951cf90121bb28e6c06d05da472e1118258810301a404047ed8c261b4e36987eca39301bc1ef8424a2b301448ac481b8d361b5e40d86d7101b203433e512b820e0c3a3b1c09103650e9e325912a874b0e9c07583a48dab1b543b151b3a3661d928e3c22d045e19128d0c377234147160c981bea387192c8db51c18ffe1d4e40887528da32004368877b076546fe17983b28f9703bc2b645758cfa15d43e5880ea37b45dc01951bb8cae1a723bbc7770ebb20743ae51b9860645323e5c8110f9546de33b869c8eab1d541da86d10ef546d640d91b3903a1d428d8c32b22f319f48bc8754a35f054c19c47f98ff218ba3d5c8030f551ede3db881d0e3146b632f86b0a3571efc3e6876ca35320743db51a78a3a18bc3dd88030ff1469638e91a390061d528d0c545015207628a2c6332289467e1bb8692a33b0ba414744c38cee1a64308881b103a1f9a25cc4b901ba130a8cdc6b90cdd466632b8383066d465e00c802f080946561cc8368a32701a4083807aa2b70f9c8ad46758d7e19d28c8c145005a09328c7c37106d9463606c80dd0acd462e8b986728ee320243b851898d7a461e1ba8692a30b01bc21051838f1e16c63f187068b4f169c2d88644a30307f40b2517f81c603a4019517d8b2a45ee33e87d322f3200c4095177844e08a4322517580de127c21051738cbe15928b8c06f0cda19842144fbf895203c208fc11f09a93dee7bd84e11f7d45be3308672a2db00bc0a6516b80d2111c03f51698be21a4a8b3c6470ce94596323865f0ce1458e24d84c0a2c301a4083807ea2bf197c33185c6a2bb0b94307515b812a127c23051538af215dc3494569812a0f848a945658ad203b42b2514f8932453a8acc0690212110c03f515780d2126421e8422a2ab01a4084844300f9454e237849708c1454624c843d0841453e21e84c0a29b19f41d9880f10221de28a5c5f10c6a45262a283790d25451e31a914586ee450e2a28692a283146c89fc67d0f6e44f640e880ca27708ac14751398cce163c89bc7ff0fa320443e85135853a44ce33e874b0fde2052898c635225f17c42a08692a25b12bc25b80f0a257199c34d87fd2253207440d512786021862892c67b063a0df41a8426184560b9c130512386020a72890c25304d5) (ReplayFast.packedGroup 6 0x4dce044808d0a7e15144c689b912ea4d7c9b493718f4a1ef29b7c67b26c60224046808b25b20d541bd86b30df220342a387a52352147c4dc936da6d214f44ba536b86360d5a9b3d36726d217b44ba5369811a021c23453678f521d3c043808b0bde229c9b2c23f05450706044808703814d8e4d3865f09e627629b0c089010e0dcc43f81c1841207029afc4c90a414d76046848f0dd94d6e2a291a106ee03c404781d8a6b314f429b52fb841a4bec04e535780ae02da9aac0590499460e03184e51026460c0ad5353837a02729a8c5850bc54d3e2a181dca69b00f42178413250a01d2870c431086643829a5cf630b3a3d5a9a4c04b016d4d1e048855d0ab203c401081aea68b07d409081aca68717c42435341813a4bec107533f83de0cd40aa533d835a06c40948530a6770c3c07784bca673014c0a5533782160c3a953c58b254d4cd628b8566a667126c2b643eb87d60fa4322473b81160b541a6873aa6630b8c1de932aa57f0adc95f532f89be055a996c4c90a354cae0858312a65345e4196527b80d607ec07847e580b249ec3f2532787861a4a992c0752647491c04f518b80b2462a990c5ed0bd11dde3bb83b2a63f181c35752cd820e4b3298ec01923b9475e38091d6a6370de40ed52cd809a4b3298cc2b304914c5e172830aa62b0b94187531385ae1bc2988c1ff07454c3e1718312a61b0e5c078530b85c607fc949530983fe3efa983c60f260b16142f4530387aa1042980c5ef05894bfe08c8164a55f07ec03592aea5fb083c04f92fb8dca1c9a976c4a925d94be625284289f7f0bc47df52f7894a109a97ac6ff0dcd4bce2c285bea5e30f7c977c4a523094bb635692d0a4931b7437f8705249201d2919c03701ea48ca975c31b06a14ba6084916aa5cf00c412652e589324612971c3290ea61de41d952e1893212ea96fc2bb05721a4a96ec10503a2120405b43bf877e1a4a96dc31d06a64b663b2880c845317b411452d78e5e04ea91cc57309be083c91c8156a5ab13940ad52d38dda475a968c2f10c1d4b3e26b813ca59b060c8ee525982ae49640cb52c3a5860e8a965c3df08514b260118246a58f0d241d152c5809e4772961c2f10d5d4b0624c8428a57f120c05c42c18bde0afa15ec2c10d1e0af2114c247045217a295ec5ed0d254aee35682f107554ae68bd8592a52b07ec0b1527b805a053293ac10508fe02e2934c3df081149962f782c2a46702749198276a49304f42758156a42b19f43c083b4a40b0f941f18644a3fb0bc435183aaa3f71ae48b251f5866e1d743a851c3809a47728ddc7a7101d464608c815ea31704640bf814aa2db00748b65181810e47ea8b8c677240917f616d85fc903b03dc8fe4275811609d240cc08d24f5205e24a9274902b0b649344813891a47d2408c6772385202e0439248874f19dc1d348098c8e45c2401c64723151fee02c91908ff301bc94a47f5810e4992397c67b0e5d1fbe33d92148fcb016412347e38cee46ea3f0c06b230101d603080748a3f19e428f451b8cf2146a0cac0890329028604380a084ef022c13b41978112065a0ccc0890331105603384148827019c209409d810e0272228c08d08a1104603384108833019c20c441780ce105a12ac06504a9056e031815a82af018c0ab415980c605620aac06302a9113e046844e813f021c04f427b811609ea229c08d08a51a6633b869886a319ec1a845218cf2148228ec6790a390d5e33d835686ab19ec1aa43538cf60d4a34dc6770d351a7e33b869e84f3022c13c407b80d601ea3efc8030ff1045e40181168fa7200c3ef475f90061d7a3e6c8030fa51ece40887f48f4320443d0474790221d1a38dc8110e351b2e3fd86ca8f2b1fec3d946ff8ff61bfa376c8090dd91b1e40486c68f0720243ca47818f061e023b7c7830edd1d6e3c1875a8e9f1e0c3a747378f061cda391c7830e451efe3e687be8f5b1f343d647a78f9a1e9a390c7cd0e411f6e3f787e08f4b1fbc3d247d58fde1f52317c81d0c5d1f2640e87da8eeb1dd43e447c78f8e1f923e2c7e30f891ed63f187b48e571f8c39546c990161b223c2c80b0f0919f640c867c901f205c33e47f5901e19f237cc8150cf91b36409867c8c5f1fd431741178df2045a009c6cd00251b2e36580128d931b2400946c78d8e004a95bc34d03d60b541c752a983c24aa295ac10100964772940c499250148b6036922ca48719e4921469d8cee1a728cec0932339466e323919a8ceb191c33a516f8c8e45ba8a8c06f22a1453e084914e88c3025423040bd811e02f205cc08f01710976036825c84b701b412d428f81260a3a89dc093227519b6323866c884701bc211416580d6059203ec06900f9020e0348082816f023c05b40b5811e02d205dc08f0175057e035815e80ff01a403f466f8c8e19ba339c6470ce519c63238670835f02440d741ad812206b2212c06f0849109e0378426a4a705fc929517587ce45d2959c04f22c147c608491f084c301b413052b18d761a4a957c2f1242548960bf9224a55b05ec10752ab82ce4892954c089022206dc0ca52a78b1200ca952c7570e971fbc3a552458be20dd415f41d58c6617a20b1c06b02c5074e0ea869103a544be3618375225d1dce0f58065066a4912389c0890e2510a603784288e270664389827a8e7f0dc41b547138e7e1c4a1e7c7c70ee5)) (q (ReplayFast.packedGroup 6 0x9c19e8017028a5094423883b011e02444278153124d211e013833d002e0514070802923ca5094423884a909f3dac76381b91ed9212e425831d0126024442d832b0ea2213c4658153066a26740c98f7e91973dcc1a68f6a90b7024446788cb0326054c7b5484f863a1d743b283530326267432e91ae90970c74048883310960cac0c987511ed63dfc3b2833506a5211e013833d002e051407080d523ba509406f80950122213c29a88470ab20eb44e6885b0716401a4e6c4ef13660e2c7bb81731c99213e29d8847908e213c27789a2908f13a42808846935b509449a8fc3284e220c0c989bd1e3a14ec4e6899309d226b278ec935284a3f0ca138883032626f448780e101be025404780910a6a26b44c9941109d227342ac83ad13c60e2c78e5427921e0c7433d808f0122074c09691b111c1508e0478027002e02440a581d2a0273c0414c90269f8b023c04980911dfa404c14a90149f87243c07080170052509c8f288e1049a02441209011066a3f12772d423066a3dac7e181bd1dc9509e47082410e5d509606f802702c916962d28644a847023c04890011efe06f477f54218df21b4c308541f86ea023c00b80930052507612682c4a8371be43ea858c9f03023c04980911e02400c0de8f80a833270c1c588fea82f0b0c07080d50625505600b802904991fb63f686f8a80719ec3d95007811e02447c2cf851e3b500c7cb81bb1e393e167c29006a8270c6c8d85411804e005c0a6540f8a961472923c03700ea491c3fa540d811e02442a181d8a817038406a830ea8131b4c37c54078d220f42a02c7d10f66188c2c74f859f0a06f47835403836e06e476b5401846208cc32253ff81160b2c37a53fd8446096a9fdd3a306f202da9fcc56d27ef036425f53f5821612fa9f9c48f07b2167420c53f1822647aa9f7c08d091a1bb29f6c05327d7040c15480b8a7d307dc1b181aca7cf194c34d53e5894e109a9f1c2df061d4f8624c84bca7bf089414753dd899214729edc595226f44dc33353d9a79203c4048836ca7af0c048a653d58c264f4e3698804a7a3487c28e53cf8bd617b423053cd867e19c29e5c5b704b54b3e02392cea793024c17480f0a78f17b42f253c589ae144237ec43309ae1bf403a53c3821e044c76446fd8dfa04f29e0c1270ec547ae03191eaa77f017412653bd80ba00ca9ddc6bb0d5d4ee618483750be202ac16153b78596086c1498276a76707d49d7c12102c947b60f191ed02b14dd60fb836305d20e8a9b3c2b7062b040c05c430d862a036c18649dda3461dea4ecc545016607724e3d30b07a126e62fa8612931b15fc2c749538bea42da497c5a111af1f243e748a78afe18ba43fc5430af5053e36086928293053c00c8148905320a43908087114e21fc0449374914f229c414c82913ba19dc40748a7914e271c4dc48a7931a276429f88d70c8e4d9c34986c112a620a44ee86770112022c453892f27330dfc9bfc67d0ede0d52453c98d13b214fc46b864726ce1a4c36089531052277433b808701161be4453874b26fd229e0d288d7114e0224043808b27664e0e1428f0092eb0ba41d548d78112022c1b988d7125e0c6c1ab876b0e964e0a453c53f131a276432393670d26077429f898d13b220a44ee808901161b044a993b7114e02cc4ba93690f3e1d949d781a527314ede4c689d90d82254c41489dd0cee4ed6043808b05430c0489982a0a76714fc0e393af90520224046808b275e11642f685370a6a40bc31f85e305d64ec6254860ea75f20a44ee8677011a021c9c38974a75b041425f53ab8d824ea619e8670a74f1c8c0e1440d8bde1a4a201c403003a10329d2c6f90da618629d1c10501714e861f08404a73f0c643ad8328a73b1eb4407539b87f611aa9ccc92f272f0dfc1aa5395810e022c9bd49a786320e0c19c498d931a13b44d353938ed2468c90c5391850a463a9c0c53d27014dbe29f936ea71f1c84407536f834a14ca28fc54b0a3d4d8631683569ad70ba41d449c78f7e4dba414c8290d76271c4d384e9131920a69b089c71ad626e429d8828a71b19e489f4d6b8cf244fc6b5538b86e21a4a917d22f07694e0e043808b06ee0de44a9937f914e4dee18082a09ad74d844e3937b26de26e4414c55926fe25d46b585350a6218d431d863f0d661abc0fb82f11052021404680870116181c07893830bae041479c53838bd21a4c1ac892f0cf64dda6b5c98d26c2271c2ac93830d661abc2f985d50bbe35aa9c4c13703854e1e40787a708d135ae6b593858fd218426b5c37b0112022c3b387b306aa35ac6e0892f06b61a4a9c1c65f134e13b44ec537fa6c2271c2ac937f27031164298537f88b24d844e385591052021429a863b0d6607dc35782f10c0e12d4078536f811202349b7537b8112023429d936f13714dd60e188d7026e26329b9c7650e314d8e14285e4a6c34d9c9b1937512a64dec4979373010e022c9b083710e3e229c46b874b26fb08f4151537b8cf60224045937aa6eb02240459375125e19ec9bdc8d726f3203418d876506ad4dd69b3936306de4dce3498647131a13fc4ec536fa6be26329b6c28506cd4d8e9b1937310fd4d8e9b1895303821c7c39187a526da26e433c867ca6c74d8c044808d26de24bc1cc86b30a8e4dd44dc853d0a4a148c4ba8dc526ef46ec9b453758112023433c913f0a3d) (q (ReplayFast.packedGroup 6 0x508e87d859d22095076037806d0cc24bcaa0cc5f50d3150461c187e3274f0ecc982c78110493a9e1318ea693b30de44ec52c18a7e06940eb529f84a621428d7c0e701ae0c4a438c36f0799217e42f8870a34f14fc349518780de01ac0348ff11d5a05bc82d514384ce099483e507f84ce434a83cc01500460932834c0e901ae130282bc68b283940f62ef85e10b7140d61b88368a05314fc0ee501787aa10b420850138096040403e5007894e108a7e2d05704ce413a7e1c47707c21182295c52b0ec53e968e391e49f270dcc8a14f918a3206627c1c1e90226056a7c0c3ef0c893dde296915a9ee70b4c12a4f6b80b6102a7a6c10100fd3c9e1bc81d9269e046c3b14f2580d601a40c348719056210409b883090bf3c9442f813310e13c96098812f11813c767d284e11edd3c66036825b005203c2773c679063a064c8d34ee586de1a4a6fdc6630d5d370e36191869b6b4b0422449d3809a02024e6c62b0659270e4e187d50b1e1874315866723820cb24e1c757100a0cb43108666937b1a3c34083cc936f1fa430c49b38d1e1a340ec81d700a602e24d1c459090d267604d89798df21e9423649358a96146a482d1bb08cd23fe1bc85f101660b0a47dc019253d23be11f82fb0549239e04a8093260922ae1e4889185e6184a446ce91215a10bc85748878f9a1faa337c6610d8219ba433c22906ea023c049941526011c4e36691a3065108a61148867126a092c4738651284a221c1bd86670ca2024c04887ff0ffa1d743d986790c4e37ec6da8dc3066e0b4c10f81e902261c4a443c2290496239c448942501c2035401482fd23ca0c3c43acfe721460cd4867486784961b0443a42298496219c361822910eb19c407180e1012a024c31c86610cbe2452114c867124208a4477824b1156220c44f808f012225e404d8875110e26f243ac97901c2037c047802b002e14ec43a899308160eb44f183fb07163d32443c1931e09219e477886704520c7433d8993110e223404a80930bda17a42be8585227a196c4ed488d812a024426284c926b226f2443c0e301aa12fa43cc23f0b29219e47f888710f2219c443824b11f6038c06f8091133a159c48248678496268c433888c9347221c12589a3111926b62bf913c9347197c4ce89a30a9626ca496c095012214fc29a4887910e23fe12586c122ca0ddc12586c101c2037c49648878452092c07180e101be024447d856711fe197c1d689ad206a43b41c594190326221a4d6c9ad136e15344e149ad8a92153c4e9498187b24762482c193206923fe125888c91f71b0412588670ce12236360867090cf038c06f8095012218ec32f856d0a7108a6114890511ea13a447d422991de243c12588ff1242219c0c98229111923fe360824b012a024447f853b0a6e18ec33848ef918a23d427688fa913f150444f4229812a023c00b8093012240a4782809b052e23bc1149016925b0eb41e5489f812a023c01580170bda227a493c3fb0b19245630785ea9133159c35a48378be61a6a416cf951f0606e476a424b905a26b41258837122a226244fc4870962102244cc89909da227a48ac8b505e60f141de88c50cf648ac3d986490c961fa448a86130be61ac245ac08f0126505415e486b8b1e213e3ea8756906f092c4488927284a20b44d688e7116a21ac1ba865101c2023c04980290122479433388050e6a24b411b85ef05860bcc1de826b200e20dc19a884f036e06ec773492d86ea023c0499300924f20b44d688b52821242618c832a916b2484484892c849720b44d6824b116a239a490c377281924262798926916b194445a823d11970c6490448639f1a06e4766485b87160e9a125c0e105220354187824a90774e9c33e4837811e024477290068497092c3488683105a26b407080df079a0eb434680950126179c30088470ca219344844833a2f2485a125d425105a26b441d88cb106e092c14880e101aa0c3c42d88470ca220cc433485b81c6037c04a8093012214dc29a863f0ada17ac35e86ad0799212e3ff8753242d20de047809301220f0c42588372026023c048829705263c0a41bc3b9078620dca08886310b5212e1dc83c3106e0a4400b8029048e3f14425941110c70d3480348378522005c014824701c24794047809310ce218c11e8fc5106e0d34793829520fd232e41689ad1076232c43388630ca208f4903921691970a4400b80291196091c1e183b9105a26b441d941110b6401c1a68980919720b44d6883b119624840c9824b8522038406a80170052092c1878981847e3f12490c8c510cd233e4008666919720b44d686c30522038406f80d5061e0f341d6887511fe2316328884690eb025404885590a69216e0498f8110b606e40dd8f9090b73e0404780931da206dc78c484b811e024c79281b92079211e33d922a90770ddc0478091281a074c096883b108748643ad867b0cf920ee46984ff118920b619e9423105920de83c8fd5066a41a2419c19311fd20b619e882d107620dc47a84ef11f520b64168847106604dc4214847826204bc462482d905a218c0998874907720ec013833d002e0514a1280930122210c49088c5063a0cac3a8875d130219740a988cb067120ee013833d002e0514070802923ca03548ee9425107620b4423817b1c82054c43c48479f1e39147b6833504ce3e5c1de8f929077) (ReplayFast.packedGroup 6 0xcba23dc47b0856009400a8ea50a82150c2028021002a053403780691c9e39442198fbc9c9f10c42168e4e9d4b10ac03580691d4a061c7f14ea588f610ac07480d71d4e12ea23dc47b086211ec215806f00da3a94219943b21793a9675f847b085601bc752943b21c13a96133847a9d47199c8e0832a88f741a423d8ebf0a8e514c21580e901ae01bc0358069097a3a946c48ea31cca137ca2b4ea581ae10ac07484bd0a8e514c03484dd085a50ec7528ea128af4af4361942ea8a71a142bd545189be510e0c388449d7f11ec037806b00d2510c75f806f00d601a42188ff109be05cc0c68844a88711eca2183c5235d512e219910ea887151c2bd9068913713944cf447b913610c423d5187865e3b0e427859488f7512c44d8ec301d2039c037806b00d211ec0c69187108a13dc42986710cc2197c307885110b217d487f516981d2035ca28447b913610cca25847b0aee3b0c21580e901ce035c03784bd288a3894a2190e126560f0c8b4830ea88701bc0368267217950ce010801502993de6132908288f73b0c215806f0866443423d857a9d8710c40378ec30af243ea761c6bf0d860d0244dc06f00d601a444d8ebf9d5a397c73a818d2885226e21580e901ae226c25e4e3d9d8610b475f489ba8963de444d9433288a38f4752c06f00d236242168d869c7b41e42bc857701ce01bc0348e3d1d163a948a994531d4651561e1932aa8a701b4037806904c63a52752c06900de3a2c0368e9501ce035c2f8830f1cf3098c7514e3d8856039c06b806d00d601a42168e931cc639e47448ebf02e238f434985f1061e514a71ec06900d6398c0f18e8901ce035c01185d128aa06d41bc81cf06ee0dcc188828f1c7a3a8407b8ea500824d02a2ac06900da3a4c07380d7004200540a2833d0626514e1318ea09d83197c3364ebd9d16138472c4ea5852a0a647414e7d8c021ac244dc42b01d2039c06b806f00d2008c7608e7d085a3af49aa847b0af61a0434286c32656251425e8ea508fe0c04163889a88f7009400a847b0809514623e84bca89f039c06b830ea89b0904468544ba8660ccc4e48503130d5126310832aa88b10aca1d4f7980d201bca228e5100d63de40c38173108a511e2758840a0d310ac834544588623c94034806b1c823914a21c17109c22112a20c78f0f1a16c4378800702ad50ce2b894329d4f008400a854502993a667538e98903b022440e543f8afe1632a19c333286517063a9832e8b7b170431c85bca87b099c868543b804a005420452f5837a4bd2805d43b201606ec790543b837a06dc785543980de01ac7e8816b1f3550de3258698a86b11642f151ed866a0b648f654338a1213c44d453f187b2113a734c1e927e1390e3a983289c6b090490b4e339c66391471881b91c8538ce7198e35037639a2719c1bd036e38ca97ac09f25ea04f28cdc65f23354b061b992c0a86301b4035942782e605ec7e552e386324b8a9a6c303076d3f4e2708fd2a1730f549a64ff3848222da740d07304d24292199c3331d2e3a047f986b90cda42e4a1380150046093407380d700da0c4c4a088c1060650a6120906aa84f3a5c7f986b90cda42e407380d70626509c181894d09d22512a13c01500460934037806d00d642947ee906b09c2090446350b9802a008c12680e701ae01bc03583132172099413390831fae1384a1450b981ae039c1898069002a008c12694271d0a42e4a15825306062542a15c30311d1509e85c8241115e094c46a52f3931a429e42783289fe703a4072856c9d033fcc19e90a71d014a7e036806b00d24a7c72d81791ee14a7e036806902e605b47244e8180de01b4035801500460934740929f106209047e984e120e54a7e00a8023049a01b403584f5120223440a990bf84823f4a740c01500460934036806b00d2211446382411d0205cc7e950a78d820ccc74b866d1fe60cf47f185c5214e50b27f1cfe3217e267c2858960a17f13d427c89649fc7213441f84f11089262e4c5825311e13a5e07480e5284d0cce1998e97217e39f4035806d1fc6039c133932b1fd542fe036806b1d2e3f8c1998ff30d820cf485386610cda42e62e29068a14f3adc27a8ff79202094c4e24eb7a53e20d274bc3331cfa3fcc0b98e97067a213427488409d2f0ccc2708e7d00da01bc85f80e704ce4cac8714e7d80de01ac0348e6709c23b02199cff301ce03948538e97066639f41d58eb711ed39f603580691cce0cf442281711cf90cce7f990a71d2e01bc0368333067a211447b807304a625844d286610b8a4bca199c06b214e26bc07380e5128a0ccc1d588f707063fda199c9451fe6429c74b88f7118e099c132833506664b8a74bc06b135e039c072806d00d23a5c7f18173108a0cf44a283ab11ee0e0c85c50a780d63fcc03680690cbe1ae4359942b1d2e3f8c9988173214e211419e942f86062512a15c65f0d7219b4a14d0690b8a50b27f9d42900d601bc03690fb1fe642cc270942b0cc250b64d2825311ed50ae03790fb00d63fcc27080e70ce21b044a2932b06064352a14c0e901ca50a435c856ca85303a407294289f2b01ac7ca817302f63f32a14c671284f197c2b64f959f2a01ac034911f82e2397a7cac0691ce93dd67ca816f02ea3dd27cacf9502d63f3288dc2550e0e056a75bc06b00d2399c19a8eb6a183430488d859d223d)))) (q (q (ReplayFast.packedGroup 6 0x477a96ec2ef27954aee0ff92baa57f04149fd51bb820a4afa8cac36f232914ae0fc852a9d831ae47604f4d80963d328d6c05325b944ee35c91ac9c070b9c89d4dc5834a14d26e0c1a50a66190c1b64d9d8112022c9b5498989520bac07847a9853e4bfc0468087011617bc8dd8679131222844c2824307f60a8c3d4846a93130a7c99f91bb1b8217bc4c492ff08c61a3c340808d010e022c29693491c0636746e280bb28a6040c1b183cc8f531d3c3d45349a5fe0694a299368a37746ec6e2c29f26d24bfa4c4d2ff011a021ca3085ef131219f437c874f0f4a4e54a324989a5fe5184a1c85ef28c6262404680870cee19e49a4846b1b8a0fec4cb4dc58ab237129a4c7a90f4a1d3ca1d93952691518e9b487a90e461d3c0e0939510b950e62f7946125fe02340439463272a50e437c87a528cb11ac1fd8896a87319e433d8dc111420694a1c5463a8c64bfa6e2c3fb13093706044808d011637142ec8dc0a8c34bfc2f7946128c71d343d39368a8a319dc37c533f853e514499f54538f521e943a79452a67f4bfc046808708d217bc340808d01161e8c3d487a510021d3ca3086f928764e5499f86af0baa175c7015461810e022c9be8892a8bf19dc33c89c0a8bb19e437c5451853e4bfc9b487a90f4a1d3ca28543b8df219dca1d54538bde514aa2bc67b0df1514e37c867b2871514634786810df219dc33d85ef287250ec1cc86b50d66175ca21c63d06cd50ee043808b26fa22b2a1cc08701164df444753cf85e60f324c4d2ff011a021c04585ef114a090c151874d0f4e11ac1fd8988a6931564450533f8c92197c33388a8a5ff4cfc2f792fea67f022c043824305461d248d1874f0652189c33e52ff8bda225297ec2410b1d0a7e14f85ef05fa22223f8c7a70fe10a7e2f785ed053e222445e8749047e1f3497e8594853f021c045829ea5fb0fec461429f8bde222411f829ea5f70e6435852c9847e263292dc2e104bd476611f916984da26343e88732827f135c09f510d805a0064126506984460972833d3cf0bc9418e1ea8414a0ab058c97f818ea0a3041405d4f73843e3dca826c6bb0d65410e02c814ca047196432786551ad13dd67ba8e5f1eea05c473a5019820e0c4a803cd4307f634927fcc8870c2514ae094852a9f7f01a40808fbe9feb012c2238f4c9f8f04049a44f79809a04640be81469eab0eb41d5836f06d93d062d690069e5b04a429787629e4307dc9d74e819d02099c7bc4ef38b5e097a75dc4a10a5a15aa73dc5ed0b12115c2f14e63847e090453f4cd39cc632ec2768cd29cc713a42798cbe9ca30a1415f4e258bea1a6c410875f0fa60cdc31585a0925f15fc4c685f5125d36e635e83ca9b37022408981e923b1261e27784f509f634fa426c84d130e13cc4be484d89fe13b44cf482b863244f21c7c84d09d2211202fc38f00be10c40358069085610b4a1d8e628feb15140ee46eb84c6396a373c03f25f91b2e29681ae88f7078c07f91ea880f06f41f9c0f725f50e3e23d805f02da1384096806b00d2510a185c46f09790ae60f884e502ad017e73d847b00de01b415c905b209a20ac82a805f289e0acc1c7405f80de01b482680391e4203d402f830b0dce02741488f2d071f0994821430b80de01ac7e8810f00da413409694390e0a4cfc998906280bf01bc790806b1fa2043c036904d025a50e401c80e701ca035c01081b5201606b41a483f320c607bc16c8335267e1c2413283cf20860e3c1d7830b05220a9c02f905087e7008407281ad0692039c06b806f077a4fa4828925b00bf01b4037904d043e0b4c07a80870856017c0128015247e1cf43a086cb0dd61fd423183f3080e419a415ce7b057201b4037826720990ae621580e901ce039406b806f00d60ae40f181e103ca079c7f88fc71fea3fec4158e5107720d6c1d48559098120ae15c81e300d601bc0f38ffb1b7239ec23d817500d204b4215906922a615dc6cd818728ae077441542b9885603a406b84c11cf611ec75d87291c4a0ae40ba80fb007201bc036806b1de63f8408792489de70ae40ba8069025a10ac07480d700d6099c0c3882b097a039c06b806f13b211fc18790e09c4b39ec23d8175025a01ac0348e25269e366c0c3882a9c4b39ec23d80fb00721c9c372842b01d2035c7128ef324fe027a796c01525913bce348868b0d1e01bc073806d1e8e3cb413394531e81389607380e501ae01bc0368021036a06f48058f2d035a099c1b783711c493aee2b88e7b08f605d407d80e701ca035c0378021041e084c0da81bd075e0ae480581ad1b360dc41ad8f4f076238961858f409b3701bc23d8e7b057206f40ba812d0856366c8b484331ea9366e035806f1de6366c034915328a23d6215cc1b502ea01bc034812d01ae01ac00a80b708fe120c15c84331c4a3fe48a9945122190ae606b81b5002a02d40db80e500de01b401082b906e206b480c8265204539ee23d8e7b1d7551160de9444a8b7022c10f86c8a88b03dc04f4ebb92fa01bc03484d7288a3aeaa2cc6ff0e214bf60de92fca88f119404f4e7b88f601a4037806b1cca39ec0b4812d030e511a97ac03f01ee4bd2a2bc0e901ae120c25e54539d4e4caa993c29901413f8e1338ed29f7b099c1348f9e9d7f09947d04ea7878a4c9a2cfc5f50b3d3a962fa838327cd394607280210ec60dcc0d74e4f8eb6) (ReplayFast.packedGroup 6 0x194461f55b582ce0d12ad9c2fd04dd56c62a5940f243e1f8aad7d1a927b956b628384ed14cd44863ec8737224156ae3ec87d10f021fa41d9957f0c25564635c94632b22159aad4c0af0fe9569e3e6898cab4b171476047df863219743ef55a38322075aad0c2411635567e30f851cab3b0c0c30951b5a36a5372532c54b0a9a2992ac2d5850c311fce3f98618ab370c048939585076556664438618ab2f0c049eb95278f660dec3f495272275476612991d8ab2b2774195559384a61682ac8c6b9227612a4a31558f82fe075aac6c4a10acd528e25594a290d721ac194558b84820c649795589a346537a9e6c65f2799561e1f58428aae752642ca533983ae4ce40ec5571aae233ac27a8a4a94a355cc67c84ef14a15616369877cab0714145dc48998d7a2262ac0c6630d6155fe2f9837b227555f61818b34a7a74f4c30c54e9a9d219f2abdc2fd0c2555e6398878aaaef0c043f65575a3521472ab9c4eb0a0a299aab8c4f10a162962ab7c54d283155b62a3837b296125d61b6897506d11356016803109a955ae2a394b0aad318ec29b55678f921f9a17ac2ff05ea034aab2c2fb0c25504617d9410aac71ecc40f869eaac30c648d84d1d89da34720cac1110329557e16f83cc832b06548f18012aabb44fc9ee540f8992503aaadc6270651556618086d0aaaf19443268c38aaab35042848cf4a9070bf414e4e258cae3892a1cc2fb076534266848bbd2aaa2fba684cd09287214245d94d099772140c5e9483f80be20fa00fc091003e551a67ecd0919fa520caab54e5aa860d9a684d55929ca3422aaccd2d1a7e13dc6774d099a1213ac6a755579a6213c467955118c965442aaac4f117c1554e25084a329c15546328864f16fd553e27a8bb4aa9b13c4508554baa962fac2a48be2aa9715342a58bdaaa93552450a84fb17b9552628684f31421551e1b4836b0126550aaa2c09101260daaaa1c323064a00caaa0c399079554fe08284c0a79b1ae49e6553d8cf24532a9dc2eb0d6154e634086b0aa6f177432251d1827a474410755358d7a0e6435951f380c647caa99d3d5244154c611e8328aa5f16fc2dd952d894e4612a5bc4cb296d54ae3ea92fcaa530dec35a55278be6184aa92c24322f9548612194fb8c965482a70c6b929c151961b794650d7a53eaa91c30104864b8a4e1c12d13855486910951fa2721ffc3158e42a14f1884853551d8e3a1c8c8d1867d0c4e0caaa8dc84f131954661c1869caa2f090c9cf55158b0e1912a89c54f0a96353aa88c64d0c9e3552a87c64106cd54361c1914caa17468ca6e46d18da2199aa84c38325c5541e3ea92c8aa0b090497147918f8e1e42a81c4ed1aa154061fd939ca9ff04c450d54fd8c6218cc2dc54fb8732510aa7cc2631d9d53de00d922ca9eb153434c54f38afe193489c54f18632196c31754ef89fe2fb28dfc37b237d53b6427832ea9d708241db54e98f0248f2a73c4e919fd5396276850319f1538e2978644a9b70dcc0d294daa9c3197c35754df8486537618c83289b8314fc1b98dc09f030fb47c04e4f9c9e19f2a6dc53329b318d4349539fa73e19f2a6bc05f11d9535602a80b6a9a713cc5714d1189e63442a68c84f06591f5e3eb87d90eb61eb4a65832ca99f0bcc15f4cd399a63312a66c4ed17b9532e31684d8a993041405b54c7846e0ca2a62c241131918963ac875b0f5a19f431284d8a897512c26c5443a8861aca89ec4cb2279530e2768af0a9830d9c0fb81aea97f45ec2c754bd81620b0aa5dc497098152e633085c2a96f153c28d54b581da0eaaa59c375029d52c635c946292d3017c4b4496780be259a49cc05f127152be17494ad83ee0ea2a55c10900fd4dae0c8936aa95300bc00e814aa94f00b43b154a586320cb2a51c4b301e1528632386bf0d25527e32b83830d35527635d8dfaa9371af435751b3a3664baaa4cc7ad0fad470690c91c12441525e89f935ea92b198c2e15493a36a1a6aa48c1f5024206baa32c39928c951ae33b946aa8931ecc36687ff2346512433341c584120712a47c57f28354e769ce84d8a833194ca0c548d931a184c13185a0a9172e7c1c18b78a9131d441945487867a0f2aa42c137026627ca526c5011499520e279850919d552062648934a8ff153c6a6547da3461eeaa3dc01d049951e63188692a8ef09044e15475a0aa0632a39c309058d519635e9464829f191c0a75471a6d646cc90b4fbb8b8616ec2e29184914f19644534fb98b8a16ea7dbcfb71f761a5c7dc546f8bea4f9aa36d1a3121151ae3d987ff244122ee02f88baa8d313a44d4546789d232aaa32c5df0d69518e32f86b2a8c3046c0a64cfd89fa13fc2748cfc949b13f42748a4ca8b713cc52c5453844a0932a25c62d06554de633d9378907704dc41d54458c9619445c4543b89fe13a45f0543989fa13fc5de4f278a863c9a9a0c0f7268148e60f392388e7707ac39d413f808e04fa373c0f70dcd415e34390568b3f194c2cf52ad81f64ab29fcc49b27f1460e0f89182a68f07e49a34fbf811e3efa728c5ef1ca14c9e0209326a7f70194a2d53e18862512a7c8c1ed1f21268e29e89a2a797042c9f05353807e4d4a13ac2d504e9205e0f988169027019c409480b806e202a401c6751005371629f8dc4a69308b412e533f85c23bca75dc1f91d751b2e0fc86caa5ff00fca2251df83f6)) (q (ReplayFast.packedGroup 6 0x39c07288d107560ccc198857300d601a4a1981871202583c42f84f526b23e5a4a6c84d12994c169829620a6c70cc44aa83330cbe25642a68944a6b325141c188f6a1df43bc2ce90ea9ffb06947fbc37306d137c622585e291a3213446849cf88b24d624e4c1932485271609b8908933f5194298499986360d4a4b2c31d066d2346468894dacfe26a2495c0fb041a483c03a48d18662234419949238662248c2a6854b1331240642c854d1089234632f88d112fa2404280884492030394034833d28e923462a6960e914723dc2a68910913708dc4c647f79d22167475645998bea3ff219cc31d06fa0cda198c8d1067209042cc89c906621804a7d89ce8fa70dc49b6459980be2594468833900de01ac00a80230666171412682411fb6226c84d4339938a23442bf824125fa1f643ad94dd12010cc619889c90666151ca7089cf00be259419c89c51fee513449744e38afe207c41088230fa21f4c369948c867301bc03685c50b790cc64a6806d0cca0ce44e2864d0cce1ffc3fe875d26c6273c4808ff72a1e0cc419b831d12560e642e490ba8663253448086bd01d203941bd86b111321ad43188639133e0cc42f791890a46178a198c0e701ae01bc036806b061e228c17e90a51fba37c42cc84e306621fdaa87cff700da172486153638c9a199c3fe91290bea51bc1bd93632a1e0e2c480550f914624ac1b793d39d6a0a14a87536385fa54ca19cd681139e192c91087fd22521d742c2899f06724f4a75ac5ef26c50ce648089cf01ce0394037806905fa228c2f785e5050a0eb4495831d07160cdc8db833904ce139475a568180da01bca4a857d12021944b40494d80da01bc4a685bd00be25942e29684929b253406b80e706262714b419685909a2722b41c30300de01ac199854729c2273c2fa90e511363fb2b40d29b11a159fe426898f09d22722a43c6c1290d24be329892eacf705a4b3d55418d7a5502af0c53f2bc13efe0ff8fbe9ca30dc4728532781f24c9a4d1c5ed134559f635f887ea79710ec9e5535381ee4d4aa31c6b928c557fe29f95fe993319dc64c524982da49228f6c06523d947a603191e8a883018ca20567b83c6577ab3cc309060e03c2a31c65f0d5e0bc4a31460d8cc618343585677a7a6199ab3ac10928e959ce09b9218a2cb1aec8b2567180b610128d2d1a5243159be35882eb2a760dac09381aea45f48bc333566d873a0e6c07849bd8d760e6c35882e5137955061b79540ab2b5654b10566b8a961f8aa39c0a728e559a60288080accf023c04a8486accb024404a8536803f0dcc06f80e10756007a080c1010171598e6ab8d0f09d6351ab30c70f0db5408e3259022acbf0ddc9a7565d89921362b2dc37f143959666b581f703b1595e0ee81d9023648d2b16d62d19b5595685582651d51594e01981a12a8d59462a3857aabd357a427685031955593e18d963e993319e433d8c98ac9b1a5c845564b84e24baab24c09101260db2b23c68503b959161bf9438a94f529c14750f7a1d243cc34b90f6ac8707fc1b4564187060dfc58e563f86fe0d4ab1ed3330a6958ee1be8b88abff068caff56398ada14d2b1bc2df05ca1792b1ac1f50242057ab19c1f70ec5577e087815687db0fb42304d4baa26352c2a68d5a8eab1d541945023a046577ab18c2ed04b558be2528422934f195c4d34e6989ca39a2b16cca506fa3162b10c37f076958460cf8532a2875844b104e87847a51c24dfc9bf1d0e450c836562b847a09aab14c0db01b20ea2b13cb4b09fe2d1293ac05724e92d3e5a78b6f09fa2d82b0cc1fd031926fe4df9618ac4b126c25d5623a14a13947ee562198ce0e2c60c561f86fe46dc91d8354ac3b42cc86a82671d5d26fe13482631d21248e4e789bf0a9226ba48ec91d125613a4491560f932a13a44d755719d62435c13390b4aaab583cab89554ac370dfc1c18c00ac1f343c6a384fd1acd55c628184ff1a1529bea4f960f0d35299e1bf8350947f0df451f4a6594ca29bc2a78a66949b2934ab84a7394e615245365619a146450c74e5617864e4812b0ac05b0295584e62e838b181d58461c1960f86fe301ab06c37f06a248ec34f560b8a865282ae6c64b2b99582629f8530ac0f0c6c18c8c02ac0b0e0c5bd484b909648828dad1b5293d1cee10f873aac07094c6b15601814e0762793c0f1014e3c9aaffc4d30a6557f65bb838b17151fb618187ecabf70c0c5d655f98e721c92986c395261957de0ce836aabeb17bc2a18dc2abe70de40538309058557c6af995f10a0a13ac53655f39a66298c27c8cf4abe333fc2778a52804b0054012806900de102c22455ef85ca1ac2af6cbbf09ee2f8aaf5c383074d2d1eaf5850309da2d1aaf5cb5909ee2d12af4cca909ee32e2695cd2b0a0613b467b4d2b9a5613dc67655e788e61a4aaf2c4eb0a0a2842af1cec3065157860d28536abbf194c6a955dd81b603641d555db96e2090c5f955d985c60eaaaebc383076557061fd95c0abab15649b755d38fa24e12ae8c23f1621573eaba880cab9b195432b8c44ab97198435f95c98b8a19b29e8c6550a9e132c9e88698a7531afc9d455c787061b5ca3755c58d9e2632ae1c373074206741b455c187f2339aadfc3f910f156f61fd83f919c154ee1cf953b06cd56ee25a84ad01e1429e853858eab7306941b455b789e613fc5ac4c3f8c9e) (q (ReplayFast.packedGroup 6 0x232a09ed71b025a1a2433f8647027a063c0c3806b027e4f6cb858a730af607f41a094250d1219fc2bd849b0c8e2f8411f850316262ed4b3c96c4ae4f08fc58c5725847e2c5ab85c13f09ae5c2c1248deb1bc611046ca570ba7b604fc26b971b025a04f40c3806b031e1a2433f864706825094539857b093607f4b3c806b2d8a36547138deb25cf01749738408ad8b19fc34583cd06f61a242bd85470936191c25b966d17c620445f04a73ae3604b409e81872d8a4f6c09f8a730c8e50ea9edd71b025a04f40c393db2d8b4eccb6253dbae4a04fc26b970b0ca209049ed47f18fe211b2b92c13f026e5c6c096813d030e063c344868b2766563c55757238c560ca2b90c075241e085209fc13f179e191c8538d30ae3b0f341a0413d827a135cb8e91591c4d5c762238d958c8e174209ec13d027f09045e7413dae36059cb8e813f1bd637740c08dad021e59ec3818731088e3d346ca803f037a04f209fd71b02ce5c8421591f11c3a06046dd810f2cf61c0c38587310f26456421e8e271c520f5409f8414ae43013c126822504921a2c3438f4d25660b0ab8fc7890f615c766ea91f11b915c6e323971b02ee0d0c6e7571b8c8e5c6c535555b8b2a1f643ad955b22f95c6eb718a10ae3359e41e65285a50a4d62367c6cf0b195c5e37292feae2b15c425f535788fe4d5ab89c4350876389ab88c13717955c3e372809eae17191cb85570d83fe15eab85cbe10c8e34c409b8af4ae131944917570795fa04dc69f570584862862b81caeb02662a8a94dc6890d1603c408181dc827f191c26b813f1a6215fc326929aae0328444f6813714b15bfe3848335079e0e42539caf117ba04dc6964a6594ca29cc53c56fd8cae19dc1c5881aadf717bcb7cc5850bc9212e120884aab27196cac956f7a44e58aab7ac5852de718042f246cb82361b2ab78c37d224a0ecc13894ceaddf0df4b76c67b22995bae12190a6add33e942e156e78502463a2dcc6010b715b9602980bc9f4b0bb47d256e38482429ab70c6790d995b7e2259350adbb1804a705599ab321652b6dc4591b895b6625484a126a1590e0fc9642a153198c30085ba92cb094c4b24e99a1523a6474750a9a152099c1329086a15341dc13490a8adaf2d04a378b3cadab018407e82cb01a55b4e346868f03b15b4601880290046006c1b994e4ad9f088c9aa54378a9650da8e8c10f03c64742b66c53b0a8606bab65c68d0d220b0a080c04b02015b2602a93a2ad8f0e2c18e8350a9c7538c1b656c38ca2199a7cec5ef050a0dac1b38641024e1b2c2f44f05ad863e7478246538bea194c26156c58d161a240eb56c3837a3c12632c1bd036e3bfa60bccd918ca0e2c60b56c189c259ea19cc65b04a60ce2b5fc499084d567e84890d704c642d2804c54b225246a4acf86989f371af4b3686b29e3f0fdc2c64f099e1206ec0db8f1e9e133c240de90089eff3dfc76d4f1b9e363b3a7ccd2e51f13007403f4f879f0e06e47cc4f7f9f3606e47c44f1b9efe06e47c74f059e3606dc78256bd805e05927cec1bb20093e2e7ce8ee103723e2a807c1bd0376403ab5dc241047e2c1ab5cc2671e655ade01d8074a23f05ec88f56b582f605c472e4e5982f605c472c56b3805a0512b58c03701395abe06d84bcad5b044c0ab56aba2ee4d52144c60505121792b54c37703b15a9ea00828ead4b07dc1b1933c925705ec0f0892aad47078c0b7892aad4308ac2d7825aad3f145c0d7569da8024672b4dc5a90c895a6619a8158ad2f0b643765695886a1082b49c3d90916104ab48c03700e95a3e06c80ed09790d4e18e8352ad1b07f40b1561781160224780527d806200bcb0b415583c649f40aa568b82d23b5257dc04f04992b2e1bc85ef2c15082e57d89ef04162b2ab44c22b05ce4792b43c04d02955a1624f83e708514e9e21e807e95ff51bc18193a693e727cc66a8a49040a2b3a4f9c9f315fe080c53c49f3841608244f9568385ca498c8ae5681892a17fab3fc2ef04bd547e2ab84970a61429ea8f861d214d547ea8f8666a7fb0bbc9fe5661894211823e1c7c313fe13fc4fd560f96c22dbc2808a028f8714342838b5c8aa7154c0cb870f0f85053e2f6814e91570dec3f488aaaa67117c2985203a8de480c4c653ad88ea4eb2a87c6bf0cd953ee8d5851ca91b0dcc1b48637289b17b47c954338be20c32a17c3d70092004a9b6c039022206dc07d81972cc201d29b1c4290062097280bc491202d4a46084806903fe4a429acc48b07b21042992c43525e14b5608881e1032d3f46219846526493e5e14782330bc53a7e2b981e725593a5e09086ca8dfb00e437e494d83e24b52491c105092e11d405b801d08c12476198891d108a248c28689a89247217c1c7891d118e017c4b083330d72151c35785f31d8217144d2857f2ba64bf248ec33100de01ac491891d0665248e19884f309ea214a480c24125e523462c28eb48eab2404199438f909a0cc4468838f0a9a13a4199898e871f0cc4468885f01ce039406b8069118e26a4199857312fa14041c793ab1246251418988f707564d643bd83190eaa50bc3af919904ca3a7a491d3ab128a4d641da491d89be13742b98fd091a3583c19848a38c860da242fc94d0cbe0ccc491863b1d2e217c29f853303224dbc19888a30ae6234433293632c1e24743f787670ef2588242fc94d0cbe) (ReplayFast.packedGroup 6 0xb5c13b4f419dc2042424d8f411db63b2c0348007225e3b4cbb780f124e24c2c1728ecf1dae3b8c0f2974f1d8e1384379512fa2b247c4084849b1e823b6c03480071db20f54216912f1dba02540788ed52d423b2c07f8ecd23da3b1c0f184e1265e124c77182ef29f14cbea208410a25f3d0476d8ed9085a5a8476580ff021202342458ed523da3b1c0f184e1001d3d06977801d25d23b82117c24f1ee5056603a80030825001e77081591c623b2c1178ecf1b26105c76982cd01fe001a20bc44701da0364075830f26561304897968e800f0564718844701b2001c1c8c1670105001e0ac8e31088e08bc76793c31dbe0e447a08089000e3b240fa81f71d8e3b5c20b8335265d4f0e9e181fd1d8d4f0e0fc8ec903fe3b5c1178ecf066a1dcc997c707265d0e4624883911db54cbe1178ecf02b238c48f88ecd0432111c06c80eb04aa098c2cb8ed501063b4ca2a932b290e173a7a0c1591c62111c1178ecf00ca077c06985b1265e3b1c7a08edf03fe07e476b87731d914cbe06c9750a3db06040414f419d9608bc7678417278607dc76b84df23d9105e0ef932e82b308bc76781591dae3b549988fe2872312542468ee31e823b720accee1045e3b3c0ef80eb05b2056476381f503fa3b2476f8ecb011203ec20b97791da65dec9f7872507214fbe1178ecf00ca077c9f786ed1dba12542488ee31db610ec7a0c3e71e815dee1d7932aaef308bc2fec2671d9d0e462b9821282b3105c1178ecf066a077c1c8877302b23b240fc84df1dbd0e461178ecf066a0b640ef80ed01d61c242d883cf049e09941338ecd1da64cdc99582a7075e3b2c768839101f6022c10f8f730d2a17f42cb915d1dc55dde1539336aeeb03fc765516bacb64772117c0d901d6479400d822f02ce477420b8e30845f03ac8f2801b01b245ac71880d901d647941118ecd04d23b4c1898e311daa09a476983bd045e3b2a898d1e51d9d1f163e2878e882f05ec76543c589ca105a117cee11c6203ec76b81df01da036407580611b26472c8f2968904be3b54766801b006208bc1168ed10b2e16d42d985af04d2191476d8ee31da6124cbb390b90dba3b64b5b842b2656515420283c5061e44c42605773854e0c3abb8c4e11d8d4ffe0fd8164a2af0f5c2284f89887a3e248ab42e78b2e0b9c768808b05c23b4c1778ee300c60b249ff86ed0f8e1c942ff80ef01d61a5434b8edf0ada15c476583b102e2084a88dc1ef00c60cd400486f1241a1cb400682548013001c004911aaec70b2417082e31d9e3b5c10f8f83866a09543838f82ae5f3b74b428edaad331394bb1515183fe1ab42ef972f0add1bce8ac8ed9021201fc37991511d9a3b6c13196411daa3b4c3c793310b625a6476b5151803a4542bb7c01701aa45ae8b58ee0aedb01a408380f0aed706d40d6576983ca0b3c376576781160b543785279859a0b4c76992791da14ef61f39150a40b48149de576586e64d3ab50c2c905960b341688ed11d9e5a8477153018456088c1b89300aec705947635761a30a037403f529189224a4476f54f7a9ee01fabafd1f11dc15d7613182671dc23b348f88e30a523122c76e809525215d6e1b987f4aeb309a4766575783025d562188e30ae9f5d3c7705753820e5d46b2d8082ae9f041c76a81812e9b111c041565b83023b52b20c59d07aa124c20c562d86b20de48ce4f05856649d22d2c5ab0b4910de21b8f4099470de405381dc93bb50e44ee9530905b3c144164c17982e328c1be8c56980b305c1c1837f180929265248b1f16560e2c5a04a49ac822ca41be8b32947f521451f8a48a90b521451656119cea05cc7e6560fa28658b260acc150716318a7b6c17302f205ec7b64eed86e2596a774cee9052e0a4c7764ee99dd20a547eb4cbf997e2b3409b8bac8f871f0cb074a85954a298a4f2c9e52c222a140998a7eac2304bc0988b1093cb27ec4f2813713e94b7629f96108b6f129c96e85b7006210a2ba5c10f23d15d2600d80b6ae8f38bc714859d1bed5d16270813ca48f03d4923574380a60532ba0c05b02994a6600d9298ae7f129c214573d8c8e0d0470e400fa3d651040078410ad73424485a82651d61596e8c781f706cd53fe1f68461064e1912574c9ef15d204cc5504e3f9e8a5ae471f5485acb6287a7e2cfc51cfd2a96a4294ff15495cee11b8e50a60f0dfc1c18c028ad715ac98380f0ae733ed472a82671f65332661e8c8b06fa3302649cc93188e0df46644c778cee19ec63b5737820e5cd6028807ea49f016c92754cb826e532c8d856ed86fe5bb2b99c2371c9d58e609b91b0ab2b150c958530781c6037c04a80912c7145262f788e6a01717c48a44fffa60e179a7bfc31b2b29218e4318f7c9e2f3c547ff81bb1f19260624589809c7706ec78b4e39a0163dfa71bce392e6638dc1498e3aae670a5414b8e84ae63038406f822907455cbe2b6853b0a6d5cb61c59170ae571c5c3ce8452922b038c070809501262452941c1b9041d3a6e04980911d051cfe04980910e7d3a0e1b7836a9027204c9418f909c7338e474182991d3516e633185850b715ca618982bc864f00c40178326aa2b198ca8a571b86e20aa4171836d03ee03c2b8cc3792e315c2e18395baad8b040c05b5425855247e29edc4a325a1232e4658bd693d32814511813713d129ce22a85e291970fec5e5413f8ca2))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c1dc84710d251c5e38a8edb024a3b1c003819100223b8c769815904aa16a476783351dae3b540688edf09ca5dd40f480030112018c40b86f70eea1bbc387810d0e2e1a542aa85191fc7177c76e4717800e0eb42ef83490e2d03460138021005e006435692bb075a0ee4aa180d106d9205e0928ec70b523b3c12a83351dae3b4c0ac80111dc6064438a8edb005e00640108027000e12442458edf1dba1ab4409c5df0b4b0eb4aa18f5484ab3b4c0ac85a91d9e1c5476d824f1dae09549488f9084ab3b4c1278ed72eea004477181251d8e07a404487151db6000c086920d09ca4bb476f424f82b25dd42d48ecf024a3b1c38a8edb049e138440a424f8042009c003848901e204247c84159aeea004477185a91d9e049476381e90e2a3b6c086800701de0bc41758ed71da20cd41a681591fc6066424885171dbe18242b740118b523b3c0928ec7049e0954769977529f200447188335102e3b5a12ac24f0e2a3b6c2d48ecf0b3a049476382df1da21384bb1424f8e2a3b6c2d48ecf0b3a0494763810d0042009c003824f01e65dd48a880f11da60cd424d84971dae3b5476f8edd077a4b1c409424f8b523b3c9e181251d8e16a476780111daa0cd476b87151db6124c0f480030112018c37a87c70b3a001c1de85a50755004638a8edb0926049476381e90006022403186f70f261bd412785a91d9e167408691e904aa5d7400882191da6104c766842b00e64acc71851518e2a3b6c0928ec7021a0084013800701e603c424d84971dbe460c76e45a98b522066016825c8b5300b48f38ed71dc216bc2d488189fc71c5476d81251d8e02240f4810d0006138490648198e2a3b6c7718493024a3b1c0f4808900c6000c086802f005a0f3c769977523ca5a2437780ef1da21c3c1a681990a2e419a40bc2e31fc51cee0928ec70042009c003930b02163b5c93883351d9d1c5624c802f230a1c1e21d8ee08b671c1c7b943cf85c209620acc715079e1d0410f833504ea0bec95b41258032056406d81251dc60b9476982ef1d9e099c8b58e30824b1cec0ac81211d92022409281230006364c2d98ed305c2205c8a8974f1c623b8440c85a71db520667678065092620643775151902e05642d98ed305c23b3c03281211d921cec044800322a21bbcba78e31103303ec765481782423b240ac85b31da60b8c76b82df1da20d341708ecf043e000c8ff827a8b675d74767802d024604946c98ee104ba16ccb4d473b82423b240f08eca8b4b1a542ff415982b23b5c12c8ecf2eba3b4c0f5d3311da9056612c8ecf00ca04847648089000607ac0ac87c50b4a122425384a909461bdc76d8edf1dba1e7428c88188b4b056409281231b261cec2d28ee08e7705643e281211d9209647678125024600bc40b873b2a5a3b7239dc02f02b2484cb9f8edb0f8a04847648089000607ac12c8ecf00ca048c09288170dee1e741ec8065000e364c22985172a6e19142ee873aaa6f1a9c2b7521382b21f140908ec90112000c0f582591d9e01940178123024a205c37b879d1dbe54dc76e851908a60f6490955379d9254b603285df0e771cec7684817902e3b7c2489213ae7e3b6a40bcd932e7e3b6c40b848b1db93e461338e30902f183c2ed86a70c891f160108027000e03cc909415982423b2412c8ecf0042009c0038ee302b203cc07884990936125c76d8edf1dba146426e93f30f8a205a0accee31f2204847648089000607ac12c8ecf00ca454437a87c7005e056476f952d0b3a3b6c9fd8ee0aa5b1a5c001968082b3454401792f91db63b5412c8ecf0b3a01940908ec90112000c0f586f10dba1e34b46816703025d5c0ac8e30a2a3124c247972e9f233b8c12c8ecf00ca04840178021004e001c7c886390cc6058c8a88489092a124c76f8edb0ada44b497251518b2e3b8c76481eb06f60224001802f0032008401686f501a61f1c8f1872b0bfe1a5c76f915109425b642f5868f0bde551c147515182ce07ac08680070ade15b428b857103323b2c1bf82129f2304940918d930b0a1912001c2c9005a479400147179f223b72166c2651d99000e76782d31da20b6476b972b06c654dc16d8ee3000e000c76f80d18d5a4544269856e80073b3c1698ed105b63b8c2ef8edd05b23b5cb9583631d920d241668ed3000e009c16495372eda38c476580d1021a00bc28c8f910e221c5c36e879d08a6000c1ec8edb2a5a10ac8f6572b9d9e0b347698007004e0b24a9b82d91dae008407882d31da200b48ce8309074554de76782d91dae0b240039537075a0b6c77184a31dba129c76d83d909523b7c1698ed105b23b5c068810d06920d8c76485192e563e42a9bc2db0c0e3b8a93cc2db1dc6001c24e92788d531aa4a9b575f8d5e18e42f153fb88764b9291fc6d90f121b6c21593310876110476b8edb1db20b641ea97531da2087c9fd810d247e0b9477184930b3a104a91fd7531da24cc476b86df0e561b6439c800726564cdc1d782911d9648fc13a817b03ca0d24764976b04195d4e16f9776a4a30bc408392508de7111c0858083000e01a4bb797511dc601fc00e975f1d9e1bcc9728eda8de73b2c0b38f411dbe079cba98ec709ca1bcabafc10b088e53daba8c2e5242553e6131975f1d9951561ea8493085a165c20987930dc200f49f7d1ed1d954f0ebae8ed2a3db03ec0bd8074a25f) (ReplayFast.packedGroup 6 0x169627f945a8aab1b0c1bb83ca88e717c425e44518afe1844443858c886f447cb08442385364a941944419822649621ecc38328710f3e2f796fb057e17cc4484391988213b461b42e783fe15b2166c5ef050a17a215ac45926410ac633c955c83e303fc0f842aba90a28fc1c1838b145d09ee1bb83cc84b309648628297210d096614c829520f5095e341964684ab07dc0e941eb8c1e128c2f440af811e0dcc057415f82060aa49f140af815e594a0adc45502b317b49a84125830e0cfa001c003024a042c769412582be38c41348267024a3b341118ece824b000c06d815f1c62099c898400989e613fc65c4007892e0ad2001c00302b23b8400392811db5001e0af8e31000e000c8349758800f001c1778ee30006095c0af8e3104d23b349df94551db1001e001815f001238c2001ced3000e3b84001849902b63b3c092843b098203449e59433061a057c71882651d9a0ac476a94a10681056e17085b51e3104967708003093210ec6c981eb024a3b8c003806f24ee3b4416b80d12796118c12a821f061e0b8c12c8ed708e611f476e8ed9091e0f5c22887990f361cb43a087c71ee609ec1c585fe800709547708edb00060494771815b055612f406882cd08c6124c0af8e3104b211cc23e8edd1db210bc228879708250b361ec83d51dba0ad476c42ab88823b641ea815f1c62110476c803d0856124c20987930dc24fba0f5c4bd01a213040ccc5f11b85056e0cc8ee100063b6c0af8e3105563b7415a8ed9085e3b6c770800305563b7415a8ed907aa0494771849304aa057c718806108261e340f583131dae3b2c16f80fb02b50ad6220830a85573b6c0928ee3092609541ec82ab08261e2c8ff8313061a0b7c1488ed1043e44ba155c15f2ea906669188ece80073b6c0cc82ab1d9e057c7188ecb01f6122407780e901c601840018007024a4a4c24b92791dc63b7c76e81e7011a1bc43c6969927e50aae93686910d1a09d6b44922305890666077830f091203bc0af8e3100c2000c0038291059a1a3c18982ab056a3b44766808b043609947678ed5077a3b2c0ee8ed701f6079416a86f5245a1d04980827503310b36077831304b3364c7538ed484ab3b8412c928d1dc60954767859d1db6165c166425984aa3b3c2cb8ee104b24c54771859d1db60b3638385ca84b3095476783070b2e3b8400381251dc6167476d84990ff210ec015842284ab165c92d415f82be3b82127c1091f1108be16f977283e30b44378415f82be1bcc769415f82be111c0848f9882bf5a84bba81251dc6111c0af8ec71d9604241c88f411dbe12540f18edb25d2139400d805128823b64b2083d51d9e499c20c415f8006001cb2d815e833306b4764415b9da20794bb3412582b6042471881251da63b842fe80db1de5056e0928ed31dc21274003815905de16bc78c412787be10da092cee1093a364c08582e5024e049425e80d11daa042c9958ea70be20c3a092c5af1d9e1bcc718842b08823b6401e8ed51d9603ec09291ec824f0b940858ee1093a001c6c9915d1e323b3c76a932b1d960c3c2f7918901a210ac22384411c623b6407d817b007a01d4092d23f0599034625e85410981004608597508013472cbac4003800e364c0138021005e049476387151db6004476481270252000c24484930922122c7718edf1dba14b423085db0c8a1a9c75d8ecb2b7612c417782e502e23b3c7698f411f21000e0048edf00060044764802101a24a7476940d181a20566bae8ece800705640688ecf0e2a3b6c0928ec70006056c0cc8ee30b3a446c76b82e32785056e077815901a23b3c0048edf0e2a3b6c0928ec7021a0304bba8ed30e760b9416f815b1dc63b44384859d045d06660ac80d11d9e04947638003021a0bc41758ed71da207bc19a928682b31c5476d81252ee1034612c881905c23b4cbba81251d8e0bb476b81ef05cd002601680091d9e479c76b80091d9e0f3c7699775024a3b1c0f8802d04ba0b9c8f24009824a3b1c004833503323b5a004d75d1da61c5476d80d11dc616740ac81251d8e07c42728003021a4544004920c83333b2cbae8ed30e2a3b6c0688ee30b3a05642a380111d9204947638003021a001c76a83bd26ea0eac76894e10116066407d90191c6106660f884e52b6a47aa0acc7151db60494763810d05be0b8c7688ed7066a16cc4a640d181a23b2cbae8ed305ca1f140928ec703e21c5476d84e5000604348f5920d02de5a2c19a8e3124a23b5a068c08b011a3f8c76840118e2a3b6c0928ec700c6000c04481e90b523b3c2aa8ed301a25dd42cb80111dbe13942488e690dee059c3c983c5083210ac1ea8ed904ce59a47184011849e3b5c01385551da60564010800700223b8c0c887151db600bc00c86ad0332122c4098edc83330044771824f1dae1ab401385551da6056401080072eea095407881251d8e07a4044806300060434377870f075a0d240cc8517252d093e2aa824f1da515560088ee30042009c00382e504aa042c07842558022127477140d180223b8c24e8ed32eea049476381e90006022403188170dee1dd437791ff0b523b3c12a8ed5066a3b5c0ac80111dc6064401780190042009c00380d11dbe1c5c76885a50b523b3c10f87151db6049476384e500223b8c0f48003005e001c6c986950d46155428b85191dba11842ea827b0692)) (q (ReplayFast.packedGroup 6 0x42c260554d8c4a0caa79bc08b010e3cda3cbd2c70f2e4d62a9bc6bd073209ea913d22704dd546ea8d8e34aa5b0de41b88ac30cf63d04551550584823b3aa7dc45902b106fe0c981bf2ce615ccad78750a9f353eca7c958317a553ee505954d14291dde33c867b17290ce61be877706712a4e5d38a9303262e2aa7cc50b2a9d46ae8d5851ea9ef58dc99549eb8a0213f44f554f586065412a76c6511d45536e225900f8c024d42791d00f1e4606dc78854c986820622a5ec4a308c152167b681771c8305c47205473811e0af2576c2f107512a967e382bc950b2a945428aed025e2f620dfc193026e06faa36c60526a12b3e5678728a8b753ec1a954558cca0d02a20cb75154e04dc5ff53e3956e04dc61e4ab994b62ae2567c70524a1296e9f18acf07162aa22fec5fd14b604dc509543982125d32a1ad4352e0604c40978bd6a86b29844f88137143150ce1c1837f16e94fdeb1d8b9ca7e72e2c3f78b76a42b082433d837d24294fc61bf8677101a45c43b286212c7d4fbe1be8352a7c70dfc1be8ab6a34b04dca0941bfa34a06fa7bfc1371efd4f56a36871ca797178432253c385b20b5485053bf836e58827bfc2091efd4eb609193fea71f0e2c34e537587161f8a9b6c6510c96311a9abd5cd0cba31626b0cd4b1ac149660f092589a5b16146964ed183c23b426acc03d1ab10f1624883c4a62f1954a7a4f9d86e23e7298ac08b2da94c0629d951ea5ab0ddca3952c789164fc283dc10b20f521fe361887e833315040cc52c3820e53da939c10b262d42a604792728b0f161485442898b0e0a2295bc0f52d214a7624b93aca02f137480b5291836e4b52811c6952045007e015801e8c171aec3055287810e585a0d9c1f503654a0e0829356a5030e7cb375249821e492293cc3732ca53eee3308fba9b37018c6cd401f802e007a938c53f29b5340667b8d070a9a3402936c36f2a8d499e124824d044a5b2a2d4c52d0b5146f602c91bca4b303dc941525183d25ab291fc18313a548e614a96b08deb018c0f786f48617125c185523183ee4f221ddc3bb07821a4a909c17124714846176825ea41b0bcc30c51cb8ebe0cda8e2c5f52841259632d8964a30717c41b294bd2a8545ae2a6972c8cdf17143375163a2c6455e24d80d90ad9271e2fa84e3283115563618377138e15528a8c5412561450e0c995cea2674f543335131825a568a88fc5f12715446e2bf9592a18b17148b741bf826e06fa861cbbb173e3d145bc484f8b1e213c721507b893a130235bc56320f614d429881f70c761ada83dc68d0d065d7a824d03f01e2158c7cd503f8ac2181ca4d503b813644cc152473b85fa1cea696c60126a217ac2f78e0294bb17a42f18a5185d6183a228c5f508a129365268a5119de297427c8d2c9ff3022c9084ee980b61022764cec91dd23baa7f2c32707d53f8eb44825f05da0d9a7eac6610cd93e461cc8f198c0244ea721c31b06592da6a76898c966f0904a7692fc9403412c7ef816f1d2127e6850834d215527de2bf89268e2f3c6459b8e431f2213a428087170d8227dc3388b13164619845b4825316c91c5e274830d0e2e2c4a4fbc33d13ee27e44fa85c516d2094c5004f919c862cdc78c8b450b8a2d7c2bf86190fd21f4497e8b109c8756dc7214f898ca248aa3f9c2090fe51c5e12087171ee709246ed4e439ee62d8238bc2410df21b348be87d52346135c38b4b6984820c64721873304d52cde78c8b3716d213fc7b9c4e916cd3d061208ee096d314047a08b690cc217149d5957c96d314042748f4116ca0c0c59c833d164647ec1298b69125e09045894f458cee571a7a0c9f90b8a28044fb958b13e92cde78c8b4506062cdc7a085c516be2c842bf865b04a63d144fd8b1104824bf418c87cf0fb21d743ad833b02da0cb27a2cb210cb60cf45ac91fb16c655bc2fa84e29e8356dc5b04f1989fa13c45ac4ee18df219f43ea875b1dc13bce1218ee38fa21d4c770d7230b1d3b7e2be861d106e179276ec2b51db718fc4e74ed986fe1a7276bc56f034a0eb276ac1e3041d3b4e0bb92ce9da305d49b64ecf8636578a766c5af2cfd182e331855d0c161aba765c48f22ad3b2604b8ee91faa0a647f24ec7806e01040218e889ce70fac8c24ae980365aca3d8c2ed26211e565748795026204dc50b479594be04bc5ea45118d863b92062c5110f621e543c487290822033c062820e9cd312442b984dd08225c7c2884e31a5861aca6c9c49708c135662198e9f241e47b265cc1110df9310607693f69823076402981d6930302344c04a9d8d9a28fe311858c945f17bca5949cda71e47124c3c11b035d253602994c89123014c05b4819ac36304240bd14318b1204e6a58d668f8f156c96e47c58bda50d20ccc63103311e6e018828f05d639ea3ccc7990f3639cc13290488f3709a41318e708f3340fc737826720751dd61b1852a8103013c040473b8bea3fe4964472d8bde0a141b882c48e2f27342c74715a186427c1328ec48e132c549648be68e0f188c89c46f386f2075a353c059009e062a0a2c02f003a05122fec5fd15ca04bc5e845fd826204cc54e450d930e17f4283850d1a59096612c8f451e520a4c79e46a38d021a3c1e445fd930e353c4c385011a6116d66a4854d1ab116ce34883ca8b4b169453b8a6109d229aa2d4c1f92b1916962d295ad14b9) (q (ReplayFast.packedGroup 6 0x1b41209072802b03a4073805f0046009419e8021002a052c94f885109de01a42e2895e90a3217c01289612b9650b2074c023004a039c19e86c1004200543368661029601a4277942d253d039e7ca802500461b04338866101ce47ec074860f129201b442c88511d6e254a42fc023004a1b04474885f0ce123a60128023067a247246ec6c306ee0f42012c02511d123062a3887e915f151c2f9949a909b098c6bf433184a63892012c84d131e0094a348330909b009442648359bae099c6ec46eb8bde1792012c0250dd625244a288348dd700944858343115e3c9412089c2842b19e491542119f563afc72540c1842a0304108402589621bacb95802490a70a14b4c87558c820b32375c6eb0eaa151c1a1802310fe24423aac0230dd60d0c79286c3004200540a683770eaa1ffc40f96c30046277c32b87e328321a641bd838b13ae17cc1e6893111a2513a3aac6eb06863c9409687530eaa242446e484984820cb23aacf25002a00840a6865100460ddc361875510220dec1e6884185e659da3aac99509da26ba012c5c900491bae429894912822114276884080d3262c4be88f100da01ac03481532862396a06bc131040a094c7c7402381ae01ac03480230dd64d54a4288c08dd746bc06b806d00d601a43cc96b502f605c43758e588b3309947ee438f9c6e05cc7644333a08e39fc132904e81cb3f140de8e3e81af241c06b884906f60ccc072838f2a1d0cce199956b0ea90e3e06b838f107e241c424837b108a166433585c5235e2144181857f1272216435885f30c261fa43e892fd1061212606b891d01ae20fc48388450b3201bc036806b2b9621248d783031d6e588a072c0d7071e20fc48395cb10a2197c33480e49093035c422859900de01ac8d783031092438c7f5484981ae166441f89072b96214457f885906061564a9e88488eab1d5419849598a2e11824a8c517032d23b605c81d281cb039c07283ab0b2e03a430780d70b32216441a85f50706442a460c06b00d23db472b816d1c8922ee0eb92bf03a5035e460805f11da22ec00a8023049a166407380d706260c0c120806d00d63f5c971833520d5230683c88c091ef0c64a7648c7863221aa460c95912d2231c07380d700da23044c788f70626262ca1448f78b8a507246ac37911a9231e4b488c691ab02cc2f882c6918f231c47b838f01ce035c037806d00d601a4189834112a2572c2588187025a3a3446a897312120fec31248c792b223dc2cc80e701ae01b403489a90626231c7f68ec11d3250744d78237134a17d48da4fed918e01b400a80230b8a50b412694289d1b094c7ee84e1214925a6181859892cf1aecac04955a3a64942488c06b00d2008400a814d030d23de47b890786820e3a47bc9552b96241c45788f70b32039c06b8313285624e448882410afe163ead5858e927303a4073806f00d61a542fa860f12712566a2a838e92ab23c447b895189d20cc21c7cf95071e2524420438f9f2a0e3c4a484ed10892526035806903190e3e1c788539f2a01ac034818d10a525160358069004200540a58f749283141c27d897c91d3259c474850309ee25f2474c96109da257a45bc8b721190e3e4a080e701ca47ec1d5838f0b32035c18988e912d125061c794d690eb1984338438fa3f6039c06b83130b320394036806b075621d41c785c501ce03a430780d70626250448385f5285643624a0c59901ce03941d580d7062623a61c188e890eb2444181887492733fb427090e491d30c0c867438f8cea466c1c748b78b3a424a2ccc599128225522ccc9450b32256449c972d0666572c4a880e701ae0c4c7468559129219e426588b70afe4bf43e794f111d13a360368069002a008c1268ff3210a3a341339074ae5b5cb44a8857f0a8e25044aa859912b253842f988b725fa1f3c3e4959311d15cb649c894112aa1664ad28958ae5701bc03697258b0a52563009494938f1f1431f93808b335c9434a893901d2039c037806b128a25044aa95cb138e254430784dd09be16624a0c94509da25024e3c9451272572c4a88655138d5c9634a838eae070a341b656d58bde0a149c8836b0c6e19040ff869323fa3ad21b2c64506ca5a9ab59c5e30bd20bacb5356b1863a0c6c5c1557faafe0eca9cec6250656189c316939cad5b559c309561789fe2c4277ec2412e49218e77e88629e2f064c9bc4efd9e2e06f40db8efcaa97552cb0b8be4a65f5d8400d91e501de4612007c3a329360eb2005c00f00164cbab50c087011a3c328f9c08923e55a6e29484a107d95a661b88366a6db193c9b650db89c2436a2d2c3d523ed143628685a4a1c7138426f90e2a3ef019c24991f6ad23135c734566facde159a7f8c4dd1fe15a2e35d860cad03134c2688032acdf15bc35d86b09fcf434c2708fe6aa9f4cac077954ea8db51b452e56698d7615eab2dc679291d594e16684a31d69591e02a824cac8319dc33d8ca4ac7717bc2c582830bc958861b8828524c92b1609b8e4e9313024c4c44ab981b203b42604a5b9572296c56245918afe09042c8561797e2153c5ee56118a96152467f55e38732573e1b783669697140c27f8b4aab8f19dc9cf55b5848620caad0c23f2b4156be0a081d2ab5b014420555a397c613b45ec55838b12117c2f5557d81c6117429a8537261218fc2f5555d83a6077429f9632aa9f) (ReplayFast.packedGroup 6 0x403c696802107d612947dd43ef804a0d3e1a785d10b72161c8ad8d2c869f01ac453834f16a10fb631d83ed2d364c7a1a7c3fb00d6523c68684ed19f501b61a7868d00da0fbc2c2900f22b621624cfc06b0f233d045d843ef804a01b61a786890d061a3403686630b0a180480786b122b65ba2036c06b114e0d3c5a885c7080601ac1fd90370f220fec036819318460fba3c8d48f1a050fbe56d854309710d3e1a787910cbe554c1f748598c8e197c30094b91f4a44ea1f7c46107de191ca7f479190b20d3c8ad87910ba216e23c8c34f00d628c4225806b07f624121a7c791069e166c01245ff8c0e53821a7c7910b3601ac453859b080601ac1a78ade8b37161430085ea869f01ac2e38a310d2a01ac26483fb219a277c81b9111089a01b41a6834f220e1ab42f591150afa162416b86cf2c5e443c2cd85ff2d2501b60368c74914f339c4eb8ce48f2309c44cf8b4d0f22191c35c865f227652c4a0086090bae17742a3828f0d2619141bc8317114e33846348bb11e2e2b42453c06b15be229c60e84c907f6308c035914318e5308e035948e914f01ac56a8ad315b6203426388a68f231e4442ccce719ba13b466f4791933e21643c88b4d8cc61804a9c900e8f2301ac3c88a3199e633c44ebc64d24551e461fd89d68bff1e442ff49d780d6523c8be8b4d04862eea42cc27110b2308c42c85ef201e01ac56f827113ad21662f7900f0b8e01ac42c8ce119ce31a466e8ad119ca13241bc864d0afe28c46e3925d1c4528c695884ff19c521662f7900f00d62b7c2f7900f10b2171c2018a3090b354b41bc8858946317bc807806b14622d466798cf10c9a01ac9154a318bde0fec71389df0d261a842f1857d22f6249a4cfc27106f6267c51886470cbe5a742f7900f16a2308e6708c691e2e2ec25a8cc2316a233b2611cb51183b31ac78b8bb296a30fec035880d291e1d9463992eb177528c64cf82e906f609c40358a31183a0a3c1188c6d18462d42636d5150d0e403a611c2e9051e162c118840300d6171c61185e30d0e5a9c32486ab13be0fec60f8c6b19e233ac18e857f2279308e35686a91b8e38ac28c8e2c983b0dec518806b0bde403c4eb8b5199da340c5a1c3fb291d275e4eb8b431e2e31aa5a1c06b099204dca804a3180d63384634819326fd267e174899f0d0e17bcb5386630cbe457c355806b14622d0c5d89517183928c60358a3115bf33b468195bd291d28c6201806b13ae277c1fd8b452a2e307a4efd1132222146481b49d7928a2ef24d4c51919ed267e1748403133e0a3c7cb82310d5a180435486471351267e1bd827100d60a0c4cf86470d721a4cb168abb152a4b64975499f8806267c31985e30d5a18044d4c5c71c56371c7168e270a3256f4676499f85060dec138899f0d7601ac684880d0eca4bac6358c7109fe31d24cfc6932c5a54b442ccad30c4b13b456a45cf86e25b52035c6770b9e267c33b85cf0cf2341c67f853b19ea01ac31388590bda275c32386bf0a22447c7c98cb116a22b7c5df8301026e090c19687570c4a1d2c1f882a5012e268a42cc5cf0cee19e468389a919fe33d442c806b19d2100c1fd8d6d13ae1afc4ef8373034a263cadc836b0bb2190caf049df8b9e19dc674806b1f3a2b7c5a8809b20a236624ebc5cf0cee13b468749c3ac6e492a4d7c9af06c6273a4d7c5ed08b20ad42f3858525d9216642c86770b9e267e68594e719e925ae9c096db0c7e25f242cc6770cf2173c68389a90aae07fc4cf86bf0c8e01acaf8885911e2005433b85cf12d601ac19e9675261923c6aee84bc90b323c442c92ba935319dc33c85cf1a0e14ec4cf86bf0af5269667f84ed19e9267e33b85cf19ea19dc2e78d0f09da33fa4b9c4a90ad9173e2e7806912e6197c35c866d00d6191c2e58601227623c425c49958d72197c33696dd0b95263e1b991a693171fa4ab2497d8a7a116415a96a50a6925ce2e7806919f925a6ae08cf292c30054b409533006501a629d806892bf14ec2ac863f0c7214c42ed893092a7371493885d91b81252600a92a6928b2ed42768bb2928318044684939861a3832498c5592775247629e92bc91e314f422c85ed0bce0d6434945cf8cf2173c65688f1123a191c35c94e1126219e403582f306022d242f782851d6a4e2cb1085e70b1211e4b304931923a19e42e78cad11e244ec1bd883e923b19e4682861b0cf2173c65683032ced244618096769217157498f4907873e182435848f18cf2180468185f30cf2173c6568c2311d3188c18196ad2b2520feac283b28b9f01ac30d86790d7a0dbc1cc883f11d215644788d050b9e1ac42f993cf2265173e41f88e90ab223c433c806b0c7a198caf18c231a0609842e782531bf123c633c806b07323e4489d8d032cfe308c12985cb1bf123a6035954119fa217e19e8a4c90b314f4428c5ed1dc921163318e7c907f01ac41f8399296233f241fc06b073252c433c8281106334ac6824281aa6a18ec29d899e81d318046fd40e7a75628c2037c53d08b217b49c08535228e134c0d6406b8cf601ac6358c7109d231b2036c4ed18d901ae33c867b18de14ec63b80698ab259a202fc0151b824dbc1409680804b172c76040238cf24502010c5850bde17ac70194b8802b217c83c8025004601b403580e7067a00544188845107e572c75b802109c242fa010d07900de)))) (q (q (ReplayFast.packedGroup 6 0x6a429b41a786e200bc00c8c0b165a09f40d380f0980b301460b4e3b9e36319471d90009f8b19347e24ff3826628b22dac5b50a9651fa549ca9327e53fb66a284ff1ac93faea778bd49bf30dbc6fc4fdd863204dc7e4c3fb2a993f16327865118853b9677282be9f57337c0cf85591c613e860c88f9b812e5aa223ec47d08053e5e327864d17bd3e56b9f92f90d5d3e4e02a805903b93c9e059931a9e4b150c361919e877f036c07784be87730ee41df4d1d89fe347278ccb9706fe2ea278bcc8109e63212662cd4109e634ca004c009198a13b465d4ae7a9862b9a101c20b0406082453a4aed83ee2bb2772d4d505853b8614288fe9d9314ec3494ebf86ee14fc0cf8eb7982202e4b544ea39f2e179a746c189031a0134a554e7f831206340a1807e9cfb0ddc8144e73857e591c1614e59a4f60632373c6e70549392e0ff80f09c571aec7154e3f8a7615ec2ad85809c6f1aec2a18e2b99da1602712c4a91845206e33b881a91830dc49e948418c9623041bd88411a0537e65a88c0a9b8b0a141b54d9b82d247426ccd65122e135b60c984cb28b534b622f85e299f334042a5854f19f134ae1bc80b30a8a0762687c81f0ece1fba683c54b22e134160c98cfa9a071b0c13d4cff826e3a8a1f6c02107da51ac67a4cfb901a1d943f74cf78a825a3a679c585278d1556490855510fd2306460881099e3180c30280f0933f267c9a84cefa2424b22676c55f0af533ae1798e5099d306745fd4ce79cb2339c0b98fc899cf39647374ce5929217aa671c57f166d3386b988bb099bf58cc3b1855f209933763b196a8969315742af839b169132c6484812d13b12b6e22c8ada87df0de41f74cafa5460afa518d63503ad18961938e728b0f03c4082934e87fb07dc0eb402180420ff41cc8a310b0e33f401083fd07323a6c1b786bd079a18942a0857b0aba157c25a801115b21ac45dac63d2bc51896657862507da57046138bbd138a09047614add9e822ed2312c62515b932be43f8cad0aba5aba656c87f0abe160a140c5590501262608180ba802b00544c44cab802a5a02654c0152379329e00a926c98ef0054abe4c75802a48c22aac0150aa931ce00a904898e300548c140af802a02ba637c01523dd31b600a9204802300540084c6b802a5c6a634c0152e15308e00a97188ad700542b54c21802a4a6a60ec0151f35302e00a94e497f70054b3c4bb1802a59b25cfc01524f12d4600a930c969b0054add4b49802a3c9a5a2c01529452cd600a9542965b0054aa34ad9802a49da568c01527912b1e00a93d8927b00549ad48a7802a4c2243cc0152615160e00a929281e300540784581802a44b2019c01500650ff65688ad907fa146ea338cae87fb005456c893d114e197c35c8021173e2cb4563813722ca3b0460585cb04822cdc4e2860b0c5216042c187570ea2241c4a096dd0c0201a43ea874b23522cd4124830d0a8e157c89d8cad10f20bf4a418fa10a3a03c4929851b07fa3f5c84482d701e6123c6cd4b2d8d72191c1b98543289a32ac65384c707f659f403485470aba12f40828cad048207642ca81912aea1f3a56fc20926992b664538ec10b962b5c1bd8f1895af01ac8dc49538ab2254a56ac9491d692b161218ac493bf15649c0499fa2ea170a010c9df0042267c22c85ed201e00924e6c57f0cb257124cfc99f13be273432f93ab14992b4e99e8534933f01ac3d987e915aa277c0108ad31d82172c4cf806b0d9a1f342b18561124e15f4300913b07461ec417495831f752b5655d8ca895a726544ef4abb86061862555c5f123112a569f79125149f06441388edc93bf33f44e6c06900411f7e00a86630c163e6a0dfc5f12965039e120857f063253c4a444021804201ac4eb865f13be039c6768c6b037e292c9d48ceb19de132c2a49143053a2b4a0dfcbb319da01ac0df95b5168906fe35c864700d60dd42f8900b22a22b4c677812f040a2732073c9df13ae039c32f93aa81cf1f7c01089d713be039c0df8bb71692293c18d813304860cb43ab87d50e96263468192fd290615f413885ed2de506fe4eb91fb0042275c4ef87df01ce0a740df8541029e0ee4518d13b0c02009214ec3770a8a053a073c65f165a2e342f680e70266090c59b832f16d215f43ab8c7305fa1d2c300829d13d709c42f247df93be275c35c8647004201ac8058abb15ae1ae4323900b0be20dd48a884c913d60cf456f806b152a2b6456a8db90a920dec40686cd00462aac3b287df08964bac2be8271264127ae35c8647201617c41ba9151037f27ac264806b14622de40df8c2493d727ac56c4adf80d628c48a18c250a92308255dc6470d72402c0358abb171a58e418c8bfa93bf277c568c8591765277e4eb802113be2b4456f806b166a2e7c586c2431dc12b7e035867d0eb62b7c71a8b0c95bf01acacb4adb8bda403a568c6470d7201ac8058ad115af2edc8d28ad69463064c40691430eca28c2568c6b915a2132403591430a8e53842f9942095a3191c805806b1e822a52518d56d06a5277e0358f411719275e2c388a787da2ef442cc06b1e810fb60358f8907d9161e67996e317650fbe2f880b305890fb62768c20869f00546dc839d2cf20f42036c09703a50086010834f004a197c32396dd0b0a14ac0fc93c10c89008603686350c7618fc321834f0d720fb41f796dd0c02) (ReplayFast.packedGroup 6 0x52166f58df704ca363aa3fc2f1079951a61938f80a10b024404a85349d6f18442338df18be637c2752d69b0bc53a2e7408e791d1533762a183771d6d2ed62a1908519b92e665ce8b991d4a2e2a4decf2528d224842a195371c5626f416f8bb4a8d3150c361928b2a6d519e1298d4499ff194467f5449aaa248aa78dc13728911116222818f1e365d02a2ad40317212f6e5e884ed17b5422e08382c6957f19ec55f4df98d220b1a696c1f901e133d684590ab04c6433a467c61b119d294e22c87c5093a2972287ccf11a590a1e1438df88a0f143c67a850714a5513e3618ec89f5f346404d8b609f473ebc72682651f4550c6b2a908aa38f13548e3542f81aa038418988b4a6df024c04780d501c25ca24e9d36f13a550b695a919305853a561df932a9cf33a0473c8e94a85701544d1499f8b0a267a9e9c30327a550a622a80f0a83b0a2c0785417993a32242748c90a7c3182430380f0a3ef496c13d43db87b647da9b3c6bd096e12bc4968d030d6a1824187431580aa0c52833c55d0c721aac681815f26ce007483353d98d7a0e6c30653d385fa2cfa9e7c263066d2bbe33185ef0c022bbc807534d8d7a198c2f78601201e03a435884a1073a159a577d34d23112b965778ae309962b929e4cb6116ce13a45b7441f883a107a3f9c3030fe54efe1838580a6b74d6c61d46a188b214f44e785350c7e1a843e253bb8c7e178a9add35b18892bbe26484c715dd4dfe1be91b88cb34dfc622865918a94dfe32d865d1aa54dbe25b91dca6b713a46284b2f8cf219ec5974c7b8cce48ac3ff86790c4619ec3e88c83124e31ea9abcafd15d613a457a534d8a46526a99ec4b11b254c2e35d86012df603a44b3827f26154cee06d84c0946f19e433d8a36a63f569c3664969a54625a298dc6790cf63182986cd531a8613a46b14f879e123e1c001530b8abe0e8a11ac53f0c76599431c95950ab258244b085d904694c262f285e70b121182983d2952d1a1aca2b1c56325b94b8e2248e3d004134b691c8093129234b401951158c3a52fa78bc4a914b9325678b84ed09fe32324bec6790cf6320c27f8c9492bf15644af89df12fa445296cc5ed22a1327eaac861b27ad305664f930718293f3e0c88edc9cef1ecc33e87790ede5bc2730ce7702f605c47304e779cee05cc7e747c78f8e03c28e5c10b23954aee1b383ab25630d9c0fb836c9993332440c84ed2c1d174e2c585d295a7455c56951cbac6e0c4262dd61928e92ff65fe838b0706316a5fecbfd06fe30326b0d4bb090d174e4a485d3012648e26a5ca25144613a45134cd581de52d23cdc5890f36357a64fcc9f19aa0df46294c9381b6037430745d3929217742e980e11ac1206640c8c9298bf195c34d91cb1041206640c838b2c36317a2dac5b51a9534ee33b86791a75313633b86791899106e1f3841b14b93326664961306fe0e0c5ff52a78bda4c8492e85e2a5470fdc1fc8d18948b080c522529f8b5e179294dc6790cf6325a8bfd5cd22e135862c4923922fe183a6afc4572641107e20f858520cd16d62da8d5f0a9235526a5c5b51ac9204e6a588131ac215246ab529381b20eb2945c57b02164a0624d84bca4f3026c152486390c638ca072c0e52e7149de72382631c91102601784089c77129ca4d486390c6099471d5271a12a42ec1328eb899cb5a3c67248758d8221d2749ce95085a3a4a672c4bd093a31bc0718ce4a4db07ac2f2525d85d60a3a924d23922ba07ac2c4917ea47317942f380951291475691691e70799342e07b91d4852f41b479582972141340681b83ca99f333e468096111a1548c601c80370005483607d82129c7b4f8471e50e1886610c48708269212d481624d857aa3df042c99d51db8212020a8e9c54d0ca547460108bbea37b593c9df9218a36b4db433351af871651ba8d2c667153b1ffc40087d11539467e049808f282d466e11b9404a30718a426c517b8126023c1624cff863233fa8b2cbc109fe2f1a7d5c6bb1f5534561be921a928b251428184f7179d34466888d14a00340045e784f317a5457e1be93ef036e5c228a1c5592939450629681f923b544f613896c6a25b0904a6e4b3985fa2ce2890c2531755445631d904ca227099c829511184ce433a887c241047e2c2a885d20d11a93c6678c8bf09fa35bac5904ced8be61564a9441a781ea3f42013c027034d338635d8cec925b0e64670405f925a017a883c3752c0143963279356a1c703d491c47078c361c1a638c0892d410d761ae8c709303019c4c04c6b811e31aa866c0eb25013f460218fd08aa707b42a950bf8072492265cc1791971429607f97689a670234a1746fd82f21bf25a7c67b10652d2e5a58b4e981755146054b4bac4e2d2c2848b5c95cf2b9c27f94d294c7298c27685071469298e51984fb1901143e281850f14c526964d284f70a0634ca563c3a1073e2b1a844d36d245523b62a188eca10b150cb2f811b2d5141e61c58b92a0eb0dcc0ee4ebf81b23afa839c6810d0a0afa476d4c9031e4ecc03b80790de623b2835c1ff2515413e08d814a862b0acc18a50498996153c8a15037831a3c6c9ff4391872213fc2798c32a0532e0c27f8b7ca00313fca6647df895e12dc5d887df0abe5a2c2c0400f893612740074f1b831e04640c64cc583ee47f260bccc509fe540a596c1a9165a14d43219642965b)) (q (ReplayFast.packedGroup 6 0x2c7447b8b2b151a457ca358b32951b33745464b2b96822cacb6b858522652c765948a81163e46f458e4b09923a31cc33388070f021ffc83391a5165e1d9c8f98a9516120f645ce51f3975e46fe33b87b2a34b2ddc5c48b752c8a2c1a549ca93175d466633c8b5aa2870a346054c738c9619448cc9444923b5b8c48e4a9d87e22a7255fc679157d227e2f88541113e370c31b8633228524768df837523e61af4a7291f3234a419c64f83f1123a1ddca4a922a923b1af41ba85f108b224744d1941f0c6218cc05585e904fe31ca8f9d1a528d647be5ec84ff17e1469683385f10a82227c6e186370c66450c833946b234a257c3bb94489d7f15f475f51bfadc646fca6451958d860dbc2a092bd0c6218dc8ca953b2a6a07e45a651bfa0ce46fcb7584b1168d33fe5948b6319fe2a328dfd067096225128d2d445108e2e728ccd6eb16512cbe3d994050eee090c597516b8be605626f8c5f311a124d6a1b8df1126917f622c82cd10a618fc2fe5143850a1f4cb2993b916a144ce91087ff0ece216cb63912b8be609c49e35085850a234430292baa0cf231411b870695df2bbc9a64ebf889609c42f44d098ffe201c3a987670f0246f2467c3fb09b11dee3bc877b119e1eca63dc7d3237e394263bc37b05e61b42587c5f52235231663b88c5001e3afc32886670ffe201c3a98781225a31ec587872d1ca2040c179928d1a120eca587d133161d3afeb718b7a9cfb145c8ad4c77918a003c60686511742481c89648c5993e0feca3596e3001e19941a08b7d0ca23e2433386791c3e2f642e488c518ee38de4a0930a9abf09c45334d0986f62302462c00f0ca2199c4038781174651545e98a9904120edc1798e51247a2312676c6012285337609f83192bae32b61319198993f469430e861b283531de40286d317462f645888bd10d76327c676956498d703fc6cd49bd8cee1b324d7c5470985167ea0c84dd0b3d25f608484bc92d716246af49618cf634121a7c375069d24c632a916a9133150c0eb4203875e080a433c92119591ad633d948e8d5742144b045fd935e25aa22dc1e923e50d7606e8c76850306d42fe41d181220d72095c10318d5003ea51800f0d560e640e8812b06120e7443393e083a31aaca51812b0502003c45a839908b607441ce93e088b70e6c35a412ba9461af400786ab073204ac1cd839d10ce2fec2f78583092e5d7a095c6ab29460a0400788990cca22d41cc81d1176204ac498934d0b9107461bb92d5014e1a34b6981dd023658ca095c3770cca22d435e85ef25aa0b1c5d880ad08b6128425285e30c7e190431985891292462420581cd03a20f44095834303024b8a22dc5ef0d7a5d7c22d8d92926357d42ae863129352266a5186ab0736003c14086b58a7e17bc96a9189283e18c463946ab801e528c14086bd04f60c1c18494bb0d56180443393e11f8a1ad444c897d245522662b1863b18e51ad671b968e8d5717bc35e827b061253b435886b50c72178c25084be801f003ca5186010d565b8c7cb94c28d57528c140800f0cca180430486ab0b0e0d0c2e48e7d077a161a355cebf0d7a09eca058010846b0ddc35e827b0d62497c93786312b2a2262007d4a3050208d44988cdd0d5626f41cc839b073a003c2b34cdda9460a0411a89310d7a03a4a4d864919ba34222c3d2110b92161c895959e9a1319942e483431c3e48aa66ed2110cca1724a51828106ee0e640da94c3048242748489047077a3a6484381010302060c07f8fdb2aba043490949bd87320e745da81052746337400c963292630ddc35e827b0d621ad492f926f0c62159c4de8bb520ce56522c3c5c91a1108d6a5182810cca08d42c383992dc6554433387ff2806325246ed3b3030d161e33294a3050208d435e827b24de4fd211ac53f1d7e0ddc35e89210ab224c49b380e90d6a57fc31d863d0c6247bc908839b2a3e08d446e858702860d0a140d6e30501539e120813e8503539c14095510cce51563ff945509fe2f1c1fd8a9ca92b19448144281adc60a0263dd403171d0a0633294a3292a539c14083750d7a17bc30085c92aa231eaa4ad4a30502539ca7683750d7a17bcb1d91e729de198c9a88585292a24c48ad54efaaa219942e48c7ba45631ec6b78ec8a9db219ca7654e785020dd4a7394a2a9db0dd435e86b50aba157c5fd83cca9cf1af4a72c39929af0a147ce944285030a04a69d6e3299344cc462d617162d0a06b718281118a44ce11f8706918b2c1c4628b0885031994a5193470732259c7e282f3050217cc89942818732259c2e48280a9871c1c915823f0cf22c529a3c39906de1af41e649678c02259a140c28107320dbc35e86b50d62157c31e95cf232a0a2c0d79347005e23ec1e6810725f24b8aa51d6e3294552ee2f78e510e5a4b5404780ad19d22d44b298641129206849c847c79242150ca8f87c6a9730b34b298460a96b19dc7a054ab8ca230f2a51d46b2b454a4e06d9293079933a614288531d0623042518ce8a22b17bc1428eb51dda33c493647078e0e44549155187826e461aa4ecbc907f62f527f6c2fd0c313fae17e82a49a134844b5c4b5f9a1216544c68feb1fda48843ff95210b82135c5af4d099dfa08fc1209616969719946849521169539f6a4e959f1d3204040c18e7ca93b5a2412e967f2422006c016827b0d0248e2a44d2111d31) (q (ReplayFast.packedGroup 6 0x27d24efd191146126663ab87510e961d941528fa11331273ea68898c92e70fe45e049498caa153c261493d8cee4712210d1750842121a49acbef28762f5a496cd2907f6351a2d9c6830b65210633b8840922b347468848d5a8da2d32420c2431c9d1f0e2f684590956297431f89cf270207e499946ab85060fb2350d10d2085167e3ee881f0b3d11560499472840302bc2f6813f0a8a11541bc80b3285e10744ec81d91f26046c4a494f7040111560578455096219942e8830d0682435c18195e88c9b06841b64155866a055227fcf170bc5115e22b8032883b0fbc46a827f2655106e20d841c88ab04fca6984ff08aa199a27fc651072111563ff8753200232c41c8441d86e6268c31f8934883717b42a28373083653644d1441b834a1a821f6c53f2bfe1aaa114d541045217b42a283770d7a550495e83cb07a245148a382e3073a19341f68841005a0504953845518410fb62f686bd228a468427f893c8513107420d40af827e0a2405783ed0b0715142f8941f06ee1af4a3c8aab0c6e1f0c8a2914b01662764b54811b1082160c1e64841ac661f1435693808f871af41cc95c32a6a389435843ed87da534a326c399073a193405484ff125919362a2837710821fd22c1d4790d661ac40fc82e50b05161e5248ca8815f04fc14480af13b204b41f6947720010f1e6749620840323fc46a828326a902be4ef8249051217b409f85450cca08043198585015e0ee41ca858684030a242f6820111ce2452100c13f06ee0a241f689df126a1f0c100864d078e12cc4b943c7aa2244dc5af420186ee15141cb819d078e563c2b282008f870fb43e1497399e225ca1e3d25f072e0f1a4efc3ed182e40044258c94815f0ddc32096490b1616240578b9f13be016c3fa49df8b16162432085ed0a8a573c05785e1090d268e22c95e08f8719943e196eb2a9125ce2f693c70bc60a2ca1449358a8a11643e296db165a25ca433c54508b2067c29a4841ad52046cb0a89a30ec50fb609f828907da219c0cc88410959247644f8bb490cf04fc49086c30a8a0ddc2f692bd228e18c44ef84ad0aba157c25a8235925a4f8411a44ad924212d42568c1c87db04fc14483ad07d921062a280b32d5207e44908c6911fe340c1748b4c875b151405985f10d864514b548921113e21fc0fc83ad18d2340a1f6c289027e12c41f6850310ce5bac4208b6290cf21045ec43ad83fe0eb417482f1278d0a2600782370512429c8004289851204fc2b08629923a0c1c4334289801e08dc144862926da44e2314c61d0c564822144c00f046e511433387ff0fa2165489c87fd2252201436987b90c5215f4a798561027e0ddca4e828923de45942f783fb17a624d43088bd10be614fcb1d87c79f260932144c5ef149244341bb85432bea3e4c31a824d044a0a24af985e919ca1f1c99e4a49806251ea4e3d5f316a12476490887f1a0601a4a9b8b4890cb4f844604777a43244c44cc46b7a2862e7a326c665169655522b0c249001d13fe2f693e114e50be6799859d1eb508ee1219134827f419c11d82f909fe1adc2b086510cce04fc11b80ab0c9a23dc09b96eb23323e222b0c6510cce5bac09f87ff100a08dc3e886d30156158410a8a868ac317b422c8561201e0fc4a1f8a888d6f1adc27f82f904762474833877710ca23dc32886670ffe1d9c8af81371f1219e464148658ca2247498d922a8eef194433387ff0ece23dc09b895f0eee457c64a4777a806317235bc2f90ca208ec83386b7157e48aa35bc95f1f1219ec56084f3157913fe17c8651123a199c11d906709fe19343288667100a1b4c3ff87070f6608dc33c80ab174e449c58a464d900a1b4c54e856188b214f42f689a32cce041430885f3138e1adc2f38561283913fe17c823b20ce194427f8777245513fe32886670ffe257ca018b9709fe2e4217cc2f92dd608ec83388650c9a429c11b8a4901562c9433c8f1b1fa102ae2f68371050a1cb405880ab12d6023c59a8c0b25622b1c9f084550bcd292683396eb28ee04dc2fe8b208c9b419c54089410bfa2acc558864d0429219652d823b05f2292483385ed28ee04dca208c350cf6064c915937910ca555a52dc23b20ce17b422c900f1f8a199c3ff82f928065104a3b4a49a8ee327c26b8aac85f3247411d906716ee0be45ba8a49160e25042fe8f97042a2e02524c30114922e0433c944894932a3c4af8b8304121dec1db42f9951e17b433d82f9170248ac40681930c423e5c3b2835710cb09c4b7a42f992be40a211dc91d20ce08ec17c88652dd6292409f8237122233fa524c2f90cee3e22488c371050a3944396896b011e02c459a8c0b19aa04aa432c6510cce2004a358baf12222c6c2fe96e117d50be611d906705f25baca358b290bfa313484442f9a88a2e243338677245108ee54694e7151a2924148823b0ffe46d211dd1b50ea62a4c403878104760be4684967318790be68df8c0884771d9c3a98a93123a296c5538ab710ca0ed41d98811074e4bac90b80ff05f2079c2fc823b1ff12a4e48e8c1b17f22aa48e08137181d2a3648e9067288a199c3ff87fd10021d9c8948a8d15262a5464c86cc952b116454a8b9d2bd645ac5cc4a93975e2e2c9f98a932266064476d4a8da88a199c3ff940316e9292648e906718e6199c3ff87fd100e1d4c3b391290eba1e0458496eb1492) (ReplayFast.packedGroup 6 0x2a5433b9328865b576c62a8bf3063201bc2318d43152a401c19687d70eb2164c3d691828153537c11e87570e963faa037cbf31332150c361837716e2276c3d18d0d0eae1d2c39785ed2cbe451404b80a926fa01bc13883fd0bd24f1c9f093da9a1b537c62a47a396e23154ac48b711a4a266462a87a31aa6350c80384c708da537c04b87592cbe1eb409688ce93332dc45f9899918aa576c8038ec329bd26665b88c5517e6576ca6f8b4f0eb6328433e841b0cf2357244fc31b047a54c417e89988f3758e46a1472f8d86150c2f6914517e61e6c0598583113e5aa4650819104821cbca38837b04e2340cb1b926c8f3712c41bb86c32bb604b4777879b1a86150c95e8d0d1dd20fe41248de29ddf2fccaed8d43134631546ae8319065a1d643d6965d07f23b7e2588d0c80df2fcc68182f30a860ddc0ee89d9012e2dc4aed82a50e92468ca6e806e9dbb401ca824edb8cee543275ec33d21893ae607d92d299a34a2c668929309793a8607d972091cf239c6784e858b5e4ff2672cce515693a06a458bbe85eb137417a4e798ba2387217ac42d202e1e3c3da851484e714b4b3042398dd2123404680f726a6034c106823904e60bd489a4e4b8936392a50ac4ef09d22852732d3a3209e077272ecba906022c5a720c08b262538f628b85649c7314642a94a9395262c62712c2491abe37aa6b0d25f0799357e12097269a3b4dcc9c44d1183fe2b42674d1b3243133462a186bf10fe4a2c24d968f24d608145a881a5020a5aa2636d3051db1309e17e82532dee537a56ec06b15b92b9e52494b893173bcc4c549af8482520c4cfc74923461f34a98862b25f9257e2f796fb2d12267a48ec3032a11243eaee930e91ab3a14218908290cf1e043ad876f2379205e5739356866b3bbc19a8f2a9027137c732427b89be3f82105c1dd03b2046cb4342058d8209ea101c1670416080c1028cd08f63058c0b080d926391a763428681061a48dc56c82c48aaf3b343d84531815e204a256c98d200e1652151cd5d04a6312a11ac4251c7903061b886bd07320f1ca6b406f86ee1514361853100de17b4a3c84ad05463162037c5ed00de14c459386c30ae20ddc2a283af121e4af4151823f18b215742af8229049208d41a182fd01b6059c71580c11bb114c603783770a8a02cc0ec853103f22472298c199095a0eb2151cc3b0cee2c9c15186f90a621f549648c548a6319dc593823f28a2203c3a587bf0aad0a8e59386770df21f549648c55101e1efc3a5823f0c6e18cc61d853100de312c2a2869d02b24f1c225827126be3e84151469d921e180c34e91a116a23fda34ec06f1896243c0c8819d281e33c425a8c508aaf15142f6806f0b0a3c946258c51281e52040c8844b264209c47cd82a28a632e1c5a78c0680df14c455a935b134601bc2ac886680df14c455a935b134611642f6890f0d3a3064792806f0c66156c2ab88d48a634d6c22c853d121e257c2c282b5102e08944d785310c6a18ec32184d3195631b4a15495f836a257c529863f135e4e02529c5ed14a526be0da895f18b233a4ae689ae902f309c6888d1d183238dc62c8911102e19f4603876f170e593c9758191032609c476e8c4a9a3b309c61d889f170e04dca098c069a232c9c17e8c270b0a2e1c11e8ced956244ac89a4c278cee19e462c8ced18951d563aa9390949f18ac6af8ede9367209476c469d875e205c62c8c07170e1a744d98547149e31442a68c44936733a45c3831b2c1a1a7c138881f0ece3f3cb27469d980e31641d788170d3a151c8bf469d970e14fc33d8c3b0f66203440f876528de593c9758c55032209c42998c452b9a18fc34e84eb0d36314461385f3096e1794b7d89b292a71aec4a949a386e617b44d196db0c6a454a684c3f70c22221c2ca4a4f949e01bc60c4cff847a2d3a537c3fb2995299e09b81931c8651f49af46258c4a4612433c06f183257fc29e8459270214d431d8b871f56293c62c406f8d86219c0374a4f980e33a4527881f14dd293e18d87672c9e293c5334a6fab9a29ba674c5f30bea53ec62a4ce5826e30ea2d1c57f0b450aee02a92bf2d920aec8a94cdd8b5a4f924d2c9a52cc532c61b093c0993313548bb4b6388e2579a2ccc59916c63af41318e7909c2396a5b1ce8104d2099c7e94a799eda29e40b681771cad29e67b68e411c89290e53c8a270706290a1f5c3eb1f2916665b184e11fae166472e4c83a1b63fa2639c27f058931a684a90df04d23ae2541c303150531762708f8296730c0c59c47b1a2761ec4a704c4da1c22d8c2168ea0984303bc9314a8984a62a2260bd68924b60af2204c01908112fe67c08460976b4ad4845808297330b8c89d4b639cf2420a5afd2112cfe44ea5a5c06100ce3ab25a4c495092643ea357d2f727ca1aba599c49d0c1d2cbe8ae8fb6965b5c145014b2b8d06501a594c7f90b852c96857849121652c7654285f50f292c6e6b5924105852c267c3842d1c712b1e29e81be9583191c35c900a953b47e454e45298a52159a558d4092af52aa62c28e03253d2a9eb1b924889ff17bc22f84ff07d92a76b72818e818306d42e8926f061e411c54e976d01e602a406084631d1e3ca439380372e1d2a764b4840321312a566a1813716012a4e5b0813715152a3612095d0950f19ec5a14a73848208fc58a4a5b9ac212e2518c23f0482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7c8588147215a254c215816912aa10f485793590f161e3c37285b124a240843cb81b5038e412c795804301ee511a3cbc16912a610ac21e90af26b21e3c2d892512042051c856904b0f2e118c2328fc71e551e5e4a9842b26b21e3c3da81690f2e145c09f89870a2a07e43cd49559fbe42c44a9842b02d23a444aa89990db21c049288b7093333a440b492b72ae25ae49008f2a92ab051c856803d12a610ac0b481b5034e3cac0e3904b204225548f6414792a610ac0b48443086a3a4485781471fbe13844cc90b110924d64795878f250616c40e3884e93333a448578fdf09c22c044ea41478142051c2378998828f42c44a98119086a42bc2218e9100b610ac0b48a672506051c795884909ba2a52533c953209610d485790b108863a4421581b5249e299c54acc5b2165299e26e8a951d3d254e67e8bf3216647ec332904b12a642b40b480a10ae60bd4857917521620f5c246914f1d2200f421980fb00ea33e436c85170f06113c23192e092a7028402d8a67215e308c85984dd12a5308e67e8bf3949a47ec99981fd1d192dc6a309020960305a423f846f1e56219c8584a95a3c24d624a9cadd0862254a533c05b24d1291602d811b148a39fc0a54a4580b6051cb9a818c9403137c97790b293b710f474849d58142266624b84be8a275c7c289495380fe3a4248ec17d22a9219e2188848909f49448104849a50a4ada419c4e115b905a60b4904a90575a548574587a82a161a0b4c167014220ac74888331fbe05a48e18fac906720cc0bb8fac906720ac74880a100f520ae03881751f5a4aac50047d782263f7a3e3c1b90a2e261c81047a3837a475cb3d4127886610c485690b5024e42ba050c0a11bea508214ac2950bbe42823cdc573216502863cd90ad0216428c16881091d2201840828f2b006e021c82580f3086647b436c80a1216612540f386ec814303cc0858109020a3cac825879b215a3a4401b843323da26fc36d86e52146028481081b921c6027465c90a105223eb402c924c81431b6c37286d90f3642b408590a305a204247488061020a3cac01b8087209603cc3d190a50dda42ac0f18fdf0242028423290b10a5a3a5c0d981b521c60d8c85040a18142027c14a81b527d242823d1c0d901b60354249848f215e42c47bb852d169a46323cdc10b21460b440848e9100c204147958037010e412c0799695215e124c21891ed0db21bb40f18fdf0212036482a472fa7663f7a355c6b90cbe538498886b08cb336a434946218c8e1ae4a26455985fa08fc677451d83b609c49b5405f834a0a1402f44ad848224721eec5ef06f20b1c16080ad0d550e06124830d210d08ee7d48e5504ca3eca101c203148908767c782651c89065656880152cdd01be1799620808b01146a1930d17e62a549ce83f91dbe401a02fc5cf1b8101166a180451ac613a46a9404597e6017c0378cd7008a35a41c18c54808b017c2ac8d5d06f612b46508373008a0d9c0ca8b7104e219e40378cd7060208ea0cac4ad050a3282022c05f00de335c62a838106f619642ac8d5d1aa6132c35d84ad036a2754414863d0d66151c18c8679105619f440691b100460f743ad91a90652147410e8045032915661bd84ad194201bc66b8ffd0c863154aea83831ad1017e0378cd70a8612b465083730e5e35740d2879b27ae2dc49608c11025a017c8d886210a8e15648b88d688f3712b4650867712a635a2397c67900de46e466b44ad8e5e12b41bc806f19ae31545f9867b0f361a345a782371ced1e6e0378cd717e61cbc2568c5506fa0de41d6c67b101a19f43b283ac895b01bc66b8c5506fa2fcc58084ad1ac608241da87790ea61e6a256cb0100de335c62a84ad1ad21e8c9f7819300d2357230ac37b0d661ac42a385f30aea0ec430a47a397e61da48d1879b952a4862397cb7119fe2fca256cbf30cf620cc0378cd706fe12b497586358eca19ec40644ad846e18d4179827105262dc42568379058118d603796ed19ad12b60378cd70cf62fcc58088670cf90eb63ad877680df01bc5f984ad1602315418c879a83a30dd43e982851182214c7ce896b0c7a0dac9dc84a3183a45740e8432d86ea17bc14288c110a63e74a3284a319264574772406f895a0eb41968ca100de0dd433b8d690d7a535a256c3ad00de12b4183832d194209f41ba96d1079a1a0434187c7057d12b61d6832d194201bc256819d050a3a0a256c3ad065a328403784ad0ac717bc3e982850c8249b2256c3ad065a328403789db0d7a308c06e8864875b0cb465083991ad20e541bd8bf300de31542f78285048249b43208633231e06441d68f25034a358c6ae95b11a850eb633b8c5517e60c64397432d97e618d462a832d1ad212b43ec875b22590cb65f986350ac635740378c550d2a0cb46b183ad1db918d65808bf3152a158c6ae8d4300de17bc0c98241109e299c75f94708ac72fcc03785ef06ea31544ed87d70a7e1e8c6b486bd231251e431a903f0ac62fec42489090eae1f54256c06f0b06090425648498d7a01bc1ba89db025a0f346518bb08f471f5c29f867b00de0dd462a867d0ede1e8c89887ee8f47315418e87a28faf315418e867b152a46c23d1c75b10910cb632b838b1a0d01be986832d194219ecaed8c5517e60c64037872f952a4ca2196d5db18aa2fcc18c806f13b60cb469291951ad2) (ReplayFast.packedGroup 6 0x16c42b886e50e621ca497f813b08c61194856805108861014b1283d3216608e400942af80023eb40db811102d20abc967817d1d2103fe0508c6f092e00047d68711255203fc8518ad905c627e207fc0011f5a04440f08711032e145c0b480ff041e15c424b85730ace42ca15dc16905ca0bc485181bb21550abe0008fad01f63a7c65c90b3215a4c942b490af0a2e10c4768429583c200047d681111fbe0a5474880fb217e32e438890ad032e145c2b44295800206247ef8fad022205a48aa90ad259e1bec38096c103d34ef485741bb81fe4a220a2c571028a412a0bed0ad029b0f8423795ac828b021c248806700023eb40b480a103ce03dc0de92d3041e0b243948c6f0e0a07d47ef84e52bbd01f60008fad0ae206ec02dc0011f5a0444248816909ba154c28b8569215a010e80b9579259d000602d807d1fbe046402190ad00023de474884330299016e02d90af093205148c2800122d905160508001028a12c44488f2b0dbe1cac03e8fdf0ae205a48259259276640820a6c00102d24adcba18f2a80fb054402d90af000202840a4818d009a4e9a03dc03d23d9016e000805b1e5601ec2278fde80f701ec0a28043215a10b427084b115b9016e03d8043215a10b40a284b100b601ec0a28043012e150403e85ed090d01ee02190ad085a00040b480a111223cac03d90b108ca05347ef8f791d22069c95b88670db213743c190b3258e412c0fe87c6829b01ec858848b0002010c856842d028a15c40b484e126061e3c3da813f0a2901ee050800111223cac20781450ae205a403e8fdf09c201ec592904b029a1b2c810414d959e496203ec043215a10b400081691ef23a4495b86d90f12405c8598e97052901ee0008043215a10b40a2857102d21384981878f0b621ed492885152042231408d904280b720cc7ef4043ad2a42bc8ac8e9108624564748800125063cacb4a90af00b605a495b86d90e02053408c811b1fbe408427092508003010c85680011e56412c0e3902103c205140da857102d201ec748803d01f6083c39486dd086601d203dc0011e56071c81081cf00a606d40a280a100f6126421e807d02fa3f7c25e81130ae237cc23a84832162454c859851909be12342a9407b808642b40008f2b038e40840e781450a8637cc857842d00f611d425884832162454c859853509ba26a203dc043215a0f5403380011e56412c0e3902103c202240e78053036a05140508df3017207a48dd82b327d6454c83690a12166012410d90170f161b2403d87d683d315c40b480a11be6428c07f820f0e521e3480b90b30576126c25e84472b3d010e0008f2b2096071c81081e1036a0514b4a804302af45647484043a15e15c40b480fb041e1ca439586dd008641b421896b6808749d423f8df31e0a0abc15d90a321422c9498a400182ae408482580011d22010c8568145012203d40da857102d20284b4a90af08624adc36d86df0dca1cac1078e9f03ca42cc855849b18ea21e485090e32145055e82580011d2200dc07a8097028a150c0da857102d202840c8925903b21ca439386850dba1b9495b809f0856118c940857a8003051402190ad12aa02840da857102d2110c48e8fdf20963b543948705000242bc1ef8a451402213a000c043215a24747ef81b502d205142b889550886412c76a87270dca1ca4382872503c6018c0508555010e13840ab80012682027c14884632ce20f8485884bd091603bc24e86ed062242dc16890a280872554021414789324872021c0a100863f7c0a381e9052b40840a2857102d210cc95b86df0e56496482541e980f63a420a3c72f0087010c0da81450ae205a40a384e109be42bc85981e920963b5439386e5013e118c2328f77216107a602181b5028a15c40b481e908c60a520f4c145008606d42b8816903d20a5604f82950dd107a60a885550086025c0da81691be637d423290b1277a15e48ad91751d22412c03496d3031a263c215880b2d460aac9eb4147828a155402181b502d210443c786e9028e027c857846308ca42c48ad85170f2e40840f484188f2f12640da80a11eee42cc8258d5913b612f2208c1b5028a15c40b482958e563b54825414787aa10b4021857102d210449ac80cf092642c485b904b26820a449398295214505160b489530856051c85681450f2e06d4424846308ea3cac02189350fca3a424aac0f7209524d695b80f5264521264ea81449007400449a4797828a02843cb847511211e5e3cb8e9112a61f9622390b48f2f254c7958145092e1e5c4a9842b02d2051424b80a1097e118c92382910fc91e5e2158f2b02d24adc36d86e5014241b425f8463248e4c9c14882972146497c56c444f82325d0a0a2d0b50142051403d8e91028e42b485883d712a610ac0b4843b215e122c3cb8f2b256e119442486d909ba1e0c859844f093607f499a4797a162254c21d90af0916051c85680a1028a01ec748803d00c20234215808f0f2e06d40e3904b204203ec8f68d5903c21b6485986ed093607f43cdc2c901e11e5e0299261028b42c40a390ad12a610ac7ef81450876111c8578e9109c200f49ac87930dc247b48254145828a013402c96b8828b3f7c4a9879709be138485990af093610f43cd818d028a14348b784288f373a448588147215a05a40da81a71e5646b40e3818d0a1a200cab486728f2f)) (q (ReplayFast.packedGroup 6 0x428415d90a3036a4edca6a906c80b742cc00390b1000a122c857843d25e242b402581fd2d7a4b92025c0011f5a135c00390b102d23f7c0c4810f20260534795403f8856012a002c005216e00fc0938e9100b64564856405b800a42dc01f842b085a42bc025ccdd216900fe00290b7018a42ac0f290b3000e42c404680011f5a02840258e91007203ec8f681210db61b7c16793c30dca1cac8518015007e07e47959021055206dc65c92752159012e00290b7018a42ac85980a11be603fc02d804b059e4f0c8518015082e42d202dd0b300ce42bc0008fad264a10f485684d712b9012e00290b7018a42ac0f280072162023437786e50dda1c9407a803f83ca00047d68169037a4d4c0dd820d0522428c1d79272800b031485581e5000e42c404680011f5a0b7400290ad00963cac01f80f700b6055c090c06102f9016e00290ad216610ac0908e910862016a090c04b1e5600047d680f7000a42b406290ab05ba079485980072162023499290af00ce1bbc85a86e523e204ec9a9404b800a42b485980a11be60484215849b24ea4a0c23f804a8243031485582dd03ca001c858808d00023eb40908e9100c200e407d817da39e47b2090c005215a42cc0508df3093649d4941847f0886012e1bc847322a612ea002c0c521560b740f28007216202340008fad02d2135c03d8e910096001403390af029a3cac090843d12b9053623292f48097001c858808d018a42ac0f282dd00f63a440008fad0096048479580f708ca5c5c377412188563d32025c0072162023406290ab03ca0b7403d8e91009603fe07b80f59e563fd485a404b800e42c404681e505ba01ec74883d700023eb426b804702d21bc4377935d0dfe1e1c8ff872507fe118c2328f2b00963f1c08081b5052206ec96790a3001a4fac89790a080f7018421980fb239e01ea062d0b3000e42c40008fad014207fc24d8ad121420314856804709ae0f5c07a8e91031e018421980fb00f61b6c36e878507fe1194795808f114e42dc72081e103c640847ef812124ad03d60008fad018a42b426b90b3000e42c40b480a101ea42dc7df88a71e56024423292f50222408207ac0011f5a03148568047216607fc050849b15a2428400390b105ae03d443c8091011e40840e9882d1e56209c232881c81eb001c85890a1215a028485190b5088e47c483693b70e861e7493f8eca818b055c06284311055031607d80011f5a00e485981ff0142126c56890a123da1b6c37280c51e5606f404e90e30522428c1719336818b1b6c39886d90e721b7407d80011f5a00e403081ff0142126c56890a106f605a404792752506229c7258879052206d485b82c9214644bc7208279276e00340f092d680b74bc485740518572139438587932605001e0288f2b000e012c02d80c5215a11dc21c93a0818b03fc0da805b07ce127c062902101ea42cc0f680011f5a04440288f2b02d24b3c37d870d032e145c23a846081ff014479580070096028407f405b80a23cac003804b0142016c07fc475016d016e07a90b3215e001c0008fad018a40840888169036a010c0be400781ea42cc062902100a23cac22580a11d22001c07e90a3092e11d41888315215e10c407f81b52e2a016a07fc4dd00023eb40b49283118a42b426b8513202d03d60288f2b08ea00047d680f5215a1284062902100a23cac07f801d00961184748851708663b4482540ff81ea42b40288f2b014202dc0da904b00023eb40629021022205a496786ff01fe07f414a40f580a23cac02b83e1081503160288f2b089602846f9847501ea42cc06281b51f8e3a4400380fb209503160a6852f1be602840288f2b01ea42cc23a80c525ba3f1c941904b1d22356485640c5829a149c0008df30142014479580f5216611d424b844b1f5a31bc0628fc7016e414494194d51d22001c00c90ad118a03f40d684d715d6428c1b885ef29424fd2062c14d1be602840288f2b01ea42cc23a8095089657fc82581e7018a07a474880fb000d07a6164804b020200cc148827f042e58ec85082772bf20aea062c57300023eb40b483d307c20f9c85690af09ae10b426e80c4829b37cc05080511e5603d48598475092e00047d681691f86456c23090ad215e0f4c82584d7085a39a207ac475012a14b40fc8273124600bc00e858903961d8c05c85ef1d6a454c9f0920a80a300047d680a1012e00fc82580f7037a03d4859814d204214b40fc856918de42b426b80511fbe366c2b885a880a314b474b805103660dcc9a783be829b412c07a90b300023eb40de811103c20a540fe80ff0dfe3b4c15790ad0e4e15a4387895081ff1ca407f40f5889603d40008fad02d203dc0f381bd0ae6083c0a68729215a1e3480b81e881eb3a4407a8006828b10ec85a4007a1623a440508497000e12fc0008fad007205a4231847508de3cac8568433126a06f4825400780023eb47488169000e12c423790ad00fb10cc26b818f1495001e74880a107be001c18595712d7210d418a90af1e56051403e902087bf00047d6803902d242b421980750db21e2480b90af06230f9c9fd90b4852f00047d6803902d2125c24c90b1215e10c426e8239a50a01d209dc29120da0a648518097052e0b7c050830e80a35244bad81b28027078c0008fad021e018c0de80f7007e02340b480a11bea59ec3d187030e0a) (q (ReplayFast.packedGroup 6 0x10bc7134417827e50d21ffd3e115a90f4e11f8b2683770dd4206417d894a38ea0b4c16902f9065eab3861082fb065c1e98a19141e06ec50683fb143605f4ae58a170bea0ffa0cbd4f907a6286435f8a1b141e06ec50683fb08a2285c3238677032e281c2088a09140a105c17e89f50bde0dd45658ec913ce3414509441787be286a208c3032dd906ee507817d096206ea207c3fb0afe50fc0d6c7d10b3d05a61e98a1902d20f4c9e68a1882d306b450b8169141a103c2f98a0522361f743ed87d1259227d4563945d1425103e0d68a17227628141cc865b140e19ec18e8a11141e131c4d641ad835a569450541ad885606b2202c541223d065e0cb8a0907cf0c0c1efc6190cee50221e7d6372541065e1f383cf032e282a1e7c36f07ee0f7c11b8a310e5a0a1404b87f1079d0f7e1fb8d092b3217cc17e88d113e905a61f38a0f0cbe06b41ef8a172b9605a21ffc3e114090f9e0578a1887c3446c46b943e87bf15fc35e89270f9e1f543e49457140e0e6435885f3223628121e9ca1109da283a1b3d689239a0afa193d29507990c4635f865f1c6233dc2bd430b9f5e026cb8842478052005c45a824685ef2e345c884eb17250b5e09b939c85970b2c246849522310b2e88b848f22390b2635993ad0c890b0e6728b8685771a441b3836b064a5b3215cd64d211d09ee13d826510250abe1cb887085534444754429784ca22da14acd5f212109e6345863706d908e62c289ea841f33c4468420d826204bc5be41ed96fe2e242a78b8083d307646088005820a00120f0c1ff1dad06ee50884eb141506b65088a0b09d6283a0cbd5cb02fb283c0b4ca151421055e7d38fb104ca394a023d26f008d05362a28379016614741f74145a7fe062209dc0ad0585049e759826721b103d63fb8eb2819f30dc5e98319019e240469e408181022ed2067c0f5024e033c5ae813b158e34d433c8f4117a504ee25c812701ea17143608fd4824f32ec61b80f502760e0c0938d40827732ec61b94f517a5049e5e9811186063d04ad5862325f903fe219959881eb34fcb718bd2819f30dc5e9951717a630dc0678cbb0cee19ec6a08c8501ea34fc7c88c271a7903d606780af1975033e17d80cf075e30dc1488bd3068224e4a8b40cf819e19dc6a08627186e03d489d837b13ba2f4a07ac6771a8217cc30088e91a79033e61b951717a5017e29f805e819b09047a0862725e503160b98e708123024438380a08123443c181809104820332048c0a1018a03d4048812d28ee033a062c30d0ba20312067d10f019e028207ac4fb1461033e18196770c9e033611f8b1281230284186824901220d04100813f11da13cc77e40c58682435a050c30d27a609246af8091868241f203ec5d100b7363c028cdeb009709a470940478d7a0c3c5d895ee808739ac8088267202900feb9f83272b0d00e635e92fa8027439c7628269213d001ea338c3c800300048254005890611cc9d14001807242b400390b100023eb4002803f2042010c00390b1011a00e48568005091a079c009807b1d2200047d684d707ae05a4215843d1cd242ba021c08d091a079c009807b1d224ecc025403f822206dc28c8ed328b24a42009c0050142004c01f8e910086011c7cc90ae808f13740024043887a010a01fc013000a00fc0a2804389ba42ba01fc03900e20142009c0c300023eb401c90ad008e001c858816900263f7c01f8e910086016c857888d0471016e16480a109324b94213802b24f642d485585ad05ba42da028ce91215a00047d6816900f9010e0008fad007242b4023800502d210ac03a86df0f6a15cc9e2403f800e42c401c90ad07ae00140008fad02d200fc215843d2d2242ba01fc0131fbe00fc85182c9007242b40008fad00860444810809103ea1fe4857842d15b9010e0098fdf007e428c959906d019a030c01c90ad000a079c00390b100023eb40b480a1008642849e182d7043642ac85b8d33255e41ec3958091011e15c4632820e8087004c7ef803f21460b2401c90ad000a00047d681690126014485b82dd215607ec3fc90af008600047d681b5037a50947954051800e42c4002848d00023eb4008907b03ea15c481081b71c7100fe05082cf05960b4485590a1216e024c9574013800e42c401c90ad00023eb4002967b007e3a440098f2b1e9a00047d6810f000e42c42468169085610f402890ae807f16c436f87050e52030c16480011f5a00e48568047000a079c0b480a100e201d4446842b093213042b8805b042500e600281e700023eb40b4803f019e3f7c07a967b0e0a1ca401c82c90186031201cc005019e3f7c07a80011f5a043c01c842b000e42c424681e7011a05a48f5847b01f6428cb9b8e9081eb139441540cf807e456474880cf204202440fa80fb00c2001c8588005091a079c0468169014215cc14b879b1d71033e74880fb00023eb4030803f000e42c4002848d03ce02340b485192522478c38680d30e4a0b24062c20d00b70ebc17b932b214500e601f800503ce00047d6857302ae00e48f6920f255900fe0008fad036a06f49418f2a800b001c85890b3000a122c857803f264a42b201fd0b3000e42c4002848b215e123c85b803f00023eb402d8e91007247b436f872b0db61e1436c8739019e122405084d707ae0ffc2318465089a3cac768808f204207e400a80f10022) (ReplayFast.packedGroup 6 0x90498f4211833204b443a8c39026e04cc55981451451066643a86c10ce22e140fd85f516fe19dc3248b7d09c62ac42079317160e2dec0cc806e83f747ec5c493e323f604b45c481451fe630f20a2c3770d8219c431e91fb290e40dc1e88189028a0b8c08393b303f60064ad7830f1a564fac7aa420789d201ba0a2c6c1028a0f2a0e1d219085d06e61088fbd24ed056e134908c82430b945cc40c5818a3f2a08bc2631d11045633e92b90eb65c8a04cc099185a033c1fd955a8133191ca26842f0132313c330866d0b8a30942278ece8133546c217400d8a9a195434a86770ae2056c19c85f50bf217ec28e91712806203440789310aea13a427a84f1071a1ebc3d3820726d213cc0068191069606e422d831f08d21314266844b0132114a006c54d02b615c432a83390bf217ec33b9171126215d427a838d101e1e9c10393690d2a17d4278872109e6500c3d784e90a3a06d41a4800d08d211b40e1844b00f616941eb974b09ce0c8422984c5268a02663ce853913061bda006c54d02b615c432a83390bf217ec33b9171126215d427a838d101a1d9440787a7040e4da434a85f509e213cca0187af06fe1b340da83490132026c2038121001a045408b831f09b60c849a28e6d229e40e2190cffb229e399a18fc4e707b618ba08bc6770a9a13c42fd85f50caa18b418f84e70b4a26044824115899e0c8408b400d8dea47a43a0800d022a09dc1ab44f388c64fe219cc54d0caa130a0add1d30dfe056c19c87030d2a15c43e1433986721bfc33b84f329f617cc36b931689e713cc0ad86770e0244fc4e447018b8a198433686c11262304a0adc4f30dfe17b41a4854d0caa1c04382858502b6198426185f31cf64f1c2f18fbb230a40f44af8aa88e0b474c381c51d09d234da380c6ff036a0d2434a85710e02294c31f916327011c0622c853d02b6130455c8ad289e71bfc8e984f3008a153432a86770e0214747a08be88e0353ec2f984c28dff1bfc2a686770e02474c38187050dae4dd2382c4f5185e3af451047038692153432a870317fa46da381c6770dad1c0633b84f10f211bfe27984e91a311bee27a806e8ddf1be48a686d30c291bb618c91f512111b9633095c88d9f28d436786e5085d1b3e36586cf143a572c51d958b02d11b3e36786aa8dd33d040b446e589d228ca36dc37908191b3e51a84eb14651b2e5318a3c8d930fe416b46ab90b205a2337d14d169e19f417982370ede592c15f46038a96558a09dc3790275174e2f78c728b1341a460b457980d2337a2b4c12302c1047608e90428837268c20d456383ee32c20adc60302b5154e33d937e8aa3021c685428781c20a1a026c04d13a5147633c9048869f1af41a742898b120a2228cc3831021144e2c285d289f71afc24444bb8afe0fec36744898cea15ec62d844725d23a3400c87e088f30dfc5274339841231b2196cc25183e13a456e4307863232b4ae3426fac06314207fd2111ce205dc0b88e4924a6396a037c26f01fe0c1c5f683390c8e2bbc1968bf11706195c13780ff060e2fb419c8a2f0b0a01bc411837511a20a1416685f30d361a641bd836b0a4e552a196cbf11706195c1838bed0b0a01bc411876b01fe10bc1c5869b0be644f43754307867209bc07f8a2f00de1d844698b83060e197c196842f08f20dec4b2447991a603fc1378339145e2e0c183865f065a10bc32d806f2d62094c3b083751b720cf419d816902a62f72196c375050a54d41cc80c11f3a07341b543078b2e01bc41180ff0bde09bc1ba8bf10bea46bc9f3842f06f60a143e9856306460c1c739406f80de0ce20e8c1d1065901be369848909762e0c5f8826f01fe0a745638be509f62fb42c2826f01fe2b1c5f28679053a2a7c5178d05085e234416685f308f201bc30944fb97e22a7c13780ff11a6165c2fa84fb03a20dec901823719d6184a27dc42f0326343c8d744bb81fe09bc5c1865f0912033c5638be509920a7454f87db0faa4d345f6857f131a08dc055842f0cb6446c4578ee689132f1c07f87d50bde12245dc84bb124e033a25dc26f0afe2fb475e8bdd142a033a244c6d30f4a1f5478f83f70afa3ada137cba904de2fb407f85ef091210bc33d84bb2dea09c433e876f224a2e0a25dc4891e3210bc33d91b9175112261378bed01fe2ea44a08bf10cee2e0c36b8df1293d11ee30096f5128209fc355426f84de2fc45d48f45170509be1378339a0022fba137cba917060c0c13780ff060656ac4c68237019e27dc0558bc684df0ce45d440ff81fe2fb458b8559170503fe2448bef08f603fc25d8bb881ff11ec72e8efd01fe09ba25dc5c51cba0c3477e8249210d11ee25d848917de19bc23d8bb884df2c5c77e826f0e661f44adf80ce897712245f7833d02d21b043308bdd0cda171427c8bb8891f497c0b14489a99a033a23dcbdd09d6033a19cc339085d088633c867d0ede4fc4b1f93970aa208847fc4477933e090c18082a522f20cbc0de94e888eb57cc346910688e7489c90b446585fa08f49139530884f11942138c9c885f033c64a8c9d085e28e42778c8c88cb300ca738b9688a32cdc3118f40889f0fe4067444384820c0c1378ee30e6510e61fb8241086b3b0c896442f885e326c5cb9607120110be33093ab084f318c2138111172d109e6318c03182a53d45cb42f985f23da220ccd8f1c52)))) (q (q (ReplayFast.packedGroup 6 0x9b41e88b7f17be2f3c06b806e87a304bc1c7c24101fd09b6578850115c505b60a2833d010602d405e800502da0dd42f88ac7058e0ef413693b3244a15a4431836915362abc5798ae5157e039a0b6c145067a020c05a80bd02da123c1f0416d828a0cf404180b5017a10ac04e826d244a05b2136c14501060cf405a83e1017b10ac130825d20d2097c92d8589003600b406d809d02c247741c78b6504da2c4a05ac005017a098412e906904be496c00d80db016e491405a40bd828a0cf495a80830856001405e87fb221a05841e840bd828a0cf495a8005017a0f6c1f0c005028a0cf40a48a7902d228944f68a6914b2094c12081371f3d0f6e0a2833d02c2058c00c80d9016a12040df40bd800a051419e86c107b60584193801906ea02f21edc145067a4ad40418005129a10ac1e8ca7901390c9e0b0832700325b1204ec169144a002c534406581ee0fcc04e83d10dc60194b4b43d79c8e3e347be923112550f46724817b1f1d0836130934924225a62102c39d0b0107a6082805529aa02d424094b282ef27a41068aad02662a3a0b6c1e90f3103fe7c681711edd020eb5f814501060cf451282050cb605a4129816d0dda03fc56e817723b60b8a07fc37b067a28945af8261269229b4ae780fe82ef051419e808302d228940b689090eae1f5410283f10b2105b60a2833d01060014b8040ff87161b3a041cadd040a00140a2833d00e603fc125825307a2020c3d880db04be05dc0b68fca87a304b40a2833d071a0974016816114f10e360bb8e7084972dfc0978aae81ff051419e91db040a05141258b7f04a62b7403980ff067639247268b5f04c24d245f195cf20f10cee0a28005067a052219cc50515c5092e0a2833d23b62b740398205000a051419e81490a0a30cc32d825301fe1bb47248b5f04c24d24af895cf07163202102c145067a29a456e85051a5d07a60bb81b88133497c157400581321b0400281e90dca2f7a0f4c005013207a412585c5028a0cf45348acb0409092e0f480990d8219b4760863d0c72198412083d1169e323a102cd2f0a0235320f4c0990d8207a43368ec10cc235546218b650cee545a0f4c005013217141208c4316ca537c3ab87d5053a165468f83fb1a5d078618c8464800b02640a2833d0d822b74002866d0cc22f7c5348c4304960c64039846516c9001614e81450cd20ddc36081990a8621fc90294a1251607a400284bd040a046c06d81e1073215e20ccc85f028902662cb80990332172c125c3770d82191c760900b0972150c490920519a1066604c8add028a0cf40cc824b00e60cec19c8133184e30ca19dcadd0a0a2d6219cc23d065e1d5c39a95b2814748448fb400586ee150ca50965f097a028c0024099833210ac04c830584da309c39d89af1202311c13883170636578c600426d80162c8a125ca25184e27f20fdc49d14a107be1bd833082d755141254099828a10ac0cc833d013207bc0b58a25026630ca0f7c1990856002a0b5c5f5033209042e09384813306640a2833d0bde0264005c2530632196c2bf824125fa1f3c3ec875d0f921cdc3ad8337067616842d1826b04da52940f782dd0bee0c140b5800a81330ddc3608647188e289412095950132140461941ed858e013c9334199828a0cf40b48b7f0ab22c4c360864720162f0c0cc85f517c618a40378501179d06665bf83e107f62f3a0a2c38d03f60f5c037855523f62e240cc85f50d822dfc0a286710c9218ec43a86470e76194c2718b070a8e07b419c869b06ea513c980837b02922cbc35143d7871a47ec5c481990bea1b045bf86710c92138cab74339871a151c2a6833900dd0f2e8869234871b47ec0fd838d188e0f2c614824107ae314c2748c3c87af155455b8c3d230e0fec2588c30879713ac61e438d83f606640a2838d06ea5aec5b4438d833217d436086710c9219dc40d87b3115507ee0fd819885c73a4c2198431217906660cc814510ea47ec17182910492210462b95a106320f2a171c199028a21d48fd82e318ae090433b8e4e85c70e340cc81450d8219c432486390c7a21d48fd82410b82529440f87510eca0b8c6b28b6d07a210bc1c592eb04e220dc37543d1aca63ad496887d285c7066412081450b82207c43a91fb07a213a41718d4487a30e340cc86c10ce218f443a91fb1aaa2d9451783d10fc616d4563853f1a5e347c7ee8af287a30dec1c587d3191d0f2e6ef91b0871b06640a2887523f60b8c6aa8d45098e13bc53d838d1a4e0904103438d8a8213ea171c677033205141208e4e8333066443a8bd4833321d40cc8bde840f0fecab988ce8333081c3608199067212248fd887511b21b0433886390c7a16cc595810b05c641ac88a830e86731b0443a91670af61a4468084470b9506662778168828b04b419c838d033215540a283c98df605a20ccc1990d8204b443a838d17aa0ce48b3879515420f245dd84e909ae01bc2588189031e3f1c22293b31e110f260cc8875071a2f542758338871b47ec43a8199025a0e340a294b5160604dc6a2438d833221d43ca855506720e3452f84e914e90e36099835789ea033a19cc19910ea34bc096887503322f7c09b813315e60514534432184a624ba108d21124b60f220ccc19903f71b048b3887504a6000476682612422097492d801b005a1a8c91c4199842206640fd8677063f) (ReplayFast.packedGroup 6 0x1244165404d9e3a137413d403f8d82002c01a8691007e0f3429d810b0d1a572c257822f22ba4c22023c14921821e547e0403f828a08dc01a833d0a860524346837b077a4a541238a7902d212bc25b81e916a21b3c90b831b0ea21d941a882712d96092201ac6c10c8e00d40dd8248806b01340cc81310d8215ec0029205028a0cf401f95cb085615c402b86690882014c039859907860ef40b5804702e600d45fd81f92d52052201ac145077a0f0c179800b067a0ebc92f926b029206d40ec81a51cca09cc01a80810146339c0b486cf1d4211ca051c005028a0cf451896bb2b42035c7308253071613bc6434081800a051419e808114625aec062815304ca395a040c1b519ce3c548208e6f034e4112039c145067a1b045af807302e5014e36084b72b96002c02980a32e920972029c08f028a015c334804d033204c4360857b000a481419e803f2b96002c323859907863a9c023815f23760adc8ae805324be262453c926b03ae05a40a792c104e61b3c0fd85ea80af01340cc81312b96015c6da407381462ba412e40579d821b042bd8547028a0cf401f800b08163dac02b816c809b04c436084b7028a0cf4002803f2b96191c03892b5009a4b14b2f81bb00e628c4120808080271c5492d801283331b0425b8145067a00748ee95cb00620974098857b0a8e001401f86471492166475391bb0332110476094a902d9066600e86c1096e051419e91dd000a00fc09895cb0062097452485990c8e3a9c8dd802b089219a402394a902e71b042bd8547028a0cf401f816d94f2597c0b640478d8212dc2bd855f277e011a0b6c005028a0cf43608647029e05cc78e41318d8212dc9028145067a572c0058647026202d40a3843d005e0074760814b14923a64753915d23761c54b2f8b1d0475053e0dd8a308263572c2578428816b097c077936280e73c740bb879504a645a2005c145067a01cc00584b123b5020627795d0801702d40a2833d001605a436080730a8200fc53c4073800a051419e83c90017002c2a081bf001612c40058145067a476c039829d04921b040028541007e05241208a791e3a1aac4f282fd11aa0f0c0a7407380161b042a086472d7e4b9433088511fc900feb46857a80171b040cc86e5007e0a740a2833d000a090407f800b02ee01cc513400b80165374274875713f6541c52f403f833202d42f88a2f007e020411b8ac706ea051419e86c10c8e05b43349415221a058425984ab16c604c460e8bb10ace29e41e681f9054e3a0c99086cf03f715f418d886a826305b42e2803f158e0514886843b067a058405a829d000a15940a2833d02623dec0b9ca850ca61e520b6c0b50be228bc01f808106ea051419e86c10cda29243308db5282a44341f88485080205840199267044a0ef46058a792a0a1b3a040c375028a0cf495a919303d900fe5178ac70be20dd414e80b5000a051419e86c1007e4ad404082c503c207ec10585c502da05dc54281730f2a19dc073416d8aca05b2105c66d0c7211c42f141fba87219b433081fa83c350e4760403f86ea17c48bd8ac7053a02d40a2833d0d82191c01f968d0aca45cc8c681e10496082c526424b800a1b041e6859902fa2ec2105c005158e02d414e8a2f007e159476085c50c8e1b040a2837522e60cf40f0968d14f20ef4ac881f91f3a1b3c51b831b0902218c1208ae5139a27ba0f0d1c723a905c6b44925b057d00fe0028145067a1b0432381710cbe4c1ca9a94b1269a53841de8b5f0c0e00fc2cc4171800a051419e86c102da05dc54282410cee05c4336817301ce1e542e28a4c82e7132c1408ae482e305dc33083210f2905b61208005028a0cf47d3813194ca03fe2778356817b129497c85c5101102d60a2833d053a052204ec14901074ad4105407389ea2da4514400b94ea309c4ff400580161b04330866d0b8a051419e8add010609040028073144a0c6419487570faa16541fc8a58800b020c19d800b0d82198433685c5000a051419e809d0492476c1208e4702ee07844f2409d8d82191c0dd8145067a002c36086610cda17141ba868d01020cec0418add000a027419c89ec813b2b7404e86c914b10276120812f1aea393a041c00b0d82198433685c515ba051419e95e5179d002e05e8145067a001400582370262094c05a80ff20d2027404181790719020e0a2833d02da020a04ec0bd028a0cf4002800b046e04c41298083085602d407f910d02c241a43fd8e491ee205cc04e413196fe28941258b6881ff0924027919324ce28ba05ec145000a0cf405e8af317be29a46218d1f025e0c647e48d2e81af509c0b88e5a80170514002833d0292051419e8005010602d40b680ff00162bcc1e88bde8017051419e8005010602d40b680ff14f201c40058b7f1536035c1298589179e04c4136400b828a0cf40028083016a05b407f842b071e002c125426d9f1e05c47b8416d8856027207fc33d252a4ecc91281612d1a1ec40168019005e52c412e8ca710c62af454d8aaf15e62bdc1298241071641ba05ec083085600140a2833d017a1fec124910d06ea17c40b0809d14f2013ca29942c817b051419e80050292020c05e814502da01c406b8241067a1ec42158005060a29a43ca80fe81af2dfc5ef91d9162502f60a2833d02da1ec404180b5017a10ac00283750be2027416392cd0962)) (q (ReplayFast.packedGroup 6 0x3fe35c8130817f14fc00a837903b2081c8ab80dd0a7e17bc0d18015010a08bc05f81dd0506042c07f41dd86f20b1491a81dc817f582422f85ef0a7e0de432381dd02860fb403982832c76457405f82c4845f0de400a819f0bde2c6c29f8085011a021c045852f1e723d447af828319560884123822f13bd091e046808709be3bd2110c94713620dfc4924207810a005429f822106f2081c117c14303b908862f781a3033e0de42898221006601cc141963b2c6e239c93642218bde068c289819f0062143c27f4207834614fc00a837903ba48d42f782c70ba60c4a05fc661195100561bc8647017e1ae409880150112022c103821d12524de4466421d8112023433c9496840f0224045891f26f2230a0f0d391050a0c941b583a107fd032e3d294508193367447140c7922e367445c40bf81660a4405f80c70192032c04481e1040e005410e8221129d0876044808d010e022c123879f08d2092c49f420793a2081c4bd4015802a4a743aa41e1802a02cc29f929d188258f200ac1e10d021ae494e821d033e068c05380ad0a26178c2f48283002a0fb210ec1e10d7202cc1488089011a021c045821d045e091c3cf8469127e25ec125c91b12de46ac9cb42478112022c3b2823b129627049cb892884771d948d48089011a022c28f852126c224da117c0bf018e03240658089129e2744110c9b50442109a10ed29d03c21ae434080ad0342082e28982cc840f02240468087138226c423493712485081633b939883d3029c05680b300be06740d082851ca2083c0328513154d07860e686470db5073e3d4869282db2b2c0b641c99e623d9c2ce8f5882db05143d481e902da572c2a186bf2c160dcc257857b039e07240fc93af03c2111c3368ec10ade18e42968a5c839f150c35f857b06e6572c10281cf02024e8c00c87e103c3061c53c81e102d108164148089010e022c7808c711c06177c77f8f130b3a3c2c21d8f1083d312c40b6c16d11720a7c444960b06e607a4459416d82da0dccb3e8547040a081c48f891909d62492103c207128e24ec2758942840f021c04581c2840b0224046808b1126225c44e888f1116367432e876d2c3e1efc456935f00d222820fdc88b0cae587a0f9c91711ca504449b41e98cf64ed20f0c087011620f44178839038736740dfc76b034f1d2c9bd4145800605120b6c7a92c1505160a2816d115106669af87b7271105b6043808b11be26440cc874d26f905160b68881028a1b0c043808b06ea17bc4c881990eda055c4998285034e3b2413c8d9711be06acba181371b45069e4408089011a021c4dd935f0f821c8c0b9419982da220404480870e4205ce9c488de82db05140428089011605b40b988df2bea18cc0cb93791265065eb29817d8bde0a144e341739152022c4d788de82db237c0a2816d126605ccafa86370fa505ce0b68933028a340c1798087011622a411e8423062e573c16f933682db022c044937882d74d7c4c841579b3a237a0a9c4cb1355053e9c98d9c828f20a40a3808701163cf42ef82f8828f02340438f60828b051400189ab09d226420a2c003139504c63d491a681af0a142f788530eaa33142f34009815e035c00441038cca024206bc13f015e035c0988c9f0e0e1dec1fd8237019e051409995b70c36017c0818d3a8267327c1fd96e3026505167c48390826755444238b908263080448a4103850a17bc1b98e510e5a31ec8bd82f3020602b419286d107fe0decafb40ff86f214fc1ee8f9307d9035eb759000818b09247d440bd838601ba051c093012a03840718ffe8103042c25c85f114b501ce92a82c680cb00c42f7858b0506013202bc033166a5b9a029c09508ad01362f294bd0bd1011e14b80f4807f19f48d8875b06360cbc11e8b30806b369c349400bab9a43946ab40058446591a001c145067a000c36080050dca2932002c003000a03fc0a2833d02d2000c0058005006a13a452f958b1a9500d603780cf098e00d46918a75048204cc1034035a98a1f643ad84ef225a352a015cef709c23d62009c0bd25dd000e0a2833d000a002c0018013005621642778bb2805713e4002401382d21aac2758a2308722952001c145067a000c0f08145067a000ca1c86c1006a1a340a2833d000614ecae5800b0cda18e400980eb01b2477400e8b331b26178a009c6c10cda18e401a868d028a0cf4001853b001612bc25b91dd002e00742c08d9328d9000e01a8003002615dca0a94b128c60812009c6c10006051419e865f260e572c5af80350a86052429d86910c8e29e40b480131f2a0fac0be802b005e3f9418b9535219a0e642af80f1079a5b340818863120227ba009c145067a000c36080050cbe4c1c01a95cb16be16641de85772961000e01a8577007e00d429d85430d22572c2b8800b000a051419e84af096e000c1de9295242216640a38e988007051419e814900161b041d783cd24b64574023814708520ccc009802f003a2c740b080b71f46055c53c80030d2e0b740f2849510ae1542023c6c1079a45740a2925b067a0524005800500a6004c0238449163a013447d816080a71b041e6915d028a496c19e8149085619a4220805302ee1e545428b1d032e2c3a029c6c1079a002c0028145067a191c1d78fa302ae07cc02693b30ad2058c193886317f2497c00183d718e20a44763821d00ca) (q (ReplayFast.packedGroup 6 0x106c0428080819727444528903017f0c0476d4085817e22b40428894817f0234043808b017e4dec3a687a708d251444bd40bf810e022c0d340818056191c040894b083624fc3d4898f0d72256c042c0cb26d1020647580151126022404688b912864d7cac487ba80b3203c3df851e805701640158015011a021c04583a501020214447893711ca0e0c8648f510602437416f924a810b005401580810112021c0458085115a244c1be81bf06a5021600a802b0102022404593970ede209404289031db223e2042c08901164e5c3b788250ed61d2c9ca88a52a322272040c089122e256c4a788eb0fde1dbc412938f128d016604480590a8e0204042891711d61fbc91d9374810b005402c854701020214015812903e50216044808b03f6223a040c0150056021202cc02b002a0214045808100b200ac05f8917074a23941c190ca817f00540158059011602fc04481310caa587c08d4131928e00ac00a8059017e04a61bf8130817f02240458893111e07ec45640598056005409480bf00b222942a6889c80b300540158129017e0164217854d12490166015801500b200540158129017e152c044808b06aa1dac3d28131129611649b4893e8263022404583550ed61d2c043937a817f0224043808b12b622b405f8936825300ac00a82210252153402c4129915a24dc044808b1d0e238a05fc1bf06a90216043808b12b622b449b81c311c5020605f85e10bbe020424b929d010e3d9c00a8e03010a3d9409884b902521302098c087028e10ec0e48828817f17842ec80150bbe380c040802b017e4a7404291cb0261021600a802b00b2067c55c945f028e20a42fa80851381051e3308fb88263125c2f085df1c06191c79681310cc216ec2e2933b2d4d04c62f094af0bbe04c43e281b303465a14117413190523cb42f094af1c06191c04383bf051e0d9401681652d0a17d40a3895b115a26c4489866906020cd4641412981b61f14a5340bf810e005401580590bbe4a746cf80bf0a9a2274abb8946817f256cabb88ac810302240438081253a3c3a040c089010e4a7477d85730056005402cc089010e022c4a789d1084e22940df9396805700ac02c808129c2177c94e9286810301640158015010202fc89d808b011240ac94385d50bb6270c80190270762224c48b811b9d0e22e205fc02b002a016404086ad0116022481880bf0f52179205fc089011616142c588292d0a40b42ce9631203d0206aa9865f0c8e177c89d81ff0a525a7202cc02b0b5252c4a3181f7074500ae35c80150c8e00ac02c8081002a0224046808b205e0ba405f87a91d4502fe0468089011640bc00a8081233a089480d82331c06409401585d7138602fa040c01500560224046808b227602048178e0324ba175c2ee9025044a270c80d80bf84c640ca040c01500561ae43238059839607340e7402b8cbe191c046808701163ce4638802b296244ec29585d70bba5aca015c6b90cbe021c046808b1e7231c4323919d2d3a08c43ba8f5f2dba0fac7908f57061a3bd42728b391e850056323808d010e022c00a80bf0102053c0158f3918e20164a5894e12c66158c09486a880b3016400a802b18e2021c046808b1e72020408d8f512c5231d208dc08d0056021c00a811b1ec602fc040814f03463d7a08dc015010e0234015808118e22bb47a880bf03663bd40a78f5f09be0882042c23b1019016605f8081002a00ac0a785ff010e02340778c7103663bd47af94ad1ea2016425381311ead016604680871ebe068c7b1402b829e020405f80150c8e021c01580ef01da554c251849f0752021402c81b327823cb42f086450cc208bc4148261048e0722015c14f010202fc00a864700564a1c042811b0cbe2b04a58856317f1046e943808701162bb479a819b11fe48dc08d419b8116021c94381b31dd63cec8ad8f3702631394110411b8ec600bc08d89d908c102160a7808129c20e94043801501163cfc0a794e11e76020405f81a31e6900ae0a78081017e005404385df29c200ac33083a510525a141308059039206cc103402b829e020405f85df29c2191c0158d6b00b24f0479693ca80b3053ca708081017e005404480871e1e3c4c0d18f068057053c04085df29c200541bc8089010e00ac2a2965900b23c3c78981db1e0e1a5c096813080b30de473d963b002a02140cd87f50066016420e4207848e08ba015c14f29c2020405f8015010e456c230802f040e06ccb19822f044200ac123c221010e068c7ae84e51df108be0438f531e9e3bc427289a11362152c4cd4207829e538404080bf002a02240438f0f1e26068c1d28f0683471a5c11089d10a9227020a7c0bf002a0224043808b029e07e40ff8c711e02177c89d8564829f02fc04080152b1a45cc3238c710ec64f04295802d0c8a159c043808d01de12a42528585034620a2040c01501020224043808b033a4e0a040c0150112021c0459383029e188404083632bb223fa040c14f01020a2c47f82e51181020600a814f010a2d14103854508de0204b10414f817e0054323822f029e197caa98bf9050a091c1b09286829f053c00a824b04aa5764b10424b802a02fc11782478e5a23042ed8ae6845f0054103c087011a022c1428f3883474d2c12d8f2e829f02fc00a872d00ca4d5205fc05f017d04c649b814f11c502fe1bc8647017e) (ReplayFast.packedGroup 6 0x3045158319018e1b2c1b7839929ae2cb4a858749019250d44e786cd008a19e456d8a7081932cb45018087148e27c452b927905e64d1a063ca2b018227c40458a7d010e291c35e80c70c0203a433186b106f6151c0b480c914ee01a45388d6d14d5032633d8575108619f40db876f06a5031e0b48a2b0632240402240c182d228ac0638a030182309c02240c1818e280c06086cf010e291c0458a7d0d7a180433186b106f60324346889f02d103260458a7d0cc6021c52393d90d7a03a41a180c70452295c59680c12dea403c530828f27be5a6c1fd94012532378a063c343010e291c0458a7d0d7a21542f780c701d25b641a740c7810e291c0458a7d14c203043678045150e160c52b40c1811629f40438a470d7a05a442a839914560c640508b2d25e6211402240a187320ddc35e80c1050a510c46080a706d607e49f0408d850a161410781972bed022e33b86e8810f021c53886790dd1021e0438a7d00d21432044c12d0299021e0b48677010e27c423b8a0308221b2c2fe8a570d9a1eac5378a60810f104436583af00be0282042c2fd19d900ae3f48aba802b00ac3ff8014805700ac00ac08500290206055891080b312742f1402b80560164045896c8057016404080150402023404487b926be1d9c38d802b075e021c4b788bd1b3a4e2448d805f10dd022e100801481031d1c0158087010223bc44b40818e8e00ac04388ef112a222404680890f724d7c45087670e36021c6ce9389111e106c42e405988c61ff489488010f421d9c3a3802b002a021c0458081027e002447980c7224a527c34a891f0be601649b2889680b300ac1d785ef050a230402f8058818f265c03496e11309021633380150ca2193c47c4081811a021c9cd402b805602bc00a402b917223ac040801511d61944044808d027e199c3ff87670f72031c02f894b0a42132c4a34015802a051445c88eb005602064498087015100560158085111200540158085010222940e087210efe2b7a040c085002a00ac44584ad115a01a40408896810b08fc042801505f6021c045829b0e9a1c840e0874b0efa1d148d48089011a01bc45883d911c601a4466935f1185021618080870116032200ac02b002a0514043808b10ba21b44308085047a032621186272769021600a814510da00ac17d885c81030224043938901021c7447e91a313890206044808d010e0662015c089011a021438e8719234646a4040802b002a21ec4668985026e242447e4085805600540448087010a21ec466938913090216044808d271a02069af8521099625fa02cccd5261100ae040802b11c600ac03480ff00dd00ae0a28089010e032408d802b12864e2409b93d48057032406587a90056016435c811b010a191c044808d0382082438e872123461dfc4e283b506f652c448f938b0a4a148c80640cb80b201a408d80c90112021c09487590e42032a094c069138a033a02cc11b019202040a2895b025201644e8412983821c748d189c5132d046e040811b00b227444cb84e9136101660428081126e0dc402c802a823701a448188f309d223e2064c01501022214034887d019221ca042c081002a0214442806910fa21cc00a80c989d221da042c0850112021c064806900de046c06740c981020224043899701921db4390938911c5032604080c8810b02140e087190eca367407fc8c309d22322042c015028a022404380ff10d9020600a8145010a020443681290bfa245c0068946825302040a2867726ee24fa08dcd1d1b390206042808103821c8c33b867c810319dc00a808d010e02042fe938710dd020600a808510d2020443b876f136502162f7802b0c8e00540a28089010e0214436894f0d7e14ec9c5891701ff22e46ce876d0e424e244a140858bde19dc015808506e217f407f8971011a021c37c87a508d60fec06740ff8a765282042c015010a21a445986770112021c41d891e81974e2406740858112022c1024081802a0514044808b10d24e5c43640598a761ea4a50402b80b205144ab80151102021c045802b11524dec3a6874b0e42070404089ca80570164046808700561c7c38c87a50eca055c49985fd08d225da015c01511020224043802a80b326ec4c880151102022404381730112023438c91a902d500ae0b98990802b0054046808900b21d148d4802b02d626ea015c0590e960054015808180d251444f04059802a01644548145272a255a02cc1450102017c00a808512ee023404389bb00b21ef43d2846b07f62642042c081002a05144ab80b3010a26ec02c87bb0f7a1f34369872d046e2634ace8df1105102160d28d2a8103005449980150c6a055a02cc015011202340b5402b802a243400a88df002a272c01588a9002a01644998319028a255c02f89bb0cf203fc4f089411052196c0a989ac80b300540a28957011219ec1be92da805700540a28957010e022ca6f81a70ead00560a2816d002a00ac02c86b9010226d445088fd119a261427e89630dca309c41440818112023433c80850102525c47940858cf2022404694971185020600a8679043a545c44b4059810200540658015010200ac042945f00b1021645088fd119a0214a914059810e022c02c80ff054222b202cc089011a016448940ff87060224046851f243e59aa042c8fd07062702015c02b06e6191c07f802b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cac17286310c6648dc041804d0c8e17242e1843f068251d208cc6470482200a041c6890d1605240418149029e191c1a1811902d209046ee414f8d121a2c98c9656823304640b7414982921a24345867f0c8e1a1c0a783430069053e32384168233360c6e786890d1619fc343830702ea07d401a8119029d013670e804d0c8e0d0a0b7cdcf02de360a06ec3431bb90136085804d04f209b40b3842b01ba0c841488e290c661a1cb1b86310c6e2fec144911505ba165c2df92232d1248b46f58e07042e0cd419d8e2305aa0d3413b8dc70e7a07e49d9878d1c5a0f146dd433b877a387219ac64704822e6a16ec647008a097c8ae8df70b3a38ba144c1df075e18c433f8695176216e43598e2304be07e40fe82dc809b18cc343804c84f3042c31986870012003c026d6370625003e34486330cfe1a1c258857b0ac2003c9df855b14925d4c026426dae7a18cc34396370d1219fc13684b11c5610f471f8289009a5d4cb44948484db0024190830902ce1a2431886370d1619fc3238e1d077a388c3e9833b170e2e6c1c58bf704f20cd4136433b9ade3d0219cc1b71b8d0cd60ef83af0c6219fc34a8bb1183a1ac471181fd03f216dc16ecdbb1b8e37dc3b982d92dfd037607680dd01de18cc343801105b90cce3238530860f0c1c6d9416f8d121a2c33f868702ea05bc01a91911b650cb6319863100222ca2193c6330d0e58da190c6471c490c1e6c1816f1b9d0b7663785e280d709fcb1b9264804321648e88add17662de432b869513ae0b745dd8661004201ac29d8bb70a9e13bc35593a91d0245c2035c06b0d2a3a045bc865713ae008435f8d9880d70b745dd89d70cc200849d484ef0d5500864eb80030042087428d8021860e00845df8c29063201ac3898021060e09045df4307865a0e0c56b4305846e4c7a16ec02105ba03345df42dd8b2e0b7442c90c285d3549c8a642dd8006275a165c09b01510ae615c9092856f0dfc3bb42af826e1142153d4df23465b82151c17d0b0a594a150c30d20f90a7e001833e853b17bc23d429b96162b7c53f429786465c0a0f0c373011e029c05681e1034206741ff428b8516002214ac06f25d610ba145c0af027e0a2c1bc940d0d76150c36d8e370cca0a542e3973c852b17bc2a180691c5612c4077860904fe4c22145c0690d2a0a540cc850305150a5633c922b0c9e1944aa896eb16450a2e14a864f00d20804333828b0ffd0a565ac96eb179d0a2e3e886950f6619e431181991e3e344a140c28b052e197c140806917d219e414d8bcb0cc601145a1829485370a5c14a82810402197c5f084eb09622ef214bc29b04020a5a14dc297052a0a0403486630d2a140c2768199022219e414d96eb16862d5214dc29705021aec318828f027d0a5e32f8663019a011214ac65f0cc60a2c0228bd72b1630ea147c5430db50a2e14086bb0c6204fc2a186db05162d1cb75894485170a0403486490d2a10ac10a819885071d7c4b242818cc6197c4018009008a562c9ad427b84920a5213cc6b309521ac2139c2e528fd09be5fd83090abe3072136c6bd0bde507ca3c93e117621ac212dc6e71c9d09565a881a906d1092e8898e74847701bc90b84268413011413782531832082455a42318a1213f469c41118462331c5ef823b1aaa092c00481110089092e11d8d5500d2352433c8f4117bd091e1c183190f021d6c36a83b3195a537211dc231198e310c1c1867717be19f48a686d5060d08ce41186d32b3908c600180af008908be1b986b68443088465e85c51d82330433b8f41174508a6884857320c90886607958b174508760b58ba2840f44845bb40d38e56034a03dc54f1671005600a807a840b005496941fb802a42920f8c01503e107ce00a86c681a7005406941db802a1bc20e7c4a90d5a0b9a0c2cf75030a021a0e6c2fd06062d020cac55d0329072e1fd82411f9218ac31685932932233a0b8d06902e10726b7c80448387000c2e441c18cee33ea0dfc3f712e5069e34a80c8819707dc0fc94b08193032c06481a7022205b20d3c16d0192066427e806f034e0ebc2158ec11c6e172a0d3c16d034e0ebc0cd819907f205b4ad58a730b29069e5e881bf16b503260e081a7033203240018505148107060e0816d0cbe06645e88ba709fa4ea403741c18332032412083f90b2a1f643ad912d182605b432f819909fa4ea462441bf86023bcc4c587792afd068e00193cc833305b40cc96e3034506ce1cc873f01430e64050894103a106660b681990366068c0668f41008a250494d41b382da068c0cc81b3033220c20d9c16d03662dac17e89af04e23bcc399962b04a20a8c300841f2e4906ce53990a6834706645ed8be8833300840d18199034f000c5d3419997a21ae432f83af060619b45c085c517ce06642bf96ef172a069c5e289f7110e2aea0d3c0ab046e163a0d1c1110006008435c86e5033f3334120857f118e304a0cdc2fd06062cea0ccc7092b562e9a0b9c3732c1505b65f5816b9e82055e3118627048221aa0a9c20929d1053e99c8148829b03ac0b2414780e62bea0a2c2e901263962098c6390dd504a6b44967f0dd5046e55a8c27151503fe5988c27180d032e5e880c9986a44b47a087570c4654aa063c67b1e81030624d8d2c81170ddc1cb819d055e075c0ec948d27da3a0a043c087148e05a40458a7d0d7a) (ReplayFast.packedGroup 6 0x5b1a026cbe904820134690806107ee556c5f4406197d2013469081990cee19f43ad83290c564ae41fd8d38809b01843f4804d0cee012c03e910b046e27640968e4f17d101f6026867716d62c345f440658be617d40e4406180a22fa2026c199009a08c46ad404d9896003c0b686bb009a325c025900b16d62fa40308ccf06ee4b62030c37d2a450136007944d009704fc02580c9296a0134181813f17d22e0476d80c8809b013409f8ccf019201346098ba706322b2433b96390439016e1fc802080b3003c202405184823b8a026c13f0006012e57c8be9055e34e2024d493065501062f98238807b304c5878ccc8077162c016828d06460a5c15a94c0806b0a142f7837106d6244439681e91189003e007803b0d121a2c04e80348077003c01d8183006b00f401a800f0d121a2c33f8687088e10f47148dbb2e8a196201ec035001e111c00787b1001e060470e4035801e45646ca8035001e48fc01086890d1619fc32386871c4e1964216803d1c524a8c7a68420807b13dc09e403b801e00d42238e1c806b191c73c40299abe0a2ca3595a08023135c421400f8c661a1c007849700b1003e02680110052003c41a800f04d209946f740298022010401d804d009200a402d8441007a00d411591e6806b10ac01a86d9009610ac8f6800f04d2373201ac2ed088210ac3c4803500a237f46ff901707aa5a4c70284131c0207fc24980950b02073c7044035885637946f183d52d26405c2098de71bd2124c04a80351bd901463c480610856003c10d82691c22383c1ea906303e6138408693ff1b61012602680410022003c024843b00a101260208049089200446f5859700761a2408c84b1253258c4ba392d125da59a2024c597009101360088d7d001e36044268041002235f4007868b0c8e1a1c02684b11b065a2415f80930681013600881191af90106008800f0c8e01f201dc04d0b2e00440078029008210ac01d8dd91afa37ac6f28441007a378c1ea804b0db21e2420984931bda16bc1338dd68097003c6ec80fd0c8e01d40b380dc807701042158029009a165c007803b1b02363c6c28d890882019c6c383d504c635fc2d78d910926104c3c6800f1b02030c0f88d7a807700a400780830082003c01d8441009500ee02680290082003c224803b04d2383a01dc03b0856165c00783d504d209946f785af1c2e124c20987930dc247b46e640418052004401080650042003c0608d811b0a36241678067085a361c201846f08fe118c6c58d710916010407c82992302030e0f28d7a818300840078431010709a470840659afa10c46f24029802200a4323843b0ba1016e6f5800f00950136008800f00b6012632385c8807b00f46c380491af900a6007805a802300a4008403585e207fc2c081ce802300d400786890d1619fc343804d0876363c709801101861962008c083006a0134008800f08765c4c0968d8f1c2603f403286fd030e4ecc19c8dd480cb043c0328dba810700d4026843b1b1e05e411b8647010e429c0b4404d801e01340418e130182003c345868704465a24739824881875b3c060c2671bed020e00886470b92020c1a18011018205440c340c1a21a0924a0a800f0d1218cc318868b0cfe191c34396cf26aa410c2e18073044a23fc24e8105097e15ec453971c8107004400780832d9e462c6d782671b61020e32380110492003c345867f0d0e020c6d28341079a099c1b38da08107191c008910d001e1a2c33f8083068e03040ae83cc8183191c6db84d702f202bc53040838022061c032d10d001e1a2c33f864706824ffc1e6404d806a10ac00886471b12361c6c783d5221a17242cb804d1aee462c6b9813d09ba1f846c6404da21a0924007868b0d0e138409e84151ae61e3c1e59355208616c40b3807324a2071c6bc40358042365420c849914924612008c0111c3200a602e800f0d161a1c1248a49049a102c23f80728023003c3238e0b1b0638742e885c90876165c70d801104ce0002008c00f1c1603f4344868b0cfe1a1c74296cf1c4200d424981792171003e00786470ba2003c00880652586363a008c065001e18cc3188011009a54bc6c7801d22c100460418029001e18c4008849d20f648dc92f826f22b9020e032800f0042191c04185cd1b1e041cb9b807f1c4e0074212842d1c51020e0268082812715846af408380ca003c31986310b7653f46c7810700fe0074997406580ca003c0858499097a019400791750d121a1c210815f03a9019600780211b2a10c4714403d807a00ec6f1404d9b2a003e0078029802e024c014808f20ae502a007c04d001e18cc3439689267e1792007c00f0292070c026400f809a111c041800f0d16052433f8d00801f01342cb832702920ebc041816708561a2433f83bd029e15c425b84b10af60c3c00785811c7e111c21d80c103fa077c0c3806526aa044c0618d7f1b1236146bb8d7905b205ba061c155018603ec6e58dd31ba236ac6de816f843231720aad6b70dbe1cac3da82130a2a374c2708daa822736fc6be8dad1bae37246f0811301f605520a7c149077a013431886370d1619fc323814f01b203b40b785ad0d6204644018b4f015e505cae782552c865d4c1998de882df18cc31885c30be60464323880305e6185c77187e8829f0c9c196414982920b84323868b0d0e024495082748293)) (q (ReplayFast.packedGroup 6 0x55d2065c1a1050a082c16685e702761614b41405f834a14fc142805f1d0611d41ae8b5081830de4048408f83c21cb2021c5f10a82044a00bc2d105b609aa009c65f0d7e000c8fd8013002e00bc1f183e522b2010c2a185772e82071c09240439d82004c0d19159002e197c0a0802f19c205940c384412e8211f40b94017802e004c021855f011e10240b2408f8026068c8ac80171dd2061a021c01322b2005c8fd80030cbe1afc82683110af60e842a091972ce2081200bc01308823b02009d1fb053e0304760843b0d7e0304372801300d2032c2f9913b06f60344009800301820c3435f86e516be005c034808f0962032c2f994e123f61e642bb855f221e055c2cc817f276605940dc821d0086006426b81b711764204012907081a30c0c41f40cb807a000c065957b0fd23bccabd87e90fa219e411f898d2aee2eaa065c0cb16162cf4ac58b1e819719e43f640c1802e023c760800300260084060913b24e63b3466e811681833b040658cdd09323b0432f86bf29c2030435740cb804247ec998808f002e01a432f80cb022e479426a813c8197008400b91fb2662023c1768116802f3b0432f86bf002e10fc66e86af2276538430580c1818206fa00bd1fb1d8201a422391db25d248fc08480211e9a060400b8019023e032c0e9801301a23384731810e81a315dc2ff80d0821f004c0018021011e3b04034803d0cf21afc90280f10b9618341bd810f1e8229fa087d59b021e0fe410e40cb80d2197c06596cd0af241d40d7411f836a2c2406581ae821f0c3484090971fb2138459c408f80260922012c2fd15122a02009c6bf004a000c8fd8013011e07cc0874013804a3b0403486bf023e44eca7091cd0aee292400997250bde067c2e582ad267a179a08fc025221a2924034865f0242047c0d34121804a47ec0ca855f221a059409080030249065624e8121004a47ec001865f0d7e4134a31857b26621a343488073233e4d544ca84b724f60492009c6bf0025048601280690cbe013c0e1824c804b009408580250242000c189402583e2077c32f82bd004a59a4034855f032900960018e37096e00920f8d1fb000607c422a81f38a8615047e3865f020a25342bb904d29c24abc09241f18d7e003c22a80690cbe59a42af855d03e6036c35f81f503e20084258894d0abe47ec0018fc7016e0064102c165024907d61b890cc83e7041407841f1a506197c21596690aba06fc76080030aae3d3408bc2e31d163134870842d022d077e3468df882af2e940ab8f411749022690b9219046e02220eac0690079003e007828e839f003ca3441bb801e06ea0e4c00f0db5071e00782c88387003c64c41bf801e18920d3c00f0b0d067e007840c8337003ca274199801e4af20bcc00f077105d60078f2482df003c8a8416d801e2aaa0b4c00f2899057e007911e82bb003c1dd4155801e14420a8c00f29c5053e00796e88293003cb554141801e49f209ec00f1f490466007938a8227003c6e1410f801e4b7a086c00f231103f6007869281f301bc5518b9b13922f8206eceaf02f6417a061c421093254fa04ec28b244252ac333407b8a7a00f2026c07b039900d601085030042030c91087fd22521ffc3b387d10c960804057828b013a013406e8b7d11ea30ac2f78f1f214e11e411b803517fd01363328021009a030c91087fd0eba1ffc3a98201080602bc1a2828b013a00242b8813f036a0e0c07c81bf21d2335447840f98706192ca6e8909048a269c3688c6b245d030e026828b0a0d013604e8021015e059c026812d01fa043406180f8821b00242b8813f036a48843fe880722521e0428180dd2bae23dc28c8383293e0b4458888bf076a125417f81e7040903f614580af027e008404e804d028617bc0a08513025a03f491087ff0ffa201c3e8875322521e040868909293e17cc68a8eb505ed0436100850316fa30ac195862b1e3d03f614580210186140c61e40c38516194433387ff0ea62424af6404d801e002409f854301860a3c4ec86f304ae064404b80fd0ca2199c3ff876727de140c328813f00120de4a06828b021a2f64645804d214d043632886670ffe1e844038247037e11b45e040fd827e00241bc940d0bde0a2c2a1850316fa30f48539221046e1ffc0f487530ece0adc5ff40c3818603e628180dd85162df461e95211641030e10080c30ca2199c3ff850317823bcc5a940c387ee327a060c00f22ea4bbc1f485a706be166a04ec021015e140c10e4083801e57d2025c4fd004100f60608083007a069c04e8021009608741fc84fd199659f494b849b018612f2064c5050041030e5d380830182012c12095052b3231841798ee103350306001803c813b00f404e800301062e9cae5819e813b00f40018083007a330c66584e90441020e0418b81007a069c0b68083013a02fc58a409d807a069c0b6838301062bfc20880c10be602744688b94818308cca4f409d81062f9a049c0510055020e01e81a7296a05b203ec50b004101861bf866e809b08dc01ace5118ee00d201ec00f00960184041819b06f250bc2f7804d0402002461f95950cce05b440287db0606304c587803d00fa16142f983a710b60dec6308ae70069020e0268c3f2ced01f600785ef0096013400483792b2a05b40308ccd11a231844258ba680c302bc0264041a4421ffc3b3885b0082) (q (ReplayFast.packedGroup 6 0x17b44b0810304ad03a612a81d50d8607b4162826f04a20e641cd839d04ae0c745a68287099203a4022865b09750a0e07c81b9100607b49eb880306f609bc0f9838304a909be140904c83db19dc33c81d503e505660f985f30bea01141a3815881f306bc020800d04ae03e413494030ef209bc33d880d0eca07540c981ec84df2b7c03740f981f200340ea880281f3003435e81ef0082095c0d7819301f20d7c346828106c2011448582c5001a0954020825705020dd435e826f079a0dec1a982830ed10d86305900f039f073c4ac435f801a1af40dd40f98082095c33d880d235203e20f7c04104ae19ec00681af101a46a40f786bd02da01ec128828103264f742a386b304aa0dec02f41ef8082095c0f781af28061de40378adf04d107be006804104ae19ec0d781d50086064c13481ef0cf901d62158074804310c4010435d886600821abc42d00410d56278802086a3145c2b741b18a2e06c201ec53300790d3e29a803c869b14dc01e434788b200f21a2c45d007906a60d4803c867b117c01e41ab835600f20d2c1a500790cee268803c8673134c01e43358a7e00f2190c53b00790a8e8a482a2859b2504166406b8bde01aa107d149041d048600d8120862b17bc051430786e60c82182c291060d07de0fb8d60859b0dc4842419b9d360f1a060c73f10c9017e33d92da808300340608041007a250402f804481830034020803d0cf201a64a08045060a02aa02fc2e32cb5010603485fd0081003619a805f035e17bc0f982cd062a030412b841104d20dd40cd800c866b07cc49e8044862b07cc166833b0bfa095cb7e825480bf0b34162805f04ae07cc19c8314859b0cf401e81f30cee20348d485ef059a17d4022833526a10cf62f982cd807a0b340f9433b83e617cc2fa94fb00890ce60418802866f50ec12840c19be20dc40f986770bde01043d9819b103e03041344335889652dc1474315882209a2166c949051d0036006806e83df1dbc0f6d3ef04a90036006828e83a301140f781d08073180433180388183527c12a404183da1cb42f7837122f6394414282cd2ca6030402042cd850a17bc32087d30256117424e85e683db17bc16680a300be07b2166c237128201144c687d50fa21fa41668eb50be61842166c941050a1904af186f90682172470f41ed83da17bc1428371059a3b940829264859b0c5416641ed846e19042c287d3008a0dec90181ec859b17bc051828506e20b34b29806b01821b1408c852706d65774189406180c2071a199c63f1d490cb618d8319040102766da809c865700a4a5f416f8be205ba193c71303e50c86192864c83db07cc0e182f7230e084a0cacfc703d90026004819486230024b8340f9801203e2032c00900c908260048208861f00249e4427b801209ea07fc00901fd046e004811a830b00240c242c380120b0a043c009010d002e004800a807f002401f430b80120f4a183c00906150bfe0048a92808b002402242f580120bd217bc00912590b8e00488ca85c30024a0b42dd8012590216dc0092a590b660048cbe859f0024afd42c98012544a162c00911c10afe00488da857b002444142b78012264a15ac00913c50abe0048d30855b0024622429f8012324214cc0091a9d0a3e0048be0851b0024633428b80123462144c00916ad0a1e0048bca84ff002465a427980122b8213bc00915f909b60048a8a84d300245d6425780122e6a12ac009170d09460048bd6848f002460c4245801230ea11cc00916c108d60048b6e8467002459f423180122dca115c00918a1089e0048cda84430024694421b8012329210cc0091aad085e0048d66842b002462c42138012351a105c00918f908160048b308403002460341f5801232220f9c00917ed07c60048b2683a7002456641c780122b0a0e1c009160906fe0048b668373002458c41af80122a8a0d3c00915e9068e0048ab4833f002457541798c2a486a0aac363295d0546aff803c828f0c0c60d413f9e9a4acc0a3413385fa0c0c59e41038a820552057d1490b0a2924a5c805f050a2344166965306e217bc06096211ce63f1c02a8227052e302c057852702f216acab840c186e20c245fd8b5103520daa057c371059a0a140a8409d846a0082020c5ef057e0f3c16240098206027409f80c10012003c14585ef014602bc1008133196e48843ff87b90082017c06b803d08964cb42a78cb28083027410080af0266303414580408267027409f80c1051617bc051820128d630c43288667100e1e040998d1518fd04ce618865100be085401e4103813a0304057828b040208746158d1b244257ac2fa88070be6345c3c088d11a2a31e204ec13f01820a2c2f780a30266017c01e8679020648a404e410387f6327a060c0af02050106057813f0cca030405786510cca024433385ef0ffe201c3e88781033e539c0d18237131a34545d58041175d068e33280af29ce0c743288667100e1e043fe875d100a1f6c3ff87670bde0d041d296f1175e57f442d8b0f066e17cc5d5825103465bea0cfc651015e199c3ff819f00a22e2a0cfd6c31002067a0d1ccf5286209fc80c419f8fd62aea0cac241154505fe1fa8020806b00d44b4417389d6008209ec3af0121049635e854506ee0662090c03101b60a1a08fcc110065045e60893a282274b0401e410f8cee152c683880d0c3e) (ReplayFast.packedGroup 6 0xd3404a811e80f348141a84063807a024401e8063006a05d42f682890472072c0dc4063807a0c3a02bc17500f1007e0d28057066a018c04a80d501be0384071801f010e05d42b5406386e60cd402b806302ea0a5c04680a10672047a050c373066a023414b803d069a0d1c0ec8c11017257745cf4063866a015c0318345010e0d3425493ba80c70cd40468373052e30445cf8b3500660db40a891571a21015e1b98063034a0cd414b80fd011a028404a8c1100ad028619a81a506e6021c1a686a51145023619d833d0699018e33c803d00c601142bf832a80f300f40484063807a00e40484057845e00cc3528150809319e498f403d807a0a441b981b50bde2504047828503c205c42e494152c42028491b83410002431c7a582d3043e48cc758813f2032464c03c839f018100f60318083007a06740d0804902aa003c2f7801f2bb247f405940498fa6018c01e81a50322020c02487bb104217bc06588c1089617cc9af8213043a527c1224049a346018c0208317007a020ca6385ef003e07a4396403d86e6371469580630a861bcc0968373182200f41bd808312ea0c94024403d86f600f4031854306e603b41fe8d2b00ae25643aa4057805e04b41b980630a86304469580498016018c041801f27222b5418b80410be6012410982f7273900f6031854306e6076403185430106007c056808d02a200f419d8056811b018c04185430b9d018e0318335034a0dcc142875503920dac04a834502fa1b12031c08d014e19dc1b985ef050a4e44051836b00ca19041bd81970082180c03140a7811a064405381590532194c9e88df10089029e04681910cee02bc46085f3014d02be046819106f6043a053d009101902360578335011a1b140e4408d815e0cd405380bb056a0dcc883808c815f19e405380bb06e617bc142939106d60c5c1bd82a3064e089c11b94cf2299029e05780bb033a069414285850bde083cb2985e9014e2564524872c817702bc022857f056a02ec3f487d105ee163205dc285060e17bc30886190be60bcc059c13b15a902be14285ef016615140b488ff0d8a05740cd4087834a0cd41a74063842e334c256822a802f005c022803519c6021a00bc5c9008a00d40578017006a0114014898d0fa21fa45b4957b0371005e0148249075e15c48238029131a1f6439b8249002e09ec91283430bee3f6c0b3818300c6078c747920d01f6034a057c5c900520312054c2dd044e33249eb409b846212c40f982cb0441021e04180f8808707cc09b81c2806b021c01a8003058602a4021819f056e026c19080bb096e12bc057810303ea258410940bb8aee026e02180350006094436184b10516021c0cf809b03760bfa054c04300060adc0548213296a0942054c0ed01b2157c0814099a54a49e2021c087006a000c161804305fe02640d794df2346000c15e811b137a06dc0224099806a000c04380a9008604dc16280e70176021c0018417025a02640c340af81e20dbc361839501c9026601a8003010e105c03b8079026e0b1402182ff0d8612c418280a9015e0dbc25792e9087a0264078812104e647542de82f90089039e00182c506de1b0c074857b01320dec2c080e5aabe0aea05dc1fd06de1b0c25784b70b022d441e682df27660daa057c4b1010e4142054c087006a12c402180a9096e02ea054c0870086000c20b80a9026e0b0c073812d015e03940c340e78006095c0c880e7036207540e081f281cf1b0c0fc857b0d2207da072c12d09ae45647c340af810e00d40018417008612c405480af058604dc12b82bf050e0bfc182813502ce04b40c093451c66135c7c380e503aa0a040c9814105fa3bec78180fb24de0ef403a89591f0a1b747868387071211340ed40e5825a000c0438417268a135c7c38181058604dc12b81f307163e141de91df08820392057c087025a062454e9345105902a60438003037a010e001808701f20dd401a8003010e1b0c09b80a905e60f34161837b01ce07440e180430cae0c640e389bd169e1d7c9e740438d860dd41e685ef06ce010c0578e5083a3021c00182bd0fbd039e09b8003010e011419880e7038502a60018087026e02a43f581d1008a039c4dc81c281cf000c022808703aa19e426480e70585074605480350006021c09b82bd137a06de3ef81c2815304dc8d18003010e0024a6e82c28137026c05482c282ff0c840dd4035810e000c01a819f035e075c2a0827902fe06dca8281c6836f021c0018035033e075c2a0827902fe1a3415e82c3036e02840e181d111a20a142c286052ca617cc7ff861108961fa43d08466836f075c1908679010e000c01a81b683af021c0018035058606bc0eb826f05fe046ca6f8045234600e44de81c284df1b0c0dd41d78d8606ec01a8087000606f60e3867b036f06bc161951705fd00d60438003006a00a412080f8806b021c00185d1058606dc124804301f200d421a41b783ae04b482381b7037a40747948f4d11b9075e0438003082d021e43f812d010d0416128823d0471021eb2f854300060ddc0eb81f9010604142588101274600640b28a79030e021a082d65f020a1b0c2a19205097a120c0ba41ed8482003401441598592085c2a4821882072ec413740e981f203a414381ed037206bc171899c81d30a0c13480e903da06bc406912904aa07cc32b869b02b2)))) (q (q (ReplayFast.packedGroup 6 0xf4170402b80ae00ac004803505ba00cc1029517040100ce67f830e80570b7401f401f816600ac1474011ae1a01e2004c009006608cc00f801103a6087402f82270cee2b1202fc23302ae2b1433c81d509d2334a019c01f0022002416c82472ac217bc33b86790cf6089c146800f068e01ec06b811880130244004801f002200cc2f782dd00be070c16d806080bf007c004803305ba022402f8137101e1eb433e875b2c7259cc31688cf0415017e00f800900660b7433e875b011204dc40787ad2896017c258805a80bf1d6c0198011013213a4058400980220234004867903aa205a004c011011a007c00784630d2a022433e8781001209b418093d7247a08f433e875b242e4e7c02f4009801e01a40468011003e19f43ad80090159023600f8089026e0b5ca8e884307e23d0409b800f0bda19e40ea834700f6121c04b9389038a0644217875501210226044808d046e027c00780ab0209027e046808900660412046c3030112007c008819f011a084c0198677047219f4727914d02a640ec3c0874f025e0e1412d83b6811b09149cf94dd0cf21d4c0ea877929d6033a044c1f506065bbc122401f802203e400f405f83ca1be43a58e4f226a0a9409c82d501ee027c1c987710dc5004602b805f01120044109821d095a0912008c05f065a02e40448cc90022023405489dd03e102a6664808d095a02a4118408d848e089c11980bb04fe195c05b808d103502ee33d83fb2a4900460448cc90172017c1bc80110759022602f800f017219ec406867d0eca1d6c05d80bd011208ca05ec0b919fe017a05dc0b900be19ec33e875b0df21d2c00780110aa602ec1389379032202f4185867b0cfa1d6c40687650112003a05ece43224604b479381f08177003c5a7823707de021205cc05f017202ec102800f040217b405e900f054e0d1a05ec0ff008902ee007837902de0b8205cc28d040212b410d405f80be015c12b40b78cae19ec406881b0eca17ccb63827119e5017e134825506fa017c0c880b7001a34ac00740b784d2095433d837d27ae06e2059c677043102c614c829f034e0abc10c8f7f02ad02b690b8023065d029e1a38a5c814b05cc14f4099862202f200bc125001f005c007406389d2055a007c337001d007e09e8268801f003c0378017818e007a007c0170bde1aec0ea800f0cc618044b385851bf6403c1998e7d029d003e35d8017001e03e400f831b1202011200bc0910132018c00f8017006a07541a486630c02182c4b3858506f633a413881cf0bd5026635e801f069201bc0ea80170cc618044b38dfb06f60a3c2a3825506c2132ca2d868d0d1e06440c981af022e0762031c235047a2d3c00f40418c4e0264194401f803e018c02040a3aa2e068a031c091268e49bc05393f48083007c1058257040a08f4aad83fb03e900aeab082ac803f007c33c802b0082250418f8044805707d400f820b0bde19e41fd8063120a536c022401f83aa17bc015801f06e225040b885c903660d04000820920c100ae12b802b021a0cd401184508057095c120828d280a00aa040c84305c101ae739822320e5015606184b8809300cc02481a9072e0dc46e24049809219040198e512ca62fea024c033007a0dc42f782850fa60b043968309077a05741e0820f00f608442e48fc72d7100ee10c84e9042500ce00580a500d6577401e82850bde028c1b880811ca23b9411b8055007625ac59a803327220b340d5804900890206052806b19aa0dec01e828502564804020864101021bac2f980ad1036084c10a8fdd0441029603595dd261e5882035c03d050a0dc442988c12d320dac2ed80530e5a5884035811d20320d049d9818480a70a14b4c8323064a230442984a306e20dac2f780a3014a02bc0d480b30162014a059c0b7003a2562057c2852d320c94460885309460dc41b585ef041e5a7c8ae83471dc902961429699064a0dc41b5885301b20294b4f833d166902b60e181a3095a074a04ac677042d010e0218212810b08f40f840298122200c33d80170b0a06e401480848047071c09b81f48023015c008802304d20a34036c1ed169d008e19a8543012a004403682b100ae008c170867906fe0d2c0f68326804719e433e87810d221a3401183b3043607cc17d866f046101b604a8057066a07d410e821306fe008a008c543066a19e433e87810df21b4c3418281002208740bc80ce80231a0c2a183350cf202b4057809500ae0ac40c886790df21b4c0088abb051900464218011025a01b44bc40af850201bc13482cf0ddd02b619a86790cfa1d6c02b8545050e38d41054023a2e2408c33c880d225245c430f8022812b0254341854705021acc1bd8543066a19e434680570d2202b4057854919a610bc337806e815f0cd433c868d00ae1a44147829f0cde055a056c6790cfa1d6c4068765015a15246698295047608d4149914c815b055c9eb81be812b150c0ac833480471a34011869f0be65b7a045d5170455018e1fd965a80af018c02b8fed00a21fa2043c0390089015e401803d0122015c04a80870a861a54340808b00f301e42bd4095812a00f4053c091014300e400b409583e6018c12180570bda021c33c82f7022902362fa8044810f150c1b981a5003e023414b80872c920db42ec834d0672226401981432671021e1b981a5052e150c0468643064a) (ReplayFast.packedGroup 6 0x13407180a7020a046492d8001006e094c0668b88806f2fd404d8c5729ea23040784017802e00dc01cc5cb019d00de0818006802f001c06080a3018a040a003c007002b030406580ab01460314010400780fa001c5fa809b060638347a0400780fa001c06486850d0200540b880012ae2094c033400780fa00e4000825300ce001c00a807d00720004129801701d6036c4df804f046e443417882eb008200dc47f9043031e037c125404180fa03845c480af00824bca003c0070072005c077843f012226fa003c0070073005c17680ef00d201f4867825d045a00c413080152d3210a401c8fe701f101a600b825d05de01f4b1d811e802f097c03e800104a6005c033c0711712110c04f400780fa00041298c4702e6001a00bc01700fa2cca00bd5710002094c02780670876472400b406780fa04ea027c00100ce049a01bc07d01fa12e41df804d1666097c00080370876111c093804f00cf03d42ce907e809f2fd4049809a806f01f407e84b9009a0efc00a825f166655c4acf804f2c76093200ac07d04925684034400b802a019c010804d00fa01b404693f9077e3104880812118de4a745a480f302123d2406e8eaf001600dc03a86d903f602cc8764121a20a44042ea85db0bbe07aa005c07d20be417400584a11d760b9c2b6900520b207f47e6825f09c22054000408da7f24352036c0150042013403e84dd022201b41df8b3321b2414c2b985f51aa101b600a84dd00d90056010804d00fa434c9fc83bf188243ec59990ff16920b4400a90f9253a31bc7a380f302122d2c756905b006e079c0bd80750dba076a00ac07d27f243ec00a804d8156032a00ac3bf00fa2ccc87f82d121fa123422384411d5a43c400a81e720b5008625c802100fa45648a7804d22c63d341ab90f521e6434408491f109ba1304090849703be4d0a026d0d3009a01b6181808c8043008402ad6bf097204f4237847f009a01b42e591031e9643f44338eb08043030405186830d02015406080a30d0a1a0403e813d25ce2ae499984b908fe0b1c0108ead02b6434a010c0211d5e3a7426e81208283041c9598f4d022d003607d800c827f002c9d8413d827a3ab41ae90f0827b0d5c0108eaa810f021c9fb80ac809b05cc0264033818a15ea001c003006504ee0018146801f000c0074013800632ba004c013001104ce00181328273000c541413580060a6a097d597001104b617480088257000c10141258006081a090c0031671047e00181cc823b543c004411b8012000c14e41198006576208bc0030d3904560018380821f000c610410d8006290a082c003246d040e001954e81ff000c9b740fd80063a5207dc00319a903e6001881881ef000ca7b40f180063012074c0030555039e001901881cb000c88740e380065a0a070cacb0011037e00189f281b3000caee40d7ab56002206ac00312e9034eb3e8008819f19d400440cba2de0022064d1670011031e3358008818b1afc00440c38cd20022060c661001102f6001821c8177000c5d040b980060e9205bc003062502ce00183aa8163000c5d540ad80062eba055c5c5001102a60018b76814f000c18640a58ce60022051c671001102860018b0a813f000c60d409b8006336204cc0031715025e001833e812b000c4874091949210a2047cec10011018e0018062811b000c0ab408b80062ddc57f8b848113016c8be4087800650ccafe4085800608741c18b7c8107017c54c40818bda029a03ed1fb001101e61bc8335267101b6064807d019d01a600181cd0541019674780212135018600182492b4207341868dda80bf000c024821d0fe6033a02bc00900060dc435c865f050a17bc4838cae809b0d5406740498012004c0248bd90006024c10e4049a96a2df4001821d008b0e0c33b91b88007000c00440439e463e2a020c31b0632302201fc79504a605da01ec1a51fed00ee1b995450bde023c142872d297607a41b5403984be0974075928e806b0004a1184df1fe100ce1298a2d15fe287a00ac01520b500ae34b90d48053397c75680f500471384088401f8002007ca1e8eaa803f007c1338eaf05ea3ab200fd0d305ea435200bce9d06ba4342007c30d210e013484e400d83fe0d42005c0eb0f950026005800d03e60944004828f098e26f400780170f5600d426c84b105c5003e005817304a10036006800b0012003c01482570142200a00bc00b10050036005800d00160024007816d0a8a07ba005c017018e00ac00580230101002e019802b002e19f43ad800b019e09dc4e2822a8017005c01987b3103e002400f81b3050a0c542f7800b0076019498b84c3055e069c2a581372e66012200fc01f00560c3a019c00906de007c33b8679006608c401c800e806719dc00b80090366010c228401f818e005c0048291003e067c0fa810506de0bf401986770cf20104109828b00731af403d81988067007ca8b8244803f031c019829f0066005c00481a7055a04dc6138087003d00ce01580c7001200cc274842f045600e46138044806700ac2748095011500ae004802b06ea00cc004802b007a1b0c33c817e807b002401a81ed1c9d00ae0158009018e003c05084b1014a07d2015c02b007a085404d89a4807b19dc00480351c9e5584042402b802e070c33b802a806705bc007402b814609b200bc009002e01b4004802b0106)) (q (ReplayFast.packedGroup 6 0x21c08e863d018209245249699044a005457d809c801b003c006806e8007000c058400f802600041248677011e508400785f30039003e04780870172004c33b880d284244a483280210ae61f8a001caff066202a2000c0130cee023c00b80c5023a0304000800f005e021c0088b43000602ec39d80590141000e009811d018200440478087018a0e0c0158b7f00b25aec0014011970a0e0c058400f8002005c006c11d0182004c045833101a202c2001c98d0afe06b2000c00d002e04740608013011e000407880f900a215fc2cf4001801a0dec00b811d0c7a0304062808f000203fc02c90352d32083413e8003001e004474c810b016d00467e380e703be00ca007c1f90936047406080c5011e0d441908581251625f4008400381a600f40ce8022800300340018017023a0304053801f002200040809765001d004674c825d003600c4205809c801f005c006801f0006047431e80c10002006403b800f2d1259fc12e8fe3005a1a3c91c400f814e0474060800f0022012200cc1090202000c000811d0182031403f801b0032097400780432d1e12f4b669204803f000c053811d0182004c00f8001096212d403f801b04ba009c012805f001d009e1b995a8803f3a6425880b5003e01941c180e4804b000c053811d0182000425884b500fe006c12e800f002304dc7d98fa904c63ed2007c241004e009483b400d802e047431c80c1018a023c0068541006e03ec0088080801b005c08e86390182023c00680ff001e425409492712176098c86f810f020a038cbb682df0dd5003e001811d0182031404780b901b2025407d8371005200040078033002234440898aa4801f1a342a18194801b000c08e80c1011e029c0148001020200dc01a803906420034120800e8073023c05c811d0c7218f406080c5240a00cc08492d103fe344406a91410bd500de1209094806b029c04780b906b60d641b9804304b204e40134029a91231a200bc035005201bc01c8013006e195c04791711036151c2f98017017208a2014c0390052023c1bd803b010d00e60098037014e00e402280e501420bf48434039806e004c4de84ad23460394a6e40378026008433b9420805300a40378035a96a004a014c013296a00a417e82f3011e004c33b87b30ef2207c09a8e51010e02e483285730fc6008434f402987be004e047816b015a0c0c5c480132dde2e72009c08f02d600a400980ad003a17cc3f64013811e05ac05683030cf62e74030801d06e20a142f785f31c2a184c17287e92336004a014c08f023e00a2017c08517b100aeb028bcc8053568408a40279cc60452011c49b06a1008601094b5015210445ba40218be600842fa86771e822e12010c677296a02a45be88d106065aec08a80ab01110076b1d85ef06e20a1400e88c0803f0924b5d8064803b025473940179ca2230475a828502321904776401580ba514a000c1830001002e0638000800f030c0004005866a0722001c0970003001c33b9421002a000400386770bea04cc9d24001800a002c001800101da043c0b2910d137d000600b80032766002c002801500fa00040b08163005e048c0758105085240d4307801e8003005c001800b000a005403e801d004204140718165005e10a401180012862011c078402380060084082910d02c9008600e80170006002c002801500fa26fc0118429003e44340a6860e803f0004154804f01e1007600b80032766002c002837106d2190c31e812302ca063c0828149137d005e00193b3001601f407d80d9275a4a5405c8145231d000e0058015000a01f400180fb25a2025400080230852013c014811104ce3f9a001c00b000a000400a807d0006038c00b813f003a10dcb0e824b055215cc086401d8016063200bc00300fa0054071800b000a000406280e1014618f43e980170316038400580050d4226fa00bc0171eea1fec4df401780fa03a41544003802e007c001843b019d000e00f8015004210a400e802f2596002c0028001000e01f401381050ada43dca3a800700fa052c21b8fb709ae02f452f8a230706000a013c01f002a0084214800b000a008e52489be8043126400fc00b000a000400a8021006a007c0158028803f126c01a8005002a005c01183712a8a002c01380c5014618f4b4c827d0b020314051863d019e15c4b2184370882007a013c035000a005401180010042002c03e80290056455c71e856d004e07e40c6824b00f2013c095402b800e049c133802a806b001400a80230002002c003807d020a043c0858ad92d3218f405180c50ada00a413282b90566043c082800500020054003807d15b2009cb4c86430c7a0c8c05186810d06031408b856d049a05247db86a703ba00fa011c001000e01f401080f901e200d42a3865280433fbc877802321d5002e00b800b088e0292005c00b002a01f40718105021e041c56c81308017005c223800b000a567a005c0150042032405280cf0d021a1431c824f15f60894039800b253a4c82005c0cf0016112c052863901921a042f44021888e005e00a8037002e00e40104017802e172c0644037802a172c0678054802b030406580ab014603140818014800b00dcb448041009a0304051800520e5013612e967f2c750106082810f215100deb4485890182028c340868504ea01aa00bc10f0281001e00b800700fa) (q (ReplayFast.packedGroup 4 0x50fc3ec87d10f021fa4ace85f324360dec46086b517390016000800b000a2f641fd8bcd0022003c9d240118cf219ec03d815f1739001600080070156001404183fb0022000c004806f0002002c181812d0cf219ec03d815f0fe62a42008c00900de000c54b8b7b179248541818b8f01ae0042002c0010016000c18180052749004644d8056800f00042e5811b17b205cc5f14003800e000c0558000800702c400180a125921f6439b80e505fa0042009c009009601ba008c12504d5001e05e805b0006028407285950fa21fa47f640038022000c0568677017a0004003805b015602c4a0489b8800f000400180ad000e02ac058943f110e26e2003c0010bde000c05685cb000e17cc6f896f9013209c44db87672d8e02a2003c0010b9616142f78003015a02f430987e90fce1f44894858d0c3a1a6c34c837b0a8e012c03780d3010e03dc02996208007000c00380b08007165c0018011801201bc03180bc8007000c18180a9001e0c0c05882fd05e6094c050973b125d001e007830301520bf405080bd05e6000400380ab00b600440438099063a004c2f9895e80270c0c05e805b2ba6317c1318594802337c4ae9973b0b29000e00780870606000a007c3030159001633c8004801b04bc1808f728003004ca5a8001011e003c037800d06f6) (ReplayFast.packedGroup 2 0x16b00020014003800b0156000c03095a1263e2fd2001c005014e0004001800900de1c5c11f800c8017002c009800b00b6000c003800506065684acc400b800a029c0018a8d162200345ec80bf16f90016002800787ce000a002c007000a000c18180d7147e04b2003c0050002001c055800317ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34905 : (runProg 6 (evenMask 217) (s34905,get4 s34905 0) p34905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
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
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h90 h91 h104 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34905 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7294 u80 80),(R u1 Z5 1)⟩,⟨(R Z754 u80 80),Z4779,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1751,(R (R Z5422 u91 91) u107 107),Z1751,Z1751⟩,⟨(R u117 Z2862 117),Z6470,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z191 u84 84),Z4115,Z7514,(R Z191 u84 84)⟩,⟨Z1054,(R Z4922 u91 91),Z1054,Z1054⟩,⟨(R u104 Z1965 104),(R (R Z5542 u106 106) u107 107),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3201 126),Z6793,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4342 u91 91),(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨(R u56 Z1197 56),Z5049,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2255 44),Z5680,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨Z580,(R (R Z4556 u106 106) u107 107),Z580,Z580⟩,⟨Z1559,(R (R Z5319 u90 90) u91 91),Z1559,Z1559⟩,⟨(R u57 (R u50 Z2515 50) 57),Z5986,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3619,Z7056,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7322 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R Z4802 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1813 u107 107),(R (R Z5445 u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),(R Z6566 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,Z4223,(R Z7568 u28 28),Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4947 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5579,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3245,Z6831,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z424 65),(R Z4384 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R Z5212 u91 91) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2320 u46 46),Z5730,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,(R Z6939 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4595 u107 107),Z631,Z631⟩,⟨Z1595,(R Z5341 u90 90),Z1595,Z1595⟩,⟨(R Z2635 u52 52),Z6118,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3672,Z7084,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u106 106),(R Z7403 u80 80),(R u1 Z41 1)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4830,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨(R u104 Z1856 104),(R (R Z5474 u91 91) u107 107),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2962 121),Z6731,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4274 u90 90) u106 106),(R Z7630 u52 52),(R u7 Z304 7)⟩,⟨Z1125,Z4972,Z1125,Z1125⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5616 u106 106),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u126 Z3303 126),Z6866,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z467,(R Z4430 u106 106),Z467,Z467⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5246,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2388 126),(R Z5773 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,Z6985,Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4647,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1641,(R (R Z5363 u90 90) u106 106),Z1641,Z1641⟩,⟨Z2664,Z6247,Z2664,Z2664⟩,⟨Z3741,(R Z7170 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u90 90),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R Z4866 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1919,Z5513,Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4308 u90 90),Z7705,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),Z5655,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3359,(R Z6899 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4478 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1485,(R Z5275 u106 106),Z1485,Z1485⟩,⟨Z2441,Z5837,Z2441,Z2441⟩,⟨Z3577,(R Z7025 u52 52),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z707 7),Z4731,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2764 117),Z6366,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3789,Z7220,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7299 u80 80),(R u1 Z13 1)⟩,⟨Z774,(R Z4786 u90 90),Z774,Z774⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5430 u91 91),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2866 117),Z6490,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),Z7521,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),Z4932,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z5549 u106 106),Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z6798,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4352 u91 91),(R Z7794 u52 52),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1222,(R Z5194 u90 90),Z1222,Z1222⟩,⟨(R u44 Z2259 44),Z5691,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4563 u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1565,(R (R Z5326 u90 90) u91 91),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,Z7061,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,(R Z7333 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4808 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R Z5453 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),(R Z6646 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4247,(R Z7586 u52 52),Z288⟩,⟨Z1105,(R Z4953 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5588 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3255,(R Z6839 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),Z4391,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5221 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z5752,Z2332,Z2332⟩,⟨Z3471,(R Z6957 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z641,(R Z4614 u107 107),Z641,Z641⟩,⟨Z1603,(R Z5345 u90 90),Z1603,Z1603⟩,⟨Z2643,(R Z6162 u52 52),Z2643,Z2643⟩,⟨Z3679,(R Z7093 u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R Z7412 u80 80),(R u1 Z45 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4837,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),(R Z5481 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4279 u90 90) u107 107),Z7654,(R u7 Z308 7)⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5624 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4438,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1447,Z5250,Z1447,Z1447⟩,⟨Z2402,(R Z5791 u107 107),Z2402,Z2402⟩,⟨Z3530,(R Z6998 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z684,Z4666,Z684,Z684⟩,⟨Z1654,(R Z5368 u90 90),Z1654,Z1654⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6294 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3757,(R Z7188 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,Z7489,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z982 20),(R Z4871 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5521,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3106,(R Z6764 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z329 71),(R Z4318 u91 91),(R Z7733 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5016 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2243 44),Z5662,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩,⟨⟨Z547,Z4510,Z547,Z547⟩,⟨(R Z1496 u125 125),(R Z5284 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2450 u107 107),Z5868,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3593,(R Z7036 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z4736 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6390,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3827,Z7239,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,Z7307,(R u1 Z17 1)⟩,⟨Z781,(R (R Z4790 u90 90) u107 107),Z781,Z781⟩,⟨Z1787,(R (R Z5434 u91 91) u107 107),Z1787,Z1787⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z6506,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4938 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5557 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R Z6808 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u91 91),(R Z7806 u52 52),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R (R Z5198 u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2264 44),(R (R Z5708 u106 106) u107 107),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3445,(R Z6930 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4583 u106 106),Z599,Z599⟩,⟨Z1578,(R (R Z5330 u90 90) u106 106),Z1578,Z1578⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),Z6026,(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,⟨Z3649,(R Z7070 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3986 u90 90),Z7342,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4814,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1827 44),(R Z5463 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2949 121),Z6713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R (R Z4255 u90 90) u91 91),(R Z7591 u28 28),Z292⟩,⟨Z1113,(R Z4958 u91 91),Z1113,Z1113⟩,⟨(R u104 Z2067 104),Z5597,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3259 u125 125),(R (R Z6846 u28 28) u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z453,Z4414,Z453,Z453⟩,⟨Z1353,Z5233,Z1353,Z1353⟩,⟨(R Z2342 u125 125),(R (R Z5759 u106 106) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,Z6968,Z3505,Z3505⟩⟩,⟨⟨Z649,(R Z4619 u107 107),Z649,Z649⟩,⟨Z1614,(R Z5352 u90 90),Z1614,Z1614⟩,⟨Z2647,Z6190,Z2647,Z2647⟩,⟨Z3725,Z7104,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R Z7427 u80 80),(R u65 Z65 65)⟩,⟨Z917,Z4842,Z917,Z917⟩,⟨(R Z1894 u53 53),(R Z5492 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3022 57),Z6741,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4286 u90 90),(R Z7689 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z4991,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5633,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4450,Z493,Z493⟩,⟨(R Z1469 u30 30),Z5257,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,(R Z5801 u107 107),Z2415,Z2415⟩,⟨Z3563,Z7003,Z3563,Z3563⟩⟩,⟨⟨Z696,Z4671,Z696,Z696⟩,⟨(R Z1658 u80 80),(R (R Z5374 u90 90) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6314 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3776,(R Z7195 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R Z4082 u106 106),Z7493,Z141⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨(R u104 Z1952 104),Z5525,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z3120 u108 108),(R Z6780 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4330 u91 91) u106 106),(R Z7741 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5022 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2247 44),(R Z5667 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3385,Z6908,Z3385,Z3385⟩⟩,⟨⟨(R u44 Z553 44),Z4527,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u126 Z1535 126),Z5305,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨Z3606,Z7040,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z723 7),Z4749,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5402 u90 90),Z1712,Z1712⟩,⟨(R u126 Z2818 126),Z6407,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3831,(R Z7250 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7313,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4797 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5441 u91 91),Z1791,Z1791⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z6538 u28 28),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z265,(R Z4216 u106 106),(R Z7544 u52 52),Z265⟩,⟨Z1088,(R (R Z4942 u90 90) u106 106),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5565,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3232 u64 64),(R Z6816 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4375,Z7822,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z5715 u106 106),Z2310,Z2310⟩,⟨Z3451,(R Z6934 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4590 u107 107),Z625,Z625⟩,⟨Z1583,(R Z5335 u90 90),Z1583,Z1583⟩,⟨Z2625,Z6071,Z2625,Z2625⟩,⟨Z3665,(R Z7074 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3995,Z7380,(R u1 Z37 1)⟩,⟨Z869,Z4819,Z869,Z869⟩,⟨Z1848,(R (R Z5468 u91 91) u106 106),Z1848,Z1848⟩,⟨(R u121 Z2955 121),Z6719,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4263 u90 90),Z7602,Z296⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5608 u106 106) u107 107),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u126 Z3291 126),(R Z6854 u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z460,Z4422,Z460,Z460⟩,⟨(R Z1364 u28 28),(R Z5238 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5766 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩,⟨⟨Z654,Z4631,Z654,Z654⟩,⟨Z1633,(R Z5356 u90 90),Z1633,Z1633⟩,⟨Z2660,Z6206,Z2660,Z2660⟩,⟨Z3735,(R Z7134 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R (R Z7444 u28 28) u80 80),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4859 u106 106) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1905 117),(R Z5508 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),(R Z7696 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4995,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5646,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z518,Z4466,Z518,Z518⟩,⟨Z1475,(R (R Z5268 u106 106) u107 107),Z1475,Z1475⟩,⟨Z2430,Z5818,Z2430,Z2430⟩,⟨Z3569,Z7019,Z3569,Z3569⟩⟩,⟨⟨(R Z702 u80 80),Z4703,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5381 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2755 117),Z6358,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3783,Z7207,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z185,(R Z4088 u107 107),Z7503,Z185⟩,⟨(R Z1047 u53 53),Z4888,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1959,(R Z5532 u106 106),Z1959,Z1959⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6785 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4335 u91 91) u107 107),(R Z7748 u28 28),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),Z5034,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2251 44),(R Z5673 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3405,Z6916,Z3405,Z3405⟩⟩,⟨⟨(R u44 Z561 44),Z4548,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u126 Z1546 126),(R (R Z5315 u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2488 104),Z5966,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3615,Z7046,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),Z4772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 Z1726 50),(R Z5418 u91 91),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u56 Z2833 56),(R Z6443 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3837,Z7265,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7295 u80 80),(R u1 Z7 1)⟩,⟨Z770,Z4782,Z770,Z770⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5424 u91 91),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2863 117),Z6471,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z192 u84 84),Z4116,Z7515,(R Z192 u84 84)⟩,⟨(R u117 Z1056 117),Z4924,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1966 104),(R Z5543 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3202 126),Z6794,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4343 u91 91),(R (R Z7757 u28 28) u52 52),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5050,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u44 Z2256 44),Z5682,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3424,Z6921,Z3424,Z3424⟩⟩,⟨⟨Z586,(R Z4557 u106 106),Z586,Z586⟩,⟨Z1560,(R (R Z5320 u90 90) u91 91),Z1560,Z1560⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z5990 u28 28),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3620,(R Z7058 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7325,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z4803 u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5446 u91 91),Z1814,Z1814⟩,⟨(R u57 Z2942 57),(R Z6594 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z284,Z4226,(R Z7578 u28 28),Z284⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4950 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5580,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3246,Z6832,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z427 65),(R Z4386 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5213 u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z5733,Z2323,Z2323⟩,⟨Z3458,(R (R Z6944 u52 52) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z632,(R Z4596 u107 107),Z632,Z632⟩,⟨(R Z1600 u91 91),(R (R Z5342 u90 90) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2637 u52 52),Z6122,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3674,Z7086,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u106 106),(R Z7404 u80 80),(R u1 Z42 1)⟩,⟨(R u50 Z882 50),Z4831,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u104 Z1857 104),(R (R Z5476 u91 91) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),Z6732,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4275 u90 90) u106 106),(R Z7632 u52 52),(R u7 Z305 7)⟩,⟨Z1126,Z4977,Z1126,Z1126⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5617 u107 107),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3306 126),(R Z6867 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z477,(R Z4431 u106 106),Z477,Z477⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5247,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2390 126),(R Z5781 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3525,Z6986,Z3525,Z3525⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4648,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,(R (R Z5364 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2665,(R Z6255 u28 28),Z2665,Z2665⟩,⟨Z3752,(R Z7173 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u90 90),(R Z7454 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z4867 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨(R u121 Z3055 121),Z6756,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4311 u90 90),Z7715,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5012 u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z5656,Z2204,Z2204⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4483,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1487,(R Z5276 u106 106),Z1487,Z1487⟩,⟨Z2443,Z5845,Z2443,Z2443⟩,⟨Z3579,Z7026,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),Z4732,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R Z5389 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6370,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3823,Z7224,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R Z7300 u80 80),(R u1 Z14 1)⟩,⟨Z777,(R Z4787 u90 90),Z777,Z777⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5431 u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2868,(R Z6494 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4195 u91 91),(R Z7522 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),Z4935,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),(R Z5550 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z6799,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4362 u91 91),(R Z7796 u52 52),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1229 u84 84),(R Z5195 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2260 44),Z5692,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩,⟨⟨(R Z596 u108 108),(R Z4570 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1566,(R Z5327 u90 90),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6006,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R Z7066 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3974,Z7334,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4811 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5454 u91 91) u106 106),Z1818,Z1818⟩,⟨(R u57 Z2946 57),(R Z6666 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4248,(R Z7588 u28 28),Z289⟩,⟨Z1106,(R Z4954 u91 91),Z1106,Z1106⟩,⟨(R u104 Z2057 104),(R Z5589 u107 107),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3256,(R Z6840 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z436,Z4394,Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5222,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R (R Z5753 u106 106) u107 107),Z2334,Z2334⟩,⟨Z3472,(R Z6961 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z644,(R Z4615 u107 107),Z644,Z644⟩,⟨(R Z1604 u91 91),(R Z5347 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2644,(R Z6174 u80 80),Z2644,Z2644⟩,⟨Z3710,Z7096,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R (R Z7413 u28 28) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4839 u106 106),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1871,(R Z5486 u91 91),Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z6737,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4280 u90 90) u107 107),Z7657,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5625,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z6886 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4439,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1459,Z5251,Z1459,Z1459⟩,⟨Z2404,(R Z5794 u107 107),Z2404,Z2404⟩,⟨Z3531,(R (R Z6999 u28 28) u52 52),Z3531,Z3531⟩⟩,⟨⟨Z686,Z4667,Z686,Z686⟩,⟨(R Z1655 u80 80),(R Z5371 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6298 u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3759,(R Z7189 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,Z7490,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4874 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5522 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3115,Z6765,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u91 91),(R Z7734 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5019 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2244 44),(R (R Z5663 u106 106) u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3378,Z6905,Z3378,Z3378⟩⟩,⟨⟨Z548,Z4512,Z548,Z548⟩,⟨(R Z1497 u125 125),Z5290,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2451,Z5907,Z2451,Z2451⟩,⟨Z3594,Z7037,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),Z4739,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5396 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6394 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3828,Z7245,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,Z7308,(R u1 Z18 1)⟩,⟨Z783,(R Z4791 u90 90),Z783,Z783⟩,⟨Z1788,(R Z5435 u91 91),Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6526 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R Z7530 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4939 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5558 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6810,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4367 u91 91),(R Z7815 u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5199 u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2266 44),(R Z5709 u106 106),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3446,Z6931,Z3446,Z3446⟩⟩,⟨⟨Z609,(R Z4584 u106 106),Z609,Z609⟩,⟨Z1579,(R (R Z5331 u90 90) u107 107),Z1579,Z1579⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z6030,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3651,(R Z7071 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u90 90),Z7347,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4816 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1833 44),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2951 121),Z6715,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z4259 u90 90),(R Z7594 u28 28),Z293⟩,⟨Z1114,(R Z4961 u91 91),Z1114,Z1114⟩,⟨(R u104 Z2069 104),(R Z5599 u107 107),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z3260 u125 125),(R Z6847 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z456,Z4415,Z456,Z456⟩,⟨Z1355,Z5234,Z1355,Z1355⟩,⟨(R Z2344 u125 125),(R (R Z5760 u106 106) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,(R Z6969 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z651,(R Z4620 u107 107),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5353 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2648,(R Z6194 u28 28),Z2648,Z2648⟩,⟨Z3727,(R Z7105 u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R (R Z7434 u28 28) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),Z4848,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1897 u53 53),(R Z5493 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3029 57),Z6745,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4288 u90 90),(R Z7690 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4992 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5636,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩,⟨⟨Z503,Z4451,Z503,Z503⟩,⟨(R Z1470 u30 30),(R Z5258 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,(R Z5809 u107 107),Z2423,Z2423⟩,⟨Z3564,Z7006,Z3564,Z3564⟩⟩,⟨⟨(R Z699 u80 80),Z4672,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1659,(R (R Z5375 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u117 Z2746 117),(R Z6322 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4083 u106 106),Z7494,(R u20 Z161 20)⟩,⟨Z1024,Z4882,Z1024,Z1024⟩,⟨(R u104 Z1953 104),Z5527,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z3121 u108 108),(R Z6782 u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z334,(R (R Z4331 u91 91) u106 106),(R Z7745 u28 28),Z334⟩,⟨Z1182,(R Z5024 u107 107),Z1182,Z1182⟩,⟨(R u44 Z2248 44),(R Z5670 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z555 44),Z4534,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u126 Z1536 126),Z5312,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2461 44),Z5958,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3611,Z7041,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),Z4750,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z5410 u90 90),Z1713,Z1713⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩,⟨Z3832,(R Z7254 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7314,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4798 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z5442 u91 91),Z1792,Z1792⟩,⟨(R u57 Z2938 57),(R Z6542 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z267,(R Z4218 u107 107),(R Z7550 u52 52),Z267⟩,⟨(R Z1097 u30 30),(R (R Z4943 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5567,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3233 u64 64),Z6818,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4379,(R Z7830 u52 52),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5207 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),(R Z5716 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,(R (R Z6936 u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z626,(R Z4591 u107 107),Z626,Z626⟩,⟨Z1588,(R Z5338 u90 90),Z1588,Z1588⟩,⟨Z2630,Z6074,Z2630,Z2630⟩,⟨Z3668,(R Z7075 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3996,(R Z7398 u80 80),(R u1 Z38 1)⟩,⟨(R u50 Z873 50),Z4821,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u104 Z1850 104),(R (R Z5471 u91 91) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2956 121),Z6720,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R Z4266 u90 90),(R Z7603 u52 52),Z297⟩,⟨Z1121,Z4967,Z1121,Z1121⟩,⟨(R u104 Z2078 104),(R Z5610 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3293 126),Z6856,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z461,Z4423,Z461,Z461⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5767 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z6979,Z3519,Z3519⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨Z1634,(R Z5358 u90 90),Z1634,Z1634⟩,⟨Z2661,(R Z6226 u52 52),Z2661,Z2661⟩,⟨Z3737,(R Z7136 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R (R Z7446 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4860 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1909 117),Z5510,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3033 57),Z6751,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4305 u90 90),Z7698,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z4997,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2191 44),Z5652,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨Z1476,(R Z5269 u106 106),Z1476,Z1476⟩,⟨Z2431,Z5821,Z2431,Z2431⟩,⟨Z3570,(R Z7020 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨(R u1 Z1675 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2757 117),Z6359,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3784,(R Z7213 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4091,(R Z7510 u52 52),(R Z188 u84 84)⟩,⟨(R Z1049 u53 53),Z4897,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z1961 104),Z5534,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6786 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4336 u91 91) u107 107),(R Z7751 u28 28),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),Z5037,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u44 Z2252 44),(R Z5675 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3412,(R Z6917 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u44 Z564 44),Z4551,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1553,(R (R Z5316 u90 90) u91 91),Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5970 u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3616,Z7050,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),(R Z4774 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u50 Z1729 50),(R Z5419 u91 91),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u56 Z2834 56),(R Z6455 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3854,Z7275,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R (R Z7297 u28 28) u80 80),(R u1 Z9 1)⟩,⟨Z771,(R (R Z4784 u90 90) u91 91),Z771,Z771⟩,⟨(R Z1760 u106 106),(R Z5426 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2864 117),Z6482,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z194,Z4119,Z7519,Z194⟩,⟨(R u117 Z1058 117),(R Z4927 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z5544 u106 106),Z1968,Z1968⟩,⟨(R u126 Z3203 126),Z6795,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4344 u91 91),(R Z7767 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5056,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u44 Z2257 44),Z5685,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z593 u80 80),(R Z4559 u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1563,(R (R Z5322 u90 90) u91 91),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5994,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7059,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7326,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z4804 u91 91) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z5447 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2943 57),Z6602,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z285,Z4227,Z7581,Z285⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4951 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5586,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3247,Z6836,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z428 65),(R Z4387 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5214 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z5745,Z2325,Z2325⟩,⟨Z3469,Z6947,Z3469,Z3469⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨(R Z1601 u91 91),(R (R Z5343 u90 90) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2640,Z6126,Z2640,Z2640⟩,⟨Z3675,Z7088,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u107 107),(R Z7405 u80 80),(R u1 Z43 1)⟩,⟨(R u50 Z884 50),Z4833,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1860,(R (R Z5479 u91 91) u107 107),Z1860,Z1860⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6733 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4276 u90 90) u106 106),(R Z7641 u52 52),(R u7 Z306 7)⟩,⟨Z1127,Z4978,Z1127,Z1127⟩,⟨Z2083,(R Z5618 u107 107),Z2083,Z2083⟩,⟨(R Z3315 u120 120),(R Z6883 u52 52),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4434 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5248 u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2394 126),(R Z5782 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,(R Z6990 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4654,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1650,(R Z5365 u90 90),Z1650,Z1650⟩,⟨Z2700,Z6271,Z2700,Z2700⟩,⟨Z3754,Z7174,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4061 u91 91),(R (R Z7459 u52 52) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z4868 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5516,Z1931,Z1931⟩,⟨Z3071,Z6757,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4315 u91 91),Z7717,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5013 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5658,Z2207,Z2207⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4486,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1490,(R Z5280 u107 107),Z1490,Z1490⟩,⟨(R Z2448 u107 107),Z5846,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3589,(R Z7034 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),Z4734,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5390 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6374,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3824,Z7227,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7301 u80 80),(R u1 Z15 1)⟩,⟨Z779,(R Z4788 u90 90),Z779,Z779⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5432 u91 91),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2869,(R Z6495 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4196 u91 91),(R Z7524 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z4936,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R Z5552 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),Z6803,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R Z4363 u91 91),Z7800,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5196 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2261 44),Z5700,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4571 u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1569,(R Z5328 u90 90),Z1569,Z1569⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z6018,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7068 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,Z7336,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4812 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1820 44),(R Z5457 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2947 57),(R Z6702 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,Z4251,(R Z7589 u28 28),Z290⟩,⟨Z1107,(R (R Z4956 u91 91) u106 106),Z1107,Z1107⟩,⟨(R u104 Z2058 104),Z5590,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3257,(R Z6841 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z440,Z4396,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5223,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,(R (R Z5754 u106 106) u107 107),Z2336,Z2336⟩,⟨Z3501,Z6964,Z3501,Z3501⟩⟩,⟨⟨Z646,(R Z4616 u107 107),Z646,Z646⟩,⟨(R Z1605 u91 91),(R Z5350 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3713,(R Z7097 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R Z7416 u80 80),(R u65 Z63 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4840 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1873,(R Z5487 u91 91),Z1873,Z1873⟩,⟨(R u57 Z3020 57),Z6739,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4283 u90 90),(R Z7665 u52 52),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z5627,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6887,Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4442,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1461,Z5253,Z1461,Z1461⟩,⟨Z2407,(R Z5797 u107 107),Z2407,Z2407⟩,⟨Z3533,Z7001,Z3533,Z3533⟩⟩,⟨⟨Z687,Z4668,Z687,Z687⟩,⟨(R Z1656 u80 80),(R Z5372 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6306 u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3763,(R (R Z7192 u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4875 u107 107),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5523 u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z3118 u108 108),Z6776,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4322 u91 91),(R Z7738 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5020 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2245 44),(R Z5664 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩,⟨⟨(R u44 Z550 44),(R Z4515 u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1498 u125 125),Z5293,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2452 u107 107),Z5923,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3595,(R Z7038 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R Z4742 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5398 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6398,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3829,Z7247,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,Z7309,(R u65 Z19 65)⟩,⟨Z784,(R Z4792 u90 90),Z784,Z784⟩,⟨Z1789,(R Z5436 u91 91),Z1789,Z1789⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6527 u52 52),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4211,(R Z7537 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4940 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5559,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,Z6811,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z401 1),(R Z4368 u91 91),(R Z7817 u52 52),(R u1 Z401 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5200 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2267 44),(R Z5710 u106 106),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3447,(R Z6932 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z620,(R Z4586 u106 106),Z620,Z620⟩,⟨Z1581,(R Z5332 u90 90),Z1581,Z1581⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z6046,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3661,(R (R Z7072 u28 28) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z3990 u91 91),(R Z7359 u28 28),Z35⟩,⟨Z859,(R Z4817 u107 107),Z859,Z859⟩,⟨(R u104 Z1845 104),(R (R Z5465 u91 91) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2952 121),(R Z6716 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4260 u90 90),(R (R Z7595 u28 28) u52 52),Z294⟩,⟨Z1115,(R Z4964 u91 91),Z1115,Z1115⟩,⟨(R u104 Z2071 104),Z5606,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3261 u125 125),Z6849,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z458,Z4416,Z458,Z458⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R Z2345 u125 125),(R Z5761 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,Z6973,Z3512,Z3512⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5354 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2649,(R Z6195 u28 28),Z2649,Z2649⟩,⟨Z3729,(R Z7126 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R Z7437 u80 80),(R u65 Z67 65)⟩,⟨Z943,(R Z4849 u106 106),Z943,Z943⟩,⟨(R u117 Z1900 117),(R Z5501 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3030 57),(R Z6746 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4294 u90 90),(R Z7694 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4993 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5637,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z514,Z4462,Z514,Z514⟩,⟨(R Z1471 u30 30),(R Z5259 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2427,(R Z5810 u107 107),Z2427,Z2427⟩,⟨Z3566,Z7009,Z3566,Z3566⟩⟩,⟨⟨(R Z700 u80 80),Z4701,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5377 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R (R Z6342 u52 52) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R Z4084 u106 106),Z7498,Z163⟩,⟨Z1044,Z4884,Z1044,Z1044⟩,⟨(R u104 Z1954 104),Z5530,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3123 u108 108),(R (R Z6783 u28 28) u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4332 u91 91) u106 106),(R (R Z7746 u28 28) u52 52),(R u7 Z335 7)⟩,⟨Z1184,(R Z5027 u107 107),Z1184,Z1184⟩,⟨(R u44 Z2249 44),(R Z5671 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3388,Z6911,Z3388,Z3388⟩⟩,⟨⟨Z557,Z4535,Z557,Z557⟩,⟨(R u126 Z1541 126),(R (R Z5313 u90 90) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5959,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R Z7043 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z4768 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5411 u90 90),Z1723,Z1723⟩,⟨(R u56 Z2830 56),(R Z6411 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3833,Z7258,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7318 u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R Z4799 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1794,(R Z5443 u91 91),Z1794,Z1794⟩,⟨(R u57 Z2939 57),(R (R Z6562 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4219 u107 107),(R Z7564 u52 52),Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4944 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5570,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3234 u64 64),(R Z6829 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4382 u106 106),Z7831,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5208 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),(R Z5718 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,(R Z6937 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z628,(R Z4592 u107 107),Z628,Z628⟩,⟨Z1589,(R Z5339 u90 90),Z1589,Z1589⟩,⟨Z2632,Z6079,Z2632,Z2632⟩,⟨Z3670,(R (R Z7080 u52 52) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3999,(R Z7399 u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z875 20),Z4824,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z1851 104),(R (R Z5472 u91 91) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2957 121),Z6723,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R Z4271 u90 90),Z7605,Z298⟩,⟨Z1123,(R Z4970 u107 107),Z1123,Z1123⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5612 u106 106),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u126 Z3294 126),Z6860,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z462,Z4424,Z462,Z462⟩,⟨Z1439,Z5242,Z1439,Z1439⟩,⟨(R u126 Z2382 126),(R Z5769 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6980 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨Z1637,(R Z5361 u90 90),Z1637,Z1637⟩,⟨Z2662,(R Z6234 u80 80),Z2662,Z2662⟩,⟨Z3738,Z7145,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R (R Z7447 u28 28) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4861 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u117 Z1911 117),(R Z5511 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3034 57),Z6753,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4306 u90 90),Z7699,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2194 44),(R Z5653 u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u91 91),(R Z4473 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1479,(R Z5270 u106 106),Z1479,Z1479⟩,⟨Z2435,Z5830,Z2435,Z2435⟩,⟨Z3572,Z7021,Z3572,Z3572⟩⟩,⟨⟨(R Z704 u80 80),Z4707,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1678 1),(R (R Z5383 u90 90) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u117 Z2758 117),(R Z6362 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3786,Z7216,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z189,Z4095,(R Z7512 u28 28),Z189⟩,⟨Z1051,Z4903,Z1051,Z1051⟩,⟨(R u104 Z1962 104),Z5540,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z6790 u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4339 u91 91),(R (R Z7752 u28 28) u52 52),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5040,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u44 Z2253 44),(R Z5678 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3413,Z6918,Z3413,Z3413⟩⟩,⟨⟨Z574,(R (R Z4554 u106 106) u107 107),Z574,Z574⟩,⟨Z1554,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1554,Z1554⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3617,Z7054,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z749 71),(R Z4775 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 Z1732 50),(R Z5420 u91 91),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2842,Z6462,Z2842,Z2842⟩,⟨Z3858,Z7277,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R Z7298 u80 80),(R u1 Z12 1)⟩,⟨Z773,(R Z4785 u90 90),Z773,Z773⟩,⟨(R Z1761 u114 114),(R Z5429 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2865 117),(R Z6486 u52 52),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4120,(R Z7520 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z4929,Z1060,Z1060⟩,⟨Z1975,(R Z5546 u106 106),Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4350 u91 91),(R Z7774 u52 52),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5193 u90 90) u91 91),Z1210,Z1210⟩,⟨(R u44 Z2258 44),Z5686,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4562 u106 106),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1564,(R (R Z5325 u90 90) u91 91),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z5998,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7060,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3898,Z7332,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4806 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),(R Z5452 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2944 57),(R Z6622 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,Z4235,Z7585,Z287⟩,⟨Z1103,(R Z4952 u91 91),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5587,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3254,(R Z6837 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z430 65),(R Z4388 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5220 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2330,Z5746,Z2330,Z2330⟩,⟨Z3470,Z6950,Z3470,Z3470⟩⟩,⟨⟨Z637,(R Z4603 u107 107),Z637,Z637⟩,⟨(R Z1602 u91 91),(R Z5344 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2642,(R Z6130 u28 28),Z2642,Z2642⟩,⟨Z3677,Z7092,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u107 107),(R (R Z7409 u52 52) u80 80),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4836,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1863 104),(R (R Z5480 u91 91) u107 107),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6734,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4278 u90 90) u107 107),(R (R Z7650 u28 28) u52 52),(R u7 Z307 7)⟩,⟨Z1128,Z4979,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z5620 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R Z488 u106 106),(R Z4435 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5249 u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,(R Z5788 u106 106),Z2401,Z2401⟩,⟨Z3528,(R Z6994 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z683,Z4655,Z683,Z683⟩,⟨(R Z1653 u80 80),(R Z5366 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6286 u52 52),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3756,Z7181,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u91 91),(R Z7461 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),(R Z4869 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5519,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6761,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4316 u91 91),(R Z7732 u52 52),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5014 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨Z3375,(R Z6902 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨(R Z1495 u125 125),(R Z5283 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2449 u107 107),Z5852,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3591,Z7035,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R Z4735 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6378,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3826,(R Z7238 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R (R Z7305 u52 52) u80 80),(R u1 Z16 1)⟩,⟨Z780,(R (R Z4789 u90 90) u106 106),Z780,Z780⟩,⟨Z1765,(R (R Z5433 u91 91) u106 106),Z1765,Z1765⟩,⟨(R Z2876 u120 120),Z6502,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R Z7528 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z4937 u90 90) u91 91),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z5554 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z6804 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4364 u91 91),(R Z7801 u52 52),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5197 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2262 44),Z5707,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3443,Z6929,Z3443,Z3443⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4582 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1574,(R Z5329 u90 90),Z1574,Z1574⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z6022 u52 52),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7069 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,Z7337,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4813,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5459 u91 91),Z1822,Z1822⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6710 u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z291,(R (R Z4254 u90 90) u91 91),(R Z7590 u28 28),Z291⟩,⟨Z1108,(R (R Z4957 u91 91) u107 107),Z1108,Z1108⟩,⟨(R u104 Z2061 104),Z5591,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3258 u125 125),(R Z6845 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z452,Z4403,Z452,Z452⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5227,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z5756 u106 106) u107 107),Z2339,Z2339⟩,⟨Z3503,Z6965,Z3503,Z3503⟩⟩,⟨⟨Z647,(R Z4618 u107 107),Z647,Z647⟩,⟨Z1606,(R Z5351 u90 90),Z1606,Z1606⟩,⟨Z2646,Z6182,Z2646,Z2646⟩,⟨Z3718,Z7098,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R (R Z7421 u52 52) u80 80),(R u65 Z64 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4841,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1893,(R Z5489 u91 91),Z1893,Z1893⟩,⟨(R u57 Z3021 57),Z6740,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4284 u90 90),(R Z7688 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z4990,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z5630,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4443,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1464,Z5256,Z1464,Z1464⟩,⟨Z2413,(R Z5800 u107 107),Z2413,Z2413⟩,⟨Z3534,Z7002,Z3534,Z3534⟩⟩,⟨⟨Z695,Z4670,Z695,Z695⟩,⟨(R Z1657 u80 80),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6310 u28 28) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3775,(R Z7193 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,Z7492,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4876,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 Z1951 104),Z5524,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3119,(R Z6779 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z332 71),(R Z4328 u91 91),(R Z7740 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5021 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2246 44),(R Z5665 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3384,(R Z6907 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z551,Z4523,Z551,Z551⟩,⟨(R u126 Z1530 126),Z5296,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2453 u107 107),(R Z5947 u52 52),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3596,Z7039,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),Z4746,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5401 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6406,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3830,(R Z7248 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7310 u28 28),(R u65 Z20 65)⟩,⟨Z811,(R Z4794 u90 90),Z811,Z811⟩,⟨Z1790,(R Z5438 u91 91),Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z6530,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4215 u106 106),Z7539,Z247⟩,⟨Z1082,(R Z4941 u90 90),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5564,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3231,Z6815,Z3231,Z3231⟩⟩,⟨⟨Z410,Z4371,Z7820,Z410⟩,⟨Z1235,(R Z5201 u90 90),Z1235,Z1235⟩,⟨Z2295,(R Z5712 u106 106),Z2295,Z2295⟩,⟨Z3449,(R Z6933 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z621,(R Z4587 u106 106),Z621,Z621⟩,⟨Z1582,(R Z5333 u90 90),Z1582,Z1582⟩,⟨Z2613,Z6054,Z2613,Z2613⟩,⟨Z3663,(R Z7073 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u91 91),(R Z7375 u52 52),(R u1 Z36 1)⟩,⟨Z864,Z4818,Z864,Z864⟩,⟨Z1847,(R (R Z5466 u91 91) u106 106),Z1847,Z1847⟩,⟨(R u121 Z2953 121),Z6717,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R Z4262 u90 90),(R Z7596 u28 28),Z295⟩,⟨Z1118,(R Z4965 u91 91),Z1118,Z1118⟩,⟨(R u104 Z2074 104),Z5607,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3263 u125 125),Z6853,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z459,Z4419,Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z5237 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5763 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3515,Z6975,Z3515,Z3515⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6202,Z2658,Z2658⟩,⟨Z3733,(R Z7128 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R (R Z7442 u52 52) u80 80),(R u65 Z68 65)⟩,⟨Z956,Z4857,Z956,Z956⟩,⟨(R u117 Z1903 117),(R Z5502 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3031 57),(R Z6749 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4295 u90 90),(R (R Z7695 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4994,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2151 44),Z5645,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨Z515,Z4463,Z515,Z515⟩,⟨(R Z1472 u30 30),Z5266,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,(R Z5816 u107 107),Z2429,Z2429⟩,⟨Z3568,Z7016,Z3568,Z3568⟩⟩,⟨⟨(R Z701 u80 80),Z4702,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5380 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3782,Z7204,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z182,(R Z4087 u107 107),(R Z7499 u52 52),Z182⟩,⟨(R Z1046 u53 53),Z4887,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6784 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4334 u91 91) u107 107),(R Z7747 u28 28),(R u7 Z336 7)⟩,⟨(R u20 Z1187 20),(R Z5028 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2250 44),(R Z5672 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3390,Z6914,Z3390,Z3390⟩⟩,⟨⟨(R u44 Z559 44),Z4547,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u126 Z1542 126),(R (R Z5314 u90 90) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2482 104),Z5962,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3614,Z7044,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R Z4769 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u50 Z1724 50),(R Z5417 u90 90),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u56 Z2831 56),(R Z6442 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3835,Z7262,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,Z7320,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4800 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5444 u91 91) u106 106),Z1797,Z1797⟩,⟨(R u57 Z2940 57),(R (R Z6563 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R Z4220 u107 107),(R Z7566 u52 52),Z269⟩,⟨(R Z1099 u54 54),(R Z4945 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2016 71),Z5571,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3235 u64 64),Z6830,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4383 u106 106),(R Z7852 u52 52),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z5209 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2319 u46 46),(R Z5720 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3455,(R Z6938 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z629,(R Z4594 u107 107),Z629,Z629⟩,⟨Z1594,(R Z5340 u90 90),Z1594,Z1594⟩,⟨(R Z2634 u52 52),Z6099,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3671,Z7082,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4002,(R Z7400 u80 80),(R u1 Z40 1)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4825,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1854,(R (R Z5473 u91 91) u107 107),Z1854,Z1854⟩,⟨(R u121 Z2961 121),(R Z6729 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4273 u90 90) u106 106),Z7615,(R u7 Z302 7)⟩,⟨Z1124,Z4971,Z1124,Z1124⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5615 u106 106),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u126 Z3302 126),(R Z6861 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z464,Z4427,Z464,Z464⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5245,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),(R Z5772 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z6981,Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4646,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1639,(R Z5362 u90 90),Z1639,Z1639⟩,⟨Z2663,Z6238,Z2663,Z2663⟩,⟨Z3739,Z7155,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4058 u90 90),(R (R Z7450 u28 28) u80 80),Z88⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4863 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R Z5512 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4307 u90 90),(R Z7703 u52 52),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5001,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2196 44),(R Z5654 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R Z541 u107 107),(R Z4474 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1484,(R Z5272 u106 106),Z1484,Z1484⟩,⟨Z2437,Z5831,Z2437,Z2437⟩,⟨Z3575,Z7024,Z3575,Z3575⟩⟩,⟨⟨Z705,Z4730,Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2761 117),(R Z6363 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3787,(R Z7217 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4103,Z7513,(R Z190 u84 84)⟩,⟨(R u117 Z1053 117),(R Z4921 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1963 104),Z5541,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3200 126),(R (R Z6791 u52 52) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4340 u91 91),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1196,Z5041,Z1196,Z1196⟩,⟨(R u44 Z2254 44),(R Z5679 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3415,Z6919,Z3415,Z3415⟩⟩,⟨⟨Z575,(R (R Z4555 u106 106) u107 107),Z575,Z575⟩,⟨Z1557,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1557,Z1557⟩,⟨(R u57 (R u50 Z2509 50) 57),Z5978,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z751 71),Z4777,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R (R Z5421 u91 91) u106 106),Z1734,Z1734⟩,⟨(R Z2851 u53 53),Z6466,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3859,(R Z7293 u80 80),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34905 ok34905)
