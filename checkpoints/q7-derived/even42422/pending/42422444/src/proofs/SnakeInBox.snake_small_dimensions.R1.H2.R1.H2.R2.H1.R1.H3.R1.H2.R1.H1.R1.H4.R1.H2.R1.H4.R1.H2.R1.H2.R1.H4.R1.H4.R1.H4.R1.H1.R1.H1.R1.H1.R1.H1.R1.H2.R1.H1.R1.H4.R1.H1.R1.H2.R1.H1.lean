import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 792723704437309462) (lf 57349)) (node (lf 12953313433) (lf 774702704428941336) (lf 12953313433) (lf 12953313433)) (node (lf 112713432342661) (lf 981886979388637242) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229124) (lf 1130534358689366042) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 79791760605869319544422404) (lf 3457387) (lf 1071957877524906022) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 774704901304713244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 13422641224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 138001461477438) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 123154362794024) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 112155823800360) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 14630600794) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056518695862450) (lf 7674521149379438624776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 123154362794068) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 9150593961442522431532) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002650) (lf 134701986709516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3227973) (lf 8560226081394077073430) (lf 1138823)) (node (lf 1008911880251703440) (lf 837753100688637976) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 127007083520195) (lf 125356808634426) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726957799) (lf 1130534359360454692) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1400971) (lf 3187075) (lf 130854233178222) (lf 1400971)) (node (lf 102816082665643) (lf 918820091662532636) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1026932872340865100) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1130534361105285182) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 94563637493771) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1026943867054456872) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 16643981418) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 7305676339897124077576) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590831888008332066826) (lf 136348770959446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 109956934729780) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130493676355878932) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 936849887898239002) (lf 1409392645)) (node (lf 12013854883) (lf 8265060162915189489688) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 1026926274868330560) (lf 4899528713) (lf 4899528713)) (node (lf 9076843046387410583718) (lf 1130534359494672422) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 864774695634010123) (lf 1044942878038360132) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1026943867054456916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 1130517869235929162) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190509573) (lf 1138740) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287270054) (lf 94565113954348) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232641372183) (lf 1103472077786349576) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 7305766411889671651336) (lf 2056429) (lf 2056429))) (node (node (lf 1279038238836817932) (lf 125353654567012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17248559281) (lf 119852807929908) (lf 17248559281) (lf 17248559281)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7453160227091591118868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3244383) (lf 1071953479344177188) (lf 73735)) (node (lf 125905692565637) (lf 10201251864) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 109958277005384) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032745) (lf 138001461411902) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187975) (lf 85770967367708) (lf 8560226106682844512324) (lf 1187975)) (node (lf 8707709976289488437388) (lf 125351036878888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 123152416637014) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 5534689829625983565832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256524826167014998022) (lf 1008911876090232843) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 918828889097732140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120868937) (lf 1103503963624030216) (lf 8120868937) (lf 8120868937)) (node (lf 17248821441) (lf 6051198665889813790732) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 16644137080) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 15301640244) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1103496267982045206) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 936849887495585812) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3244351) (lf 101166882144278) (lf 155655)) (node (lf 12953297049) (lf 94568200896536) (lf 12953297049) (lf 12953297049)) (node (lf 918844288368394372) (lf 1008908577555529786) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 134702523777060) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 684626317392527492) (lf 3408241) (lf 891809494651682858) (lf 684626317392527492)) (node (lf 57727112224777) (lf 85767678754844) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 1026932871938080844) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 138002266783818) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 9060565032) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 123151745450024) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 125359358771296) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 792718205939564552) (lf 958549) (lf 958549))) (node (node (lf 12416393365) (lf 136348502523988) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244511) (lf 9150611975841031946284) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 1103489670241091596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3211591) (lf 6272640667264605274138) (lf 1204363)) (node (lf 2885984291) (lf 864774697110732824) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 12483117114) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288167) (lf 101166210785318) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 891820490170613828) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 85769021194268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 1117004865827848268) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 1103509465208782916) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 105557411659787) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 1117018059967332392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586579) (lf 137999850315814) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 891809492369981448) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 1117012563684425818) (lf 102814874558611) (lf 102814874558611)) (node (lf 2621505) (lf 112155823800372) (lf 2621505) (lf 2621505)) (node (lf 105784551419033653416149022) (lf 134701986775060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 891809492638416908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 792724804888477732) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 981868287690965016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 8486484164185122619456) (lf 7047028805) (lf 7047028805)) (node (lf 7047274597) (lf 1130507971483648042) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 83571944112152) (lf 1071965575314260038) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 900814488306286632) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 1117018059967332436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317388120144) (lf 1130534361910591562) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 83418980732527781374738436) (lf 102260219002891) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989973884518550) (lf 9150422824656682041388) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5839167561) (lf 134701986676744) (lf 5839167561) (lf 5839167561)) (node (lf 2105581) (lf 8560172030501967134728) (lf 2105581) (lf 2105581))) (node (node (lf 14832345243) (lf 15301959780) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 136347495612468) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1130494776001740822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 8781343814799604269076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3408225) (lf 792727004045983782) (lf 1122439)) (node (lf 125355399856260) (lf 123155503644696) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035209) (lf 1026930672914841672) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 138001998282822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 8560226107782356140102) (lf 1302667)) (node (lf 7449468971) (lf 1008908577555300392) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 15301640278) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7231790284410349322248) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 1008916276754251848) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 1008900880974118956) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510157849) (lf 1130534357481406472) (lf 6510157849) (lf 6510157849)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 1302679) (lf 702645110525100056) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 16643981364) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 1130493676758532122) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309867) (lf 7305793440084505690132) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 1044931880640380950) (lf 548883)) (node (lf 15101075613) (lf 83569997676568) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878649892996) (lf 8486484160886587736122) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 1103490771363348516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900803498022609030) (lf 3359091) (lf 1044936280029069354) (lf 900803498022609030)) (node (lf 58826892337187) (lf 9150422815860589019164) (lf 58826892337187) (lf 58826892337187)) (node (lf 927853687049044106) (lf 981896874993303628) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 138003608961118) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026940553) (lf 1105960) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 688168) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 1035953265735155812) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 792723703497785352) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 688139) (lf 1269787) (lf 1269787)) (node (lf 1432179320012783646) (lf 11543593004) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9224371956933029609626) (lf 1130517865075179532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 792723703766220812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7305658335394219212826) (lf 1597587)) (node (lf 6644097059) (lf 900803493995544600) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 1130507971215212582) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 1044943977013116998) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1116978477548617756) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 125351037157460) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 1130517868967493702) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 123154362794036) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 868392) (lf 12819308695) (lf 12819308695)) (node (lf 5704818709) (lf 138001460928574) (lf 5704818709) (lf 5704818709)) (node (lf 1007723) (lf 1044931879700856840) (lf 1007723) (lf 1007723))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575601) (lf 13690830900) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195727) (lf 138001058529300) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 7674737324360576057356) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 792727003911766052) (lf 11074084997)) (node (lf 55528894275619) (lf 1116976278525345816) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416009) (lf 123158187999296) (lf 5436416009) (lf 5436416009)) (node (lf 7047274569) (lf 1130517867088445482) (lf 7047274569) (lf 7047274569))) (node (node (lf 385041) (lf 10201653272) (lf 1044949475108126800) (lf 385041)) (node (lf 103915728511117) (lf 1026915279751708712) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 868436) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130534362313244752) (lf 974947) (lf 974947))) (node (node (lf 702645114753925252) (lf 102263910383674) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184537) (lf 9150449846254446313516) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967255) (lf 1130507969201946632) (lf 8120967255) (lf 8120967255)) (node (lf 2007261) (lf 8560181037701221892104) (lf 2007261) (lf 2007261))) (node (node (lf 14832345237) (lf 15436177510) (lf 14832345237) (lf 14832345237)) (node (lf 6644359235) (lf 14630469684) (lf 6644359235) (lf 6644359235)) (node (lf 17248821457) (lf 134702523662358) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1044931881714122790) (lf 1122313)) (node (lf 10846892702916925472774) (lf 10201415704) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1044945627757707400) (lf 981894677043822664) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 138002669371472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 102258474024971) (lf 8781695125257353756746) (lf 1433735)) (node (lf 11879702699) (lf 981890277923356712) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1008926170412744794) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8781316786604770230280) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 13422362635) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 11543412780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900401952093700120) (lf 1130484879725854732) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 83566373699608) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 8043681238323460374586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 134702523695130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 8560181044298291658772) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1044936278686892054) (lf 1138821)) (node (lf 864778000343957648) (lf 837753099346460696) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 98531217785703672605851654) (lf 8486511182484352008250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1130517866685792292) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3424633) (lf 111063023878218) (lf 352267)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 13690912844) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1130514569895690302) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 837764092583575563) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 704552) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 15301689444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 125353654517846) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 105558888153140) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 1103464382010146836) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 7010510422517748121612) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3293515) (lf 7674611231267590848538) (lf 872488965)) (node (lf 11476967587) (lf 900803495471939608) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1035933474257272896) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 1130517866820010022) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 774702701744422923) (lf 936853188446388286) (lf 95118293049477)) (node (lf 1351139264859291660) (lf 9150611967044938924060) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323589) (lf 704596) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 1130531063107223622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 136348502523956) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819161239) (lf 918828887084269612) (lf 12819161239) (lf 12819161239)) (node (lf 5839052823) (lf 1130484879457419272) (lf 5839052823) (lf 5839052823)) (node (lf 2056379) (lf 936849886690279432) (lf 2056379) (lf 2056379))) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559217) (lf 125351037141044) (lf 12953559217) (lf 12953559217)) (node (lf 123160269373598) (lf 1130514567077117972) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 909823892758544420) (lf 13221601413)) (node (lf 55528894341157) (lf 1026904284635775000) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 136352327729216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 16443179184) (lf 7047258185) (lf 7047258185))) (node (node (lf 647199) (lf 85770967089180) (lf 1071984267011932264) (lf 647199)) (node (lf 8707709976289488486564) (lf 109955995041832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1117012562409111638) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 5460866824533992112136) (lf 1007667) (lf 1007667))) (node (node (lf 85771907383428) (lf 12482723851) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115739) (lf 9150485875051465343020) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120885273) (lf 1130512367248523272) (lf 8120885273) (lf 8120885273)) (node (lf 1810621) (lf 8560226073697495678984) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 1106026) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 15033172020) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 1130511268676403222) (lf 7181475939) (lf 7181475939)) (node (lf 3375401) (lf 792727002838024212) (lf 3375401) (lf 3375401)))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 909828290939273254) (lf 40134926082057)) (node (lf 10847144907794593103878) (lf 85767544438812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 8486529204579442917448) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084331) (lf 127555160989800) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695919) (lf 5637472267) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 109956934729768) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 125358956118106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 1677893641) (lf 1117004867103031372) (lf 1677893641) (lf 1677893641)) (node (lf 12685107373) (lf 8486484153190006341676) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1130493675819008012) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 83569997578264) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 8043699252721969889338) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474425541) (lf 1130512368456482842) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473717) (lf 8781587009179482718228) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 792724803948953622) (lf 155653)) (node (lf 15100797081) (lf 774702704563159064) (lf 15100797081) (lf 15100797081)) (node (lf 125907571875973) (lf 1008908577555513402) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229092) (lf 134701986906148) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 79791760605869320014209030) (lf 3539307) (lf 7674737338654227218470) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 8412490002516081475612) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 136352864600136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 134703329247300) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 125353386082344) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1117004865827602472) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 136354072559706) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 8191029983444245594120) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 123154631229524) (lf 12416393367) (lf 12416393367)) (node (lf 864795044787617948) (lf 123156845821996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696388194831515674) (lf 138000521592844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3260741) (lf 8560289131788860375062) (lf 1204359)) (node (lf 1008911880117485712) (lf 102264782405656) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 127007486189767) (lf 1035930175990972474) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 1130496976098770982) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 3219847) (lf 891817191635730494) (lf 1663115)) (node (lf 102815948431523) (lf 9150503880653881835548) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551661581) (lf 9150611993433217990732) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1103490773510832196) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1117015860944044072) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 134699302215688) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185273) (lf 8191120055436793167880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897477251082) (lf 1106006) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 21475369022) (lf 1008916274136809524) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 1103473178103300116) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 1044936278955327514) (lf 2483134469)) (node (lf 15235080355) (lf 8412634115505134338072) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 105560230510656) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 134701986955306) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 900803497418096664) (lf 936857586492899398) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 10469851164) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1117015860944044116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 1130525565817438282) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 864793387331960843) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287270038) (lf 1116987273641361452) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65427317907479) (lf 1130493675550572552) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056413) (lf 7305793433487435923464) (lf 2056413) (lf 2056413))) (node (node (lf 10537361557) (lf 1117018060974129252) (lf 10537361557) (lf 10537361557)) (node (lf 9445602264933595545776) (lf 123151745466420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338129) (lf 1130534358286712852) (lf 6510338129) (lf 6510338129)) (node (lf 3440925) (lf 7674521155976508391444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3277151) (lf 936849888569327652) (lf 188423)) (node (lf 94569074278532) (lf 119856968712216) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 1117002666804412488) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 134703329181764) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302673) (lf 85771235803164) (lf 8560199086184591867974) (lf 1302673)) (node (lf 1433647) (lf 136347495333928) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 6124985639985762959368) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 1116998270033264704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559979) (lf 9150503889449974857772) (lf 105016045559979) (lf 105016045559979)) (node (lf 5704851481) (lf 1130525561388253192) (lf 5704851481) (lf 5704851481)) (node (lf 141303889002688) (lf 6124985642184786214924) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596055) (lf 7084252369413516525592) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 15435874356) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1130517865746268182) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 1044936278552674324) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 882802294054748182) (lf 155659)) (node (lf 15100780697) (lf 83568521281560) (lf 15100780697) (lf 15100780697)) (node (lf 8412634141899923931268) (lf 102261695627322) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3441009) (lf 909823893161197610) (lf 7379382255801213173892)) (node (lf 10920940888539839889416) (lf 1026906483658752028) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120410282221763) (lf 112157300260940) (lf 120410282221763) (lf 120410282221763)) (node (lf 893035) (lf 134704134553680) (lf 893035) (lf 893035))) (node (node (lf 14026940557) (lf 9329000488) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 125351037141032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 126458870415456) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 7305604282303086018568) (lf 958517) (lf 958517))) (node (node (lf 101715094446217) (lf 136347495596043) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893935505438) (lf 125355869110316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 1130512367516958732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3227975) (lf 792724804217389082) (lf 1335435)) (node (lf 3422855203) (lf 9150449835259330035736) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278150) (lf 136351925076026) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608413863) (lf 134702523793446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 1071964475265761348) (lf 81000833945388945089052676)) (node (lf 837765199746654346) (lf 1116978477548601372) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301387) (lf 136353133035596) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 1130534361507938372) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 9060384820) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 15301640232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569923) (lf 138000118751274) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 909823890879496200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 14630838362) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575613) (lf 112155958018100) (lf 12953575613) (lf 12953575613)) (node (lf 12913153249393756454942) (lf 96766956363796) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 1071953477733564428) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 828753601907441700) (lf 4630814725)) (node (lf 1351717) (lf 1008889885857841176) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 981890278997311552) (lf 4899512329) (lf 4899512329)) (node (lf 66527500755045) (lf 1130511270018580522) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 1008889888475185176) (lf 936859785516154954) (lf 139275)) (node (lf 103915728511141) (lf 94563637493800) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 15301640276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 1130525566220091472) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 981886982408585274) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526425) (lf 864785692092792876) (lf 12953526425) (lf 12953526425)) (node (lf 8120885333) (lf 138000521560072) (lf 8120885333) (lf 8120885333)) (node (lf 2105565) (lf 7453376393276635529224) (lf 2105565) (lf 2105565))) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 704564) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 1130496975025029142) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 792723704303091732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3514795) (lf 828755801064947750) (lf 1237127)) (node (lf 1026915284114751620) (lf 8486529178191163850776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 109958277021768) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 134703731834954) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 8560289158177139441734) (lf 1433739)) (node (lf 4228243495) (lf 1116994970222805032) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 15435874390) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7305577260705321746440) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 1026930675263766600) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 1026915279752036396) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967193) (lf 666609718516678668) (lf 8120967193) (lf 8120967193)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 1564831) (lf 702645111867277336) (lf 1564831) (lf 1564831)) (node (lf 55531042054213) (lf 8486367067296275890234) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130494776270176282) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8781532965983954173972) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 1071953478404653078) (lf 548899)) (node (lf 15100747921) (lf 1116976278525083672) (lf 15100747921) (lf 15100747921)) (node (lf 1630279) (lf 981886980462428218) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 1130512369127571492) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1138699) (lf 3252619) (lf 8560181056392919564330) (lf 1138699)) (node (lf 58827831877675) (lf 864776895999770652) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 1008918473160179788) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 893029) (lf 134705745166440) (lf 893029) (lf 893029))) (node (node (lf 1450129) (lf 327691) (lf 1450129) (lf 1450129)) (node (lf 105564995944592) (lf 123151745466408) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 9150621013826612281444) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 123154362794070) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 136350985551916) (lf 12953575611) (lf 12953575611)) (node (lf 9224362949183415074970) (lf 1130525561656688652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 6272640659568023879692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3162443) (lf 7453232287984164061210) (lf 1597603)) (node (lf 3422904355) (lf 900803494129762328) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 9150503900445091135552) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941383) (lf 1103490771497566246) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3383707) (lf 1071965574777389126) (lf 95118293082253)) (node (lf 24741897609229) (lf 10469687324) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 126450683002964) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040902830) (lf 1103503967784779846) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 125353386082356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 16643981352) (lf 12416508055) (lf 12416508055)) (node (lf 12544308434414017740820) (lf 134705744666728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 1071953477465128968) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 1035951068926492768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248559295) (lf 5772050484) (lf 17248559295) (lf 17248559295)) (node (lf 123710025195679) (lf 1130507970007253012) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 8560181039900245147660) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 101166882258980) (lf 13221568645)) (node (lf 29140078370853) (lf 10201235480) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 9150611986836148224064) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 1130525563669954602) (lf 7047274537) (lf 7047274537))) (node (node (lf 647185) (lf 85764591550475) (lf 1071971072872398928) (lf 647185)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 16643981396) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 1116994971229945914) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136352328261784) (lf 900814489111822380) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272537) (lf 1103489669972656136) (lf 6510272537) (lf 6510272537)) (node (lf 2007229) (lf 8781541966586139164680) (lf 2007229) (lf 2007229))) (node (node (lf 12684861581) (lf 136348502524010) (lf 12684861581) (lf 12684861581)) (node (lf 13356277955) (lf 1026943867054456884) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942032) (lf 138001058545686) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 7305658332095684329492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666164741) (lf 3457381) (lf 855785095410728998) (lf 22541666164741)) (node (lf 88859811084653856798556166) (lf 136349643374616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747592) (lf 119860189937736) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093896) (lf 134705074012254) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 109960223064104) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 9150593986731289870426) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 5682272789415183171592) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 112159246417996) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224218816401005428890) (lf 1026915279752052780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449786056728) (lf 1130485979237498892) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 83568521183256) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 8265042167208377647162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 138001058578458) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 7674755343157132083220) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7674737329858134196246) (lf 1204357)) (node (lf 1008893188419813520) (lf 8043618169236979400728) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 98531217821732469624815622) (lf 1008908578226700346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 1103503965503078436) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 3449251) (lf 114361558761552) (lf 614411)) (node (lf 90068884478223274941366282) (lf 900805693153017884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 119860458373196) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1130517868430622782) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 837764098019508268) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 1035947767908483112) (lf 1532083) (lf 1532083)) (node (lf 1008921229322158224) (lf 136354743648356) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 7305658325498614562824) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 126452897726550) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 1026926274868150324) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1130485979774369812) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 7305658327697637818380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 101166882177050) (lf 1409359877)) (node (lf 12013838499) (lf 9150485864056349065240) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 105560230494272) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 1130525563401519142) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 83571943833624) (lf 1044939579503476798) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 125354795368476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 1008926169741606996) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1103512763877933126) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004497941) (lf 136347495333899) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577454231) (lf 94563637559340) (lf 16577454231) (lf 16577454231)) (node (lf 52232641470535) (lf 1103464381204840456) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007725) (lf 999900281473581064) (lf 1007725) (lf 1007725))) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 7114227764) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 1130517865612050452) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 6272568606372032331796) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 936845490522816548) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 1035911484024733720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 918844280784126024) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258153) (lf 12349472891) (lf 7047258153) (lf 7047258153))) (node (node (lf 647215) (lf 85765396856843) (lf 8560181067388035842110) (lf 647215)) (node (lf 8707655931444491223180) (lf 5637570600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 14630469718) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 5534653800828964536328) (lf 811091) (lf 811091))) (node (node (lf 85772108734596) (lf 12483387450) (lf 85772108734596) (lf 85772108734596)) (node (lf 34638576050203) (lf 109962706092076) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510256201) (lf 1130514566271811592) (lf 6510256201) (lf 6510256201)) (node (lf 9445858999802391134396) (lf 8781650052977196253192) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2080595991) (lf 868363) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1035953265466703924) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 1103490770423824406) (lf 6778806307) (lf 6778806307)) (node (lf 3408169) (lf 101166882127892) (lf 3408169) (lf 3408169)))) (node (node (node (lf 79790579942186610048679940) (lf 3359083) (lf 936849888703545382) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 85767678656540) (lf 11745419427) (lf 11745419427)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 138004279984232) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 9328820264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1008916274136809512) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1035947768177016922) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7231799291609604079624) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 13690830859) (lf 10268893333) (lf 10268893333)) (node (lf 12685107357) (lf 981879283881033772) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 747674511809495052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 792716007184711692) (lf 3178761) (lf 3178761))) (node (node (lf 10671595673) (lf 10200875032) (lf 10671595673) (lf 10671595673)) (node (lf 125907571876035) (lf 9150503897146556252218) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1130514567479771162) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506485) (lf 8781650059574266019860) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 828753600967917590) (lf 286725)) (node (lf 15101075615) (lf 8412490000317058220056) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311429) (lf 1116994970223018042) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 96768030105636) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 110511187370117) (lf 3285391) (lf 101166882308138) (lf 110511187370117)) (node (lf 57727112241189) (lf 9150359765465805717532) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 981896874993287244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 134703463465030) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 126452897726504) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 13690830888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 1026943867457142880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 6051225685288554807304) (lf 991349) (lf 991349))) (node (node (lf 101715094462601) (lf 125353386082388) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 134702523580428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 792718206208000012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3342661) (lf 6125057707475405668378) (lf 1335431)) (node (lf 1335331) (lf 7379562404179991855128) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 126456320278586) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777063) (lf 134701986922534) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3375485) (lf 1044939578966605886) (lf 1155085)) (node (lf 102816082649251) (lf 85767679016988) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386380) (lf 125358016593996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307430383788) (lf 1130512371275055172) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 15033172008) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107619411) (lf 134700241739798) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315284712) (lf 101166882029576) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85232590957989897410068490) (lf 704523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 1117002666804314164) (lf 21475369022) (lf 21475369022)) (node (lf 53332690034775) (lf 1130494775867523092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 8191120057635816423436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 8560181047596826542106) (lf 4630618117)) (node (lf 12013887651) (lf 918817893981454360) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 1116998268757917760) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 138000521838634) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 918817895927611416) (lf 999907981276201030) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 15033172052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 1103509465611436106) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801122309) (lf 900822184887795723) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675349635222) (lf 11543150636) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056381) (lf 7674728314962298044424) (lf 2056381) (lf 2056381))) (node (node (lf 10537361549) (lf 1117018061242564708) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 125351037157428) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1130488178931875862) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 8781325800401094754324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3318163) (lf 1044936279626416164) (lf 319495)) (node (lf 125355869642914) (lf 1008889886529028120) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455598217) (lf 13422461000) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835916005) (lf 138001864065092) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 1026906486007955484) (lf 8781560015069509140550) (lf 1433745)) (node (lf 3154468903) (lf 426024) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 15033172054) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 792714907404632072) (lf 2056437) (lf 2056437))) (node (node (lf 10256777027746147745798) (lf 12886007872) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 94563772039212) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120868889) (lf 1103509461182251016) (lf 8120868889) (lf 8120868889)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 7379400274593406222360) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 136347495776308) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130525562327777302) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 7674701299961603538964) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 891809493309505558) (lf 286731)) (node (lf 12953297041) (lf 83568655499288) (lf 12953297041) (lf 12953297041)) (node (lf 1026930679425286276) (lf 1116994970223034426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616135) (lf 1130507971080994852) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900799099506311300) (lf 3457393) (lf 1071953479746830378) (lf 900799099506311300)) (node (lf 1333122667058069512) (lf 85769020932124) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 120410416439491) (lf 1117004865827668044) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742821) (lf 138002669437008) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187977) (lf 136348502523944) (lf 1187977) (lf 1187977)) (node (lf 105564995961004) (lf 7114227752) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 15033253984) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 8781343808202534502408) (lf 2040053) (lf 2040053))) (node (node (lf 12416393353) (lf 136348770959444) (lf 12416393353) (lf 12416393353)) (node (lf 11732417495893935505438) (lf 126455380754476) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956933029675210) (lf 1130514566540247052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 8191048000041778364428) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3260743) (lf 828753601236353050) (lf 1597579)) (node (lf 2886000675) (lf 105563317338136) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 900825484228100160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 101166210834470) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 936857585956028486) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 1026906483659030556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 119852807929940) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076833839) (lf 1130514570432561222) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 9060401204) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 1117019159478976552) (lf 12416606375) (lf 12416606375)) (node (lf 14698569875) (lf 16845766773) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410180968632) (lf 936845488643768328) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073885339) (lf 14630469643) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 112157300195380) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393488019486) (lf 138000521658388) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277079) (lf 936849886958714892) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 7305658340891777351716) (lf 9463472261)) (node (lf 29139809902627) (lf 1026904284635758616) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259970569) (lf 119859653066816) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 1130512369530224682) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 139271) (lf 1026904286984699928) (lf 1044946176573243466) (lf 139271)) (node (lf 97318390243469) (lf 94563771711528) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 15435874388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1103509466014089296) (lf 958547) (lf 958547))) (node (node (lf 86321931657363) (lf 981886982677020730) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 5839167513) (lf 134702523547656) (lf 5839167513) (lf 5839167513)) (node (lf 2105533) (lf 7674737322161552801800) (lf 2105533) (lf 2105533))) (node (node (lf 10537312397) (lf 15436144742) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 119853881704500) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 134701986791446) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 6272640663966070390804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3375461) (lf 101166882275366) (lf 1368199)) (node (lf 125355869642884) (lf 125354526933016) (lf 125355869642884) (lf 125355869642884)) (node (lf 936859236700815496) (lf 1117002666804428872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136355080093924) (lf 138002266718282) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 10469212171) (lf 8560226109981379395658) (lf 1695883)) (node (lf 7449468967) (lf 12482723880) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 868438) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 7674512142180183867400) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 109960223342664) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 94565114216492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120770585) (lf 1103463281961631756) (lf 8120770585) (lf 8120770585)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 1826975) (lf 9150287705672744402968) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 9150449853951027707962) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130496975293464602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 7674737328758622568468) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 891813891356016662) (lf 77978150488493595035746308)) (node (lf 15101075609) (lf 10200973336) (lf 15101075609) (lf 15101075609)) (node (lf 56630687883331) (lf 119859250413626) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 1130514568150859812) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 106507) (lf 3375481) (lf 107764488994884) (lf 106507)) (node (lf 58827831894059) (lf 864776896133988380) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 1026932871938097228) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893005) (lf 1130511271360757822) (lf 893005) (lf 893005))) (node (node (lf 1712273) (lf 1138728) (lf 1712273) (lf 1712273)) (node (lf 1466419) (lf 125351037157416) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 126459138850916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 7305649318299359805448) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 123154631229526) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 102260219002932) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956382669815962) (lf 1103509461450686476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 792724803277864972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7674593216869081333786) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 8265042148516679974936) (lf 6644129827) (lf 6644129827)) (node (lf 57729259987013) (lf 105558888316992) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 1130512369261789222) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 702645113813434392) (lf 1044946176036372554) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 9150593952646429409308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 7114244180) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 1130525565549002822) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 125351036878859) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 864785690750517292) (lf 16577405095) (lf 16577405095)) (node (lf 6376054855) (lf 1130480481410842632) (lf 6376054855) (lf 6376054855)) (node (lf 1007675) (lf 882806691161735176) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539944263818) (lf 1117015861950873696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 119852807913524) (lf 106115557171377) (lf 106115557171377)) (node (lf 123160269373646) (lf 1103490770289606676) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195163) (lf 8191264172823892541452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 855780697230000164) (lf 10000375941)) (node (lf 55528357437477) (lf 981868287690981400) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028745) (lf 125357211287616) (lf 7047028745) (lf 7047028745)) (node (lf 66527500754985) (lf 1130531061228175402) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 774704906874748956) (lf 1044957171689521246) (lf 385035)) (node (lf 103915460010125) (lf 11543085096) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1008926169741606998) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 1103512766159634536) (lf 1007715) (lf 1007715))) (node (node (lf 85772108734610) (lf 1116994971498381370) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 900814489246040108) (lf 1531963) (lf 1531963)) (node (lf 8120885321) (lf 1130511267736879112) (lf 8120885321) (lf 8120885321)) (node (lf 1941725) (lf 8191264170624869285896) (lf 1941725) (lf 1941725))) (node (node (lf 14832345229) (lf 136347495776267) (lf 14832345229) (lf 14832345229)) (node (lf 13624713411) (lf 123152416636980) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1130507970141470742) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7453232284685629177876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3506533) (lf 882806693175001126) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 774704900767809564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136355080077512) (lf 138003608895582) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 112159246352424) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1116998268757737512) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 123159932829786) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1035940073810214988) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1116987273641639980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900407449651839000) (lf 1130488178260787212) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3350935) (lf 8191020978444014092300) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 83568655400984) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943859833552900) (lf 8486403096093294919738) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076771388835266596) (lf 1130507970409906202) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 8781559987581718446100) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 8560199059796312801302) (lf 1335429)) (node (lf 1008911880251736216) (lf 8264979098121896673304) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98531217821735768226848774) (lf 9150593969139103825978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 1130525563267301412) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 3473785) (lf 122058140155998) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 9150485866255372320796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1008918473831350348) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1130525565012131902) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 864785690750451723) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 119853881704488) (lf 1466531) (lf 1466531)) (node (lf 1008921229187940496) (lf 15435907174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 8781397851398063046664) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 136348502523990) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325087) (lf 1116998268757737524) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 1130488178797658132) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 891809493577941018) (lf 2483101701)) (node (lf 15235063971) (lf 109961363914776) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1116998268757901376) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 1103509463195516966) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 837753102634795032) (lf 891820490707484740) (lf 112711552835717)) (node (lf 1351139264859242508) (lf 9150620974244193681436) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306155323533) (lf 1117012562409111636) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 1130534361642156102) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190542357) (lf 136348770959412) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577257623) (lf 94563771777068) (lf 16577257623) (lf 16577257623)) (node (lf 52232641470487) (lf 1130485978969063432) (lf 52232641470487) (lf 52232641470487)) (node (lf 208915397509228) (lf 1044936277747367944) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 15944730714125) (lf 15033171979) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 136347495596084) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269275294) (lf 1103503964429336596) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326235) (lf 792716007721582612) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3162463) (lf 999895885306118180) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 83569997955096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 109956934828104) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500738601) (lf 16845832368) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 85770967351324) (lf 7674737355146901635140) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 5771788328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1026943867054456918) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 792710509358055432) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 105558753935371) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 918828887621337132) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967253) (lf 1103496267042521096) (lf 8120967253) (lf 8120967253)) (node (lf 17249018081) (lf 5534689831825006821388) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 125351439925300) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130512368188047382) (lf 7181492323) (lf 7181492323)) (node (lf 3424553) (lf 1044931880506163220) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 1026906483658653724) (lf 15503515811) (lf 15503515811)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 134706147754094) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 9060401192) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 126458467762266) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 9060401236) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 1130494775330652172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 12953313437) (lf 774702702281457688) (lf 12953313437) (lf 12953313437)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1130517866014703642) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 8781695095570539806740) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3162431) (lf 792727002972241942) (lf 548869)) (node (lf 10537345169) (lf 9150359763266782461976) (lf 10537345169) (lf 10537345169)) (node (lf 1026932878649893058) (lf 981886979388653626) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074083391570215076) (lf 138000521789476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 110511187435657) (lf 3309935) (lf 855780697632653354) (lf 110511187435657)) (node (lf 57727112241161) (lf 864776894657495068) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1008918473160163404) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288167125515646877738) (lf 138001998348358) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187981) (lf 126453166161960) (lf 1187981) (lf 1187981)) (node (lf 106114751783085) (lf 5772050472) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 9150612004428334268512) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 6272586614173472079880) (lf 958565) (lf 958565))) (node (node (lf 10268876937) (lf 126452897726548) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 1026915280154820652) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 1130507969470382092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3162439) (lf 792723704705744922) (lf 1597575)) (node (lf 2617548835) (lf 864774696976515096) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1116994970223198266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 138000521805862) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217805837) (lf 3391869) (lf 1071961176730878014) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1008892084881096732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 126457528238156) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1103496271069052996) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 1035953265466703912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586627) (lf 137999045009434) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812360888) (lf 855780695350951944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102815008792731) (lf 119856096428122) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369022) (lf 13422362676) (lf 21475369022) (lf 21475369022)) (node (lf 12913153249393756520526) (lf 1130496974890811412) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162391) (lf 101166882062348) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 15235113123) (lf 83568655761432) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 12885606464) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 138001058709546) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 83571944095768) (lf 1044943977549987910) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 864785690750451752) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 125351439925332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370640) (lf 1130531063375659082) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 83417800140907063963435012) (lf 102263641767994) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287171734) (lf 8043618180232095678508) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510272597) (lf 1130496974085505032) (lf 6510272597) (lf 6510272597)) (node (lf 2105589) (lf 8191237149027105013768) (lf 2105589) (lf 2105589))) (node (node (lf 12684861595) (lf 15301640203) (lf 12684861595) (lf 12684861595)) (node (lf 4765294659) (lf 7114244148) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 1130493676490096662) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 8559982885914686996500) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3342687) (lf 7674737337554715590692) (lf 581639)) (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1008916274136924232) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608659657) (lf 134703463399494) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 8191291226307494019142) (lf 1695889)) (node (lf 4228243499) (lf 981886979388424232) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1117018059967332438) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 828743704423596040) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044749778950) (lf 109960223178824) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911276715) (lf 981879282807242796) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967241) (lf 1130531058946473992) (lf 8120967241) (lf 8120967241)) (node (lf 3187075) (lf 792714907673067532) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 702645110390882328) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 868404) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 8781505944386189901844) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 999895884366594070) (lf 286739)) (node (lf 15100780689) (lf 1026904284635496472) (lf 15100780689) (lf 15100780689)) (node (lf 1026932878448541828) (lf 12482953274) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 1103489671851704356) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803497552822404) (lf 3482023) (lf 936849888971980842) (lf 900803497552822404)) (node (lf 1400875) (lf 1116978477548339228) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 13690896460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 122058139721822) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456905) (lf 136348770959400) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 136347495596072) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 136354475212896) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 6272631650169745866760) (lf 2007269) (lf 2007269))) (node (node (lf 828746454143238280) (lf 1106004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1432179870104141854) (lf 1116987273641803820) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 9224371956933029675162) (lf 1103496267310956556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 8781343810401557757964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7231871359099246788634) (lf 1335443)) (node (lf 3422871587) (lf 7527172385566955733016) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 900825484362317888) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 138001058676774) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 999907980739330118) (lf 81000834017453136398098442)) (node (lf 837765199679471754) (lf 85769021210652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 123151745466452) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1103496271203270726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 9328836660) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 15435874344) (lf 12819308711) (lf 12819308711)) (node (lf 119860928987282) (lf 16443179131) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056315) (lf 999895883427069960) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 14630871130) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575609) (lf 1117004865827602484) (lf 12953575609) (lf 12953575609)) (node (lf 12913148743045081579550) (lf 134702523645972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293463) (lf 1044936278015803404) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 29140078338083) (lf 83569997938712) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047094345) (lf 8412724209487914467392) (lf 7047094345) (lf 7047094345)) (node (lf 8121032807) (lf 1130514568553513002) (lf 8121032807) (lf 8121032807))) (node (node (lf 253969) (lf 1116976279532273688) (lf 999913478834339920) (lf 253969)) (node (lf 130304007577765) (lf 1008900880973791272) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 136347495776340) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 1130531063778312272) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657349) (lf 1026922976333217799) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 8412580083304722071596) (lf 16711622809) (lf 16711622809)) (node (lf 6510272585) (lf 138001058430984) (lf 6510272585) (lf 6510272585)) (node (lf 2007277) (lf 8191246156226359771144) (lf 2007277) (lf 2007277))) (node (node (lf 12684861589) (lf 15435874315) (lf 12684861589) (lf 12684861589)) (node (lf 5570617411) (lf 1117012562409111604) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 138000521674774) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 792724803814735892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3391845) (lf 891809494383247398) (lf 1630343)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 13422477384) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 134704134488144) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 102258474024967) (lf 8560289160376162697290) (lf 1302663)) (node (lf 7449600047) (lf 105558753935400) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 16643981398) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 711652314142883974) (lf 13422878792) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 1116987273641623596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792315561036808216) (lf 666609718919331852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 774702701744554008) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 900822185693216826) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 138000521707546) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 936849887629803542) (lf 1106053)) (node (lf 15101075601) (lf 837753099212242968) (lf 15101075601) (lf 15101075601)) (node (lf 98530627489893313900199942) (lf 8412724206189379584058) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 1103496268921569316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3408249) (lf 108864000622662) (lf 221195)) (node (lf 58827831861283) (lf 8486367050803601473564) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 112157300277324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 892973) (lf 1130512370872401982) (lf 892973) (lf 892973))) (node (node (lf 14027202705) (lf 837764092583575559) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 136347495612456) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1117018059967381604) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 792724803009429512) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 125353386082390) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1008908577555300404) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1130534357749841932) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3244363) (lf 8781397861293667696666) (lf 1089541)) (node (lf 11208532131) (lf 8412616101106624823320) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1026926274868314176) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 83571943735320) (lf 1071984266475061352) (lf 112711552868493)) (node (lf 1351139264859291684) (lf 123155772080156) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510062301381) (lf 136347495612500) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040706222) (lf 1103509465343000646) (lf 16040706222) (lf 16040706222))) (node (node (lf 46731190509587) (lf 126452897726516) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819259543) (lf 900814488306352172) (lf 12819259543) (lf 12819259543)) (node (lf 6376054807) (lf 1103463281693196296) (lf 6376054807) (lf 6376054807)) (node (lf 2056411) (lf 891813890416492552) (lf 2056411) (lf 2056411))) (node (node (lf 8043618171440365453450) (lf 1117015860944044043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 123151745450036) (lf 12953559225) (lf 12953559225)) (node (lf 1008928926708908190) (lf 1130512368053829652) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 6051207677487115059220) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 891809494249029668) (lf 11074117765)) (node (lf 55528894308389) (lf 1008889885857857560) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614661) (lf 12885770304) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 1130534359763107882) (lf 8121032805) (lf 8121032805))) (node (node (lf 385031) (lf 774704900767711243) (lf 1071978769453793374) (lf 385031)) (node (lf 6936768500368374268044) (lf 105557411659816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 119853881704534) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 1130534363923857512) (lf 1007699) (lf 1007699))) (node (node (lf 83572884127876) (lf 12483354682) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115755) (lf 8265042159511796252716) (lf 34638576115755) (lf 34638576115755)) (node (lf 5839069209) (lf 1103490769484300296) (lf 5839069209) (lf 5839069209)) (node (lf 1941693) (lf 8191291192222633558024) (lf 1941693) (lf 1941693))) (node (node (lf 8117414155484147122316) (lf 136348770959466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1103489670912180246) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 8781397857995132813332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 891813892429758502) (lf 40134926016521)) (node (lf 10847144907794660253702) (lf 85765396955164) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 134705745100904) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695903) (lf 9060384808) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 109956800512040) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1026940568922259546) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 792716006916276232) (lf 2056403) (lf 2056403))) (node (node (lf 1677910025) (lf 1117004866834595916) (lf 1677910025) (lf 1677910025)) (node (lf 12953559227) (lf 11543429164) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 8559955859918876213260) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 1026904284635398168) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 109963645616186) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304034852) (lf 1130511268944838682) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 8560226080294565445652) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8191291199919214952470) (lf 1597573)) (node (lf 1008911880251736208) (lf 8486340027006813945880) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821735768159698950) (lf 123157785346106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 1103509463061299236) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 3539321) (lf 127555698294888) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 918820091528314908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1130531062570352702) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 900814492534374444) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 14630469672) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 792727002032717832) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 136347495612427) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 109956800512052) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304989) (lf 1103472078591655956) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 792727002301153292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 936845489851727898) (lf 4630585349)) (node (lf 11476983971) (lf 918817892505059352) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 12885590080) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 1103512761730449446) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 837753097467133963) (lf 936856486981271620) (lf 112711552966797)) (node (lf 97318390292645) (lf 126454307012636) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 14630469716) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 1103496271471706186) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801155093) (lf 425995) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096216887446) (lf 1008900880973856812) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 65427317907527) (lf 1130488177992351752) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105595) (lf 1071957875511640072) (lf 2105595) (lf 2105595))) (node (node (lf 156132597514252) (lf 125353386131556) (lf 156132597514252) (lf 156132597514252)) (node (lf 17248559289) (lf 688180) (lf 17248559289) (lf 17248559289)) (node (lf 122610177917086) (lf 1130525562193559572) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375389) (lf 828744804740546580) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 1044931881579905060) (lf 13221798021)) (node (lf 125905692565667) (lf 1116976278525362200) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 1008916274136907848) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 134702926528574) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187979) (lf 85767544340491) (lf 8191246189211708604484) (lf 1187979)) (node (lf 8707709974640019669132) (lf 123151745187880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1035951066443415638) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 17044108140563) (lf 105558888153099) (lf 17044108140563) (lf 17044108140563)) (node (lf 11585104751532957909018) (lf 8265060173910305767468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510256153) (lf 1130517864806744072) (lf 6510256153) (lf 6510256153)) (node (lf 17249018049) (lf 5682263784414951669772) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 16643981323) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1117018059967332404) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1130514567211335702) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 891813891221798932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 1044936279760633894) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 1116978477548240924) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 138004682637422) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1140957193) (lf 9328836648) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1117002666804314152) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1117012562409242714) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 7453160220494521352200) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462613) (lf 9328836692) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 1008900881645305900) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002698) (lf 1130496974353940492) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 8559964867118130970636) (lf 3227913) (lf 3227913))) (node (node (lf 15100797085) (lf 7379472332187444281368) (lf 15100797085) (lf 15100797085)) (node (lf 125907840344261) (lf 102260353433658) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 1130525562596212762) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 6125012669280108625942) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6da8cfc107233d49a6181926789d61ada3cfc79f11461df2932cded0d0237ea931c10d03020222892d1251a7d498627b86b6a3fb13ac07d51e780c6394c72691fd03c6479a92fc3cd002948860829220a4bb0c0c35b525b846e098a1afc70b06bd49660c683af021a08628c8c18d23210d7e18b835e8fc322843f05257820a022292ac7371c9e45d47265253845a185c13c525191261f42927cdcb1b4e351c926c17302c1492e0c280888eff224c3bf52498e6e356c8ba8d58a48f018c0b0524580c603748fa8168a4871cdc2a085bf1c750d7e192824306bd1ffe45987fea4831cdc05191750926362c2578eb0a47f1c2c192918b0e4148f62df8e52a47714dc66b5169809e45a291cc6f90dda46e41a252379c6e185c756523591461e22919ce39235a35f2918c7371bd637ec30b91751bf1440e370873d22062242917ceb1244a3b2a916c6a91a0148ae02b80c0a41f0264032822d241e0a6c3e7922991461f8a8f9d1f30fa1489e032920ea44b13cc90552238f2222843c35221813a0134060521f8e7230928f6c7450e86013402781d68ecf00e43b9807f04e61dec0098767104e10628d6c4e523591f3626e84e11d591dd641880dd0eea1e6a3b9c7cd0faa1d9c3b9877b105e47b23b6c76d243b1e5406e521b81ba1e443ca87670eda1dec41591eda3da01fa90cc0dd08321e5490bc893105548563ea8865105d484e03280671c6948461988e90a41f08b413951ad813a1cdc8d6520d879a150420f520b8e6e16fa904c02f055d4696032873904e246941128e4505f60aba903c73709ba1384902ce6d22ea39a2901c681079a15ec242426d813e09b2900d1751d6947fe3d58160a3fb046408f91b71bd944e60289138a3f7028c8fcc4e501f547c68f880dca3ef224c3d551f58f5647ce4498794a3e31e5c8b28160a3df076c0ef8de4a3db001c20c51eb812e02646f6519f813a07348cf47a791421e9a8f4c171011146868d0877aa3cf15040b447b9910a1ee28f2c32f1cb9478e8e18e7ea36346c43e651e183b605828efc1c5237d47763338268a3b722843e651d980d202228ebd1c323a5475645187b4a3a71d143a0873905ba0b8405082fb239d474617091cf84720aba8e6c4990e6e45d425884af1d7a3aac76883c70862471c76991cb89de16fa8e4c8a1104d471e269806703be03743c887950ece1db4421882b0a0a169420b51c591461e4a8e1c1eb0e720bd48e0c3b1073d46ae8d58798a37f1ce439b91bd813e06d28ddc6f90dda01ac0368344a3731ce40f583af073d46de0f8918ea36b1eb444287d2a3671e9c8d8c8a10ef546be451879ea35b12bc24951538146454a8d5c27123531dcc3ea487d915221f28d1c7d501ba1dcc3cc426d8e721cdc8d1426584ca007413651a7813e468a8d2c22d04e1468e09481b8a34322843c8519f80aa03028cec73709be136c8cdcebd22ea3b22047c069011d466603682ff046e0a02446c6c50ef31de444651978e821bd4372805100a6181a8cac06f07a610a28c9c01f0066098a88fc053223d2296452873ca3230434044518f8e721cdc8c6c09f03711fce27985be84871fcc3ff42418482090c380518b912e1fd645487f4a30b461444c486981f216f22e2c73d0b8a21a445351898e361c343af834d0e51461e11e803490d322a44345185874a1dde3bb88128fe722cc3f95159864e215e39e91590fed212e44d884a8f7f215c45987bea30722cc42b489590ae22cc44a51818e720dbc1b88321055145fe44d87f6a2fb0dfc3ad452985f20aa228ec5230a520fbc00a881d11421d92289c51301ce147211dc23b047245c28bdc36f22e2028411c82fb055145e62799148a2ef01a408780888ba30f6c2e85175814613b41ed84968e5b1d7439651739ea23d6421f8f4c86e71ce41bc8372a2e31ce41b948079142201a8b7c06f0e0218c4216516d86fa1d6a7a8c44f08723d428b5c06f084945a6034810d030e022a000c0070006000426984390a72105c0b19167905a459644287aca2c7109c8b0c61d0c4e1c028afc0ed01e600d28aec6930e0e17dc8adc73d10e2456644d88aa847b08ec11e8700a2af01bc2768424a2ab028c6b1915389de125a8a8c18902a1453e08681e9030208628a6c4f701f5452e2ce84c8a29307b42db51478ebe1cb28a2c7190e55450e0188158a28304340f48181043544fe0868069031a022242ec8a110b944f60bd812102a544ee2ce84cc84470384077821e843b088c071821ca27301a4234808ca26f1c3439651358b9613a428d5133862203d410f513180d2043c046512f80d2119c046512d822644ae1dd8310a253141441388a11085449e17b86b88ba3028c276848e8b9f17442e7875aa24b356c2bd8d62a2471ce4605512183da086410d87610b8e1d6a88ac0a307aa44522dcc4e700de115c1e984268b6b16e407b85b4a223139c888511f80d20444232808ca23b07b488dc5cb09d216ea88cc06909ce117c213511780d20444232808aa22b12a4272848ea227139c22f8424a223117c28d510f8e7a0e8c45388a9102144362d083810eb5442e2d0875aa2131ccc23d868f220f15fc882c73d10ae440e45988a4a20308fc15350ff8e0a1c842f9889710df22a443750fd856e43ee39e87ef111e22b287cc73308f6160a87bc6970d9143d639985a50a4a15fa879c697056d) (ReplayFast.packedGroup 6 0x3d498a838503d21be4376933da25a0d0a99dd32525e6366c0f380f701ea03bc0748737265a125c99383d51bed4ce624c8492a66f1264282533582e6058a999c53f22054b7607180f5061d0e2e14c92dd07154cc600e82809b7f37946df8d93023e06f40cf532f8e6e1ce460a8c0f0af615046ef532d9b364adc0f3932b836a4ca69328e00890b1a0424252e985ce4ba2993c795112620ac1e2803300c210dc9728418a64b4bcc27084df03da3b4a991c4971c9d4c860f681eb1d394c7e3bf8846a62b366c98a931da3ca398298acd9b256e39140f38def06b603dc07a87370e724c5473491751cda4bac73f931b8d0230a298cc2e706b6004400981a508fa0a7a98ac1e71bde366c95b8e4506b64c5298bc2e725014c5639c81e903da373c73a93138a82303a90dc0612435150e3cb888510160e4229ec11f0af619f433b81a50b5e0d642a1853d22054c468ba8ec2a61f150492247cd8f9a3af426c8ec8a61b3a740fb8dd4a6171e4406e5309a35a3a62983c3331d014c1673d86231cd14c0698082ed05de38c2980ce4105d63a8297fc28304e148069008ec2a5ef1dec97f52e78a7e14ec88152d98e6e393c2bd8cfca5af185c973528186b60e426e2c6811825366e0f4930525ee079c0ec80f501d2018439c8dc51b92379404b930125ae366c6e582af006608e46e3828325e6379c17692811bb203fc96c8dcea50303dc077860b0c2e10b46ee4dd9a34609ca6cdd2f701ee03d494092f71b920b949828de525ae079c6e287371b36377c2bd8dd38d0234026cdd30103ce371404b81d901ee03a4030873722ea125c6ee8031003e0f141ea86171bb200fc21b8419105220ac45188930ed21e5400a80dd023a03fc6cd8d731ba606240e68152a60b1be437681f903ee0d22980c0f501d21ce4112822d055e372a705ce47256a382a97bd30125ed4c0e3408e48a60303d40ae9238a5ff109c217807ea5fb0e141a452fb845a0d6c1588298a5f30184141803d00f54bde0ae9276a5eb0d6c1c552f381ee03d435b52f19cae4ad471052ef85ce3982976c0f701ea136426e8eb51da64bae31b86baa5d30bbc72b52e7886e1062972c60b05014b8e1c791f387420c428cec4e3233909de8f98276a5c3221440552df81ea0c4296ec3a125b70ac418552d9a59635ca96bc73709b6137c6ef91751bb94b1e8fb87b680e701cc9638e5ca5a30bd41a052c78df21bb48e18340a38b005406e91c50ed11fa643287e8a58b01ac0b781f5068101ce963828300e60b8c17582e5239e4b148e18e0ca58b4ad495fd1c31c91473e39c8e071c8a02848e74073a58e1c7c03952b584724ad295dc2f10d6d2e5603581f702dd01ce141807300ea05c495d81711c0e2e5473083af06a52e560b8806125a236b40b98dcf04da37bc08e838502e21ce41a983a1257e360c96092b9258a04f409d8b94a57f077408e8097070a1ce40de92c52572028411c82ad055e0ac417e80a91cfe1e2490392bea58b077404b92c4a5a30e1437c86ed069201ac09092d09043224c41052d584720b72969c2f11c454b1e96391c31c4d4b1e9639277024201ac0b892d183d205ba967c80f10614b361d68310a597027439c82c105554b2617b86b6a58f05e46d252c58716067c40688650f754b0e91180dca583015c162823904c54afe45192bd8f26037295dc3bb06a54ae6722835b1cc14ade0508aa8a56b1ce405082bf05594ace1d68348a56306241a952af80c203fc054807d255b1dfc3c552ab86b60a62954c5250b4a1602951c11325454a9617a839ea54709b437c86ed23864a3c1a44d9d81ea36723eec099053106d64f587dd036936863ef889c8fbb09b404f87450df21bb43a081e723be475c9548342836b27ac13692a30fba371c04f87370df21bb439c81e7036a070c6d0817314e2082410392ab06924a9470352aba386381a3eec9eb0fba098c13686f90dda00bc11b91b706911f7604f87370e72006c0f381b88eef1ddc3ee52a986922aa416e8113254f0eec94752a585e60c2a951c9eb013e2cc412581e7231e477c017929d17ce094c5c8529d8e8a1d0439c82e105be4a4e17882ae95531ce455447f78fee226c93ac81307513676071831093d727ac6f74a658a8e29924f5c9eb1b3a49d4034804f021e061c04452759a7e4a4c93a92930df21bb494e92a187760d0a94ed2930df21bb494e929f87760d0294ec3331be54a6e0898310a533212494bc80f0f1d4a4e8e19292a52b01bc27383d308494a4e4f58d9d16621be43768113251e0d046f59277050604840bf8de92523016c0ab528d82120b3418549eb93d637cc1a58183251a49dc6f78113251f0bcc188522b813a0424166922aa51b470c6f7528b80a244fa4f5cbe7251627ac69f528b82f229c24f5c13513d601a43a2874303ae47b492b4aa9847e0be41574a8d93d628445dd813d151927ae4f5813b027e2aa24f5ca4f028627aa944c5c10b691dc63f4801510ca1dc2943c721250b1cf444b88a9114d1f7e44787dea34303748d0807ca5070bdc93352818d6e379a44cc89b113149fe3cc80dca4fb37d41368dd4a4f709b46f952798e160c5c19352778df21bb41a45275875a37ca939c317064949c674c84dd1d4149be04f8739055a0aac01780f5231d49b60f391de84db07bc136526b813e1cdc39c80390076361c6d981230396)) (q (ReplayFast.packedGroup 6 0x1ada99dc4d100c20f3499d534380c24cee21e8418a42306747618ecb26864cec74e51efa42247ba99dc19d26753a461d68e90a687067427a8eb5087a0f3407684d10206025c03081dd1442394c17380dd0f2a224c41584192477182c3594a2180c21ce455482af1c7608e41758a211c39067691d819d05ee0b8c07c80eb0af6077c04b8737268645d424991ad0952125c1e2934d0d62182c734934b80c2137c3b6934aa69b03fc6c1534b80c220ac20c84371cc94d0e17b8e6ca647124c24b8499078a309a91dc19d05ee0b8c07c80eb0af61cdc73691750926125c24c83c5247514f629e80dca47739c46138e68833b1adc0ce857b09e2448e74c8d9ba38639b20ced2670339306e39c80a1055e009491d419da65a306c17393230af6077c0ce809700c24d0c760811f0206135406e87930f2a228c44987b50fc620ac0cf86b71d82135407680f301ce13d4756843d24be448c14c4c1b8af6077c04b87371b36306c05184f1004e125a991d267264548ee3a287410e72028415582af01f608e491d532380d6067460d82e7265a1adc04b857b1d82040c0ef806109aa03743ca889310561e4c45187e30f6a1e44450877b00d6076407680e709ea3ab421e925f0532448c0cf8119000601f4972c17102dd497e0308225002608b420c92e51c6d448e0dd87430e820ac489180c1018e016426151238e861d0439c84c91b1a029c5fe4c1b8af6077c04b8d9b238e306c92a4d9b8e723b0472784d501422aa41578c0f044a08e4891419d833606746cd93230606497c74e5323a4be3a748dc8e909b37366c99182f7060639829a0c02701f54c8e9968d9b0af63a6418191b91d11366e2bd87370e720d6c6cd80250042009c07880f3055e4c8a99dd1c31ce9497e04b873906b6394c0508aa905fa471c1578e3b1d86089411c82eb1c3a0a0c01e925f24ce3b2a92fc061020613446ec80dd0c161e4c35d88a309ea1da492f8eb4a65b13c435b5313820e03ea6cdc57b0336025c39c835b1b364c840508aa905fa0abc1128239238e3ab489184e70d6d48ee08582e0a38f1ce405082fd055e00cc39b84f1092d448e0308ead1d8238dc70a84f50206135417582830d76182c6ec4d9b86b615ec0cc819b012e0764030873709be306c27d811509d635cc72787710146124c07f803901f6126405582e32585306e26f857b012e07643a187370e82303c05184f10926125c24c8033078a0f542668c1b020e309c07d82fd1ca1303e03087391c9e3b040508aa905fa040c6074d7389d6335e17e86b6984f025c081843d238d306e39c82e301f60abc0848e44981f0abc21e8e3704720bac70a8a2181ba0a0c01e853d8f2a1dfc03f41d981ea03dc0f381d901fe040c29e8d751bfa46b435b932c8a7b076408180ff01ee03d439b873903d607b429e924114421adc6078c1b1d3a3b0c769835b1b89306e51087370e72305460780f501ee0764081853d0d6e288407f924103d607a439b835b1baa3a8474c86812475303e6cd8a2103da07a495b87371b96394c29b8cda9443076407f810301ee14f492081ed03d607a46cd92b70e724c949908d7306b628847618537181d288629e81ed01ea03dc6cd81d901fe040c35b9341256e4c840f5932506b607a46b986f90dda1ce4340912302ee28841018c1b0aa20d0c1a78c268a7b07b40f581e903b2040c07f8d9b256e1cdc39c92f30a7a4c4c66b932f86b6305298aced30a82379a66bc7371d3a37547508e9b1b0e15048d6931519ad4c4e39b8dcb1ca64a062a08cda8a7b07b40f481eb03b2040c07f8d9b256e1dc46b9920306b64c4c940857b0a7a39d2989d2ed2613364c8d68ecaa5db1ce4989528d9b2e46b47685281a65e3b0a29ecd9b256e076407f810303da1dc40f5920306b607a46b9811f25e603440f391eb01ea0f342bd8ed31b261a0429e8e1d245607f494652039d3a3a6c6c3857b261135ce9a18d73235a378a3b8ce531afe39442bd91ad1c9d14f6030803d04521dc414f41d99b36079c07b80f50e6e480c0ec8df922ea4bac99641d9a406079c6cd92b723d6076407b80f500c24a040f481eb03da4cec97680dd0f261e5c45188850f6a1f8c41a8863269e4bac39b934f22ea14f49a6934b023e06941ad93519ba63a629a6cde7269a3a8229ec7370e5e34ac72492551b96394c72b853d1a014d3e6ee8e4d1d2e4d3608f835b03494d2e6ea8ddf26934c64242479b8f360372940d20303ce366c95b91eb03b203dc07a806103d607b4992933b25da03743cb888510164a029a3c35b268b1ce498d53439bca15ec6ef53419da615ec8cd5281a56e4a04990533ba6760b9c1748e9725d63a8299dd2b71c92393497592e8884b10bc212530da5d24c32976c0f701ea1cdc35b919d1d6a4bb4988519b8e6e466a992c7371d2e3a748ba857b1d314c8692a857b1ca5480e0f38d9b256e47ac0ec806125e64c949018e011bda4cec17480dca62b1a0474c5203a4064c549798d9b256e1cdc0f593211c923a849a08dd50a823a64340857b19ad4c3672482e91d41480e98a932525e6079c6cd92b723d60764030815d03ea4c347248ea105d203743c988a3106a4d049018e98a683079c6cd92b723d64c940ec8061262a4bcc7508e4905d2037407b80f501de03a439b8497264e0f5474a533f8e6e1ce460a835b1b96394c2a085aea62b) (ReplayFast.packedGroup 6 0x3fc0818abf240515e6057819d12ae0f44576931d033a467404b81df015e255c1e88aed0ee20ba403080dd0f2a224c41587911142210c0ec82f30eda15e460f873722ea1ce46149323184b1aa4443c43d0146018439b8c248af30764179876d012e077c174857906ba221c60fce9b065e3a32443c73722ea4c8c44386138c2a184c39786a90d7a440c3848cd0910f018406e8795112620ac3cc8865110e1cbc9ab91c31a612fde8e18e9a95db077c04b835b15da0bcc89191cc95db0b9c036873722ea028c0ec91cd01fa040c07d84e51ce23ac45768c1f1056224c404839095db040c07f81d9014601b407e80fb09ca364439b917500e21ce4305828115da00cc03b849517ee12c42364c1f81fa4674030873915da01d403b8a23083a16941888215183d30969a1841d078a1694357d33709290f460578957033a0f443578c2501fe040c90182f5184d30960ce8957015e0f44357877101461cdc07c849707aa0f141719175233a077c04b806101ba1e54449882b184a0bd4734934b1a5b185c7134c25833a1dc403093251c624b5c74a46af8e6e03e417186ed22ea1bd4322919d03be025c030873906b61abc06e80ff020649049468c250c2e48ca357c2e323550f464ab91e707a203fc08192032386309a1e8c0af033a479c3b882e90dda1cdc4ab91750dea1914051919d03be025c0ec806101ba1e5444987d1266639a41e8932709ca125c013811501f50f468ce809703be1dc4174806101ba1e6443288870f2a224c41585790e5e1ce47138617184a1abc345835d1a5a0f42999c19d233a02bc8f387710e6e255c8ba809703be0ba403080dd26664ce2743ce97073e0eb47435333a6664c8a99cc1d90e722b0e7188ac3073d4cce3ca88930fa20ba403092528edb028c39b876ca64f0ba403092531c714c8e8e18e96a3cf0674376873712ae45d437a8645015e077c04b873906b64ccc8f3532187aa042426651e7a39a03fc081928ca39b0b9c8ce854380c2150c06e476d89ca045c9a08496815f02bc3b68ea1a56e392455fd1c323c91db6057876d157e0bec1788e60957f1db40ce80af0ee2255c0ec87391c422afc98082ed073e389c561c3ad1c5d2afe39b80a30e720abc01984950932125c272823905560ac437691750dea19148ce81df012e018406e879111421e1c98b91cd09622afa3b8d1e31d411db6057873712ae45d40ce919d03be025c0308e571c4639241768ac31c421db43b84ac3815e392417a8e448ee31eac8f38dcb0662391a057cac3015e4adc1798e44815f255c0518737158603e424b803305c61ce43b882f1055a02bc891c103184f4d348d68e70815f0ac40ce86ed0e6e255c8ba86f50c8a028c24b83d5092646740ef87391cfe2afc8d69333012e018406e879111421e1c0518737092612640cc80af1b052afe3a187410e72133405f9339157d1dc64ab80a30e6e2b0c07c8497078a124c24c82e3033a4c8472b8c27224603fc3b84ac392ae028c0ce919d03be025c03087371c422b0c03692b726424ba406e9323222a13947259327092d4c8e95b92e901461cdc728935901ce4c8a8f9d2b725d247cc1c65359a56e467404b81df00c24ba406e8797110a202c9718e44a6af1abc34583d09c43028c0ec873901fa03fc0818771055e009407d84e51ce24b2c6c84ac3833a0e1498086ed0e6e255c8ba86f50c8a028c8ce81df012e018439c80dd0f2222843c38e2122460aac15780330472125c24a84e515864ce60cc933398521aa46125317807202b2561c4990562018406e879111421e1c37686f50c8a02bc8e680bf157f2b0c3548abea39b36446be8d8b1af210f430b82832435448e0ce919d012e077c1c2930100c203743ca889310561e4445087870dda1cdc4ab91750dea191405185790e5e1ce49908d2b1c46185c68e8c2503320d6434583d11ca21dc42728039267202aa1e8c061087a4d0c20e83d126653886051809703b21cdc39c8e5705560abc1588033047212547108499239a00f40568d9692af15ec4ab93590af6255c89182f31cd9448e0ce857b2246393c1ad895705c646740ef809700c238dc116931701ba0e1403086f90dda1ce41c88349068220240c1889314461f4403a8270a62f0d6c8d5c1df0a85448e4ab857b26ad09de13b80dc92af4c5c2bd81d923564d748918e4f0e720d6c4ad895701f6045c736535d8af6039c736831107763a22908c797110a202c908535b81ce0c428d5c19d0af63b248ce81df012e4d6c8d592f6a6b703fc73692cb1b194c5e0ce857b233a077c04b80611d82040c98b82e301ba1e5c442880b26ae393c90893599d320bd4736535785e239b298bc57b1d82040c0ce8ec9233a077c04b8061262e4bdc72782e901ba1e5c442880b03b21ce490893571d314bde030873901422aa41578e37004a00cc112823905da385406e8283007a1e446ec88a10c164bdc91b53178af63b04081819d1d9246740ef809703b2018439c80e709f2104c8d58e4f05d203743cb888510164c5c9929357a6a60e7a9aac32f1d114d4e74483ad1cd94c5e2bd8ec905d2077c1ad838d07420c44736521183be4c5a8d5c0ed033a15ec764919d03be025c030873915520abc71b822504720bb470a80dd050646aa0cec19d24224d4c99652678efe1f92908c19d26a6499c0ce921126a70bdc73a5211a422))) (q (q (ReplayFast.packedGroup 6 0x8cc05784f31d0e065e05784e9032e39c40ec80f90e7208cc05784e9032e3a6c1cf83ad1d19065e119835d263a02bc27b835d04661dc40cb82e909de133c04b80610e7239b434083d101ba066c61443d18f2a224c4158d2d26750d7611980af09de0f441ae93551d310d761ae8233015e13dc3b89345032d0d7605784ef04660d748e18e9886bb133c04b8233015e13dc3b8819705d201840cd80dd0f2a224c415835d0afa184c99d43d1846602bc0cb84ef01f2076439c83d10f123a641cf83ad1d111e2605784f70dda13cc37a864504661dc407c81d90e721a04611861715850f4611980af09ee1dc40cb82e9099e03e404b8061033603743ca88930fa2494c99c41978466065c1e892b723ca39221e8c0af09ee065c119877109de13cc26786f50dda19141e8819b1a5a487a1e8c3d1046b0bb4713419784663a8411980af09ee1dc427784f309d21bd43768645032e08d43c48aed12ae4afa576c2332386361a3c4c7430e82029424e84c90e722ff20cbc233015e133c07c809703b21ce40cd819915da1e240cb89571c920e7c1d68e46832f08cc05784f70ee213bc2678d7f032e35f2576c233015e13dc3b884ef099e393c71b819785da065a3c4c039093a02ac3c488a3108a309a119c0af03b21cdc119810315da44742d1922e97eb13a42798eb095db02bc11980ff020648cc04e91cb24160d6c07e81d900e21cdc37a86ed0e72104c8f3924125922bb49468645235a124c71c84b10c2e11042368bf4a48301b417980faa3cf02bc27791e6a4671cdc88e8d9095db1cdc964911d1d823b443408aeca3971cdc8e5520b8e6e4474901cd9112ae39428f7ce5712ae365a8f3c233020603fc057873909d238747608e711b22255c728835b26352bb620986f50dda1ce45768e38a39b1cdc27792c92397447473842338e6e02bc0ec91cb0465448e2238504983f028c39b849707aa009c249874105e61db407d8109227508ce05781d90e6e08cc26785be8fe70c049754233983e02bc0ec87370466448c9a387f2a24708cc05781d90e6e34a42df4d7380c2182c6ec8287260934a627984f71d7908ce05781d90e6e16fc60f82e7012e077403080dd0f26228c3f18d73268e08cc0368795112620ac1ad80af01f213a4760843d24be0a641588e6d053b039c07c830e846735cc3538413183e0b9c04b81dd00c203743c988a3106a1f8c3da835b0dea1bb43228233046b48dc90f42338d4e1bb420986f50c8a0d6c17381dd012e1cbc39c857d26321a04240829f18460a7434e822d046a08cc30a8d29220535ce05791231ae63b2427b911b86021ada6b9c0af03b21cdc6b9911aa24747348918e6ca39b02bc8e682f322364984764511b80da307c173809703ba018406e8795112620ac3c988a30fc61e44450884306b602bc0ec87370e72446c99d8c270c16126423d849d2662254414e85bf0562039c27b80c51b2d473605791231d9246ae27b92c8a247307c173809703ba018406e879311461f8c3c888a110860d6c057911b03b21cdc613847b053e16fc11684f71c81446e0ec87370b7e387627484f71da1309e39b843d2512141260fc0af183e1cdc0ec91ca983f02bc0ec819d184e307c17781dd015e025c03080dd0f2e22144058e1d1c434adc7488e211c893a460ec920a9c430bcc17780e725c5387660f82ef03ba02bc69881971c3a38823f9c7f31d59388605781d90e6e1fcc7344e1d85de07741e8ce6d012e0f447134d7381f216fa1e8c06101ba1e54449882b03b21cdc30b933b0b7e13a473841978142025c03080dd015e076439c82f1256a255c15582af056208940cb92251d5a1e4c45187690f2222843c3809700c2384c6c5803d07a1065e04b806101ba1e4c45187690f2222843c38d73007a35e471b8d7d079a065a6bcc0610c2e0a0c6ec4d738f26228c3b4879111421e1c04b80611c2a35e41e68039032f065c0544d3185de025c0ee806101ba1e54449882b03b21cdc7278e231a621fcc7264d3183b21cdc30b933b2236394260fc0af033a076460f8c27a44a1f3260fce5701422aa41c2930103ba025c03080dd1cfe303e3ca88930fa2395c0508aa91c820e14980806125e20a0c11382708fab1f547568e4d09a235cc75847d589b2134c7278d731d811e661758e26833b1cdc0ec819c8af3393c6b98c0e88f31cdc0cec4f70b7d02be0ce80af08f215e42a187d51d39150e3cc809703ba0d6c2a1479981fe040c98445438e6e45d47698eb509c20ba42a14579833a02bc769873708f245d475a84e1012e394c60f87991d3a07742bc4c1f815e394c23c8e2105e239d22bcce750e6e45d475a80a303b20bc4510876d087a3b2a23cc19d015e3b4c761847901fe39d46c991c31d3a255c2bc4aed8c8a2afe30b8c2292af0bc49654479815e3b0c23c8e9d015e1f5673a81d90e720bd4748839e8f33025c030873901422aa417d8e3b055e0bb411282391c3a0a0c13887d510ca1e648f780dc88f306740578ed308f24adc2bcd3471ca511e60ce80af1da6137404b81dd00c20bbc06e879311461f8c71d84791ca61a041ad822d053d11e6057819d1da6137404b81dd00c20bbc06e8e7501421e4c45187690f2222843c380af012e018439c82f125960aac1578d930562089401c83d1a62e02a423c8197832e0052057c19d12ae02bc1e88aed0af2) (ReplayFast.packedGroup 6 0x1cdc37a86ed0c8a3aac69680af0e6e1ce49978c0e84b7077411980af012e018439b873901da03e420a930101ba1e4445087870ef61f246988ea509ce38e460a835b1ca2480c95a82af055600e470c801d005e0894158828325f2096c0548171027606ec0a88dba9a63077404b806101ba1e5c4428863015e1bd437684130c8a34c471d85350b5d34c605787371a5a077404b806101ba3b4c9088c0e882b03e40ee8233012e018427884eb09ea3b0471c8eb1079a0bac06e8795112620ac91d8441083108ce1198415099e3a4220ac4151c6208cc0ec87370b7e02bc04b84f309ee13bc74b87711d32185c1e6933b1d2a309e41486af914620d220ac415099e134c26b84d12592466a20ac23303b21cdc20a85be89fb028417880fa884b028c249441583ba08cc057809700c213cc27b84ef260203743c887931142228c4218835082a38d471b8e41079a3a846134415812e077403080dd0f26228c41a87e30f2222843c384ef09e603e407680af0e72105421e8d291d5a1abc241847f0d02001c6c54415812e077403080dd0f26228c41a87e30f6a1e44450877b0dda13dc37a84f30c8a13bc07980af084a3ab4357841508fd109604b81dd00c203743c988a30f6a1e44450877b015e076439b8739084a0d6c0d28c110232000c08f861700fa4b946f34425812e077403080dd0f2a224c4158c0f1a62185c95a921b26760a0c70a423389f602bc04b80610e6e08cc27e8ec91b263a747188e9703be01bc8ba8e9925924c043b880dd0f221e4c45088a30ef61ed441a8e95078a10947444ec98e6e135426892009b2713f411980af03b21cdc39c92c926023aac0378d93182a26bc1ad8e2305e2382e08980fa9b27025c0ee806101ba114439b80af0e72382c997873722ea1e5c44288630f26228c41a81dd015e025c8dd8d929c171e4c45187b50f2222843bd81dd015e025c0ec8061000e004403e807f034a06840b8828306b606ec70581131d913aae39b86f50dda3af4322922d19f913f611980af012e018439b80ed01f2133c27e8e9d1d2e077c8ba84f51d324c043b880dd0f221e4c45088a30f0e20d474a80071d56479e6e98e489d571ce44ab82ab1b0e0ac424e80ac9d2b121423f8e49093a255c6c34e898e6e45d474c80af012e01843a18741078a001c00883c900fe068474a8287050606ec74f8e0d08b217f402f922b0992102a27ec4cf046602bc04b80610e6e1ce40ee8e89260203743c987971146221441a88631d4a45d48f38eab245e4cbc27d87430e6e1d046c985ab09fa11fc64d925512ae13226c9cec31ca611fc4ab849d1b2548be1198061015e3a24267809703ba4c0406e8ea50f2e221443191e71d5610bc3ca88930fa203cc1e280130852182c13c51e783ba133c71d91bb8b8616aa755c737015e46ec7558d0118e6108c3548cfc9d571e4c45188350f6a077426780e701da02bc04b919b181e11fc1ad8499093612740d18eab1b2e06ec02c80c2a3771e4c45187b50f2222843bd81dd01ce02bc04b81d900c2001c008807d00fe06940d0817105060d6c0dd8e0b1d930eec10c4ea5815e1cdc39c8e35182a0d6c72692b51c260a0c58f4e8983ba133c07c80ed012e1ce427884f51d5a38d417580dd0f221e4c45088a30f0e1ed43f188350d5e11fc00393191b1739344ab82ab1b160ac405646af85d6039c07680970932126c24e8ea51b16255c02c8e4d25f6031220ac1dd012e0184003931900fe393414192b51c2508ce05787370dea1bb420982332592191420a8e311a5a1dc220ac23325924c0421e84d3015e025c0ec80610e6e1be437681dd01ba1e543cb8893110a20ac43186af022610540518497004e00c407d82f1267e05bc0c18340882b1e54449882b0f26228c41a86ed08261bd432284d3015e025c20a93431d1248dc30b847f1d43121424e8d7d9c46255c6be4e898a6a3b4a20ac737082a33f2357c413082e10741e283cd0c2648dc7644233882602bc39b86f50dda08cc74e8e3103be1abc743c7711b8f1914696c61719f91abe07c84d3015e025c03084f11d320f343578a21a4764cea357c8291056228c44988350f2a11fc06e849d05ca15e66c389571c9108ce21e84d3082613ec04b81d900c20774119930109f203743c887951142224c3bd8843105615e451086af02e205ec03e800700764d0c6e186171b491abe07980ed0e6e05bc41880310b821aba510c09703ba018406e8797110a218c07c80ed015e1ce499f931514424ad415785411b8e08946bc8dc88af31e54449882b0f26228c3da87911142210c3bd81dd01ce03b421e84d3015e025c0ec80610e6e105c1e280070022125403e81a1093205c40dd85050b82086a119c1dd09a6025c03085790466037417585351c7520c607386f90dda4a7c110457989e2077407c80ed087a134c04b80610e7234b406e82e705d615e471183cd12ae0aac20b8d7d056220c424e9297262d34b603087930f2a228c44987b51056065c20b423389e203e426987930f2a228c44987b51056065c91d9342832f0774057809700220f340d2835b0af102be0578233032e040c57691c323952ff692e877097ef03748fa8162832f02bc39b81d9032e16fa576c737223a3a6a561c10924811e2639b911d17ed184e39b83d18146125a1aed1bb01f5065e05784f3032e39a40ec80f90e72)) (q (ReplayFast.packedGroup 6 0x25c340848509062c741e4828709fe399473d845918e101ce0638c1f032e02bc39b8e611cd239fc510917501422aa47368d2b1d2239d40ee809700c20bbc06e8797110a218c3c988a3106a1e44450877b183e02bc2d585030a0201cc23f4d2b818e02845548e27051e0bbc0ee80af012e018439b873901f20abc8e78225050648b46ec4c1f832e307c0638e6909ea497260fc197018e025c7308e6903ba13d466b87f31c8a389c3cc822d1ae61ac20cbc0c7015e1cdc37a86ed0826065c60f91e523c619146968e26983f307c95b80af018e288260fc0c7032e02bc119c4130dda1bd432287371c4e34b473f419784664974119911b03b21cdc6e2843d032e305604b8061018e4bbc06e879311461ed43c888a10ef60a3c05781d90e6e1ce495c894b034a0464001811f00fa4b946e74197818e398472291c705fa065a119c0c7015e08cc95b91e514431cdc39c8827a572305214cce750a82373a119c43d0826031c05787370dea1bb41198645046a209c0ee81df0ee239847138e750532185c2778cfb0d0239b214cc0f900c2389c8e782990c2e0a0c3b94827818e08cc11a809700c20374413879511261f4451091e324a6389a510c0c7046608d4413828f015e104c37686f50c8a1cdc39c8e27257239fc30b8c108a87150c7304235a60208d48f14827818e03e411980971c4e473c73f82271af108ce06384f70466077c73a423389ee031c73a80c7104e08cc1728e268467076407c873904660e7c2789353012e018406e8795112620ac510482789e210f407c80c700c2389c73691cf079a00f4141807f0ef6228441387898a6a105a14cc0f901da389c8e78283234908ce27880f9018e39840cbc0c7012e01843cc819701b9031e05781d90e6e031c03692b705e608cc2678359183e1adc8ce82990ee2137469587888533467405781d91b26489414c4c1f86b2133c179841309b2137c3c4876d25921f323c4c7371d963b0460f85ba86b3133c39b84d309ae1344764919b0b761fcc60f8eac846708cc1ac81dd23861e2412d4359a3860d6411980c705e64adc03680af03b2303c35b89a70a8634c24d3ce9b0ee2045c3b689a701f534c639b8e511a57045c6984c0f8a7e150c4d5ce9b09ce3a5a2a1c7370e724cba29dc53b1da2139c75e453f9ca2139c726453b89d613d47584359a38608cc06382f3256e02bc04b81d900c214ec35b930d01ba1e4c45188350a7e362c04b8061018e4adc179853b0d6e4c341ac453b8466031c95b809700c214ec33e930d01ba150c74d84e91d39150e3c988a3106a08cc33e80c7256e02bc04b89ab0a8613a42778e1d17ea3b0233ec4f709d63b2a29dc233018e0bcc95b80af012e07640308dc7261a03743c988a3106a14ec29fce491d361dc43b68bf51d3114ee04b806106b3037405787370e724cbc3cb888510c608cc06382f3256e02bc0ec87370e5e1ce46078e511a5616bc3b68c151a0214fc29d8e4f06b219f433b91029b8f1cdc39c84eb1d364cbc7284dc58b7e096a4d3c9a71d31364e39b87391d6a394c769917506b637147614d8b8f26228c41a80c7256e076439b85bf0a8702bc04b8ed31ca6150c5fa8ec2846708cc06382f300da02bc0ec8737022634c64d780fa8467470c1194bf5879a12121c5c7370e723052119c38b0466077412d84f31d2d08ce1c580c7256e08cc057873717ea392474b877122ea4d425fac0c7256e08cc986809700c203743cb888510c60e2c05787370e7246ec997894d9ca613cc726438b818e0e2c0ee81db260e37521c5c0c7256e08cc98680af012e018406e894d0f26228c41a838b1d3a1dc42778e99079a3a521c5c0c7256e08cc986809700c203743cb888510161e4c45187e30f6a253407382f3015e26ac1ad81a5001e0e2a4d5d2b71ca61e5c442880b1c42303a4a6c233018e02bc4a693070e6e4a046ea494d81ce02bc39b8739265e031c17993588467031c95b80af0e6e1ce427b84f504b608cc74b932f1c99096e0ee81df1d3908ce04b80610466037412d894d05ce3a024a6c0c7256e096c723423389e208ca12dc0e7254e031a119c0c705e6065e91d8795112620ac3c988a30f6a4cec9a181971d31031e8e18233018e3a6c08b80af03b21cdc12d92c90ee2253474b806f22ea3a644d380fb05e2479a4d3c73701424c0c4d3494d8ee238c420ac7370dea1bb42098dc684b708cc0638e9b1c6202bc39b86f50dda139c2758e871d2d031e05781d90e6e031c26785bf04b50a6639b911d1d61096e39b825b233a3b4c27084dd26223aaa12dc4cf2591031e06382331d2202bc39b86f50dda13a427984f71c3a2fd46e38e38818f08cc05781d90e6e1ce412d80c71c72045c60a89ab135e03ec1ad92d2818f077404b80610466096c964930101ba1e5c44288630f26228c41a879111421dec05787370e72105420980c7265e1cdc8ba841300de077404b81d9129a0a6492a82f125ed25367658e530f93045c27e429980de077496480af03b21cdc4d785ab0b82044c07d82f11ca20a64217851a85331704057809700e611fc0d1c4990a3101ce39b8c7300de018437a86ed078a001c216807d00fe18f433480731a05031e0ee809700c203743c988a3106a1f8c3da80af0e6e1ce47688c0f2336045c1ad822d263211fc4a681a30532126405381bb0562031c6cb4415815e) (q (ReplayFast.packedGroup 6 0x1cc03092b512ae37a46ba82830ecd0d760398e011bd6185c20986ed0dea1914177810309f6133c030819d09f237fc4e780dd0f221e544508893108620ac443435980e6076439b873905ee4a0c2a183591bea3a6c04f81b90046382c039927d1bea1cdc39c809f03b206e40918db302e649ac03084cf09e213dc27a8e991d3a3a5c1e6878886b30bdc35b8359250601cc39b847d06ba37f433e826d2502378a23ec07309ee067427a84cf01da4a0c2a182f703b2018439b8739071637e404c82e704da06e406e8ddd0232048c3ca8db7112605cc8ff435d80e613dc0ce84f1099e03b4941854305ee076439b873908fa08d46fd8ec301320b9c1ae447d88fa4adc03984f7033a133c07980ed2506150c17b81d900c21cdc39c894b04da06e4017811902460a04305933b00ee20b417388851ca6372c6d387ad0a824cd24a5c47d256e01cc27b819d099e4a0c2a182f71bda0b9c057447d80e613dc0ce84f1099e03b4941854305ee076439b873908fa38dc11a8dfb1d860bac04c835c88fb01cc27b819d099e03b417b81d90e6e1ce423e81b9005e0abc4a582e7134f0bac711494ba506150c17b80ae88fb01cc27b819d099e4a0c2a182f71bd60bac0574359a506150c17b807303b21cdc39c83591bea3a6c04f81b90046382c039927d1bea1cdc39c809f03b206e40918db302e649ac0da8061099e13c427b84f51d323a7423e8e968f6b027c0dc80231c150d6617b92830a860d6435b454380e6076407f81031b22477c6fe435980e613dc0ce84f509e2133c076835905ce026494182f703b2018439b873901ba1e5444987ab0f6a150c6fe867d04da06e46f181190246150499a8dba8f6b01cc0ec80610e6e1ce46fc826d0372377408c8123249a36da2a1c07303b2018439b8739015e37ec761826d0372377c08c81230a824cd46dc435d84da06e46ef8119261d0d6694182f700e607642a1835d256e39446f68359013e1ed43f1c11324811ed60398ded04da372c39b8739013e07640dc81231b4e05cc01d81b500c213c427b84f5046a394c1c5847d88fa1e2621e854100fa105c241d1c90ef508ce03981d90e6e1ce46fa8e49013e08ca1aed2c90a860bdc03980ed09e213dc27a835d071608d40ce82eb0905150e07f81032405120e04d84cf05ee01cc03080dd0f2a224c41580af1bfa19f491d826d241a378a1c5c07303b21cdc39c8df9046639321aec07303b21cdc39c8deb0466388a11ac07303b21cdc39c8dfb1c9e08ce90481b8833b07840f28de504da37fa057d23b00ef018404d8775267501ce0ec8737015e01cc07e8103033a08cc9a68e71013a46b46cd823523c647942418e271cd2139c3da8e450d022c7403b82870fc631c211ac30309d646e41ae4233a386067605782330a8608cc0ec80af00e603fc081823507161cdc4a582f30eda06743b88e990d022c7404b80af00e6034c1198235033a1dc408181d912960bcc03689a7135603fc1c5876d1d322fd441b889310562bb41e68e9d00c201dc3c4494b846602bc03980ff020608d41c58737033a361c3b88e31235a3a643408827163a08cc11a8771015e01cc07f81030716361c8d68e990d021cdc03b828718e2117474f48279c621dc439b86f50dda191474b861719f5121640d8819075106760ce8232882b060c1a44233815e01cc07f8103046a0e2c39b8415269a391404e8aa91c4e08cc7348b1f00e602bc39b8077050e1f8c639441583b202bc03980ff0206482c2bc841500da4adc1798d31181e394c39b853519b5105603980ff1afa040c11a91ef03b202bc1c580fd0e6e121420a8eab00de26bc07d82f1163e01cc057873700ee0a1c639845d1ca91216057807301fe040c11a838b0dea1bb427386451d4a185c39b8cfc87171cdc39c8e711d364cbc901423580e6040c07e80af03b21cdc39c838b09d64b2411a934d1cc202741ad894b01f60c0471384851cd22b9c03980af0e6e1ce403b828717e21f8e22e8e7a890b0e2c27592c900e6076439c8737015e040c11a8e6106b6121457347d1a3aa20a2242c0730206472c05787370e7201d450d8e5d03060a64603438b80e6040c07f8e711d36480c0cec35b015e0e2a063ce6d09b639d2039c19d018e1f44063819d03b201cc734819709b61212039c19d00e6031c26c84df1cda473473a47d1a40e39fa11ace711c8a0bf460d419d80e6031c05781d90e6e39c40ce82351cfe120c734819709ce1ed46e98e448f6b0bec60d4483a3ca389c73f87450e6e1bd437687410e72104c30b864519f6304458d828309060a3c34082931cda2de48d682dc8907391417d91ce846b06741c28073018e39c435384eb17f9067603980c71ce202bc04b80611cc2077411a8e7f05de03743c98797114622143da87e3106a218c0ce8e69032e120c95b93491c89120e2738e611cfe077405781d91d2239d42a18e450b56306c2e080e50e6e340427386f50dda146c354845d0c7a33f20cec0c71cc2077411a80af04664adc0ce423580e6031c73884eb015e1cdc39c8cd7104d06767228441182901ce03984d309ae1344764819d2335065e39b920480e7065c0638c1f00e647948f18e69046a025c0ec80611c4e120c06e81df090b489473a448380c21ce43c987951146224c41a87d10906391405082fb055e473c11292fe89071cdc8ba8e6d015e) (ReplayFast.packedGroup 6 0x170441841d982fa02220cbc0731a8e043c03582f70302065c07d802902dd065e72792831ca21344711806500e6351c0b091eb09ee13d40cb80dd036b04046bf804d24ad065e7278e4d079a37b4729857b09a201cc6a391eb0f26228c41a847f093612747258d7f00a6495a0b0c16105ce0b947184161934e3922063c2f7062102be44287a280e702bc06380730146076439b873902c206e4018849701f2065a039c0af00e6031e8f291c3015d01ce03981b5018e02bc0b0819705f60c0c11a419784da48e405741618466031e057807303b21be4376873905ea0e7c1d6927b068902be0b08e6102c202bc06392b708ee065c39b80a303b21ce41c58233237e06e40188123092e125427284ef037601cc0da8e751b9e0a646d68e451ce24bb401d8173013210f414992af16ee02fc6c1438b80e609b46f7435989e2446a057c0af02c201cc0da80c7256e08d67368e450d0239fa063c1610cf208ca057c0af223602bc23e80af03b21cdc2df81611c4e058405782350466027c0ec838b0e6e1ce40dc80230d6e0bf4018879902c239b4734809b085a3914063822d1ae508d6057911b015e08d423e816107161adc17e83591cd911f603981d90e6e16fc0ce438b83b2477c9a64359879a136404d87990e6e1ce404f81d90372048c08c826d00c203743c987951146224c3b487ab1c8a0d646e48da524864cd21acc7370e72027c0ec81b902460464030822d002a00ec6d6423582c208ca057c16100e6076403087370e7203b407c84cf09d613dc27a8543033a08cc13681b9005e046409182af06ae02bc7568ddd1b6e026c3c440af82c21ce407c80ed0e6e076411981b9005e0abc1ab812304da01cc27b819d09d603cc05782810c1608d21abd2ef1c8908d633f8e70815f05842758e711cda133c0b0879900e613dc0ce84eb0a8603e4057423380e637ba0b0c073036a076403087370e720d640b08df524fa1dc404f81b924d600c40918db302e608cc04c82e90d023a648ba84971d2e133c27284ef0a863a6c74e843d03c64682119c16104660bc4724416186b207643a187370e8208d40b092b705e614fc1c5835709f6028c2498497264249020b0c23500e6076439b87390cfa05840519175092e37e401881b882c319f41ac9301046a076439b872f0a7e16fc17887370e72027c0ec81b9024604641368073036a01840ce847d0ece495471b8ddf1b7208b40b981610f5a22143e986a904f11d9e39b8739013e07640dc8123023209b403981b500c2026c26e86811b4e372c0b981610f5a22143cb80dd01fe477c6bf447d80e6067439b8739013e07640dc8123023209b40308e571da61d9c04c919d0f5a22143cb847d01b91cbe03981b503b201846fc8e011bd637ec1ab809b09ba4ad44ab92251bd235d40ce8227050603fc3548dd88cfb08d40ec87370b7e1bb41ac86f508261914980823500e607640308737033a19f423b80a3092e00c41e283d5231e37dc7009231086e138420c89cf1056224c3ca80dd01fe150c8d68d748cfb1bb41ac82350df219f4397876c88fb03fc23e476d8dda1bd4209864500e607646fe8e011bd60d5c08b861701420bc44e680fa8cfb0d64039819d26021be4376872f0206104c3e680731c0237ac6fd861700ed14fe39b87390f690d5e039932a846b0d5c11a80f906b24adc1c5826d0df21bb433e453b813249121c5c073036a07646fe8e010eda499211ac07306ae1e440ce80f901da0d640da81d90e6e1ce4980838b0a76221c13681b9005e046409182af0a7e1a0411a91750eda3ac211ac2350a86139c75648879bfa139c6fc479181f203b403981b503b21cdc39c84e91c3a13bc6fe8ec103721a0401782af1ca10e2e37683590dea104c322835701f201cc0ec838b0eda3b446fe8e391d96185c1368de30a8233aa1c5c073033a0d6498086f90dda0e2c397c26d06910e2e26780f901da01cc0da87391c0237ac6fd926501364ad44ab82af1bd235d411280ff1af10d5e26780f901e603b41ac807303b2018439b873902060d5c1c5819d12964adc974872f04da06e4017811902460a0444392b725d201cc0ce810309f6133c0da806109f218ac4d7809901ba1e44450877b14361a0435f8ec69437040c0308de71b863b5c01d817308a601f24d7ce570d7e39524a5c07306ae0e2c0ce83592602252a1c5c0f901da01cc0da81d91a524894277838b0d023ab24a5c103099e03e407681d900c21cdc39c872f04da06e4017811902460abc11a888788ee45d492a8ddd1b6e02643c4c17323e108d62678073036a018411a809901ba1e5444987ab0ece1a046ef924d1b711d9e0308de7249a370a11ac4cf01f203b40308071046a026c06e91f5249d1cbe08184cf01f203b403981b500c21cdc39c8df91c0245d49328dfb256a255c155809b1bd235d415880dd007a127491180ac8cff10f408184cf01f203b40308077046a377c6dc8099007605cc8d043578df21bb41ac835704da19f607c933c8cf309b493b447da3be365a1aece570c2e388a1abc103099e039c07c8073036a01843978d271c020bbc1ae92b723d637b4932867f0cf213bc0ce8dff01ba1e443ca87971142224c44288431056202c4318c2523e616bc1ab92e686bb01cc70082ef087a104c08184cf036a1cdc37a86ed0c8a37ac30b847d24ca13bc1ae8cfc88fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4045409180d20242061c09d0185030604e80c082df01ac0b746018e1e1802304c70f0c11181638786048c0f1c3c303408d80d20232393c70d0e4d1cae386872a8e531c3439443758e720dd21b8c73906e10db639c836c8367027c0d941b1813e06c20dbc09f036d165639b8594885301bc214442b80de10aa477c4770af908ce0508232910f01cc924483b87b6455a41ac051226120c60889138905701cc6b4482780e6358a406c0731abd202e0398d5a901301cc6ac47f380e635523f7c0731a8d1f560398d448f9b01cc6a147bb80e634f23dac0731a711ece0398d348f5b01cc69f47ab80e635423d1c0731acd1e6618191fc8f2f1a7c3ad479580d6013493147938ff21e4644787ee8f1312f42e747718d460b623b6c6a309851d9e026810500d247a2397c1cd00aa056a216c06f08591b960f685bc8cff2194406457da38602222bcc80f107509b6028917683b3013c0ec41b991421eca044c08903721be4376826d068506e62bc8089013e1cdc39c81e70372008c00d9191032d15e6044826d0df21bb41a183bb25450e2e16f810906210d5e018840e84671ce4949416180e6353a044c0890af237ba044c23302c239840398d51021a4adc03687450e8215f433f82df009a02240c68e808467058403686f90dda1d9c1ab838b04660d0a1c5c10d0e861b94376873f031a024404491ed043a08641a981ed0e4a11a42e943578e5e15e41ab8e6d268e39fa1abc76702c201b4086873f0af21d141e1818d0112465c026804f003a02442178741256e4a2c16c83a10e5e0d6c1ab81dd23d60c0411a82810716182c199926125ea2024406880b11262194442882b0f761f9c6df8e6d03ba4c6426d857b08324d3a3b3c579032d1cbe0b092b71c8a15e60b092b700da1d1437c86ed0e82044c2bc857d0cfe0b7c0269263011206341a1467f822619f6179830e8af3044c1798579062115f6945857c8cf307a407d45ab8066103a2bec06d0df21bb40289263068515e603983bb1a9d150e11b826888f308dc133438b8e72019c477894f122e0954709423589ea1fca0b0c23502c237ba11ac161046a3982155c053222d096e0348051011908d60b082350556397211ac16104b608d21aec57d22050aae05080730e72352c086818d25160aac00e804d253a0ab2155c07323b2352a14cc0a10e8a1d0439c91d1055508d639c8235257230a212dc7410e8a058412d80a105fa1ce415582af04720b84012801d00e60d746a5425ba5e60584736816104b639141ad8737223a01cc3a287410e72352c73a857b0532063494582d91c0e2d1c1598d83009a467c88b8dad1cca14c460040dd8f2e037212dc161032e11e412d804d00d20d7614c818d24ad096e3a18741099239141ad8d8304b639c214cc6f90dda0d0212dc7370e7212745fc857b1ce9065e0398d4a82c31bb437c834903d21be43768349032e01cc69f873902c2028417882af053237ca0cbc1970e72058405082f1055e0094039825b1aa21dc408780fb06ba104c2a189ab0d7e3a7a1aec161051e096c2bc92b51c1a010c7188065032e49c43b88e99012e4c0439c80a105e20abc1128e97079a185c1ae8dd5023e076c00a876911461e4c41480dd241a04045768e9c86bb01cc1c58d5084b7025c0cb873902c2028417882af004a0aac1588957256a1be437681dd06ba11f412d838b0691150e0878025003a124e230808c84b701cc12d8d5a88fb045c27380fa87170584050873905e20e2c157425b80e635a426e8d4500ca096a14cc10f05310d760ee80970df21bb41a486ed032e1f34909873902c2028417882af004a0aac1588957256a1be4249853f08fa043c1ae453f822e125e27480fa8927065c39c816101420bc415784930717043c1c544938dda1bd432280730e6e35146b48d59224a34b20cbc73902c2028417882af00e61be437692bb01ce065c69f838b0691065e0b092bb09ea13dc07387410e86255c94184c90e72028417882af051e01cc39b81971aa23a6474d85791d3a3a5c1c5849d0af637542a08c90832f025c0cb928302c20284178873905560ac41578957256a0a3c90992c90faa039c23e838b24ed11f6039825b1ab50e2e37c86ed06bb0d0414cc025003a492a12dc0731a8a357c6a18d3505d6010c24e8101033b4b0c05641618dea1bb439c8161032e0d740ee825b1d3238c47248771244a1a043228e97104e185c0cd8c22832f065c6fa91ab0339065e8d5825a82c31be4376834902c2065c1ae81b5053108ce119914e86bb4ca44f5429980e61cdc37a86ed0e7235146a88d5b1ad20d6c3408c13224a48943228abf1ab108ce8f69262836b0604035816f0036498a0cbc11305ee1be4376912b06810586035816123d601cc39b8d471c9e37b47118065032e395c26e818104660d7406e81b500e6351c0c0810f1bda01ac3a1873f1ca60a64931809123da117c2e9914086bb1cdc3cb888510c648f40398d470302393c72b84dd1bda1cdc2bd85ab0b5e154c531423380e6351c0c08e4f1cae1374711806500d6058439b823301ba0d740dad11d036a39421aec0731a8e06043a1873f1ca60a6427385d310610a6637a86ed1c9a19141ae92d8846701cc6a381811cae13747118065021e01ac3ca8797112622144158863046625341e6835d083210bc045801b02dd08ce26e857b0b56) (ReplayFast.packedGroup 6 0x75410f4e918ed21df25fbc06317ed3a2608d81bd1d0f076c0cf92c702c53a0602f80348fbb08a415987dc9cff179473dc71d0e010326303869f0d42032273ac4e10c1a1062738c0f901ce0a0400e808c9cbb13b472e4e6d870a0a3c1b64369873e0da46a8431382120312186c31301ca0c32734c39306360db2570cae115c6196c5ef4ae18cc2195c570415b8bae17ca0aac15b00360552732c70911211ae627b86b89cc3042c28c4e5d87b6109a72bc7c7038139562f8887110fd10463858890880f101c00f84109ca7042c0624e5187aa1022727c84d115539363468e129c9706b40eb4e498ec2174a723c89110e61a1a722c6fb0c06180402f83d708112006400917f24f139062cd8e3b835a163a71cc5e3006938de40f8844894b140434a84a49c6b178c2f080349c630de43ad4e27841e07fc07d4e2382860702710c873112138761c283a49c33229418b87ff06c120fe41f88589c2b0c5c1b04e13813602647034e0d812e02540df4e078bb21a1a6ffc5230b0537f604e93129bef006c1314df58b32164a6f9c059018537be21283d107aa44ea6f4c05b04d1355608a8d549bcf48d44144de5879a110c6f1c419090601fa24bc1ed022a125a6efc0630a8222b48b381689bbb1c3c1344dd9807e10dc20c848300f93756220844b2151374e02680c29b9f0bdc27586b49b9707bc09481b09b931a8c2654dc792ae1cb410f4dc5821e370e029912e9b7f07849234db98246079c0e181b09b6f040402284a1015936ce0f582209b5b045c1874da7807a01fa6d2c5770b6d366e27485bc8c6700c40928127085a18b631686330e010f7e96f821887bb0f7c1ee87009b2f0bd41d68d869b270f642044c0783aa301c1dcc3c107721d6a603c1d30b9e0c4418980f9017e1462169c2d3180d364617a811307620c2a6c5c1e902dd30561138c1525f1361e08b83109b0711642134d7d80d607d407d4d798b9608826bac05b17f222126b9c3b50eb535a601c84470942359e03e8d63a55a02aa6a8c39f06f635426afc18504d919e603586789ab70bd494d4d5985d248726aac5cb043d354618d91709a9f0eb417a8310872f0e5c07d4d4583f235126a5c3c7082d1e660fa806b0f310cee0b7803122d50cde19d83370e01351e279842c9a8b0c0c8a64d4389e645aa69fc4a1015534f6273916a9a7311648b54d358bfa300200ac16322ca00521a3c107068d34c68fb8aa89a5b0f4c8b54d2b903e12641f84d298a8205a2693c3030d7133ee29881489923058c96381a098e300941314c298c1610b2611c179184530963bf807e984705dc7e04c1f89ea306e1e98426982b1dec8ed8270982701448ec4c11878e1062607c4e70859301e25e80c485b713d407d42d785b61d5c16b4c0187a6116420642d580ae041c16a8bfd83a603025fcc02f02b12fd63d38aa897e30f4c2064b7990320e921ecc3d907ae1c025bbc1df10652d1e0868b1d830e013c8ec43478a361e2428b433f867e1bcc1a34b1ba42a1062576c01f2285067604a819c8a4f01946ec427780ca09da28ec5270a392b9e037916280ef136403b477380ce1dca55fc099255522ce08191229163026c5fa45af89c616ba457c06724a522b626d920c9153025495748a78c8e45ca451c73922f522860899132892701bc249447d80de11f244dc4d32685224e04a9316911f0b94907435f8e6a0d7a442c05b04c522062288f5090f71cdc8aa407f80c201fa03dc06100f50206030808080fb018403e408380c2020a343c7310d0d1a1639886848d071cc4341457f8e6615fa2fac7070be9067e04b819e84e3019413840ad812a02b2058c09501610a6e04c829a8343025c0d041a5812e069220dc0670835106603384188153025405444818136120220bc067082d107e033841e883b019c20e427580ca09d213cc06504f109ce032827282d3018c0b4416380c6058a0b2c06302c9059e031816688ff026c23f40ab812a02aa194c70b06510c9e385832686571c2c19545338e1214ca192c70b06490a7e04c829e8e431c1439045838e66160a2c0c7330b010d8639a83608bef1c1c2fb45f18e0e17c22f9c7070be5076603581d890e3226c438486b9152229a3f5c8a90fd51f0645487c08ed7224c3b547a191261e82419c8a126151d964508764903722844194819903620623fec81b0ff91fc640d87f08f8f206c3e3485b90d6216a426c86b1099210643588408f8b21ac3e24873911e220241fc88f107d219e44788728dc322cc3704865916621ea407c80f10cd215640788549093203c4244825901e20923e5c8650f95218e442886290a72214429476991461da240fc8a3103d1cf6458873c915722bc39e48a7914e1cf2448c8ad0e791dbe455873c8dc3224437040158ede00523b5c76b00291da63b480148ecb1d9400a4aa9823e018c8f04a2180b6454250dc105009a47624f5c70b24e5273639992a8935f01a493149ab83d64962294c0a10a511cb6386872c934f1c348a249578e1a451a4a7c06f2225253608891109297045489a448f8146123a064c09d0191031604e80c48c071c3c30144918146124224ac0a309290a060368280855f028415742a781420a9a154c0a10551245e0509100855b0284156436f8e720dba392c70d0e49163e39b858e8b231cdc2c845938e6e164a2c6c7370b19109e03784268117)) (q (ReplayFast.packedGroup 6 0x3cc070806f0a361104742844b217a3d1e86f85ce9ac301bc7a389698882114486148b78312498a0e7cd610882073a321c22d0a4d08c68cf85f6839f08c46b0806f00d600940e78ee112d2112c22890dd2186406c321817720ce062445b508385ca489a0e7d083046235842e581cea1bf03cc07092a28b9315542a48988839f1724039842f01e6038403790c51d66112c22890df21ce4aa40e792a68b9303c4037876108824abc2e4927ca55f01bc8f78451215935866b08f47255e01a403780f1225a3ca2957cf47087201a4955c0f1225a3cb20e7c1890046005c0e781509eaf009c00b859d08113d1e03780691e6e10e479c4d618462420c2e58d609e3f01a494f81969dbb3b7478882b31e3d3cbe01380170e1e10326b0c42f01e201bc0348f3b1e9e10e42198f571e8e4aa46b087611b0e3cba954c027002e49ee25b84089ac301a40378f4f08663d1c21c8f5724f6209c6b0842f01e603bc0708189119215b44ce834d0432073c953c75b254712e428b529f81e601a4013861311df23bc405529d804e005c206869f08114a161419062a1074a141b389b50ac226027f7c6d3064d25a6037806d12d2420a770c45108aa43a2118c23100de01a47758ee11ddf11447f64ee180de08c47f785cb0dc310bc925423188823b82117c231045e1b82776c4391dd93b860348eef00d63b8494284390a723bb42e58992a52f1c7432252858b824a12949c5df0c054a362eb85f08c8717f46f4463f8c861bbc31f528586ce4a12944c5fd249922de14188b6a50b159c2a7899ca4ef1a8c05f84cca4e30f3423f4fc583b63f128ddc7f506493bd612c869b0bed378e00980051bc5379e01f807d13630fc44c2c81f0ef924c66f380aa92031c6c1a691ba86d31a843ad43679202462477a84fb00de01a400b802506ce230c4988473130a191c335826924e10d9e38d80f101de01b4035834f067e0d14111839f06ce0da2498c8bb1262154c496498589f601bc03484730cd626c44c28547132d49c612b80e101e20c4427d806f00d211b41f28e0522b949ae40883a89bb30f1c6ec501f80de01b4837496980de01b4034843908a23c6a4b3c96712d215244c949678a8e156c4b34901920223dc2a388fca01f3ab47dcd19f06493bd6935900e9dc73bdc0ba8ee4919701b4035806911963bd40bc8fb8919701b4034817702ea3b8a461c8c31196264c2b489669197154c2ab89689187232c461854f1191403e0359277203e49c48075281903e0fba807c06b01e2361c8075271869a49c293bd27724f649c40bb928106a2232c2a388c6a50301bc93b853921ce01bc078927d9b0e42ba93dc06f00d601a478185391e9d49de938834d24e249dc07780e102e2088293bc34f119149c69359270a4e714e44b35271a19e1c6c07887290ebe361c84e526b81e603bc2de526584f246d40b452638046005c0ab526184420dfc10d525f8d6e190a8f7c0f101c20c428f6d1ed23dd49662cd875aa4af3f7477282871f9d49561419052a4a71a84304524f80de01b42ef8640a49b005c0128268a49703cc070851aa2ab1d4c8aa52498f0220b421e8417000e01f23b9c77304e5490e15782a9247b0c6c91dc37906dd48e61e38433082d48de113923385da09ca918c41901b609ca612c505184a211a917c4d1093611fc1f7922d904220da912c4f5084d488e258921387aa123a908c11d037a0682907c0c1018a442e1bd910aa41b15ec0d2520b83ca0bbc1c8520983b6047c0b4520780c6078c93f5205820e0714060520387c61c02900c17b02dd47fe1728278a3eb07840b451f3820a023242cc87310b139a61bb8e68a3df22d44638143117547b68f588d9027e23728f5c13d027624aa8f4c06d050200ac07d47bf912e21bc2f841bf8f7e06fa8f3c73906ee1d6a8b6c76122d9303e2388c0f08e947862ec85f0a3bf07ac74b51d1a3c60c0c35951cf91121b228dcc5df237147361c086a3017e0b728e5c3fb080600d21abc01b06ad215e3858856a3873c6483a843720ed46fe83590790d024202445c8711115272e4e58653121d46ee3af8726a373199c30051ab8146027c2cd8590a34b168426451a1813a028416e82d70d4245128cfc8670ff1395e72b873c90af215c4f5519d8e0a4a148cdc6610e41465e23d8682a323196c2f9517b88f61a1a8bbc7fd109d45ce32d890ea2c700e403d461b8c361c028abc8910ef21b0a8aacddd05bd22364468890a29b224443385f0a28f0b7407580df0621379626c8de4a28b00640158268a28722443bc86c6a2731cd443551358a361322899c31722b1224e01c807d255a224a897c0eb01be0c3a892c2f9047e0a02891d1b3248d445e1799100a22701640625111848a091c3805101846e0a02729ce530702030a854c0e30a31360e1e98d82a05f13741e68617083d3f1608f8bf69f8340cc24f902e9f77040c82d4f5182ee059a769c1f106d606c2768c1131d9707ac07d4ec987760c32763c1131d8707b407d4ec189ea10aa75ec2f1061d3ad627385169d6304346094ead8d26056a2c0c5230b013aae2ec85f49d4b127424d8f6c9d431b1444ec7791139308e611817902ee3eec3408fc49d3f05dc7ae4e9d80723a6e24e80aa9d3315ec23f419f83b6047c0cf4cfb809233ea74bc0a105f603ea3cfc44b0a6201f43cf8148897b12f428c4e958b8e) (q (ReplayFast.packedGroup 6 0x124e087849280e701cc43d4deb812e1cdc04d8dfb22ea37e404c8ded256e37ac8e38e010dea1bb471041b78e6e1ce40db8031237a03dc1e881f101113d3e02691f2922f0be448b4efd9dfa3d040624e3b884a124401983e11c760ab27a0c01d003e3cee1548f2f81f21242795c6db0b053c6e0d685909e2b06b42c786ff22e13c2e04b80991c293bf607280e7055200cc2484eef89ee0bf407d4eeba0b20a0c7954e218c2e19144e74e13927e276c3448eeb1c42384c49286a1138d388634487310e163882775c7310e16025404c8ee9a1f60ae2770c31b06813b7e12b91909da714c40a54ea3805e006c1344bfd820e2ff2744c6fd0c81394e37f83449c6f1dec03e4de3a36601f26eac05124b5106e1e3841a8ee7378c3b94dd3845a47fa6b9c05b02b1358686690d90d024242650c3ed1d5531f634586950d26328263dc69716d931e638b87151a3d2a0632c8a808cbf1964328865f1a2531c663f86a919012a2e38e85df0c75229e54588a6982b043c1884afda2e20afc4514881951622047ac4a8b88823b82541ca8118f6198457e4a818cc6197c5944a7d8c92196432b8c7c94ef31ec3278c7891171a4c2fb888b0d8929d60828dd29327040426b819c93031c041ec897d8bce00d24b4c3c9093611fa4b3c623244914a611f852891c30c3417882de916f13bc2c485ba8d671acc45b8a8104ae2a0a45bc25304aa2a2a359ca7514fa096453b46b18d6203e435947bf85e60a023ddd2c703491d5e22284a1008a040426983c70eae48e44149217103e211c1f7855f0a091d5e22284a1008a04042a6855307de38dc28246e18a9a154c2ac8cc28a2b014c233808a896f086c8b68218877f1c4c2eb87bf0e410d1e1a389810aa225f21a3c55d0a96264a0e7c617246505ce0b981cf088201ac03487bb085e10e42198f011df60d1c77b43b7838a030a1a8c5890365088e1318606839f05cc2208173087201a40e792ab0445073e0e7817502e614e446486e10416238429c892d028625f2111c1cf044605d40b9806b00d2110477c42239ac210bc07980e10a36088c0b981cf026a01ac03485cb031e3cec29a88c8868f437c79780f301e203846c385170a360c3c25b916c85ab12a428b42c983c615040b14223888205ce11181cf00d601bc16a901502e601a409a842f12d2063c92585cb0592431216ac223039e10bc07980e100de01ac0138017076e0efc0bc900d08a2115485690b1068e145420585cb0bfa42bc16a8eee868f01bc0348809068e3ea407f806d20de12641a8877d25f24a2482b435181fe01bc036906f007648d40559289037606f416a9057207a0d4460a45c9895210221a3cf2f01e6038400b83470976394a1dfc223076e01bc6ea43b7877647ba1c8c1d30eb50e0e2268ea286cb1a4c39e435180de008c17582e521463b4c84442d580de407c141905685a3005c63842c98a6e2322111c06f00d2073c79b82c900d201bc0358efd085e03bc0708027002e05d44be855b0a6215847a1840905aa088c2ce821f04360d444da4223a53a01a40378d5710120b443ad83bf04461d744ce42d180d201bc0358efd023601b478d80ef00460edc77581630f5e19fc1688f0b03620d941aa8f4105d60e42168c06900de01ac77e811b02c61ea491a8027002e102424c80e107063b7c06082d11e510e0e0208e89037a02c41aa82b107050b564be806f00d214c47a1842f004e005c20485a1253a01bc0348d57101222dc79442c9839e01a4037806b1dfa046c79b8d57101210bc07780e1004e008c00b89671ae63d340ba85370a9211147a78f430b9a3ba43ab8f571e8236fc3d491af1fbe0b2478585c9036216241bc920f22961022164c06900de01ac77e811b00da3c6c6df87a9235e3f7c91482eb01c2005c7f48edf05aa03041648f1505623c841138abe9fd301040de81489fbf01a4037806b1dfa046c0dd81d30292010476f4f57876e01a403780f101de0d94785839f0eae01a4037806b1dfa046c6ab880901c2005c1aa8379241e3b7c02081bd033e0524776c7a10f6d0d96077802306c93bae034806f00d63bf4077802303c2076c7a08f0b06cb071c1b281b09dd33d5c03780691aae202494e875a9ae7259c034806f00d63bf42e585371e9d259e034806f00d63bf429b854f0aaa0d9c4da48c38bbe1802407c5a9101e1ec245bd1ef077b0ef46b945c981de008c8c6837b03650ed63fe832a83a31ec440785ac839f10bc0138017039e07441da927b00de01a42e48f37089642f22e4c44108663cd21dac1cf085e009c00b83b50b3a167c2048023002e056403780690b923bac2258fe88b9311042198ee8876b07440e7842f01e6038428a85a111860ed41a88222876b10bc4b385c912f907460e78d61116e0ed407780e103a2062410d43b58046005c2cf9150839f3bb422083b500de01ac80681cf0a6e268a7a3c72123160c9a777c53711f93bb60e783b500de01a4794853513450ed621780f301e203840378069253e0ed445b8eed1dd634dc2198ee91b0e437c777851a9ddb0ed42208eec9ddf45b41874eed916e03c40378fdf0776361a45bc06f116e110477748b780de01a47768eea876b22dc7a38d61076a47ba7a3c7530eae4a7c07883b91b0d22de94f842f01e603840378069116e358480d8f371a9a10cc79a8f470a35406e6b0929f085e) (ReplayFast.packedGroup 6 0x44d62748489098542be34f92f51c41229e04e80a301be03b489a422384460ffc4204021813e00849b54841908242bc45393788f874d449b280230a5e1f0a9a8c02f0a5e4d429bdd36106d909260128249054a03ea3e1c70f26a21f0c8af806d00de03c435b864490834e04420937aa70332bc661855518bd4dfe8b5863ea6fb027c0159336a6f731d42a48ce2a6f332dc2a78c6284471a7c11193490ec6168434f92e3013a02ec734922501e20a949b242238066007c2f08222a6ef153c5e453758e661cc45e653738b4a2f229b8c4ef0b794dbe5e885a517954db61bd935903d60dba5d6c69d17594dae1b7837101424d829b4c09f01420dc29b3c0df01d208829b2c37b26c200d49b1c1a9266d4d86190832300694d7e04f809d03ad45663859158a6bb1cc4887535983ae041c1104cff8e661cc467f52e3a5c6132a9abc10b0a354d56452918321f14d4e1ea8490a6a31c3c39c83210bc61c02770c68b1dc12d8e9a8868f0d222d8a9a8cb8f0d3a32a29a7c6650e552d863458b60a60318049808608a69b190431e84f522d54d2e07a81f923014a2634f9288a6931c3c34f910a9c3b0e144c0c71b06360dec4c047ed86f61fb440990f3051e38741b64d018e6634029a3cd0d23fe33429a2c86b24d5496e92d8d0ca6870e1488753418b363c54122869f25e93b8634b8b8e93030dbc1b681a7035214a477047c38e7200d4190898083831f0c0e0533f87aa12525b0c6950d2e2d825c3c6970d262e1a8ddd0ff112e1b748dd4fb98da63ee23e3c05501811f0e38587c30f8e45fc39e86d9064d3b861a48ee1069e05ba567c25904ae2b3a99ec71d0bce1c0299cc25904ae2b4a99ac6fb0de24cd299bd17106de0bec154533584fa1912590c25316414cce18d839b06d94cc6386873906361c6c3805225a44a0aa2997d1850e414cae12b8e08a65343d465b532786360dd2992c8ab10b643d465c53238a4a32da990d0f517652b1e12c8257158d4c76384886aa2b7456c8f052258bc6489298cc7fd2631442e39c910aa6371a4445553198da60c9298bc54b19c94c5612c92eaa6271b8c373863aa623094c585530f851e39a2986c31b1cd20e4c38d834d0a520d02985c25715a938e63048603080a38e2984c25715954c1e95c8cc0a60b467c19553038cba2c4297ac37b0b324bd424481ad1e2a163c37d86ff11460dbc30382fb080a0aa405a802523bd4c0637e88a2a5570c6c901c71d06893d0612586029e77156c650c54718dd21062a5856118cd02d605a92ab03ad129e1f6868f0e1222ac3b79067108221c425382b319413c562cd837b1e293bf61f09202876b0ed439e4e3b8a96157466e4b398d221a3c59c42459e763d0477e85291c760dec0d6848d22be163c0eb82450de2055c6fc818906894bfe27880faa5f70ddc18d839306dd3cee01780311e754bde02b80c290eb21d443b87fd109a4bdc19452f98a962f0a97bc6df0a654bd629681af0b1d4bc627284908daf1fec3fe884d0e7a1b5c29952ef87b613b424852ed8e621a3c887446b88d6014c23952eb8e62176434692e9a2b617ca973c3e10262457c1e84e318e7238c2972c4e50a354b8e1e884e50999225644a8582a5bf00c41e852d98e0a1c1c5ef496d82e625b296bc7050e1624e2969c2f1055d4b2e0178031055e03e41e8529f81ea03dc94f41f183e20e7a70ac1911c294b26018801f02ad4b0e28186630d854afe1ff8e008a1f143c07d52a9804e4aa295dc70d0eba1d6a95cc55119614ade38a8ce89c0f1a3470352b586a63822957c1fb01f54aae1038156a55303cc1e852a787c60f42899c7350e1644ca795c84d10e91b3627882fd253d1b2e79586cb0d9a1a1c42c85829e57229472391831e554a8e8828dfe848f091c11c8602a53f0abc01983d0a53b152c670528987fe46e293ec1150a353fbe435876f112e45fc7f78720a4f7050c19548c38cca230a727ce4f0a6549de2ec8edea4c70e741a1525b99a2151c676524ba2fe0caa856c55f2159229e2a8856718b92206453888093c7050c09f89e2a493007c1345233804a03c4157522f81ea0882121ce15048627aa913c6a91999489611c8606a41f140c640520d8a1a174a900c05f099947fe2ad854718d547ce20084cca38f10141308606a3671c143848bbca323079c07d43618dba0d828c5c4050999391e3988e46a2ab0bc418851518e0e419a873c55b0a8e2e8286fc23f05f20aba862c45d0c8a19b285ec12302b142be2ad855d0a8e31b2856c55b0a8e28ca851c551148d42460f3821ea0cf1cc434690669c331cd470c50678bb2391a72bc7090286395a81ec6931a2d407e3458693137d406e2ae8547179140562ad855d1749403e3988be697bb1a4c3458bdc9fd319248074c2582063092769c0491da50efe32583be9fbf1d3c8aa4fa9820649227abc3c9245d377e0f18dde8c6713d43194077820601da76fc6931dbd32863468ca09e3704747f44ed183be483225ec10b097934fe0808d3e9d6b045c75a4e9583da3a52756c2f51da13a1e08f8e869ad304046b44abf85ce2afa458c4d9116116be0f285ae915f0ba445748ad80ce22b2454c03911513aae39685b49c43166c78d496989a225a245bc1f3116d0d460f983509c03168493b4dfb85ee44b26fcc1e9240137b63468eaa9aab1924756487b83da3552169c10b05a5)))) (q (q (ReplayFast.packedGroup 6 0xaee12c8ef505761fc443b4bb1835a0dec5af86ff22e20a3c9be8ba50e16166c9a5859108ee419c92d4ba5974a088c5f04ba586f606b42cd8ad516da088c18d871b069e4df499b917106de1ca4012802f051e0bec1ce8bdd0e9202d428380fb091213240528ba51676151c59e4ba5a01e1c1c7744b6d829e02ec0eb4ad595aa2d7e0d6837b1bea390424492f50b7927c612a89f0969713ec2624aef861a30b461b8b4b144e2bbc03c82551e211fb667b8b7b0bee21c43f6488ba20a273242cc37b19aa4cda287cc3916962bbc32486a904aa222a283c5070a1d1a0e42c868285b701bc16d47c3821a02423afc739266e45c401780330a5e4442363c70725d5088e11186c7177d1a765d28c5d0aa628c2111c6c704462f621b3cbb118ce153451a42238d8e088c2a38bc684471a740d686c70e62088c3af90af0b460d9c5e086470cca19ac63d475f8d3a1d7c5af87c28ebf2db4111859b06f61d7c0d692f50b7a03b407c84ef2302164c1d786f10e512f9e398931a975b15a46314ba38ef220522dbc4f70b6d2ce608a822101ee146234ec69d0d8e2f9a34ec69d0d8e2f4234ec69d0d8e2f6234ecba30d8e2ce41ff90150d3e1a741bd866b2602180404f936526de0d9a59cc69d0d8e2efc3848b3916fe2eb465d4c81a35e20a263dc55b0e122cdc3488cd897471b1c5d14bb18a92158c52b4ba58a9e15a45234ba397b22d768738bbe8d8f088c98686c695ab06b42cd837b190d276602c81d68d8f2b5436387c3835a0dec111859b16da168c1b38bc1174a0c6c38d9331266e3404296801d0e922e8c9c381890e4d1b1e56a87c313b22d74385822317621b1a5c6d1cb0c011b1e5bf8b611156216c435888906f6324c0c88b8d193633f428086a90d8d2ec680a869f13b22b545ae82230d162ec41ff937697631c2c5d8871b0ab6157c395834f14792ec66668c650ca22ec262bc34f0e552e364e68c99270a32e24eccad516ba088c4ec87c384461c642ef837b0e1e1ce418d93310f86324c0d48b8d191e1d2439389810a5e0cbc1ee8640971b177c99887191c8a1d2439247c386f60c6c9be85df0d3e405430083fd0f8527665bf870b13b22d8443588110752315a4ecc37b06364df434f9015171a0ffc30089d926c92e3638d8b8d18f6156c2af872b069e28e25c6cb7f10d622246408d1d0ca232f25add3710b252b561118ccf0cca19ac3238b5d0d161cc4385886b111233cc5ad8ad519e22e32679c7310e163366435888919b133c635492c299b343dc362850318e12ec6398886b1112333435486c496bf0dec0d68ba50b36088c18d933117624cdc296834f16bd2ec61bd81ad044619ac18d871b17621d243944cd5803a00bc5d14ccf84462d74668866b23fd32f65c8920f21ed321e37f852d266e2d7e00e8ba296bb088c986837b16ba1c2c6438b5f18a23434398831b26860dba65dc37b19270c6c38d933700664d42643cb5d0e16088c68687310d1621ac44489bb1782191c33286c50d52342a5e0c5a10d3e0dec98083ff080a229c9c04b5d835a33c40c8870b16ba2d7c455885b1a1a321c5e04c8f91860fec2974c87993e4e1467a4bc19976321c87c8525195d2d760d68cf10e16088c6628d0d0d1621ac39e88ab11121fc442d81ad202a168434f8191013e26ec5c18cf526ca37fc23b8b5d0d521a0468590f30cca3d025aec6970d3e1b1c36284fb0c8e132430180a504960af2111c22316ba2d8e5de901b17ad2d765ae82230aba2efa5aecb5d04471a740d692fb04462d8c5e04bcf8e6234825b1cb6319a52f061118d0e976b13bc2484bb1a2e20dbc17d922484471a741118b6d17622ed41c2855d16c21c2c668935d187d2ed61bd81ad25ea0dc4050886923012ec63858b5f18a23434398934496db06b42cd93410b212d06398886a8d3b1a745a08bcf176a152c5e04b418d3a2d045de8223175e2f5c8d9852317ca4dcc8844b4184461a748d98b5d26ea2db42ae8b41175211ec455885b26412eb60c8910517612db62ae8bba96bb4be45db469d84461a745ae8cf3197a151c66c4b5d96ba343c5b1c54719dd2d7667f870b16c622ac42d8cc3199e323423d93288d3b1a745ae855d16ba15446564b5d9976152c66a469d84461a742ae8b5c8c0b177c3024b5d86361ccc3858b5f1156216c94e852306f62d7423d90f9032245c41478e470da21b741bd9337003a1c2c3b788990e4245643238135175a34025aec54b19251a766478cc50d3a1ccc3858cd108f64c9234ecb5d0d3a1a3c5b64b5d99161a445ae5389a20a16025d6c755270d2d0659c8bad16812ec66ff8bb108f62f9a9c3c1d7020e03129c2c52321f1489691282a91cf70074019840899e31ccc3988cf09a032e944518602993b1c3c2ef8e7a96ff1cc46804b5f96fe1a3c3488b5e96ff327434e8b7ea7071b6419253658bc617849b2538186f62e9434f86010c060ff411d936498eb31d49bc4c7b8d1631ea9bbc6010c12178c131518b8b421a7c05d918aa02b168434f801f017610149714c758abe158c63a4ba58dfa178c99b4ba382ae4db25cfcb9f174a4ddc5eb4b9f974640542b38b9e97472e8c2b08bb6a6f3299c51d855b14a1088e1bd8223035a42bc97a85a10d3e16f407680f3091213cc27b91351bea0ff41ff84050de21bec37f852d006a45c429482470c8a19ca97ac0e92695) (ReplayFast.packedGroup 6 0x7bc0b74c6b808a34fa633c02f1bed318e1ea803496cf2d9c5f9856118052d9e2ae8b6698c3046c0b142fb85f60aba627c68105353116019802f0e6e46348db80f7185f184c0444c2d87c2123a5f7d2c506892eb638591b2974f0bfc14045d58b3614b40d585d5176a164a2eac59b0baa163c24881ab22bd2e4638e8b4d0e012dfe01d807c96f3094c1214b678ace2fba5b2c25313d52d7e1a2812d0e012d6607280e3073d2d4e5ab855d16a52d3618e8b4c8b0301b4078858096ab2d645c0855b16dd2d3618f803495df05cc4794a5586020a024d1cc7526f22eb4661498f931e151c4d14a49817e469251ec70b1c311a76856869c9477298c51cc5a514c128a683692551e49289602e81569407167c95d49ff824a049c380498181ce03dc11048598cca1c643204207840e4aba3f6d06d050e3c923afc5a11b9117562cd858c8b0301ac077839f067d14be296858e872f1c4c6754395872a0e5a1fcc52f07f2158c2a48a608a5f32e4529855718c9143e297850f0ac61524514452f986a30b42ab8a26894f129c2a5856514a9143e512854d185d0fe663782bd8a9a28f2122cc69016a09145c882bd1a42082c2974245970e02d412283f9041628021fcc3f90a96319c5e543f98bb2195c5df8cb904b2313a122cb8707f22e4c287831b016a167c1bd870d0eba1c6c4c087250e521d7c1c2839d0c8e0d3c0c8824513fe143490681c50b4616fc27784c507ca47844368877230620642c083a5169909161228b6687f32e1c15e83f88a5f2e9c2a5856514b9143e18d8858894f29242ac8cac87f302d45e7870719a61cf440c820b0752280a15ecb87016a1d7438d89810e4a1ca41c28647069e0af41fc8a3918c10fe638383f9262a2d521fcc5d904ca2efc12c820f0be6024443b8b7915dd0af61bd831b016a167c39c88590e1a1c6c3af819116fe1d74392864713020e741c28b8716be1c1c286920d094e07142d185bf09de13141f283f90a5e1c042ea85f110ee21bc438881911120af43f683a5271230ea15ec37b0e1a1d7c0c8850f16fe1c1c93a93890579143e93a850e9457318c51d85630a9a31b2501cc450a9a28aa2b6c5610ada291a500ca010a9615945014a0196ca15645004ba7996a15645274b55974e15242b18a0c947331ac52e8549147127fe5aa8a030a9227fa5aac5630a9a2d52635c5630a9a31aa630ccb5149e155c6304c63996e29442ab8c62947728ec2a48a5e940f2dbc5ba854d140d08c6118832488d711cc23591d8923f05cc48f4c69842202d2625c715265d312638e863c979b1cc46684b7b84b24c2215ecc490d520af23f6cc4b16f62e1c3f6825917992f9e357884497bb1c64253485986f606b41b7839b073a2162253c75d0cd21c92122c733048a1c645b884a7199909162bb80b50e1a167c1bd875f03221ccc3838b7119722f9c292885b0b062f74122485986f64df405a81ad266e083c01280fb091216c471045118a464c8a253c6490d5231a2111c5110a1203ea05ac8590446129c05a8c7b1a0d323e1f28470894f129c42c82231c764ae2643c73126a931367dc85f292fb17944be485990b231346864c678d1a1cc43838c66989b2164626868d0e621c1c6628b8318cf1dbc8bf887118cd313642c8bd897bb09545884859894e15743828b7119a22efc9819314894f129c05a82231a351fc639e87f1189a39a2253c0b517260c6c05a8d21016a321c5ee8b8f0e0e2f3c45291830e7a1fc41bd8be91a0609642538cab0b4221640c882451bfd21665c79171051e21625eec0b517ba323c5c94bdd8dfe2f72647c0b5179e2e3c1bd81ad22e20a3c3838be904b243f23f5c7eb10212e3e34d868d171d321e05a8cd298f733042a58cdc98d31a6c383888c98cf09646f685310655313e38a90fe989b0a3c15b4c398aca152c52b4b4ba2ee14ca05ad30d016a088c5a58d0516fa1a443988c4f17a61c2c70e910e969702d45a58d0c894f1cc42534b6d81ba218c2d44b4ba61a02d44c0838516952d7e1bd802f26c52d2e628868d0e621c1c8874ad584b22b5205ad30d01692bc68cf8ede95ab4c2c5a2485984b20ada253c47b094d02d61118b8701690af6578865b0d89091623b87070e7a1fc415e80a521e622444338ded0d020f945a59142816b216411180b516fe09140c88ce919f2273442d88ab11171c2c5f04859848a1c1c0c880b516fe21645bf934490b331344458c46848b02d41bd870d06361c6c3af417d8bb21a1205ac0b50b3606b41bd8bdd0de21bfc296933722e2216400e8529270e0d3c6fc8344816b02d42cd81ad04460dec5af86ff0a564cdc00e840d15aa05f497a85bd16da44d20bec37b035a2d7c37f9171051e02d4111925b02fa332c2ad854718d105f62cd81ad0b2211dc8a840b5816a166c0d6822306f62f7437886ff0a564df499b917106de216400e80250a520bec9c3840f048a4bd424b85bd069e13cc1a2817d08d909162cd81ad048a16425eec59b035a0dec720859325ea4dc242cc59b035a21625c3c68b170d02d605a82231763332c2a38ce8974b094c5934b6d8de21d2415dc34f0e5102d611180b50d1a2e1a05ac37b035a2d7c37f836f22e20bec56a86f10b362db429680b5051e4cdc012937d174a2ec474b8507069e122439587291c42191c3a4913509920f9405282bb0e162e445e0c73122b5)) (q (ReplayFast.packedGroup 6 0x378a381c7031bc205943d89165259e1e04888807d1d7e03fc6c784b11be51c0e381810309a63ea403e91650ef605948e48d25167d33863818d231aae357469d84d302ca1ec49678b3e97a7063c74184671d252f0e28a820b02e24d64387870d0e06060c0c08bb3178a2f2454485310ac205047418ba11d2634bc6a68ce108c63a1474584d3020601f43bd91c9167f175c20e4b21a0362f0a56fcadf17a6095459f4acf959e2c845be532b84ae2832873c2cd04c935de36e832494b31c3c386867493eb1c3c5838cb104ae2eca4d1d1c910a114564fa9359134615942b5817914b235dc660851521cd385e12a8b3a8a2b04340488a1b0e1a084428a83531d26361423484611c233a2c3ab8e8499831c3c6608b0904ae2eda6bbc10d012235dc70b4a5993ea4d644d185650ad605e43868d4d06a6439c1088cae934705e40ba870f0e1a4d8c995936513462c3c5de8cc904ae4df41068e1114b20eec70b8d531a82099402f8269006608e48e6840e9c2f476475880531c1d38463868bbd0e1e332458782571aee35341dd8d489aef286c7588d771c3e11a42308e170eae38429bec70d06a637449178d4ca6571c3c38682110a2a0d4c2988d4d161e2ef46648eb126554d8e9be93628a2b1c3410883531d263a0c6a6820f0a2929667498e831a9a083428a49f58e1a27d452f4a0d8d2617dc43b87fd270645724faca0d14b227d412b935927031a4c6264a598e1e2962241c48322214d4634d9350a6fb1c342b2813f027a2a3a873d0e719861594552813b17654de62418080a6ef170428c5375a3922072894c4d3225244429b9c4b1081d4dc625d8df29b1336542318d8892630404888849d12612f7e387870d17be050c55c45d78d26175c8a64ce19d2611647414cdd8e1e1c343818caf19c633742988693260633829b7c1031c41330e3868cc2955b1c3c5568bc497831a345e04cc397921c3465b814315612ad655a814319854dae3878bf0a6cb1c342af813f17ad4d8e3868bbd14a204ec555535d955604fc5474aad82862ab29acc70f0e1a4d6458b865716294d66387870d0cc2196c67353558aca29624fac70d13ea2c1c2b28b16a1cf28344f48143148d30d602490e6952b30d45cc814315293ace29c85371d6528ee51d8a68a6a71c741a44b5f8e6a443a0fac341068a07d45af816ea6a30964626534b85460dca9a1c25718994d063508602a653043410d4d0589ee3412992c70f072213043509112a6473cc4838828320bd408e0ed81df20454c86019802b004a00741bd937aa637165c2cf81b2a45b0f24240922d07e104160268104a4bb13dc92e4a0b8e121c2c50553158d3e1822986c3bb018d26c601f83c9093e26c407f807ea6170bf4157530989ce10aa981c65717814c0600f808c9a273db47b18f6f09c2089c1e384331d2d2cb621983c7045a138474b4b27964e344c594864916592b4e5948ae304b22b4a44ec25304aa2f7a364c89d0d912c9e33086570c9e2c9a689c65b0ca6344a97ec03d00f94bd608f8162a5d708f46f452d9823e0682962c17102dd4b0e2bb81b28f5b06dc3d652b988ae4a52957c3cd09b2106294ec03900f949d627293529f63135c2708fb0a4b720943c7525580a209a413186a10c01238639287490e9a2384188522f821a07a41105225822211a428d8f4f0a261394265520f8bbe1994301520d821e4a3a8ffc1e926b131b60948c6ca3f3013c0ab51f1821a08828f0c4ed07b610b28e3c2f726b6449a8ddc3d5176931368dd86d1189946ee8dd872084d7017c2d5826a87c71bec2c7859307c62ed2503c4ef091d28065008a0690bf16a40d091d510bd470602f8c629cc312bc73051b78eba1c923f6c7ed213d46ce035936b025200d28cfc2a10169461e0f3809f022a47e28c1c1e703610e460ea8390a30307ac8e05177839606ca29ec0610a7945be0f1853718c1456e26f9238a287134c29c9238a26b1ea48d7814aa22313641e684169acf112c24f8d66a21304a41a8479f80761e7a1d5c3b307561d6a694c1e31a51439e1e384330a620fba4c7c98f137542be1bd836ea15b13841138e96913b2274390506780da01ac37e86ef06893f16037806d00d61c7467886fd069121662ef806f00da21624dac3471312151c4da4fb985fa44449214fa989a63ea23afc0bf0ebd05f6346817c9e831a8c8e34ef58d1a478275ac45d1d693a560838e948a5f166c2974cd98d423362774c70b25b137e60908df8988b1ce462242bb8e361d7415d43dd87ba45ba603c06323e1131e0858c06898b131c3aa84c49d8f011c21f83c70bda14c41f94e978c2e2c6c0e74e21888e00fc03e4e1d812e3f1270cc051230d37fe3fb927886130c2418380fa9bef013c0454df5828649e26f6c05d081134fe15083709a0b0bdc7634ca98d161a546544d0185c20b7c18382ae99ff027405184ca99fb1bc4379813280430dec04f80a101d203ac6a88020820b04140624cf78dfa1bbc1a146358c6a1c02679c5230a650e7e0fc839e99e31c743204cd98bc6097c3014cd5824e075a123c247055d333e072922e997b079c8c64cbb835605340eb4cad806a06a49b54c79a5fa4cba1cbcc79072d0ade14982b696b307ac5ac82209937027c050917098c7028c6314c999b361642649c0df01d60c2a63dc0e101e20c2a297c1ab0a5d31d62de859098db) (q (ReplayFast.packedGroup 6 0x279c2a489e88d072b5c5638af28cf74c8c14482851e2d1656698878a8aff043c205c05301190e263478c86870f0e1c2a5855d13290e1e4bf8551130502b6056866111f6152c47f429388f61a3c341857e815b02b4149898c852f03b407480a3013e31d2056c0ad01da00b414b842c86ff0b9c60342978c8e240438c864718ae0a4c9b3429585663f2a149c0ad01da00b44f0916b17ba10b2148c70b221d0676351910c832b1bcc37e863a83271a5c88740ad881603ac06f80ad032606740ca83112341065648a819301be03ac185828900c2028c04e809300320284015809f04c606548299059204e415c7c8905105020ccc19784d9079a110c07f860b2002415420c81db05ce1dd20cec91505121c6c0c980eb01be0064050802b013e191c3a68727069e0674148830b04c606548139051065e0d6c82a42918e36191c3a68727069e03a406f8290833b03a406f819d05230e0410c419d8512018407580df014602740498019014200ac04f830b04c6065481390571f22414482c8333065e13641e680ff00724004993905512a2076c08f891b05ce0a448e2419581d6037c00c802b0616098c0af41938c8e24020afc28705124122056c0ad02be0dfc0c989c912a9064e48789d70e62102c144868b10ae24f20afc963015a243c4eb840b050e018407580df0146027404980a10056027c0c9932712aa057c1858923052641a484590891f3e421c140844309b20f3407f8389070e182c90c415f81d6037c188838102bd064e05680eb01d2028404f8d5082bf027405082dd0d422712056c40b121e0a2414380eb01be0064050802b013e02b44aa815f264e26a4185826320920cbc829415f813e4bea056c90f13ae102c144828701d600ac32380ad0502256c4e240ad91d6102c2ca815f032602b404e80290142027c8148f93208e06f45108fcc8327028c04e8029013e413c7ce9033037a28847ea415f813a00a404f8f9b206241340de8a211fa502b633d840b0b2a027404f8647088602b47ca8f811af60d6c7cc83ad16be258a056c3cd09b21a0414b8293052a018407480930052027c07f8039032640dc8159025032a0674056878b0efe1dac94e815f02e205bc7ff41958146027c24c849d1f8240d454a85fb19e2373a0c9c193032a47122cac0610146027404980a1013e41e47cb902d20ee41ac07f80390326065426c83cd052a0a5c8e2440b93322684205864713961c6c8db86470b2a240407680eb0d6a03a406f8975114e168410f48a78d3e229a4bac02b01d60a0407680df0a3226e44d989750a023cb24dcc9c113723c72453c8a707fe33fa4e4c31b19352706307860d20dd26e63088f52934326644d049a98142027c18d8372934303ac06f8647062224044e549998816191c4adcaad151525063798e88915b165c2c9440b8816191c4e285958e36037c00c8c5723b1102e20589d11392193448a440b8b2a2cfc205860b1536028c55688ad12823d542a088ff0cb626624a0c09f12b61a047ad89411e19256e050809f17323c1a456c90b0cb627022cac8ad0146027c32389a912b616442ca874b0de21bec320832f0e4e26364d089b90a8e26324adc95b1353028c04f86470b2e164c37886fb155a18ea205c8ad01da03a4051809f0c8e102c59f85bd0b2e164c37886fb24ba18ea205c40b115a03b407586470e3a0ce492f440b8c162a6c051802d0032027c3238ef31e063bfc2bd84df079a102c23f8837242e10642178435081a3bea205cf0301463bfc04f8ef30af6027476d802d0032126424e849f1e023bec5d0840b164226a25d0c0a31dfe027476d80ed01be00b400c8499093e3bec2058bdd0a3122b645689c492b703b407485bc9283047c6ef48ad813e0284993864712022e8400c802b04d2028404f89c912b624544a0825711592e8607580df06223c9a456cf0506b63c3a3e8c8ad0fa23b425ccc11f1bbe3c8a4e2d17313892c86051809f0b2203b406f802d0032165c2cc8519081e11ba54dca9b1642275a59fc0ed01d216fa590c0a11e42028c7a586811ea62ab607680eb0d6d2a6e04e80eb01be0064050802b0c8e24041348a9b06220b5a54dcc931e512a560168019081d2a2634f8e3894f71a7c30049f585be0b8491984fc8cbb19749a1492f85be042406148e38e1e439a3bbc70f1cc630047334137826e1c343bb8b2117651dde9ac87770a621c3c38688e319ce2c5c12b870f0e1a283467348e3826e157466e47778e1e1c343bb8cb68e071a646264515820639ba13ad2410c79051608d81648273089c1418274826f145409c81831a5e04dc1059359125e14c40a18aad14f6095c8ae41419992095c5874139826e14541058213040605c49ac8cc30282063449785310ac2050c09c8145155a2a6c53d88e30e06095c699915c925f04dc28a820b19864d643878777996227d49c041418a2a08541058a9526b204d437186eb06860d140c78141070a09bc0388b0713ea0e943bb828a828314541058cc3026e4d6409a85310ac2050c5e98a9a826f2f0c28a820b0426080c10a817126b204d4387870d17662f145e4892f17322a242988561028204dc5d08bd3031a1c0c699869315874c7493547038e1e1b9c371870d0e06354c6eb816522ca1e0403e810301fe3a9c6c48e630a164c3456190c48e0711642318ce10e06376c75781650206) (ReplayFast.packedGroup 6 0x10e41738f5d0a8234a419ed16722210b9e06a8d711ada04a4096833d06723dac7dc8dac81af0354171802f01ae0abc7b282e71c65035e01482e300460354018801b005e35c46b6936101ae0a041b1c62f0c69035e018835501aa0b8c08c80e3025a14b40988f5d07a23d7c7b886bb0c1618dc7b787d10b7e3dd206ac2e31ec60bb47bc86b71ec60b947b282e3005e0abc1768f7909e23dc427a8f6f079a13dc7ba80230f923dcc1728f651ece0bac7b580db01ae035408c8031003600a41aa936106d60d8c7af857b1da21edc3de92170af225a47b68afd1ec2089c3b5803d1db2371421c8c008f930bb47bc80e309d61f22198c1e506623daa419c1e303be3d747af812901c633040b7461d80c201bc2e184d51d4e35c46b68833108622cc5eb849901460f6c27685d10aee10b4491861d003625d62968b90924701842e18ea701c648745b6877f0a6e38849628f5c8a7b135c27d8f71138a2f5c34083c912e908fe019842d23c2248c21484cf09e63dc47bc8f7501363bfc7b1823f1eca1a0429e846108b23b647b68ea50b860f244ba88b28a7b08fc7b282e9046e3d847ba8ea71eee003c76c8289007a14f46afc1e303ca357a77fc4f31eea133c69d842f08c2116476c8f6d1d4a170c1e4803f1166309442282830d5e3d8424082390d023d9277dc45d1a793bce3368b271eed3b2618e93352679378626b84e109ba3dcc7b78f71014611f26d6c2e71ec9356e26b82ef243931d67b581e11eba07747af812901c6060c0b74c4f85e236b25ebcea709f63dc44e284d10a092cb627a80e305ee337400c80ad09263dda447c2f723f9188630584130d4e003c76c811701c635c46b68f630c7e0bb444782831ed23d848968ec907760b3c15f82cb01f23d942e7822d0442146c0c184631eba3db429c8279242a1882447cf630c163da48968ec905e20ac47b2888f165a1a047b68a951ee11f5e3eb91db259e1dec20c80070101226e44d81e51ed62f5c6ad489b887a3a9c270806705d2026406e88330f3645943bd92cf1136313c30b8f63222e3d8401e807f1bc23d742a0867b1a51313e04c82e909c2226c0338ea724fe46a43cd92cf087a486c7408f5d1bc222bc7b1489b80ce3a9c3cd92cf10661dec21e80e31ae2182c90d889b1d02001c7ae807d02e205bc18f812d18ea32747518f60921f0ba4627434d8c163bcc7b182f306220c3c1be890f0d4219b41a68f689de7182c30b8f7909ee449a76dd1a91ba53aee7108f6c9d4f040c7534eb38862352a757c5391eb936b615f8dac8a7b114c29e4ea7801e3b62745c62b050114f626a853c902f1f1440b83a89d131ec4967841c9d070bbc71940e381c603d47b4912b1ecd16b629a915b0b5a218e431882c9d03150420e4e3f857e0c3a71ec2f51ecd38e6306844326f210726f1c0ad1bc638ce5568f6a9bc70bbc7b38f79022e13ac9204de1a22e31d47b04ddb822619e26dac4d10792120258ac28111c30bcc7b3400f962a003c0868f69031a4a2c7b383bb066a23841a94d1388be4c0488c4b5f8d7e3dca58acf63001e3ddc0868b5f1ef23d9c58a826d012247647b08053050a1afc689845f1ee52d7e7b382f7021a2e64188400f801e3dbc5af8b1b1ef1003e230800e9b1310bc226842707a63db258dcf691bf63d9a007c10d163500360f08063001648749229251001e09e2005c00b001a49926bdc2e305e63d8c1168279236a48226afcf5d06723daa69dc6bf1eed34ce8d8807e9a633dc48f08f6e9a5f0cc47b44d258022004c0b191b504e5348e416882f22ca46a40b1800f04e53386416916502cd3376034810f01f5330e04c82e7243933060c18f68993734147b347c985ca3d9c3e48f649927045c7b34c8785ee3d9a63ac2831ed20ccc7b14c5787b23a02626caf31ed1300620c86111eed2f5e1d68f689793135c7bc4b5f9ece2c546e28f6d09c22d7c91c882f235209b47b08bc917a70bcc5d04bc99ec60bb430b822704f12f0e234809097434a6c5ccc3bb1ed12d7e29c8f5d167f07a40da4b21820601fa58dc091162b06347b44af386663d7256bc3331ed12ab61978f689537116c20546438132190a54ac4a924e928862c4917493cb20ec7b849e188823b624ebc9d71eee0a147b08d5f1ed1275e4eb842f1b8a3db423084691ede3ec430b83c7163622ba4ebc10f012206147b446218c2e0f1c270841e833f4824963819e8c37188430d496788b2259a4e8d00105663dea4e5cc3d1532050c5ce49c5938a3fcc24f8f72938b128424d8f7093830f1c73a49b98e1e150a1bfc09906fd26ce0e6897e93533b5475b86171c79268629c81369333017c207498d8e1a2632449c0ff1125265638683531b0926361a98e8293071c3495a497f80aa05624adc0590e1e256a4bac8450d5e12024b1c05d02b1256e1ea93728b571c3c00e85aa922b04dc0a0c70d028224542a38551177924560a0870d122a33020a0c70f0e1a0504660854b1a0e095c59141418e1e1c342a38551028125565858b290a962c5249ecddb1b6a3acc09b492389ea10b248dc91b0c1e184475d491b9c7e183471949158a962f5a487d125222e0b7a47fc70d06a6353247dc4af25dd23ae02c936a8cf7004420b45bb8b76419483f82831e7916ee2dd8287050a3c4a2ddd04b05123c6214bc5bb052e03ea0afd3230cf6057c788477593ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c0b740039eba3a7c7b382f31ec60a1c17b8f790c1e0bc47b2908323b61dec3e991651d4e3dcc067924700060204217844d252a3db2009c0e301fa3a9c7b980ad1ece223c7bc847d01f63dbc272800d079a3dc2006c4431ce9002e08b888e800b00c40028f6f00263d7c00584cf09be13647ba8f710b120f42005c029004600347bc800b19363dd2006c00d00163dd47b3822f00ea3d7406b8f6301ba03540028f6f0c2e06ba006c22f01ae3d8c0028f6f00ea3d7406a827704e23de430b800d1c7a3daa13bc22f01ae3d8c0028f6f00ea3d7408c80cf1ece0bdc17881691ef23d943d786171db509c611780751eba035408c830305fa3dac7b281e10a75073e8d18dd281af238411781cf000a3dbc03a8f5d0232003c76c843d01ae182c20e882d22ca47d4719422f800a3dbc03a8eae839f002c7ba80230052125c7b940dd804600a407180fd1d4e03ec2748f728017002c7b1802f01ba3d9c17981cf0c160a0206ec0051ede046403a8f5d03c6150406a89a52489002e7b380051ede03747bc8617045e01d47ae81e30a82035408c81cf00164912117c0051ede01d47ae811905e23d9414f8d28835f00347b58f69075a4a6a06ecf6700ea3d740f180051ede150406a811905ee16bc92280131ebe00c4017809901363d947b884f1055e06bc1e840139ece004c7bc80230052038c17b85af1c16004c7bc80751eba076c04b80051ede018c06a84cf09e213dc275879b1ee23dd47b992cf079a150421c841680273d9c00980051ede03747b1861700ea3d741788f650a7235ea009c0051ede138406e8f630c2e01d40c88f5d03b6025c03180d50232008c01480e31ad635bc18f81330a3e073c93f879b180e491413b91a9259e15042a282791eea3d9c0098227045e14fc20c87d91ee601e421d828c839f00147b780751eba0464011802901c603f475380fb1ee613a42728f751bbe3dc206ec02f162a2ab403a819119fa03747538f731ece0bcc6c3831f2541037606e8f770c4a00147b78f7909c201d47ae809703b6046406a8539248903760c880051ede01d4011802901c6191c0e7830101ba133c269833d01f5037603a80050322191c0e783010b5e18bc7ae81db012e3dbc03180d5023200c400d80230052038c6b88d6d01ba45946948f7509ee25d42df41cf99fa065431d86fb026506962738f728257039c8b5400580ea3d7406a8119000a133c27984ed09ce3dd47b88f7303c6026c753853724890016018916b000a3d8c7b3802f01c604ac17981a4800b09c476c81cf22ca1e043d791a9000a3d9c069812a84e3117c7b98f6702562cb45e44005885e01d406a8005050e3ddc22e84591d3e3aec7b9400580fe001413841cf839e03640958f66839f01d47ae8119248e003c74f8ed8825701d47ae806301aa046401881cf05ee0bcc17a82f11ef23d8c7b58f6503c20264095921d1d4e3dcc8b5845d1eee183c6e991a908be1ebc76c8e9f1b7d0a7e8da8dd2839f008c01480e31c1506966f08f790c6e0a02095d2511852374a03ac57900ea321c7bc40758c5a15e40948f5f012e04b409580d51ae235b47b382f105e63d947b181a50f9e01d4305908313ae3b641438f77039e45847b741cf9ec6019427092bd1d4e18847b94075834a1f3c2bc8f6705e63d8c03281291ebe0bd47b582f11eca0d6c116812b06ea18b404b80d50f7a4af414f8f6f0c2e073c4eb8f691db201d40c18a1e853f15e407c8031085906960948f5f0af23d9c17a8f6b05e23d941ad82f31ec608b431680f901aa0464018922923aa0a7c0d28681108518b62bc80f902523d7c011802903ba3dac7568f668c37365c7b445798af234bc7b5457982523d7c0958119005e0e142bc87b70f72186c27b84f10f923dd230dc7b70f7215e42d781291ebe0e1456b8f63025a04ac014802f1ae235b435d860b0c5a186c7b78f770fce18e40ee80d5023200c41ad8643034a1364421c57707a23dc23f3c0e3050e3d9c66e8ed88d771aec2bc47c99ee23b441ad86388f6f15e42d781291ebe077456b8f6300ca025c096812b01aa35c46b680dd0f6e134c2688f6f1ee218b48f047b78af204a47af81dd012e035456b8f6300ca16bc06e80290046038c26780fb0f6e3dd47b9853f1ecd1ede26a833c8b5f008c01480e301fa3a9c07d84eb1ee515e60948f5f15ae3d8c011802901c63de42bc80fd1d4e03ec7b984e709d213947b78f751ee215ec29a85ae8c7318e47b245afa05e218c2d745799ef21edc0948f5f012e03540ee8ad71ec601943de879b0af249fc8d480310f923dd43f386170c1e3dbc7bb91e108523bec7b884591ee615ec4b48f6c8fcf0e1456b8f63025604a401786391ba63d923e4c7bd0062351c7b78ad71ec6185c03281291ebe025c06a81dd24fe46a41c2802f1ba6490c7b247bd89c2137469847b78e3a182c7bc81291ebe07741c28ad71ec60194096812b01aa006c0178d711ada1c042ef86391eca0dd4116835b0f6e2afc14f82b10d023dc43de864304ce3d8412a8c208f7b00c4011802901c6133c26b84e109223dcc7b785071a791ede04b80d502321f9c91487b9257a069427084dd0aee3dbc8ba8f708c730abc91d82a88c6b18c431c8700867b324c7b940d7805e0a0206ac0d501ae3a0c7bc42e7867a05a206bc11901ae13ac27a84f709e23dcc7b78f751ee2) (ReplayFast.packedGroup 6 0x29f453b40039ece044c0014013885e20ea007c4e50349000e7b380031eee031c0688f73001e3d8c179862b045d003e0688f731ece031c03780e301ae003c26b84d11ef23dc417b80a301f5003e07e80d51eca0b9404c800f1db203447b98ea71ece004c03081ce81fb3da47b38d4f18e9035e06a8f65045a0b940078ed91ed203447b98ea71ece031c03080f9099e13cc27684f51eea3dc47bc80d70662078c7ae40d7813249fc3f4827681ab003c76c80d505060cf206ac0d11ee63a9c7b380c700de004c0718f6901ae13f406a84cf09e613b427a8f611eea3dc47bc8227013648dc17691a9032a149a06bcf6901a23dcc7538f67018e01bc00980031eee003c76c806101c63d9404c82e5210649448d480fd01ae03ec26784f324fe3dd40cac331240e3d7206bcf650146241c06b8f7081fb3d9404c8ea7001e3b6403082f705ea3de47b58c751ab5035e3118f790d02242a06ac29f1ecd03467b380e300063ddc06384e701aa3d8c068806f09fa3d94116845d16363de4009830d0562374c3e79229121e279206ac2f30c5647a2068c0031eee031c273845d16363de4071806f09fa3d9406a8eb50932004c06b84ad09723dc47b684dd0d020f2424081af106d031e5cc82db00063ddc06381951ede003c76c80d11ee206947b684371ede000c7bb8195018e03447b881a51eda0f1c58d8f79033603f20d2c46305a9066e7b78003018e2c6c7bc84e11eee0654009800f1db2038c6b88d6d0506186c1868f611ed23dac16782cb0b9e146c110846303063db47ae8539078e078420f91671ea103467b78b1b1ef2138400983cd01a21064414922906220c3417882b11eca08b448740fd89c23a5c856822d1ec2313c7b240d1801e2782063c1951ede004c0718f73034a3dc40638f65014213f49208f6304ba01ac7ae800f1db203f403b82eb01a103f60f080d0818f3dbc009800f1db23dcc0d28f71267620bc8d480c71ba63d8a063c0c7051e3dbc009800f1db23dcc0d28f71267620a4357819500063ddc07180fd248239a47bc809f05d21a044588f5f00ee066c4a840c7834a3dc47b78f73018e0b6e9478f62818f004c0078ed9267620a4914822d05ca01dc0638f691ef231d448782f525b506967b78f7309a6003c76c8ea7032a018407180a324823d8c5cc825d1eca0c440638f6905ea3de47b58c750349097607191ef09f906be9288dd2834b330c92888ae832b03e45d040d79ae235b41de8f6881a30ec47b5401380263d8c30580031eee2e640638f790c2e3dbc0688e5d01ae3dcc75a85b909ce0c3406a8dc881af2e648aa80031eee2e640638f7900263d8c30b8f6f0c16034472e8f71001e3b647b280d7232a3db206bc68109f6137401f8447138a48b42f5866e81a310bc0098f6300063ddc5cc80c71ef20bb422e84591ee63db406880e300de13f47b2860b23c23dcc26b8ea7001e3b640718f71138a14f41e486810b82120441b82210efe05c471040d189e613b47ba8f71013611647b6842f001e3b64419861c80eb0a0c113803d164209743e5878280531aa459840138c160bcc88b912500263dcc6c3830f06fa0b7c35091891de5004e30580031eee44947b280e30d623de417991e900523dbc0078ed911360d347ba4003801e3b6405680030c160eb40098f63035e445c2a28f61007a00a47b7860d08863de403f84f109ee1dec7b88f75239244447b4854115e500a6179822f0349004e00180ad01c6183c3088f791ede001617b82da8007003c76c800300da3d8c14380051209003609c803d1a6500167b48003000a03c496640058c8e3f12001c00f1db2000c1438bd31ec5000e06b8f79015a003c76c80e3000a3d8c03a84fd01f63d94001908323b61dec014800f08aa3b62002c42b01ae3de4056864701c64904267847d1ede06540028f7309ca13a46f18f711eea003c76c83cd001a20b4970809b08860bcc6af921b00260ce4068929a800b003c76c8443015a00146b88d6d1d4e14fc7b082370e3a315c7b6823f007e4b3c3c28b2088fb0bcc05680e30a7510ae05680e308563d8c0d782f3222e3d842a2853f1ede11f41178f728a8b003c76c8ad70025090612082808a7f003c76c8443007a133c6f2807f1ee21dec27791c91eea3a04626442b81ae3de4056800f1db2038c176807509fa03ec7b280032106476c3bd853f1ede1384215453f801e3b646c4800f1db200a6041817100523a7a03ac2ed015a003c76c80e301f2133c03a842b1ede14ee23e8b5e8857110c3b94075801e3b6403a8012875b003c76c828705123d8c88b8f60871f014c8ec43758222344a19ecf671ec20a7e1788e3e84ef0c3c158890e84e311843158e71085508fe2698431182108be11784f51ef234ec11f8e8a845f044c07191e8835f038c3f140fd860218948f440dd87a6259a06bcdfb1ed1035628b859d0a3503467b583a1071d004e0568f671d4e3dcc0718071000611f47b78f5d0a723a7c7ae80ad1ece3a9c7b980e300e2000c23e8f6f0886034c06780d100263dd429f84e900da3d8c3f386111a4a348c20c40139d3e3d740568f671d4e3dcc0718071000611f47b7844301a6033c67080131d0201b43088f6280073b647b380d3000a038c17b82f305e23de47b18f650c1e0a1c84180031ede110c3eb817102de3a7a001ced9000601d66608029800a)) (q (ReplayFast.packedGroup 6 0xffc1fd810f0cfa445c23c862f08fa0b3417989b900d230541dd8215076226bc2be81f91efe40745c8849d070e25e21b1cb4708b6447c2178051137208dc03485e51fee43a476781750a72051413487b107f617fc1ff92cf222243b40518c63063e0d8c5458f2f0501179622d842f046e014403485e50f7e0a0407580e501f247640b8826907f60ffc8e5849102322eec858437f83c20dfa5ddcbe50f624b3c29c911121691796217860b17762f4c3d892cf0bc92f4e23c862f168e01444dc823700d22f4c758817104d2300429c8144980337046038fc697cb14e40b24bd38a7248225ddc4790c5e09fc3058b4708b610bc02889b9046e01a475c8ff1021a4a2c0ba826907f617fc1ff8c01180e411424781db15521ec496790e309a2046c0ba806917ca14dc5e9448f814613c4247831f17752f9608d817500d2438c5f28bd3a1d613dc92e81ed1bfa2f4c0808fb297cb05d45f24c0787f6027c8e58131172130061ff83fb02ea3ae438e815d01422e6418f91cb1722438c1a1813109a23514822902321d614dc5f2c57b0b86203a5e9c5e52126436c87184d106fd17962698be488f31c7422d805115162f4c31d84790d4617942074be58a7210725ebd1cb04d12f4e5e9854297ab0144134454380a2150a5e9ca8b08b646e258acd8701f22c525e4c1ed0ba52f1e6b989630c0d0b9602b826885371cd4615422d845a0b9414d4bc39e621afc7964bc18e16050c1da4bbb80da00d4140852d19390d8e2788a55242614b41b14ba18cce2a2a5ccc4f109212e3e0508eee96ef025c5bb4b8d8a6e226a5abc5a518dd2d161bb836c95cb15842ae8b5695ab2b54572825504ae2d125afcbcb0a962efa14ac29500052c86186909a962b045c28d4ac193a2309c88846f38de61bf431e4abd817e1a8c9714ab1971e2e243488d16953b0e045588aab157a152454e4abd87022e34551837915221cd45478ab115821c5c55e928915721a4c5af4ac187022ac45558521151e0de454883170e6a1c2c5608ab90d262c848814ac187022ac45558521151e0de454883170e6a1c2c5608b1522052b061c08b8d15464a2455e85dd15812e361c08a8f06f22a4439a870b06fa2a6434a934496bf2c6c53f423184ae196c1184b2d89e2484a590c3810bb22b0258dc65b0ee52c563458ac095e71c1c5e04ad78e0a3fba556d11f24492a4e086825a8cab1c4c32a872094fb199c9494a778bbe06ba533c27f0691292600b802300d22922530c6930ee5297e66c8b8c9497017c69a4a4982b2063a509c0ff22c504460888bc293db27b49ae813d02762ef24f6ca5113da050c509479b8dfa1e6a519c68b19150c7e37e831f171928ae30384590c05287e3498a429423127444949e58d2e1b123e5c1150f9512e618f84b893c3137c74042b78d220ada4ebc1ed1af1175601785d4848b17ac12249d189b249c24e2c49b1b69223e229888e88fb0d3c23e49c189a63aca4c2c0ff253925d60c0922e92cf0bd48c0495189ca3982491c17522dd00b629a915a804300b401043978e3e0e5a29dc1cd0a7514f60e1853c921f07bc8d3410b82164dc2190c0691c31092619082488d971ccc365490b86f632b2483c37d1a011b5e38486d68bab006c2ea4021803200822b6c56d1455162e2c592e6901f203c63048e190764a5426448b1820e37ca457d2111dda3c6a1dbc107076d226e0ed92f4884f4dfc21342d589ca0b52447c03d05122c82433c4351381218e3788e529087210c220843908663d12421c843089611147a64843a1ba11447a148378b3a1a7c28683ff098520ce23484671c0120be05a87e78d46442a3e4cbbb178e1f242a38bd48fc717ac336427985da09e23ecc2bb02dd1f263e48be517762f1c15d854d14211f5e75087208fa71a8c71847cf8d2e1dba1b4c70f06d11f2e27580d68f932eec2a58bc68f7b19a44d345999a3e1aa4690448b8b321a7c24583fd09951a7665c856514c115b634e85550ad91a7634e85590aca317234eca310a9628ca1b3c69d06ce317c5258557195d1ee6089822082b74c140ad47b7a60a35523cfc257260a3b7a3cdc343068a0bfc12047838e0a4a1a3b9c2570be51aee02283ef24b602aa2f9c70b11221cf443387fd1aee17ca32fc2571599192e09d813f152508c618b82308c870ffc98a46398c961c4c91f462d93a2401a310c02f006639ec544840c8c3b1d848f3461b90521df420b80d300f917c614485ed010226141f945bf823a1e7a2dcc4db1d3116be07b90a88af31dbc36a85f08ad718042f092e28a8b1a643478d188a7f048c0d9453d8246079c0d9453b820e149e02a80c2818f197c06344dd80a2023a25cd2fb1cd20e4c0949125069111f638d872a885705b418d9262851719848cd8da105150ef636a90fe875b016c028818e874f1a4c32e434d874e2e8c362433d8062007c0a842cb8dc20b2c2b2856b195d0cc6051806d06024bfa175c4e5095e1092174c0a309de3b0a165c6e10596338a16dc50d22750b2e370855f196d0a7e3498d0884ef079c994422f845e299c528854714bd097612e8fbf02f23be212ec17702ea3b9a117c22f1872292a117c55d214507e637886ff0685073e15a8793064906be3508606834b047c648419b84ae2c920cac1f90b7903f635180b481c71a8c52440d786063b2a06ac4b1267d03460919176818f) (q (ReplayFast.packedGroup 6 0x25941a3834f12024b5c321897725da274a28fc901126601a40138017004a098c28f85fb181d147e35088c9062a0d1c1a789010e1e3c7c380860107ca147c4c48939133a148442787fd0656050c473820b131d14864c48f1f00de01a44964315868e0d3c49c890113121c3c78f806f00d2005c01283150dfa259c4ce824b04c6148419286a10ff6180442683e5125b14cc4da814308e62a742e748c980da01ac464838506920c5437e892d12ce092c19287fd113e195449b496780da01a40af934118f524de49989870a96266a496c92b0a9624b2464c9651266232449b91850ca923264b283a310221fd44b280f101c201b4034866106223cc483888c905060c92499c9010e3a24cc333924e92670d1c499834f12ca259c4e189030cc24cbc38a899692cf24441a38933069e25944b3893904ae0e8c408896f90de1fd46bb8ede92cf01b403480f101c20c44012801704d224440af864712ca244449986930cba312c49649338e3a24041a3834f00de01b4035838526a63f1437e86470cce19143538933121a240c4b388fc926701b438e806f00d60e149a986fd0c8a1a9c4808fc50cce191c1a3834f12de24e4499892d12cf1a4c4b3496f80da1c74037806b070a4d4c37e86450d4e0d1c4808fc50cce191c1a7901f12de274c32e89be92df1b14444886f24ee270c4cb89678e2a1f5a480c17312dd2326036806b062a1b4c63c4867870202fc35182e08fa30e043508a028b03033c03e43478fa2219c46385810f7e0d1a433c7d10b0215744dd87bf0a9623223dfc06b0f7d16062c087d100d626744678a49041626d23e8c06b00d2008c00b817102ae09723dfc20b14911606036806b10c6419c99885808daf09a4514467d80ba2762318c3ff14f518be36b83270db21b7c72745ff809e02322c2cacf15bd123e53a92210b3a1db21f9c681213109c604f9190825704ac906827112020fca095c18d04e2269c014812b04e2063430283dd213d0fce10a884087bb0f7432b8a8287bb2a04541865b15fd04ae029845b011a0f4c22d812a805300a454943878942011421883c7047e4dd41f8437f83c6150467089e0866b025404d8f8a851716142778c2c84ff3a240b14029968e00a2137cd0719ce151c664416789c21072014c1670516014411b826900e20cd4335824b04de00a20c5c37906d9059e11b828b14aa014414080e523b209a42f58171174e1efc0c5827f085e0cd4234827102ce42ca1b1c4990921059e29c816706c642aa0b3c14502ce07847f34363878e1ea43d8881f259e17948a18ff8866b08dc1458ba70316057413f928b0c610cc6581865b19450b2e1e385fe845f0b2c117428b846e01448ee848e831709fc11b836306fe062c1c3823700a201a4140816b04d203ac71a925483170dfc1b1827f046e18bc5d3828b031618c2145c37f0c5e08dc3df90111f7a09fc1bf862f046e1efc0288269174e18c492a86fb14aa0cb414086f5066a17ac07c89b9085e402c298804907ba403419883c71052207c1f940298b320e5c33e828b005119f61458b2e8c6333dc92a462f86fe123a2ffc06709c248621bfc051135e0dfc11b87bf251640222f2c53100920fca1bfc05106fd150e296852b0069123e13f8237070f014413485df24a90dfe11b91dc86c701448ec80e5220209fc11b83630c4a18bc92a436386fe09c41b1437f80a247640729101046e2e84134436380a24764072910104fe08dc31892548663404c8068867201509fe758846706c602b422d8051046e01a40b8867d04fe1efc8928281174e295423e80f9164e17941fd83ff23962d3408c928b168e0d0c1c38cfd12f20edc35f8fab211a404c853810106fd09fe33e846706c602b411b805100d2150c1fd83ff169a098c19882c514ea0edc13f871d091e07ac1048d50891f4a2c1a143319776119c2a18069046e0d8c05680870cfa1c74028845b15160fec8e58b4d04c6046413f85ff07fe123c317860b13724a2c19883431a8a259c16e930b06aa402484b903b21321f4484e496795fa259a54fca9f1546152c5504bbba23e014411b806908ce0d8c05680870cfa1c7422d8a8b0a860fec5a6826306fa1d343ac838125162eea589c54b0aba2c4a5ddc3431a8a174c0f5821e951708dc545826892f3134c26b84d121c90e1e233838719f919f62338363015a08dc028806904d205ac8e54387885e447c1b1867d070e3f0c22d8fed0a7225e46dd8051137208dc03482690bf6301a4bcc23700a20a045d38a5501ca3f947fc91d903c2183427081711d12059a33eceb1046e01a41b180ad00a209a48e5812f0bf637541c3845b223e10bc4dc8171010e4a2c198828101f2179480b90c30a7205143d892cf2222432a198c1e707fe0edc38e8a8b180e0d0c198857d23a50e1e1b180ad046e0144034897886c7447c1b183870cfa40824bcc12917ad19f688f833321a10e1e0288237070e09a223cc041037a3a6a1c3c479070e03b488d438787f611e411b8a550c5e0e1c33e836300a226e403491cb20220ce40968089172111e61c3836300a208dc0348479050203ac07291d904d2472c0b590108cfb0d6433e45e587aa179233ec3d5046e014423c828101f209a42f2c3ff09210e1e11b805100d2043c88b82f30cfa09a423c82cf07f60ffc1c3848f891e13c4309438780a20d8c11b826d04d2) (ReplayFast.packedGroup 6 0xcfa46acbff0aa2300a45eccc50aa232e2120c8bd26aa32c20fcc1f9048123464778196919f16343a88700919b0d040c28348873b2c1c2a88b0887370e6c1ce80fa91970d041a2839b1af9232624a8401017a4b8a463c2d905ca0b72237c05f08dd1a7634e854b0ab2294a462c4f705ee03ea45ec5590a96293213ec27d19e122ee3988d1882a7048c0a94655872a19520d8c5a103611a6e2918b4b24f1160e34d9344837f06fc2c148b5997a075a42cc85915b122162d285c490b30964564419f8702067a1c5c38b05b1213e63691fe8f971c543c14017802e2e3a138c01704e1150e00b85428f7f005c52f431f802e0c7a3aac0170f950ba600b82e88c43005c3104711802e25f236bc01723f51b0e00b91c08017005c00540d7802e035a35ac01717211a2600b8e34852f005c14b4655802e4dea184c017061118b600b91868a43005c682451f802e242a103c017040d141e00b8c62872b005c1ca4223802e088a27ec0171699125e00b8506877f005c9b04347802e2a2218ac01723950b9e00b91de85af005c27e42d1802e3ab2167c0171bf90b0e00b8e26857b005c24b40fb802e03ea01ac01700690a9e1f68a2e84cf1f4c122425d8cb629820d8c017017e38043af918703ad067e35180bf05bd05ce0b98c6f18ca05a464182bb057905ce63b8ca118c905a6637854b18c903ce1bd8e4a81e3089474840ef87522e8c4f240e18546168405f80e107ae0f846e440e1802e0dec485803506d63352062c0171e2a3904151854280df1ccc883406d8e3a10b2035c02f054632f2034c11322a9009e13e8c48804b045c9204017802e46240134017802e147a011c68f232d005e4c7802700d203141a5806d00d6005c01191ec802f03c4070830f002e008e1088026802f009400b8263004623540a888d904a63f2a036c59f116a239c2b288dc80d7009c0348f1f00da01ac037916d0dd61b8c1d7834880df009c06286890d42084447388e50cba2362034c0270ec23c7c0368069002e009407780f306fa05a43ad86a100de1b5a0b4c7bf018a167c0b488b481e703c4070806d00d2005c012830f04c628a2077c06d00d61bac371834480df419c07980f100de01b403482cf0d6e16ec94b866c818b05cc06280270696067c13380ef119a233c1d388ba81df03140b980270696067c1338017004606ec0a891eb01de0eec7e540ef802e009c1a580230376054478f80e100da01a412e80ef01861a8c8b68d370506368a077c027004606ec12e80ef00da01ac03482a705a206c4734831b07260b0c9a9852085a3009c078802525f60abc1dd82d6854f009c1be8f1f00da01ac8b682e10dd61b8c959425d804e0df40dd80e1002e1d5412e4267802e06ec013837d1e3e038438786a122da09762ce80c307760b820cfc01702e6009c1a58023018a3c7c07780250496377413486a122da4c6c2ce92fb033e09744a98565128d097612e89390aca24aa12ec73510ae1a544bb856512e5067e45e88bb118e231439a8695178105ce3df88d10f7e06ec0b4c01700d601a4011815104b903160dd816923da03120b4c215004d031607880e1061e01b40348023002e009413181511f9e3b941418fca804f03c4013929b04ce03c494d806b00d23bdc078929b00da01a478b80f1062a03bc01380c52536038410c81c3037601bc0348f291e1214e408f81db00d201bc79483bf02e605a417387a91dd647540d085772551031632a83bf01e201ac465819f253603120cfc17902ee0a0c7db40c580d601a47714027804a009c00b82690d860c541a3866b06a5009e4c791ef02e601bc0358069004e3bdc9398f28804f009c32a817702f20c541a3806b004a099c7de87111bd1009e062891f01c203c4185831501de01bc0358069004a08640dd8027110a070c0e682671dba3bdc7948f09054e14e41aa819e84cf19541df817700da01ac8008283200503161df891f01c203c4185865502e601ac0348017004a099c4b582551e2205dc800402781de038418a8219123e03c4185865500d601a400b802505a2009c1bd8bfd054e3b740bb862c804f0b441a3891f01c203c41858655062a3c7c079806b00d2009c00b802506a62164501869f018a124415486b512da308c76e46c3804a005c36183bf00da01a407080f10616098c0af46c3862a0d1c361871186a60c5478f80ef01c208843e882188d870efc036806901e20384188924d02bd195618a88d08baf134c20b43bf8caa05cc2eb8905077e243433488f28baf175c32ac655062a03bc070871b236e088232ac3bf1219175e57786551206191c48486930e0e01bc03487310d522d0444486c309f611b41f285d68cab0efc0b9865511e619ac4864655877e2434577806f00d211c41ff847301c203cc28c864f8e3646da1dfc3470e3e0d4c18ac34700de01a41a7890112660c54327890d12062414349866d191e0efa327c025002e0d1c18a826912660d3c07880e100da01a418885218cda057a18ac9110a420c5438889650c87190c8cd4521868e0d3c4ee4315868e0d3c4ee83150c8e24cc4b285210c861c8438a899a8a43259429086550c87121444f4521868e0d3c28fc90d11ee152c47e4315862a0d1c1a7890d12662414389890100de01a4238847307fe13ec47a864f0d2a1b2218ac06d00d6232418a8349070a1484125851e8a43)))) (q (q (ReplayFast.packedGroup 6 0x43f215bc253056e1e4c5b2492b84c2097c01a47e38e360d4a1f8c4a108621e2c4109217078e08fc1f8860b0fc51a0e49586831736094c5a74aef85be0b84513c2f1182927265b5931117711c4639c89c90e212166513885895cb027405184c8876b1c2c1da4adf95b22f9c4b44ad989a2126c459467b8f4e47242a084df0cf60b2256bc0f926b52b3e77e92f0959336743dc4ac7a4ae05d40bc8ef6881b006c2064abd930249f24f4c71b13d12a8e3a6874b03ae079c8f84aa18b3627620fac6f103e9278635885b513ae278254fd07709be41f254ec211045d2a4e358882a868f336401a8261068d2a2e7a784c4910b1ccc4424889a2722222542c66b08f91e5e2d0879694fb141c2644a458cb629fa521c143161d28de5b781431509289e12b8255166d27f612b8e168ab7151c2ad8af893df2fbc8cc9101068603d40b749e3944e144a0fcc71b0e1a07e419f4295852a3f62379c9e313de095c4fe4545964e15120fac6fb0dfe07d20f8d2ab24060cfc43181f10de528d641d88e1099527c665583ed19a5278e12c89f08e230c6c388492b8bd624aa4ddc2a3264125364a684c48d8f1b1c3e449898b4202ec90049878b4202ec8f94933835245c2497d2df231924369648a2525c521ae979800b265a038a3f4c03324911c7e38386930edd08b63f4822c87d31b440b483e9130d1b4638f88d90d2a1f2c368471f87d205a445d46d187d205a4674465d925e24ca299c3ed0a650fa61f488d90e3e1b4454f886b0cba233c0a18b0090d71a34645854b192d1b465d4854b175515e629888ce87d323641f486990cba24321f4c69910d61c142bc86d10d9e45321f3ca43149a0f9c51b42a787d20a9a467cad70d9e1b647a341b1870206c2464d35f040d17c600f88c8863f1cdc46740e181420382118c69304610c7618e831e889b11342f845459dea4a3468e43a78a8a0e9c582890d96222cc41f6890c874f2d7c1d3854582d22cac0b48ca50a8a22ec95b919c90d70fb45df43bd877a278c3c14169948a21ac3508a7d02d124161c0898891e70b7c03482e090d72d844dd886b24d628d2140c9050a9623ca13dc27b050124be02a892e95131cc46764a4591b20e5c3908897148a23cc4354a45872e236439088970a9621ac482c68b0d2a325a435c705120a21aa4ddc9bb11791e6e37d86f50f3526ee10a869c8a531a2c34a8a4486ef0c6c1bb83931cd214a44dd44ff89fe329a541c70f0c061bd43ad499388c6174a176c2ed13250e2e0f980fa84f7449413d838a925f24bc29380e5055d19561528654901f078c40747eb892e13321a6c69706990ad63f582b494f73074602854718192986587865b19910c4e02b831294bf2dbc5ba85471701295634b869315a10e661cc8b23162e151c5874a498b422af2519c69314652906111914a86071a2c81e41f1860607c2365c47b0d9526fe5b78c8d014e2aaa4cdc99b137d26ee4dd836e83e307c41cf858e947f33b42a58cd0946b311c2a58c3e93c71b444f148d591aa152c2ae8c0894671a5c5be42a794620a9c51b4a2f8d2e1a4c5024a27a5ca132a50fc73724b128669138cd0925f24bc16c4a178d2a1a4c65149e98eba1ca24f3c695143d278e38392e893c3166486b49dd8d5234524eccb5b0b1d275e6878d030b4a33ba28bc4e90a2d270e4e184550892113c7a249d3823644d463049c39386112c2228f5893873d2422890e0881b00c420649bf945e140451a49bb98da0cfa4cdc50309fe29024c7c99b1e3118464c788268c1f05dc802460d8c1a183c30890c88c1b41dc3069080936b434486084a11f5d267600f8428933741dc21e907a932f18dc76042b3a0963e5c159906a87e742141f990a0931f31cc5ab8c76896f1a8c25b49898e6e166c1b4497d92fa30da4c3cc950a9632224bec54b18811c4673f87110d6925e60d5803492ef143495f45798e42225c44c886f0af125ce050809d228d1b6e36d853292db028404e82de906f332c2a58ce885b71a7c94483ff106e143416d91e1244211b24b5c10300f9259e7a78dc505c124064808bb30aa22eda4b2c68b10d5254e3458782928f279c2a589e8927317f4700493790ce01a40cf493385be4b4c170464b93c6192c513492d9c02141c071492b958e1a0c12a8b34921b1c1c486485f81fe217a062d1ab0189099e2d0826688f3040423c43bd8d9e0ef2310c02b0c410d1e47a8346804f179c01340f38b3603ca48fc11513ad175601885d491eb178447a4335812e0cd2119c7450e820b8411982de8af31c1c2bc45f1807a17c2488c4e11c712436346930290bf01146b3473b83be217a124c02b049115ae34f856a877b1cec1de4621803a18822dfc1790b7d16b626f85ac801b0a0c0064107820e4c92485d3692365215e39a88568acf2d545a98ae50ace2da22b2c90b0a96159450c490b942e15645ff4909803e02f402e92e287d30fac1f48a3e82d305a42aa8561197124163988bcd0a9633b2481c7490e9a0b62189c2cd062524062ae92f8917b22f42ae931691fb11cc23a8421081d23de71d93068cab0ddc32a400382aa000a47ac3fd14f50a06892828091e71a5451948e78b3e1d848be48e58d4245b246cc66111b1035e06b834891bb049c51248d99622152c58c47bf8d421efa140c28105e60b621cec0e501f214621cccb13073905b61a5839902da) (ReplayFast.packedGroup 6 0x226c81641ff888214e40d7c483130905d60ff81af20f605d42e5907d02e20aac83a820d08d2117c83f9077005a20a440f8b471d623f44763904a82eb05d45a38fd083930bf48354175835e41ec0b882ab20ea03540ba8531200a07a48a082470b42166c0e4902d045a41e41ce86d6845b08b47cb849f190a15ec2da907c848f05c409a8175200a450406a81e924c208b463681d6845b1d9c116423394ea12dc91041af835e05c450d81af045b08b47e881710e5d08b60bc8f1884070bdc2788678835f06bc83a817101aa0e3c0ff41af82e203540d7842f088e024478c41af835e07fe78c81791fa237e430741af9f2e06bc00c8051009e412c7e881ff20fe17b483684a1008a07f410188210a620fda106c171032d080e250810102e21e2c4238c6b0a0a06ec0de85c104ee40b20ffc17101aa0244230875720ed06be0b881ae83fb135c26a90810a4241f20d7c0d523b106ae25086ba832f035404841618a7a15dc2c4896920f104ce268907881ab044c83640c99bf24012062cb99210102ee38787968117082404540b783ae0a3c70a408995e20c92039c63d0c8213d466b406b81761014265404388a23092012c6f51e8200cc350802511ea4d0430083ff008648ac7a7819680871d14021808d0afe039414c82dc80871cdc37a86ed0f46234423b917509520f44443880d09e210ec31d8c71105500963a186a1004a010c15f85fd058a058426640438e72009486f80330e8a1cdc37c86f50dda1bdc24c86a105621d041ff83fd12ce1eb43e687d500ca01ac17087b311de010c25486cd00e6203441581df05d901ae1608196804b1bd47a087450e6e00cc350802505be03243b880d50af900963a287430e6e1bd437680330d4217f467f806b01120b746e484cd250645d42728117106220ac40480fb004a1eb43f782f50faa19143d5861706b6487a044c5fd0e6e00cc24c82b1245602dc8d68831223a02243f987ad0fde202c413926923ca0f242dc91e30faa20e4340822c816f02dc019922b0d421d0c2fe86f51e82130c09980c5032e3d3c94491d1035504ce019922b00d604cc0148196826717f4019922b0df21bb4099819713561e541a241338e861a8426186a7016e00cc9158cff0dea3d040db86f90dee0c1407d84871256065c8ec8795030e04ca0d5c6f90dda23348ec40c586b200a4415406b8d421d0c2fe80330e6e03dc035803125c60f449158161098501ae35087430bfa33fc37a8f41006624ac062806a82c320c40cb40c58bfa48ac39b81eb03da07a404482eb018a080c50d8196818b1bb404483db0df20d0c39b913f108611b4308406b81ea17f43a287430d420b742668831225a0582019c1fd017e16841c086a1006607ec035918b1c02469457283fd018a075c49b825f125606a40d58543259603e494d91cc818b00cc350806b1c020ff42d08ae5029a08ca035c06b0066082c05f85a1070203140d7818703ae168445381fd017e1a8449b8aad223e24ac0d5856a818b00cc10585a1114e07f405f83810d4206240eb8937125603140d581a914920ffc93e8b1501f2091c8e641af80d606bc019820b0b42229c05f8381068e05340eb8129031d06be0fe803304161684453806b126e031605f85a1070217f44958cbb149101ae019820b03fa02fc2d083810e1e00c447a83fd0bc2122c3af81af09ca20c4035879707561d8a035c739116a06240b04033817e16841c086a10e1e083403580330062007c245892d0b9e1ce428d406b841a02fc1c086a10e1e01ac28485cf23ae30ba035c0bf0d424694106918b0b422b9406284ed09e2122407c8977041e022c700870f03fa01ac0ff85fd0bf62b5c8e6829925961f4407083530d6a220463890a083ff07f449b406b817e1a848d2820d2316168457280c509120e04495915f121a067c03581d6818b083c0ff83810d421c3c6f78a1f0b9a14bc062892b13e908360fe89810782168405f83810e1e08343b1882f033a241430990150062146e0ab88b4841b07f44c083c1075623d410643c181c6045428d420d8b42229c11981fd130208341e843ab83fa19ac93e8939126d08ce0fe892b126d08360fe89810dca14ba0fec0bf0b420e041e083ab0466098412f85fd0ebe38042728209041a07f418480fb239a0a842a181d7109a00c40ab484d8702168405f83c10466098412f83ab0bfa1d7c70084e503fa0c248e6820d01f60a842a181d7042200d4524812713b1150e497848b12f10ece39c929f231d08ce2d080bf10ce0e04350870f04120ee437b86ed0dea1be41198c450e8200bc51281d687570f0405f85a107021a8466c88f5068e0eac00d890715060ecc28f43c18146037c07682110a350eae10485a10e1e1a840fe8eb10756473418383b907820eec184886b0dda1bd43d1882b0afa1c9c276863b16090eae0fe820d017e23d41a3821104c233642d086a1057e0eac07c851b07a2150c0d58aa08a37038c3af83ff0a350eae3878299048e0eac28f462f8e1218ba3fdc6a3092e261c49646db892e038a194c32910ea1fec2fa884d0db52c2612990f28e831c3c30387410e01281e2c48a0691171c1c4454b0781323562582c8d90b312c062bb85b4946f28dc5a14ad384ca387c44ecad31602227499c8b428c6f18dc2394b01965222745c44aff8e324d3a57cc73d26321e0a3c9c1931cda)) (q (ReplayFast.packedGroup 6 0xcf483c81f1108e07dc0c38f1883ef03442e081030266109c28241f18872485c88881a58a720322003c007034a3c62003c007257241ea003c0071f2e0f4c06881c3093a41e405184ed03e2420435f8d3920fd07c606a906d05ee03ec1028d9c838705d422889850f0a212407f80d10b8207f4282400782a605d406a87c70a4e042c258849920f641e426881a51e32040c2288133108e21143bf86af25fa01f4041904b000e48ac16284810fda03741f941a580ba035422d808c8267054c085907b01aa149c06885c102061144099417ba0f641fc2738ae682c3054c06885c102ea0eac9b7931f1165054e0a982488267126425881330a09054e5a3815320ea06ec06881c3205a03240ba81db02c2172c83e8b8d0f52475496c85770af6445483c416182c241ec78c80ff02ea1e1c3bd8e9d130a41e4217883b131d05860ba8bf482a7054c07f81f682a703240a985390a6e41dc83e81c3008a0f9405281bb01a240b40ed811f02c212640558787037206842bb85cb22ea13120b0d02d01a201140dd817502c21654055416182ba08442cf84a1093e41ec83c83db0ba2478477d81f082a7034402281bb02ea0584416878d02a602ac83b8499093e41e42e88577038640b40ed81a482c305d41064153a28600b483d814d8b9641f2068c17501aa0534217816102f641d40688153037609dc24c84af1f2e011416b8f1908be076483b90050a720f04055878b0f0e47dc33d889b20fa22dc81643c1829a05840ba842f02a606ec13b849901a212bc7cb817b20ea011416b8f1908be41dc06a81d9200a14e40699239105a08360e1916504190b5e4c280ff1ac509de0b0827701a10ab64808b6282a703440b080d502a612bc293415382a607de78c81cd81aa2c720a9c14d1f2e058406884e502a60534217817502c2034427280d50a32126444982b11ae9054e2178f9702ea035428c849911260ac4159906d25ba0b5a068c0d102a63e5a068c1cd20fe035406881d902f6053478c907520f20f24217817510be03fc24f81bb1bce17b4825805b2279073606a80d103b23c640bd907520f20f240b0814d085e05d422e907709b2054c7cb8985093e06bc3bd8535103641f423f84e903ee36920a9c1cd00aa44f4068d07902c20534217817501aa40140a9845d08d241dc78c8539078206bc8888f97105a149c8b2849911362b04816857703ce03420a9d07902f641d40a6842f20fe054c02a804f00b63e5c78c904b0b7617b44d84153a00a05840a98537060a41f20a9d00520f205840a6842f02ea0ab422f9077222220b48b2889b205a070c0ba814d085e058422f9077222220b48b2889b205a061c0a942ada00a41e40bd9075029a10bc0ba8f19007e0f04202877b0f4e226c15644059e3205d404089850fda16ec9158f96878305ec83a81750376217c124c1cd1f2d05ee0b0814d085e05d423284571e3241dc0bd90050a72092483c81af22223e5c416810b22ca072c10642499e3241dc8028539049209da0b0c16120ea41ec0bd9005078207f62689079014607f4836417b80ba04840bd43c1878241f4202853920ee13cc372440582c241d402e841720ee10140ed902d038642f2213c49d1f2d105e1e0907d03da058483a805d20f605340ba80d507a6116422d84f320fe3c64056810301f60b8c70e902d0246070c6dc90910caa00d2202d07b029a10bc0ba800102c61dec5a3896b1e31058e8e487a7082e00440b143c187824014090816120ea01740bdc17b02ad0f0683d84d50b86058483a814d07823c6421d8404878314dc83d85c302ea0f02202c537085e05d4213840520ee121e22c907e887714dc0f181750f4e21745c685a9205a15dc29e44058206170c3bd8851080a020a213c10303c6000433d8e36880b19842b9439da45641b20b0d07b02c241f426a85c302ea03541ce90050a6e10140f1902d038614f40f38577043616a40c388611e321dfc9b7440582c241f483d839d200a14dc2e18175171a45943c0936f1e320f060c38a56873b03540bd81e903b2086c1ce8f1882c32d1c6fc900520f605d478c936f0ef61e9c40d8161155240b21d5c0d5093212842938f96873b05d40dd81cd1ad23e5a1acc5b50aee05d478c936f0ef6206c4b4907909de1b921a3c5ff1e3105360a6907522d23c64123c44b02e5053606a805d029a091c83b4345887205ca182c4e90dc90ab685e902c849305d425d84a91f2e08b483c424782e61104123414d80ba38ac7178bf1029a258c8ca85df13fe1c64420414d80ba0f4c2048bf10b42229c02e8bf107a61024019824918ce03540a68df7005e01745f883d3081200cc0ba83050bf2177c2dd80b5055a397460f91bf13f10c1602e8bf107a6102434f8e2b1c5e27fc30186270851092602e8bf107a61024182902d006a1a24019834520da188482580d5061e03d407c82f105ea09246c1906b20e62bfc1ad8567173e2d9c1298aea868b0f4c06a8a4b20fe102c78c8455068a1fb457b855b15f50d1618780f905ee109a182c05d17e20f4c204869f013e048c3448bc700ba2fc41e984090d3e16840e588e085d705d49b7878510922b6417542fd898a1db491042ed8b8645e483e42eb907641e216fd36f09360f24940877c84ef035413b429982ea16d451d907c84ef139428c425f934615c2123c08d1e3108b622081ae841b) (q (ReplayFast.packedGroup 6 0x3c6401d806102ea003c83d84510b86135403e877b0f021e148e488531092141424c8125023241d401692ef20ed049642e91c909aa170c83c817509da13c483b90810a6a1afc0b386150bae15cc35587210b4e0f3c5bb88948233003c83d85c31e32114426a8175000e3f4401d807d0f0a212428284990ef61e9c49190050f02214c051806101aa484c2bb81e901f60b8c5bb902d025203142038e7b10761b0c83b81690a6a15ca062cf1920f611440038fd102ea00ec03e877b0f4e248c80281e910ba170c26a80c520ee14d42d340c5800a121a007cf1901aa13940078519000e3f4401d817501aa38ac7178499095e12ac25484ad1f2e41d422582d7037606f48169091077241b2007c5c1000e3f4478c803b02ea031403d877b0f0247243d3885d10a6248c802800f20ea112c298802d0aea41dc1ed8efb0249003e2e08f19222a15dc2d180a3000e3f4401d817501aa003c16a907f08ae41dc54f8535122216a484081e50f3241ca062cf1901aa031416a845702c241da062c5c1000e3f4401d817520ea112c298807d0ef61e048e48853005a15d483b83db1df6198483f40ab890601f2004d06d03a206ac0a482b1001210bc4c783d3053a45aa004c1d102920ac478c81ab018a017c0038fd101560474816809f02364014004811920f60404020817501aa0b5c4c28499093a1dfc83c83d50a0e281c11c907d20d613541018d91210241cc0f28b0683a306ac062805f000e07447e840c5800e3f440d580c500a60746055811b135e40120e1c0d51b85031606281499e3241ec0ba8451115102ae0d5907b000e3f44020817503a20f540ef80ab1e320b5c454849905620524062805f04d610242fe84728293001c7e8804102ea41ec0e881df01563c6416b849925dd031615880a501aa41b475e82b2815706ac06a8a9b20f607440d583d501561264029840908ce41fc35f80c4815741ec83b84d3035607440ef8101000e3f44020817501aa02ac3c5878f242e1e8442481490a0a170c2a3907d083a0ba40b9846720fe070c30641df8872004c83b41d1835641ec08080071fa201040ba80d520f21274055878b0f4205240e88f1903be10bc20541df835605d40038fd1008241ec83c849d03a23c6408080ab0f1e212426880d50a0a151c4988a9b20ed074622882d6835741ec83a844520f641d40ba80071fa20046635878b0f4204042988cfb002206aa0e6c0a3000e3f440208175130a0b5c24c85d1140e15dc0bd902c839302540038fd102ea035408d81e317ee0b8c138417b800e3f440de811d0ef606e40d081df03ba41f483984ef02f5070e17b906c836b0f5402984650b9106962bb9114831f046c2a081d10591058627285c1014605840f2907302f70b4483641618b5a2a5483a4153800e3f4408e84df02ea14d439d8577222a41d40a6c02d190233ea064c0d501922a6c0648127824e41ec78c813388a205ca093d07b1e32040c0038fd1007605d4217845900fa41fc3bd87a7024e001605680d50d7e41b40029080824f001c7e881ed20fa248c0f49004824b236483f4121a6de4c7c56c40c9800e3f440649005023641d483d84450a6217040ba81211e32063c9b782eb0efa1e043c28475235e214c42486471da615d456c907923c2188c3339081149a27cc35e93428243048410581250192401483a907b088a001c7e885311076317483c8537093641f462d85c705f90496090821520ea41ec0038fd10a6238a4716846120fe1cb446c8c3d0d824d12090d07520f611140038fd10a6205d4518846120fe1cb4068c8d914a103260f481b500bb41d483d85c102ea3c649b782eb0f0a11d44248ad920f20f6c27691e10c46420426b83631165001e064805d20ee001c83a815301a205d47158e2f024200c40928127024640b409981cd1e3200fc0b0907b02f610143bd87a7171a05320bdc4e708ba2b9a0b0c1cd1e32048402e9077000e41d47158e2f02c2135c31990808267049c092803100ba41dc00390751c5638bc2178445089205ea090c00720ea0354090842f08960d1a090c00720ea054c068812120fa172c83d83ab168e3c640e189b31f2d0486090902d02ea03545c691650f0207dc0a98175130a25fc7cb412180c6001c83a8153024241f429b81e302aa061c78c813320f613540b0413382a636e429e8155030e3c641aa857700ba41dc06a84e704e2056417180d10b8205d402a805b1f2e412c04a898501fe1dec5b687e109c61f740e490808243054c0f983510a7e41e42bb8155000e41d406885c10b96061c83d8adf1e31017602e80d501a2001c83a8433082605cc2868b1d08d9017606a81530a4e3e5c02e907b082603446fc90050242172c54f412182a6001c83a843301a217040ba85391a9620b48b28853113615cc81683e9024635ca02ec00720ea10cc0a980d10b82035426983ab020205842828f19108e076490b91432009001e099907b000e41dc88f8f19088204cc83d911f1e32054c0858f97000e41dc02e8175130a1dec3d381590242048c802902d0a72226a099c00720ee054c0ba80d5087204cc423877f03e241e40d28f97130a07de58e8f18834b12c42934133800e41dc0fb843909a613ec02e815301a217040ba81cd1e32040c09985051f2e12644c28ded081e1e0423988530bfa0fa40d2857283ef10e4269815307aa) (ReplayFast.packedGroup 6 0x1c7e8811b00ce026c06a8e291c5a42048df86ad0c2a19dc12d904b008e1da4115808b06ba40b2045c067001e41e404d80071fa2046c1e680470ed208940f686af13a215dc21780d5017a41cc0f0808b018621ec21c907a8187001c7e88047235e48d40ba81bb038a051c7cb824f0161022e1d0838d06aa32f48de801b011502f61b582fa80db40140038fd102ea0512026c0071fa205d44169165028900568029077001e41e40038fd102ea3c6401d8015009a02f4888404d9e32110483b4015a00a14e483b401383da003c83c84d902ea4dbc081877b1bb2206c4e289690d5215dc2db90808003001c7e890050236003c83c907709b205d406a8499000241ec00a9075093e3e5c02691c3002641f4274806c817b20b496791650f0a1604630404d800e3f4408d800f20f213640ba804d14ea0edc0dd902d03b610cc29c8cfb02c61e7200ad005000241ec24c907701aa00547cb80bd1e32119428b907d03c602f478c8539000e3f44007907902ea31843d892cf222210fc060c1c320fd02f6007907902ea07fa00ad005000241ec7158e2f20da042c02c82d3098d000624c80071fa2046c007907920ee0f34033809b02ea035424e849b1f2e41d402c9113076e40b40ed906d05820b34835904b0a7200041148014815f047481640619e9e3e5a02ec0ad01aa1afc83688c52101004e16485410f624b3c6a5400f80263e5c007804d017a017483a84b108b6394202ec0c10376003c030902d00ba41f40038fd1023a004c7cb817519f602bc3ce40c1817a004c7cb800f009a017483e80071fa205d406a80c3095e12c483d9075088a170c29880c10ade14dc0649141200903060038fd110a202be3d38923015d02f60098f97001e013402e907d000e3f4406a90770a6a02f40618499095e12c483d907513824dd461a40bd80ba41f483b8535153e003c0038fd100c240b408e80131f2e05d40dd814d20ea12c40da907b03be170c0b9873b08ce15dc83f8b2d0c1a18fc52d820b19bd003e02e907d00c240b40098f9708ee035478c800f20f641b427284af11f60c4c83b844100de06ec9bb815280df14d40038fd102ea042c1f490750a62097c016405d800e3f440098f9702ea032c24c84af096241ec83a806f1e324dbc3be881f186a41dc02e835880df032c0098f97096241d4257907b0932001c7e8806f20ee30d440e91c9228602be3ca900480df032c0098f9700de02f405f84b1096a02bc0f680c1092641b2060c0071fa2412c83a853101aa41fc3048dc70bda236466440af8196004c7cb806f017e0e72037c0071fa2004c7cb80cb096241d42988049095e41ec222849900c240b408e817501aa033406081bb19f61e9441283f70bd6099400380131f2e032c258907501aa3f44030902d023a1264257907b019a03040dd817519f602bc3c0936f1e32012422285310f4a20941f783cb186a41dc1fb879d0372168c23b8e29209617bc2f6907f00de11840d0811903b64012066c0071fa214c4024844502ea013402b8f1920964dbc3be881f235e0fdc5bd8ed28197032c00f8bb4819746ec83a828b09de001c7e88061205a04740098f9702ea03547158e2f018606ec67d879d0372075421283e30aee06840ed81dd200a0cdc839406d8b961462030c06d20fa01840dd816080c3018483d80131f2e01b483e84ef0b12488c83a80071fa205d40659005023633ec3ce91c92286288483b40cb80263e5c036907d038a4422036c0131f2e071403680131f2e11dc030907b001e01342e185a3000e3f4453a84b1096641d42988aa70ba61d740928aab14f24014330818f20da41fc249907680db004c7cb847700c241ec007804d0b86135405180071fa203540dd8a75093212c483a80490a6211140658505108e485c8fb8821005a248c1f79077200a0f142768dcb00da13f446540cb80c241ec0098f97037611dc0078a75096241d422280071fa2012424c92210b8613540c88175019a032c8368125058248ac802906b209614dc114880f0a3a06fa007cf190206003a030c0d500263e5c25784e500c2030c00f849080c3004c020c1c51f2d004e05180071fa205d40208f1901fe004c83b8441130a018481681bd0b7e05ec00481a520e90186020847700c241f42c4911d08ee0104030907d0b12004c83b84ef20f600240dd91092292059c802401388ee0104030907d1e32004c510902c80270f6c0038fd1037a004c0e6404180820f6c4a7804109da001c7e8907b001206ec0de902d024a40140a48a2120f9052608084d50a6e072206cc0d5153501060209075036a0522020d0770082046480280071fa2063c0a480d1929641f2020d077000e3f440ba842f029213ec0da846920ea41fc2988041200a034483e8535005a20b442988d90ae103460c0891f12ae0342020d077078e001c7e8853100ce010404a817501aa38a4716811b0a72063c83e81ed032e48e420d80d90c1a31844e98015002e1ea43d8831920d6207c42a82290bca18e42b841978a620104414882d103e214c1f7856f094617120c7c92322ce00b20a4d077000e3f440ba907b001206ec0de902d024a40140b388b720fa170c0a44167800e3f440ba85c1029241f40b0c58906a200c48a9414989a6078c0c7412583ce44248a7914102524c6c72441198302065a030cf1901fe003e83c80071fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x6347e590011e22018438a8721113e20641d4897c80c3046c01d842f028a45943c0807d019e034c7dd827f08ba415a02ecee90012005434183a91026226439086cf268a1a5c5c5404d84ca0c3482986830752204440987f511321c843698715009a04d41938bc4809b09948298fdb009a16142ae89c8809b082c35989c902862f12023c26506a6414c02480471e4a05dc0bc90091bf23f6a023c42f08ce0444230804680932814507825313ed011e82990952136425c0258387047e0f1c7d388291a560412020c30d002a427c1a9817104ca417c34180090752204c40a92b10306063444c87791fba40447988721008e046c38a816522ca1e040208ad100f6040c87b4041802a0c3484f835303064044004826520be1a0c020860b031a3cc40b883a910262264390871525623f7408d81650f5e46a409c9071065e42940f091f700c620543bc8b7304a603bc87b89350206356a020c26520be0ea440988990e421c4c5c28ba517b5005646c80088027291455c4009861a099444e8e0515623ba439e84850011003e2f986c680132bd45ce825d18a5001e85b8f3305124182002c0e505ee09d2000c001000a41f2000c01520ea0004009845720f6003c83c8007093a3e5c02c8499076e40b40048f19020615ec0624005802a41d4000801308ae41ec22c907f03da0012003c17500123c64009842f000e3f4401d8001002a41d422b907b020601f43c28849001e41e4268845920fe14142e1907d03da017200ac013085e001c7e880091e3200ec000800f20f205d47158e2f079214c416f907b09ce117483f844d209600543be8985010210147cb87ed03a6131c1898789097900560038fd10a6205d40048f19001e41e41e48001002600ec21782df20f6117483f844d2096035440f91af07de126424f8f9725ee06ec0e280af19f5004e0b9801320ea00242258f188027002400092b9024d002600080d9001241ec000800f20f2001c7e8817520ea01241e48445093614c41f78f57104615dc429801308c241fc46c85750b820bb2009c0071fa241d40079079001241ec24d8531088a2a2c62d4009a23e000422f84e7001240140f481810675002683a800108be035412d904b00c2001c7e8811b00c6003c83c83c90092026c00987690f520022009c00f20f20f2424f80071fa214c4024801507ea046c0ba82510296004c3ce4015800e3f4440e80138f4e002649180d08003001c7e881750002004c004801503020aac83a8531148d005683b8f190882001c7e8803b001200540dd8013001e41e483b83cd00ce026c0ba8e2b1c5e06bc888861b1f2e4b3c8d781c50f0a40b4040811d0ed2051c836824d098e412c02b82d280130024000842f0232263a004c015037600247cb907b000201340818040809b003c83c801320ee44449678785002a06ec0048f970002001c7e8817516fe01063ca8f18802b004c0009077001e41e40038fd102ea005483d804122823c644c7803b020602aa020c01520f6004c00081e920ee003c83c80d51c5638bc2e08041030201347cb8101093a44a42178118809b29d411984bf091d010600a907b001e41e483b84d91e32263c0264015802a00047158e2f008200542e5907d0026000483b800f20f205d406a81811e3208b42208f9702e6143497b806e802b004c000800f20f241dc1e680071fa205d406a91411e3200ec11684411f2e444430d810b105a207c83a8853186a14c424c857125ee1b42009c00103d241dc29a907d00da004c6cd907a802741dc000801500da450478c8441001e41e40ba80071fa200ec081807d0ef64724957860b0efa48d440d84d9009a154429a907d002641d406a81e90436087c0b5918901163e5c458849913a215dc4f0408b800207a483b800f20f2001c7e88479093a40b496189d080db41dc29a907d002a0004007907909b238ac71785c10b9641ec21c804d1e320604020c1f5008101360079079000e3f440ba803b0206048403e90750f0a21242828499093a22c47cb4041800e07a40078fd102ea035410c8c6d25f6462481688ad13da251c25381990ac9005600a8f190376000483b853520fa010400d8b95041600040f490770116366c7cb907b00b2004c83a4041a0ee14d483e80151e320134020820b13d215b2020d077088200040f48041000204b40038fd1007606ec0f4800f20f241dc1e68067013605d40458f97013a07146cd902d20f60474081801300fa41d43bd83d70eca089401a404183760c142da800900822a82026d0770a6a41f400a800103d238ac717804d00da082463681f515420a62036c00103d2035400a90770a6a41f402682211e3211040038fd1007606ec0079079079a019c04d817502d601b40458f97013a0714816811d1b3641ec236810307ae01f40788034811700040f48d9b001101b683b853520fa005478c8441000e3f4401d81bb02ea03540368f9700120b5c27481a280db41dc29a907d001e071474a85930b6901360dd800103d238ac717820b0b9617340b7800908da00c47cb8107072213042074015967e000683b90050a720054802800f20f241dc0269111000241f40038fd1031e10fc0609074800341dc0079079079a1364802804d083e000430586b0800341dc0079079079a13648028001009a107c03687a90d5e12042ee89d10f5e19fc888842f002a) (ReplayFast.packedGroup 6 0x42e00b88ed012e02544c881a5100a1f14711893e81fb1c1c1b240f38b2e384c95d4093902e383200bc9df030a005c04940e1827e3312049c0e1012602d2070c0e1012603f404b809901e6249207ec0931232025404c892711e2094c15a83a881c3024c48e8943012e026407040f3927e2de448940e192521a5c51e40938346025404d80fd01260cd4079890f1efa03847da8537134903f60858095034602640708fa501e603f2085c09301e6065c07080f30346025c04a8f8d01fb26944de85a51359038607985b4812703cc0d1810b01260e040cc85a101ee069c0eb81fb25920f42049c1a301e6042c1c081990b4203f404b80950132024c7c181d71212038404b809526623e1c95381891301024e08581a301260dac8e6814f0f71024e4dd81a9034603cc08581990066168407e809301ca467c0cf86c304d217c40be40938352068c079810b07021c3441780fd012624b44c481228127024c0d487fb0332168425484e5036205ec433805b254e162c99841998066024c04d809501321d7c7d1833507ca0a840d386db13b625c44e3868b1c9a176432c8e54829f025404c834f1f41042e0cc80f38346024c04b80950132042c0d680f3066a3e0c15182a1035e17540a78981012606b419a8097013202547c182a1035e024c07981ad066a025c04c80951f060a8c15085d5029e384c9648bb50355053e103814f091a457a0d7c0fd0912081c37281ab8b360e040d680f30a5e163c94886ff05c20b4491d410b821600cc04d8099138e45444ed410b821626f20d2cf0b127d068e05f81a3033306644de41a3834602fc2cd89bd034a02fc0d5850112f506ae04b809920720b0481f41a592a216bc64c41a3834626f40d680bf0217042c4bd41a3937a02fc0ccc97b012e026c04a89ad134a129441f89cc8217276c04d8095094a20f443287ff0d2a025c04c868706c2256200bc01702160e040cc4197a53e4b2c8c6410b8136025404c87390e6e37ac0cb8d7f021636320cbd26d1bd5005e04a8099002e37ac937926d1afd005e709819717ba005c285809314061d743868097012a02641c881c705863e0c1788f84802f280c1bd89cf0b3e1d743868097012a02642e98bc9041e0e440e38f83066a005c48b8f8f1f02185c8f08f88832f24fc0cc82bb06f606940d1813f032e158c4a241a386f6068a078c095013203c434b90fa834b025404c88b9117e3c2c401879101e1068e04b809912422524121825311f106168c4818482174b2c08541a1836e37aa0ccce13140504f609e8a14830b061447489d5131624ec3458731012e025472b4185842206120cbc8011e1506160c29189133e151c4c54185a31226da0bec0bf13c638020bdc1170a261a8c4f1417590ca05f46904169a5aa0b820b3c035077e4d2a0b2c73d22b21ff418b832b15d6094c5a4416380be01442364161860632a40198ee082b736bc6d8875a82a70fc46db4151846e0b920a6c6530cb629aa0a5c2570c9a056a0a3c2570d320fb4194404d828e01345e2414784ae051a0a4c881232a270a0a2cea3252103661be83c3057e2d1202ec1450a962f3406c869300b903660a2854b179a0364663868b00b9051606c88d9147e2d7c41b8cb90d1a15e457940d9829a03642b081730292052c1408a891796051455940d9829a05240a583e904960a0446c8bcd01b22eca0a6c54b179a052c140805c829722f434e814b0a961c540a682151876190c586414d82961a2c398805c8297052465c869f117a1a7446c856102e6143410a83ff25120b6c89d8397151202943908897113e1f043fa881912a61f245578c430746388c6fa8385032248f46054149917a082c34e414591b21e0c06c805d119e1c4c1258143028a32ca0a3c25316e505169448168801736740054139a50a3ce2096c13f0c5d049e1f68a0c824b1cc44b241238e9223ca08cc03905ad01ae2d0806a82171cdc1d941018dde0402083c5e704f902ae38980aa820b33fc3f541018dce1e6a078c697057103be332860481b31c1457c40d58e161f3c129924a8047177401140d38d1e45ea068c54d1989033638593448197034446a8c1d172e032c662813f143a2a140668c1681a3235460e80cb198a034460b8a85143a153460440d1972e2ba4067c79f0daa0972066c8d5183a2e5c065847d0cd22ba40238c18819733145f985491811032612b828d12de1f6a062cd651d6e10dc75440c38c962a1a060ca710d5229ba05ec59d0fa502de0a1862e815f1d641b6837106464c6a055c71719dd022e2f0860680f70a94999406f95aa2cac5c5825317c101b644e8e0880931bcc024400393da000a033c70f11c9018e1c2923c80ab015409181cb02a101862d08381017e02dc0cf405d91b21f2a023c69304ae2c6c36c8fe8808311648ca4015808e010400a80090d260ef2023c0470082002400a804d26a2197a023c06100121c54020804700b9018600480410aaa216202ec5590de5013656e82551679011e00a80090e42010434988991dd20c34023866d00b9011e34986c90fae0994026804680bb39e43b7404d8a9627f4565935115b5011e390889710de05c4829905f0bee43fc2ed80471e2211840c290570a724002023c60b09ae040c6ec936f20ae1dec31591db04f24122020c009002a099418680410cda19d4305804702e2013402e92b10306)) (q (ReplayFast.packedGroup 6 0x3160028da881431c3c75180a11b161c346eb853102f2017452840a1801600140c18dcc813b00146a440538e1e05fc0a2401f82e62964062870f09ce1fa48b5401b8e1e0f54254840e8033017c002870f0ea61d3c13287e91bba103c25d816880173964002c053000a1c3c3868675000a031c00f8997014200646b28eb7021e20d40488f4f0212002c00d401f8142001437386e3022202749a68d65003e44c2088c0c701420014387870d1d8219c475b8d651e9e20d46e7801a818f028400281730e1e1c340888671018e3594087857f011a3aa400f842908663ada088c09d0142001438786e70dc61c3431e931302220f746b24111821e04ac04840a1823200140508a5902e64ae408840a1800a046441d87510e9e05040508a3482830274002807102e61c3c20389c28233001452c800502e604642208eb68233001422a8172822311542258ea881b300fc01e8e0e818b031406c83831aad036621a84431aa5028647584c2813b001452c4053800a00ae387870d07b9006e0b987510e1e1d3c7668d6508623aa4203840d0c42014c53e4005800a006600c80a1005602747ef912e801323dc13740058012001494d82f505e61b8c37584150681001600483bb000a006c06c8d4c8037060423081871ba23a1429c801a81b3002410483b1077605c421787510e1e1bac3a987470e9e044470488e304ca3a8c06c8d731b0a0ac48c1815b115206f46f841118012085407bc70f0e1a0ab41cc814104ae23dc6734009800a1c3c37186eb0232044c00483bb07620d0c088816f1d4603dc704411382260f7a08cc0050356068c0dd870d06a623fc08c8d8511c6260c07bc70f0e1a06bc07b41198e1a0d4c323842f0e1e06bc5398a1513f60464454824104a61c0a0d7c7510ea61d1c3a7817702f237446fc815a83571c3454e41a38ea21c343a7826d1b8a11842348a1b099a068c54e870d06a62634708899483471c341d38a7281ef29cc50a80f713f5045e02e89ec822305543a887530e8e1c343a7815b1a9a27b4087826d14360e3c08884cd07d103de12b8240800b0174002400981ee03d437186eb0011001637186eb000a03d407b8d9d00130eec1d88ddb06850016386800902261c3c002889d022e03ec0d180090226108c98984eb08d50016386800914e6044c3a8870f0ea61d1c3a78005022e0c441dd8e931c122b845308ea3035d045e38682f3060e0d4c0d5400582260012014c8d914e500260048117005101b63208b26805306d408481b500ba00243a8870f0dce1b8c38686e9164e2b84320931300da13ac27884f7042a16344eb81b71c3600a423789b8836f1c3c386826f04ae0e62036c1b500ba01b20dac05d0369045e087811708e501b61a5806d04020c22084c34b1d25002602e80090e1e1c3421181a280130024089810880271c3c386801282130014183820101f5001638786e70dc61c3496e829d061e06940028b26801305c4217870f0e1a06d408781170212084c0db92ef093200240dc82b11aca224c6ca41b98e1a1c3c137865b073106de3a8870f0e1a1d3c2648a170ea21d3c264870d0e1e002415881b715c229840dc81bf1aba3afc6c7849f016e22a20dfc70f0e1a1404591865b1a0d06e6387870d066106de6b28ecd1d8a28446ca41b595ae367438786e70dc61c3407d800503472c9c0d141b384b22f7a082c105074d06c602e8a7280db1c3c386826500d906be948813f02b506ae37186eb25a10696387870d15a5068e38686b10b323b520d0c70d164d067e3548d18833327746884197913a367a0c7c7f70655061627f8c7e82fb0c34829417b8c2e430a0a7c66b236d051e02e8d1e824f4bec30e8131040a4c6a012c59d004a019a00bc0170595042e00b876881e7005c3b540f18d261c1c9a240b187da095c34c81470dba1b7c2fa8f2b0a65029e12b81268113194c4f2404f809e029c681871b011231cc542866b14c646dc65f855f19e9029e65f854b19b5013e0278cf8811332fc2a48cda809f2f4458f825d0daa1b6458f82570111006e09b8dae80230044087909e80230244046840b009e43047f180a721aa0044863818f03024062008c0a721aa0234027801b081602447a7801121823f8c29881711f5e060480c89230f521abc8d78f1b2086079c0d9883b0aee433424f83c909b611fa008c08d003e00448b540a7811a007c0538d43218d029e20590c1012f10cc0b94011811a013c7f1840b218202440b88f4f1f5e06ec0089043023a060410590190a6233ec0ed88af0f3a15dc3d38b8d21aa3aac4204011837603e4046840b218200dc00c801d01223d3c7d780a7218e0044868809709ca4354866849f01e21e2c05882b1213e082418540f1a42e00b2008c40b218202340278fe3012205c47a78faf08620042053c4cf01f243047d784ed09ea13cc27390cd21b2435486889b5079231ac3c38807103612046b082af06d60d5490590ba813705a45ea409994862b8a04bc4e90715025669b81771b31018609a806081272ebc54780a71685005e02e8017030a25740c28017012623042a6895e8127061400b89df057625844ae854712bd005e0498097002e025404c88d711be1c2446d88d304a6073c36c80f0812f03cc00b8097013602544d688ed037e14944d240f381e626f44c88547134903ce085895906f2277c00b81a101e5) (q (ReplayFast.packedGroup 6 0x1820c1c05d048a4d2468d418180ba34820bfcd3f01f5058602e816082df01745c9416980ba2fa2045c69f07fa022a0aec52f009d056e0cf819882b31ce418d807681373d3c41a809a82af08541bb4093812609a20a9c54902e505460b482e113123a8c49641418d46167404e41378c3e18a403b412b8e162232093c84308da05ca030c9eb24f2092c0304005800a049a08cc0050e2104460028ace821300144734105800a099a081c0050fcd03de002861c81b7001431a40d9800a3b2206bc0050d69032600292ea818f00140ce40c5800a0c8205ec0051b25028600289fe813b00148b64095800a0f62049c0050479020e0029120810300142e7407f800a1d6a03bc0050e0101d6383858280db0cb44a04053946a139c9ab400b8cb6002c8e740438ca205ca01fc00b24d500f632d80c8807715a40b9402b84a61c2c3c9402987d605ca00dc2590f6d0066335864e802f0494935400d800a02f2005c25712dd00261cc865b00110016006800b2516001402e800b0e1a005c4f6822f0e1a08441a94017801606340064005801a2d1c3a780050ea6005c170805d0e1e1c340cb4017818a286c0064013888a05ca006c01700260014387870d0032182c006801b1a92390c71285152106476c3bd8029085e2a0433a8e76805300143878da700fe020c7018037007605c475181571b51006e006874f000a1d4c387801700520994463801d05ba1fa475180190c16004c3868e6f1a92390c7128515022239dc33a842f0056398c3bb895b133239ac05f801b267605649678da90f0a2dfa015c03f085e182c00d807d0ef6476c6e9401b800a1c3c0b88179028a36a2006c013000a1c3c006826504724b041588ddd00be016c7378d491b02398c6d484a1088e05e4449400d8032182c00b8013000a1c3c37386e30ea61c343a780291cde35247018e25007a089c0068641003639dc15882e107ba2a04447807508421dec32b85ed23b6298458b8e6304e6016406d840f0932151c021400d800a380c00b8e251a92004c28a870d0032182c3878675085e0032014c0051a92380c1418e248037005c002815f00361c3438780051c06227432b8028803701740d24019800a1c3c3868018802f0014387870d002e00663368b271ced005e00d860b0026001473b8e6f1a9218ac31281031cce39f421e80191b02396419783331cbe373417781e1002e01dc0298e628033001473b8e6f0032380c38787530e1a1d3c05282e100ba227200cc0050e1e1c3400c89b902a2099473180371b020ac40a9401b800a35240098e6f08a605cc32386bf0c6e39f200cc05f1371004e0028d490032006c00980051c06398c14485ed00531c3c3868954803f14c4899401b803200a422b801f005602b4002809d003601b404082bd021239ca040c01300320014387870d1cce380c144803d01423792036c01b013a004c00c802908ae0014387870d0a1a12ec06c8e671c060a2401e8de50c92002200dc005003612a4735401b800a006c029c95b1cd5006e3878357002600640148457003e00ac00287530e1a1d3c170801b12c60fa47018d811b5226fc04981b3146d006e0028e6b0ea21d4c00d862d0cf900ae32386e70dc60c0431d80c6805300ac00c401f8032191c38786e70dc61c3403640198256004c37386e30dd61c34374801909ca13a4285831f00ba275c07b8e1a80330274095842f0026001400f80530032118c014809501ae1dec70180051c4a0a0c04040d7800a47248ed81191cce389473183c70506050204ac0130256035c00c8095022a0b9a04ac2ff08c600143a9874f05b204643a8870f0e1a1d3c0f582cf020a2272029c12b000a025200fc12b000a0254095805308e2004c70f860b01ae03dc28685ab174e349c00f40538c16014a06bc013000a035c7014119800a380a06bc0051a9204640028e670256001406b84631ced035e06b8119025600142388e63085e182c00283c71cbe056c1418e591c4a189473e815d01b205bc6d48915026e172c29a8e7282df0624397415d85de001400b81e1066637320adc03d085e182c00280810ef647248ed84190282138471286251cf90206217800500fe020406c817102f21cbc6d44141844e48c2095c119000a35240b980050882399a08cc0190e1e1c3422e86748213001406c8e670a7614d409b8da881b3001407f8d8081af001473b80538e1e1c34336402981b2354c0258d408033001473b40138032004a00fc91b1351004e06b8109026a00a40298647003e00143a8870f0ea61c343a7823704ca2b8446382f911b229840a180131192139c23840d78052002c0c180d6822300141438d4881af1b8c375834900a602b432386e70dc6035c3aa863c821300a4062c00b0312031206bc053018f1c3c0d040a18c162c9a014c053003e1c3c38680290142354c0638d370a6204dc37085590a1a27c466440c78e1e0512050c70f028a00a40bc80c480531c340144053803e0014029809588ba39da029c01f013a11c400f842f00161c3c38691451d4619b4305805302ba02841a99291012a1b8c37583af14ce0af204ac15d127a268404a837f1b7902860ae860b0e1e09948a2800b000a1d4c3a781710312031c11b88c705f20af449e837f0141031e0ae81150dce1b8c375864509d6035a050c9a11b79014e00580050142014c6e640a18142) (ReplayFast.packedGroup 6 0x18c05d8c690ec60584951847700d600d403d9205148102ae0e68b090319018e0c8802b804a1ce405a8109030201fc0d785230e1202741bd838903a200ac0e9401580c6005405180250d49005639c81090029028e3a480250305022e8c9808a813b00940b7408386de0db40c881ad051e1b2a040c02518d100ae18d87330d2e00ac0e3407f835a01fa010c7390042042405a407f8e72088403f80a301be03a407580ed0042020c084829680ff018c39c837b044201fc04085cd009d02060318081004a0dec37f9171266e0a9416140818e7204241bd8221004a08f402780830df61bfc11f84ed09e20dbc8b888a3266e0e1414780d903da0274301816f037e191c1a64015804a0052031c0b5004b06040b480f7042206fc040806303fe1a340128385035a1ccc14840818636062c14782a100c607fc07b8211004a06b40ef81e50302069c0c880210e0e0e242ec87071c8e11dc0dc822301c5009691e802501ee167c39c806303fe0dec05586a3017e02040eb820b2276469409a83e5144a11dc103828f0302381c43f887110963bd467981f681570e14012873301ee084403181ff0e0e07cc05580b3221e30fa059c0f700c607cc0128733042207fc38383ed040502ae07b8211041606c40318385004a07fc18d8373051e06042ec80ab10fe220c425881901a633cc05940d382d204fc059c3a5187d02ae06981b8813b077c0ff81ed02ea21b40fd8544804b03dc2cf873906f6009405581d704160274041815d009e28948fc86f10dfe04449778126813b03dc10880210166083c04e40b38b3e0dec1b8836f05421bfc161823d009d02ae07b82110042167c1bd80b9016602ac11e80fb046605fa07dc0f70b3e084401080b9015608f4059839a81570574027822b02cd027611e839a804b009407b406383021cc404e803302c206e40b4870b1156216c031819103ca43e2031c161030202ac39881690e161cf440c81bf00c60e8a04ec0ab06f61ce4110809d06d217343b140ab815606b497d40ab9cd24bec019818102c202ac0dc40f7836602be0d78547036902ae14781910d95027611081ad06f6020c0ae804f01461bec1f086a102ce24ac33e8606810706b41108242804b040c39c80bf0702168435181ad03ae082c2e68081009e237470040238e661c1c23d910504dd006e0e48547032d000e00d86a100060df4041809d015e0b64147801b0d42008c0128211038a061c0a381810bba1ccc35086b103da02ac34281d510e63992057c09d00361a840418023000608440128147038a061c89380ab03da06640ea81ab0ca61b14384888881570df40c0824d03da11ec7fa865d003a2fe2011c21b00450276001801b0d420df4041896d01ee085c102839501f60a8405740838006020c73492fb042e0a841384083842a084400d815500061a841be81c5042e081475887b5013a020c0e7821e8047087c04e400380361a840e280ab0046039c10c850b042a304c10881550f6a027410f802525ee000c07c91010302133c15885c103da1ac47fc8fd71de209147f585fd07f6052c12482871fea11ec0cc4245894236dc94c88b28157051c0c085dd003600942d1823d03ca07b414981b88047051c0c085dd0432142c07380ed00360094350876103da1ac412286f50dde17842f1809d043e092427c8413015609cc30486470c3221e443e8023037109ce01286a1042237cc18a84b9120d091628586a12682181c515899307f613e4124821e8433051c33980430295073e00d8211004a1ac40e2824503da09347e48ffb0af63fd20a5c01b004a1a8410881c503da1ac476b809d043e3ff40c08aed049243c423d81b88037052c3368b27003605040f686b11dad052e0ff81f3038e051c0e2814b02d1006e0a381ff038a05a400d816e839708641f341c5842a071204cc099039d07168c48211022d06260e581c504a60622137c65b039243d40cb426d8c8e193c593426b836616940da407d885e01f20b9c44102e5099e227817284bf10fc0b9407980f205ca12dc56302e50966281817284ab155c0b942518a9e05ca127c66302e509362bb8424849315dc24a42458aee46f2027c58f009d090e2c8804e8483164c027423f8912013a11ec5b1009d08ce2d9804e845b161c02741ad835a013a115c52b009d089e296804e8443166c027421f8b2e013a10dc737009d01ae34f806a840f0dec10342198bd60a9a0acc5df0e3a0562109c65902e508369a28b9a80eb30fc03a8b3a84132f64065858510ad05260a48172840f0c8c49940b1838e06e40b480b1035d080e88781d080bb017455a41ff80ba346a0fec05d14bd026602e809882eb01740ba416580ba0592001c05d000507ee02e89f083ef017453041f580ba29ea0f9c05d142d07c602e829a83db01742cc41e980ba272a0f2c05d0a21078e02e8bce83bf017418141dd80ba2fb20eac05d1919074e02e8bae83a3017461941cf80ba29fa0e6c05d1739072e02e8bbc8393017459141c780ba2cca0e2c05d16dd070e02e8b50837f017462c41b980ba32aa0dbc05d185506d602e8cee8367017468741af80ba334a0d5c05d17f5069602e8c048347017454c41a180ba2a420cfc05d15d5067602e8ac483330174581419780ba2c5a0c6c05d15e9062602e8b0e830f01740c380250605061e02e8ca880c31dbc452917f0ffe)))) (q (q (ReplayFast.packedGroup 6 0xbc820822900ce00c400080650272426c043846708c2305402890bf21860bd402583c7217203cc3f28abe8063000c00280590f7a00b439487490e9a018413d402d8e36000a002c00300b219ac8a287e91d4609940188167006a089411c908f0072018400180590cd6451475187e9006200d411b800100ca08e4847822504ca059c158802f2082021c2338461217e430c1e38051008a03cc08587e510522afc01690b9219e0e7c15d8004808b01147d682cd2135014608f811d202e07647f0403980c20ac402c904101323ce484d8d9d059a4a947d690b901fe00e455f926700f900c602c802f2082021402f805700b63ce485f8fad00c63f8407f85be805f000c02c8099142a27ec034808305620de4017866b0062095c831823b04d2014401b805700b63ce47d6806301fe02a4956807c80630264536402f805e00c403990d100d202644fd837906e64494000828521362bf48314073a1a202b404c89fb00b21bf404187bf029900c6034831b00061c6402c86690e4e1d2c5ee9041002a0264041806906aa48ec1b980310df601cc19c9017023e076c3dd9246805f000c0348059064600bc38c8bdd0cd21c9c04180150e9648ec1138031809e09042778194805f000c0348323006200bc02c8e8d0e36022c00a822700ee17a4335872a80d34104030808b16b242e404c8a2306b6423c0308069213501660018061011a1c6457f87290e921d3402c8f4f01362bbc041409b8136099202cc003011a269c79c8173218618ac0008247217e03748698aff0c1602645258bf120c604e402c92371f5a476c3bd8a12811b028c046809d1e710236046810f21350236051899d0119028e861825f02e63ce404b90d1217e371484d409d848e465485f40158132014c00a403b84b600ec6624099813a026479c8df902f23f8204ec0991e7205dc80b409980063a340b889e900c2000c3e18b471436087466791f112ea2a8c0f591370cd207e2045c9e90005020e0308b20810301840be406796222c6403385471649019e0018067057627ea033cb190a9a2c42021c04300ce2f64040806118a2033434b8695170600cc64f4067998a2f6468480290426066c506404397b22adc00c814300860a7c68480290c5d010e0a180670c5e020c1f2824b0085020e5e080818e623432021c0030e1603bc6868d0b0e621aa434580430c5e004c8ab40678d16343200cc00300f601fc00c82bb069e3314033808104ba09445428cca80cf000c15d8cc504a2000c54280671615006603f807b00320084030870b187e0ea44088125149d0066529807b04aa000c03f813b00322c440678cca80ff020c03f8a14810701840018c3f05760d3c66283a91032020407e8bb9150a2d72040c0611142396a03fc061187e01fc5dc900f01e101fe001806102e201ec12a8019043901ee5d9806b80c21c2c61f83a91022049465a406780c230fc5df803f162101868c4800280bb03845ec4053947229a2012cf25048e4252010c55301a1006e50a80490769005658090ce800b03d4434400382d2017400280610042000c0294005802a001400d800303f9006e0f1801b0562062402e81a50e16005403f87f080370604398802500060184385801500fe22443c8801b0132094c98790f280370ed4129801a804b0ac402e80610e1601fc0108164800700540128003038a0174030807f000a06840d2819f016e033c0f883e503fe0ed41258a76804b078c00a802502ae39a41a5828f00f62802012c015038a009202ec70b00fe1cd418b80af0e7a1ff41938061002a071402e4061802a084407b405380fe44cc0fa4025975a01fc0b24015830206bc01280150e62068c0e681e90e1201fc39e87fd031a03546fa81c301160772012c1af03021c2400b401580fe00540df81af03721c24012816f0302078c0c9838500a606dc1bd831b0105014e0298025811606fc0f88ac2802b2eb400a807f00c200940b44061802a014e0e3816f03020adc0b44015802a06da012c73500c10056051801480471a8437d82270f7e3912007c8c7046e240a004c0530a2500168c48009000a4bec8c4808100ce01ac8c4808100121c741bc80670046045c0b48e6905424bec0c8839306361ce4094813106920d0c0ac813703fe077c896809d0062003a011c39325f60c6c1a5842b068605ac961400f83022c04135800f05c21a8c0dc824908f6008c877400f836202940ce813b03810026004834b23120e4c734808125f644940b6833f02d64b0c0334009a312000c1174005811639a416382a30012003c1348159000a08ba007c009049600940b4826103be045c0f183b48013022c38e8e6904960094151839325f60c6c0f18379042a08041a5834302d64b0c055826103fe077c004800e8157242c115811880cf022c39c80f7043e019c0e2809d828202c40ff408b8116078c0ff871f10e206042ec81691dbe071a045c169004a06740f1808b00fe2f0405b824b07ca29dc92981ed0c8e04aa045c1810e16005c61f407f8d16060203dc6970e16078c44887911612071a035c1e72585018e7d69041037a3f82015c1331e6d00860d08143034900561bd831b002a45c4147836f070a4bec03f81af0e121ccc04e81930e661a5c4488791015500560c8802b004200940458014804306a40d38191035e1c2403f8733004a008400a837b0e72) (ReplayFast.packedGroup 6 0xec20389fb0396266c12790e0800f00cc00540058002021c04c808d00a20d9c000808701320234028804b001202bc05480e30e9a1d2c39f87490dca0014036810708e611c401184fb01ba045425d84a907ca02544458401002a09c428f81d7048603a409a8733170e221400d800d025a01aa002c001010e0264046805101521b9402580e3000a001c35b8026800b00040438099011a014405486e50096002405781bb01c601943a48475237204541328679002a09c40028a15145e012442b900120ba409c29b8e86800b000404380990e9246e404680510012001437f90af01d20096010855f00f50016000888b04ca019404380990e961cfc06d804f02be1ccc52a93450009001e000808701320234028800900ca1cfc3a4802304ca001c06d815f00cd001e000808701321d24011826508ae0194028808d0e9a1d2c46e80b5000e0124061900120ba3f2c2e1805309aa14dc40740078002014404380990e9a1d2c04688dd016a1d24011826508ae00240328067158e08d40038bc302f205dc7de40238806098c056401d84b60954018401380d20046000805107f100360008051142a222c39980e70abe01d2002c00100a200444fd4003806a00640aa8dab0006001450a808d1bfe0ea45118811001a279c98e400582aa006403f8dab0752206439e854d0d2633a2001c1550032000c1328fcb009215340268acc800700040aa80df056200140098023009601946d5802b000600bc012801880070ac400180791dca3d3c047809109ba0a5400e80e5055100be13286b31f9500ae15880651b5600bc012c6971585008e50a82b1000a27ec0aa80651b560352009c0730023020c2a68022800b001454686910e6201fc9a2400f8d520222005c3810d4602fc0a8400994362d1c06440058166018409e80828003032c000800501a20334008806700c6022c2de800917c63454685869304ba002c2e18e8e8013022c0338009008e2f645e58547177d0026045800500c603aa002c08b008600040628259000900060008087013601a402d808d00110006000800f002600ac84b8e5d004a3d3c1ba8037098a0614002402b868a025c0b98005212a447c7924013801e191c0008be300ce018c68a86931cb61dca007c001013a342c6758547199900060658001001e1ac402040018102018c033800f000203e423080451451003e892802d0116016c004874d0e92018c007802a800300040099101005a022c02f905300de018c00440018196000402a80710102018c0458469000a118484b8617214200f435c8bd90b86427201ec067007a03ae5d88d088103022c00440558d62019c51487ed21420104792802500c6117422c87e9000a425426b842d00560ac427984ed213a42642e18adf024209142bd817102f23e9c81d80551fb50096076802509ce306a020c0012142185c84b402b84ca01bc0404013a24a4404016890300b50046034809a801300240158513000a099c1a28011002600dc84b40138056144c0028013212900ae0048f4f005603ac020909681d720ec4a64041812e4252015c10d081500260048041000a00ac0a44041a61203ac67586b1268e1aa486481731e7d0026043805b0e961d24020800901d9010684b81731e4900ae0778345008200aa077c01302663cd203bc131025e01da076c00502663c92075c15304a23312065c02d00bd01fe384870b00fd017602e80cb17b21a6c66240e99466082206dc32d01b5030e024905a80c30184061407580c201d2073c0610419000e0a7800281c7018466740e180c2048a06fc0610fc503760308b3881b3018455e40d380c22b22068c06115ad03360308d9c8193018455140c580c22c5205dc06112e502de0308936816b018442740b380c2192a058c7d1000502be0309366815b483c00140aba36e000a054c06113010296030850e814701849b6409f9186000a04ec72d0005026e4d3800281331c9400140938e46000a046c75d0005021e38c8002810b018454b408380c230fa03ec061186101ce0308a2c80d319a4001406580c20c32031c66b0005017e395800280b71ca4001405980c2315202bc06117d501461a780028097018410e40458fd210b201cc64f000500de6e180e71a5900d6030811280630064552402f803229e2011c061188d00560308db2800b000c02c80150cd619a4002906300ce008c869802f04ae056a017c0030046434c02c80150cd22f8c35487c88047000c02c80150cd21ac200ac0030132434400a847d13f50056030800520c60a24142909b1e7248340004005800601643de800300b20054868866b0fd23a8c0028e8d004607bc3ec871b005e433c6a38b0102c608b4049402f8006018402c801521a219ac3f4802f0a6a430c2168ad7213500be675909b0006018402c801521a219ac3f491c7222e2b5c8698001085a05ea011c00300b20054868866b0006405c746871b00460eb40498269046e218a011c0030e361fa4751824b000a064404f80591d1a026450a89ef0dfe0c6c27e80c50192288c01b80571e723f841af8fad01fe046c0f0912300f900560018005013e016474680990c8e1cb438d847d226e27ec0418c6d029a00543a481010c62008c18e8076800b000c017847d00c22c84001800500b21ef4018908f224a000403380610272289c84d403180c20ac4002906300b2)) (q (ReplayFast.packedGroup 4 0x2c450c8a92801f004c00e40038002000c00983f8800700040dd8019001a050c001804a8017000400d800f17162dc40058a08801f0004033801b001a094c0078a6d1996016409f818e801f0034033800104a61a5c007800d0ff20c9436c8410801f004c00486470fbe1de41468079001e29c2003c0070011006e006804700cd005e3378008801b002400b800d1772000450a854d17890036031800c802f0024006806917c61a4c32387070f921cc4354888c801b003412d8bbe802b01a4004401380c60022006c0011429002e004806304b5002600080390012002c50580170012293c5328a5c801701cc004c009197200b40558020801300e42a6855f19c900060288000800f024c0004005802600040028087013202343a6874b0e92014406980bb0096038c0058009016e00cc05f8007028a075c0f3849680130004005808701320234028804b001200143a680dd08e611d4210800d11fa266405c80e0801b00040438099011a01440048473084211d43a6874901761d2c39f8cd9015a177c130831d062a092c06b8077044e0284051800d142a288c2948856801b11d41f2802500b9002e00080870132023402880a90096034c002873f0e920364003800b015a027c1308d2d00da02f2005c001000a01440438099011a034c02580d9000e) (q (ReplayFast.packedGroup 3 0x15a005c00900b2020c002802900d2000400680850286033a002c007001a016412b80090c8e1a4c0018083000208c42fb88770ffa00140348057020a49ec0424005800a005a001c0590012191c0418003005200349958066800700243238083000200340348067014e01f2000c01b0002000c02c40018002000c00980a48007000400d800f0032000c665855f1a11000e0078003001a002c00d8abb0c1622ec004801704da1ac40ad801d18fa04aa00ec007018e20cc4154019801e006c536400f8006002c009800f0032294c79d8a688033004c3e187750c1602c435880c11055003e00580130c16096c01d87c3001e) (ReplayFast.packedGroup 1 0x22005400080051a2a019c002800d007e000a002c0130021000e0338007001201643498003010600040068005005201a40058105003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34617 : (runProg 6 (evenMask 217) (s34617,get4 s34617 0) p34617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h56 h63 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z7204 u24 24),(R u1 Z3 1)⟩,⟨(R u80 Z790 80),(R Z4774 u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1751,(R Z5543 u106 106),Z1751,Z1751⟩,⟨Z2607,Z6292,Z2607,Z2607⟩⟩,⟨⟨Z165,Z3806,(R Z7596 u28 28),Z165⟩,⟨(R Z966 u84 84),(R Z4921 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨Z2735,(R Z6536 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R Z4162 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z5138 u84 84) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2964 121),Z6759,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4562 u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1546 126),Z5296,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2318 u46 46),(R Z6058 u24 24),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,Z7285,(R u65 Z24 65)⟩,⟨(R u80 Z809 80),(R Z4822 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1794,(R (R Z5576 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2644,Z6400,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R (R Z7696 u24 24) u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5003 u107 107),Z1051,Z1051⟩,⟨Z1937,(R Z5739 u117 117),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6600,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4215 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5172 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6822,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z621,(R Z4616 u107 107),Z621,Z621⟩,⟨Z1606,(R (R Z5354 u90 90) u107 107),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6116,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7357 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z4852,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1827 44),(R Z5619 u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2663,Z6448,Z2663,Z2663⟩⟩,⟨⟨Z294,Z3999,(R Z7746 u28 28),Z294⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨Z1969,(R Z5768 u106 106),Z1969,Z1969⟩,⟨(R u56 Z2890 56),Z6656,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z458,(R (R (R Z4312 u63 63) u90 90) u127 127),Z458,Z458⟩,⟨(R u91 Z1389 91),(R (R Z5204 u90 90) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,Z5974,Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6849,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4680 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u80 Z1652 80),(R (R Z5382 u90 90) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨Z3452,Z7047,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R Z7521 u24 24),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R (R Z4875 u63 63) u107 107) u127 127),Z909,Z909⟩,⟨Z1854,(R (R Z5668 u106 106) u117 117),Z1854,Z1854⟩,⟨(R u56 Z2684 56),(R Z6500 u24 24),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),Z7810,(R u71 Z319 71)⟩,⟨Z1128,(R (R Z5082 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z6731,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4443,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1472 u30 30),(R Z5264 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2256 44),Z6018,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3306 126),Z6887,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4732 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6214,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7132 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3609,(R (R Z7238 u24 24) u28 28),(R u1 Z9 1)⟩,⟨(R u80 Z796 80),(R (R Z4783 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1760 u106 106),(R Z5552 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2612,(R Z6362 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R Z188 u84 84),Z3827,(R Z7636 u24 24),(R Z188 u84 84)⟩,⟨Z986,(R (R Z4943 u90 90) u107 107),Z986,Z986⟩,⟨Z1899,(R Z5711 u106 106),Z1899,Z1899⟩,⟨Z2772,(R Z6548 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4174 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5150 u84 84) u106 106),Z1222,Z1222⟩,⟨Z2058,(R (R Z5842 u63 63) u127 127),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6768 u24 24),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4582 u106 106),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1556,Z5301,Z1556,Z1556⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7320,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4829 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2648,(R Z6409 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z268,Z3875,(R Z7705 u24 24),Z268⟩,⟨(R Z1072 u117 117),(R (R Z5017 u106 106) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R Z5748 u117 117),Z1951,Z1951⟩,⟨(R u56 Z2826 56),Z6622,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R Z5181 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2102 57),Z5902,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u108 108),(R Z6832 u24 24),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z631,Z4644,Z631,Z631⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R Z5363 u90 90) u106 106),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z6126 u24 24),Z2423,Z2423⟩,⟨Z3424,(R Z6985 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R Z7490 u24 24),(R u1 Z44 1)⟩,⟨Z859,(R Z4860 u106 106),Z859,Z859⟩,⟨(R u44 Z1832 44),Z5627,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2667 56),Z6460,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z298,(R Z4014 u107 107),(R Z7753 u28 28),Z298⟩,⟨Z1110,(R Z5061 u84 84),Z1110,Z1110⟩,⟨Z1974,(R Z5777 u106 106),Z1974,Z1974⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z6672,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z462,(R Z4383 u106 106),Z462,Z462⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2244 44),(R Z5986 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3201 126),Z6861,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4692 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1666 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6184,Z2488,Z2488⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R Z7567 u24 24),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4888 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,(R Z5674 u107 107),Z1863,Z1863⟩,⟨Z2700,(R Z6508 u24 24),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z4115,Z7825,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5108 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z6740,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4486,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1485,(R Z5270 u106 106),Z1485,Z1485⟩,⟨(R u44 Z2260 44),Z6028,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4742 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1724,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z6240,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3524,Z7145,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7246 u24 24),(R u1 Z16 1)⟩,⟨(R u80 Z800 80),(R (R Z4795 u90 90) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1764 u106 106),Z5561,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6374,Z2623,Z2623⟩⟩,⟨⟨(R Z192 u84 84),Z3833,(R Z7650 u28 28),(R Z192 u84 84)⟩,⟨Z1030,Z4977,Z1030,Z1030⟩,⟨(R Z1920 u117 117),(R Z5717 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6560 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,(R Z5853 u117 117),Z2071,Z2071⟩,⟨Z3018,(R Z6795 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R (R Z4587 u63 63) u106 106) u127 127),Z599,Z599⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2345,Z6084,Z2345,Z2345⟩,⟨Z3382,(R Z6948 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7325,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4839 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2655,Z6416,Z2655,Z2655⟩⟩,⟨⟨Z272,Z3879,(R Z7716 u24 24),Z272⟩,⟨Z1076,(R Z5027 u107 107),Z1076,Z1076⟩,⟨Z1957,(R (R Z5755 u106 106) u107 107),Z1957,Z1957⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6636,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4286 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2151 44),Z5918,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6837 u24 24),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z646,Z4650,Z646,Z646⟩,⟨(R u80 Z1640 80),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2429,(R Z6132 u28 28),Z2429,Z2429⟩,⟨Z3430,Z7017,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R Z7501 u24 24),(R u65 Z64 65)⟩,⟨Z873,(R Z4866 u106 106),Z873,Z873⟩,⟨(R u44 Z1836 44),(R (R Z5637 u63 63) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2672 56),Z6476,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4046 u63 63) u127 127),(R Z7761 u28 28),(R u7 Z305 7)⟩,⟨Z1116,(R Z5067 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6688,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4408 u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1439,Z5245,Z1439,Z1439⟩,⟨(R u44 Z2248 44),Z5996,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3205 126),Z6867,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4708 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2500 80),(R Z6194 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3778,(R Z7586 u24 24),Z141⟩,⟨(R Z938 u27 27),(R (R (R Z4900 u63 63) u117 117) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1868 u108 108),(R Z5683 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2716 u84 84),(R Z6516 u24 24),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4135 u84 84),Z7842,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5119 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5819 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6747,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R (R Z4511 u63 63) u127 127),Z546,Z546⟩,⟨Z1497,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1497,Z1497⟩,⟨(R u44 Z2266 44),Z6032,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4752 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5524,Z1735,Z1735⟩,⟨Z2581,(R Z6254 u28 28),Z2581,Z2581⟩,⟨Z3534,Z7156,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7255 u28 28),(R u65 Z20 65)⟩,⟨(R u80 Z805 80),(R Z4817 u107 107),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1788,Z5567,Z1788,Z1788⟩,⟨Z2634,Z6384,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R (R Z7691 u24 24) u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4989,Z1044,Z1044⟩,⟨Z1924,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z6580,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,Z4199,Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z4600 u107 107),Z609,Z609⟩,⟨(R u91 Z1585 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2382 126),Z6102,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z6962,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7338,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4845 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1823 44),(R Z5612 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2659,Z6432,Z2659,Z2659⟩⟩,⟨⟨Z290,Z3983,(R Z7736 u28 28),Z290⟩,⟨(R (R Z1100 u24 24) u30 30),Z5045,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1962,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1962,Z1962⟩,⟨(R (R Z2876 u120 120) u127 127),Z6648,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R Z4306 u90 90),Z450,Z450⟩,⟨(R u91 Z1384 91),(R Z5197 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2198 44),Z5960,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨(R u80 Z1646 80),(R (R Z5376 u90 90) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6148,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R Z7516 u24 24),(R u65 Z68 65)⟩,⟨Z882,(R Z4870 u107 107),Z882,Z882⟩,⟨Z1847,(R (R Z5652 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u56 Z2678 56),(R (R Z6494 u24 24) u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4058 u90 90),(R Z7768 u28 28),(R u7 Z315 7)⟩,⟨Z1124,(R (R Z5076 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5794 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z6713,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4419 u63 63) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1459,Z5256,Z1459,Z1459⟩,⟨(R u44 Z2252 44),Z6004,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3209 126),Z6876,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,(R (R (R Z4718 u63 63) u117 117) u127 127),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6204,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3508,(R Z7107 u24 24),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z161,Z3786,(R Z7591 u28 28),Z161⟩,⟨(R Z943 u27 27),(R (R Z4911 u84 84) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨Z2723,(R Z6527 u24 24),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4151 u84 84) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,(R (R Z5827 u63 63) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4548,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u126 Z1535 126),Z5287,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2308,Z6048,Z2308,Z2308⟩,⟨Z3335,Z6900,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4764 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z5534,Z1739,Z1739⟩,⟨Z2589,Z6268,Z2589,Z2589⟩,⟨Z3568,Z7166,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7216 u24 24),(R u1 Z5 1)⟩,⟨(R u80 Z791 80),(R Z4775 u107 107),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1754,(R Z5544 u106 106),Z1754,Z1754⟩,⟨Z2608,(R Z6358 u24 24),Z2608,Z2608⟩⟩,⟨⟨Z166,Z3809,Z7613,Z166⟩,⟨Z973,Z4931,Z973,Z973⟩,⟨Z1895,(R (R Z5707 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2740,(R Z6538 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),(R Z4166 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),(R (R Z5837 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6761,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z578 80),(R Z4564 u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1547 u90 90),(R (R Z5297 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2320 u46 46),(R Z6060 u24 24),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,Z7290,(R u65 Z25 65)⟩,⟨(R u80 Z810 80),(R (R Z4825 u63 63) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1797,(R Z5577 u117 117),Z1797,Z1797⟩,⟨Z2645,Z6404,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R Z7698 u24 24),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5010,Z1054,Z1054⟩,⟨Z1943,Z5741,Z1943,Z1943⟩,⟨(R u126 Z2818 126),Z6602,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5176 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5875,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3115,Z6826,Z3115,Z3115⟩⟩,⟨⟨Z623,(R (R (R Z4618 u63 63) u107 107) u127 127),Z623,Z623⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7360 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4853,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R (R Z5621 u107 107) u117 117),Z1828,Z1828⟩,⟨Z2664,(R Z6450 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z295,Z4002,(R Z7749 u28 28),Z295⟩,⟨Z1106,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1106,Z1106⟩,⟨Z1971,(R Z5772 u106 106),Z1971,Z1971⟩,⟨(R (R u56 Z2899 56) u64 64),Z6664,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z459,Z4371,Z459,Z459⟩,⟨(R u91 Z1390 91),(R Z5206 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2208,Z5976,Z2208,Z2208⟩,⟨(R u126 Z3198 126),Z6856,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4686,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1654,(R (R Z5383 u90 90) u107 107),Z1654,Z1654⟩,⟨(R u44 Z2459 44),Z6168,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3454,Z7048,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4882 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R Z5670 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2685 56),(R Z6502 u24 24),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4088 u107 107),Z7821,(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6735,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,Z4464,Z515,Z515⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨(R u44 Z2257 44),Z6020,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6888,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4738,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7135 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R Z7240 u24 24),(R u1 Z12 1)⟩,⟨(R u80 Z797 80),(R (R Z4789 u90 90) u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1761,(R (R Z5555 u107 107) u117 117),Z1761,Z1761⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z189,Z3828,(R Z7637 u24 24),Z189⟩,⟨(R Z994 u28 28),(R Z4946 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1902,(R (R Z5713 u106 106) u117 117),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6550 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4176 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R (R Z5151 u84 84) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,(R (R Z5846 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6772,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z586,(R Z4583 u106 106),Z586,Z586⟩,⟨(R Z1574 u27 27),(R (R Z5302 u63 63) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7321 u24 24),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),Z4836,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),(R (R Z5586 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2649,(R Z6410 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z269,Z3876,(R Z7711 u24 24),Z269⟩,⟨(R Z1073 u117 117),(R Z5019 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1952,(R (R Z5752 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u56 Z2832 56),Z6628,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4274 u90 90) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5906,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u108 108),(R Z6833 u24 24),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z632,(R (R Z4646 u63 63) u127 127),Z632,Z632⟩,⟨(R u80 Z1635 80),(R (R Z5364 u90 90) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2425 u63 63),(R Z6127 u24 24),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3425,(R Z6991 u24 24),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z864,(R Z4861 u106 106),Z864,Z864⟩,⟨(R u44 Z1833 44),(R Z5628 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2668,Z6464,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z4022,(R Z7754 u28 28),(R u7 Z302 7)⟩,⟨Z1113,(R (R Z5063 u84 84) u106 106),Z1113,Z1113⟩,⟨Z1975,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2935 57),Z6680,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z464,Z4390,Z464,Z464⟩,⟨(R u91 Z1426 91),(R Z5237 u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2245 44),(R Z5988 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3202 126),Z6863,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z683,Z4704,Z683,Z683⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2489 80),Z6188,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3495,(R Z7084 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),Z4889,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1865 u108 108),(R (R Z5676 u107 107) u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2706,(R Z6510 u24 24),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),Z4116,Z7830,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z6741,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4490,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1487,(R Z5271 u106 106),Z1487,Z1487⟩,⟨(R u44 Z2261 44),Z6029,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4747 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1726,Z5516,Z1726,Z1726⟩,⟨Z2560,Z6244,Z2560,Z2560⟩,⟨Z3528,Z7151,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R Z7247 u24 24),(R u1 Z17 1)⟩,⟨(R u80 Z802 80),(R Z4797 u90 90),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1765,(R Z5562 u117 117),Z1765,Z1765⟩,⟨Z2625,Z6376,Z2625,Z2625⟩⟩,⟨⟨Z194,Z3854,Z7671,Z194⟩,⟨Z1032,(R Z4981 u106 106),Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R Z5718 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6562 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5158 u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z5855,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,(R Z4594 u107 107),Z602,Z602⟩,⟨(R u91 Z1580 91),(R (R Z5312 u63 63) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2346,Z6092,Z2346,Z2346⟩,⟨Z3384,Z6959,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z7326,(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R Z4840 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1820 44),Z5606,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2656,Z6422,Z2656,Z2656⟩⟩,⟨⟨Z287,Z3881,(R Z7717 u24 24),Z287⟩,⟨Z1082,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1082,Z1082⟩,⟨Z1959,(R (R Z5756 u106 106) u107 107),Z1959,Z1959⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6642,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R Z4290 u90 90),Z436,Z436⟩,⟨(R u91 Z1375 91),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2161 u46 46),Z5947,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6838 u24 24),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,Z4656,Z647,Z647⟩,⟨(R u80 Z1642 80),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2431,Z6136,Z2431,Z2431⟩,⟨Z3441,Z7020,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R (R Z7512 u24 24) u28 28),(R u65 Z65 65)⟩,⟨Z875,(R (R (R Z4867 u63 63) u106 106) u127 127),Z875,Z875⟩,⟨Z1837,Z5641,Z1837,Z1837⟩,⟨(R u56 Z2673 56),Z6484,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4051 u84 84),(R Z7762 u28 28),(R u7 Z306 7)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4414,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5248 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2249 44),Z5998,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3206 126),Z6868,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4714 u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1689 65),(R Z5397 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u108 108),(R Z6196 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3503,Z7100,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z155,Z3780,(R Z7588 u28 28),Z155⟩,⟨Z940,(R (R Z4903 u63 63) u127 127),Z940,Z940⟩,⟨(R Z1869 u108 108),(R (R Z5686 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6522 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4142 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6748,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,(R Z4514 u106 106),Z548,Z548⟩,⟨Z1498,(R Z5279 u107 107),Z1498,Z1498⟩,⟨(R u44 Z2267 44),Z6036,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4758 u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,Z5525,Z1736,Z1736⟩,⟨Z2582,(R Z6256 u28 28),Z2582,Z2582⟩,⟨Z3563,Z7158,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7273,(R u65 Z21 65)⟩,⟨(R u80 Z806 80),Z4818,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1789,(R Z5568 u117 117),Z1789,Z1789⟩,⟨Z2640,Z6390,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R (R Z7692 u24 24) u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z4993 u107 107),Z1046,Z1046⟩,⟨Z1925,(R (R Z5731 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6584,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5167 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2081 u120 120),(R (R Z5862 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6811,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z615,(R Z4602 u107 107),Z615,Z615⟩,⟨(R u91 Z1590 91),(R Z5346 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2384 126),Z6104,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z6964,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7343 u24 24) u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4847,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R (R Z5613 u106 106) u117 117),Z1824,Z1824⟩,⟨Z2660,Z6440,Z2660,Z2660⟩⟩,⟨⟨Z291,(R Z3986 u90 90),(R Z7739 u28 28),Z291⟩,⟨(R Z1101 u30 30),(R (R Z5046 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,(R Z5761 u106 106),Z1963,Z1963⟩,⟨(R (R Z2877 u117 117) u127 127),Z6650,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z452,(R Z4307 u90 90),Z452,Z452⟩,⟨(R u91 Z1386 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2200,Z5962,Z2200,Z2200⟩,⟨(R u62 Z3181 62),(R Z6845 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z652,(R (R Z4670 u63 63) u127 127),Z652,Z652⟩,⟨(R u80 Z1649 80),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2451 u127 127),Z6152,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z7041,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7517 u24 24),(R u65 Z69 65)⟩,⟨Z885,(R Z4871 u107 107),Z885,Z885⟩,⟨Z1848,(R Z5653 u106 106),Z1848,Z1848⟩,⟨(R u56 Z2679 56),(R (R Z6495 u24 24) u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4059 u90 90),Z7780,(R u7 Z316 7)⟩,⟨Z1125,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6714,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4420 u63 63) u127 127),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1461,(R (R Z5257 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u44 Z2253 44),Z6008,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3210 126),Z6882,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5403 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z6206,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3509,(R (R Z7118 u24 24) u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z162,Z3801,(R Z7592 u28 28),Z162⟩,⟨(R u91 Z954 91),(R (R Z4912 u84 84) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨Z2729,(R Z6528 u24 24),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4152 u84 84) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5131 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5828 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4551 u63 63) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u126 Z1536 126),(R Z5288 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6049,Z2310,Z2310⟩,⟨Z3351,(R Z6906 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z785 80),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1741,Z5540,Z1741,Z1741⟩,⟨Z2596,Z6272,Z2596,Z2596⟩,⟨Z3569,Z7171,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7217 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z794 80),Z4778,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1757,(R Z5549 u106 106),Z1757,Z1757⟩,⟨Z2610,(R Z6359 u24 24),Z2610,Z2610⟩⟩,⟨⟨Z182,Z3823,(R (R Z7633 u24 24) u28 28),Z182⟩,⟨Z974,Z4935,Z974,Z974⟩,⟨Z1897,(R Z5709 u106 106),Z1897,Z1897⟩,⟨Z2741,(R Z6542 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨Z2052,(R Z5839 u117 117),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6765,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z580,(R Z4566 u106 106),Z580,Z580⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨Z2332,(R Z6062 u28 28),Z2332,Z2332⟩,⟨Z3359,(R Z6921 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7307,(R u65 Z26 65)⟩,⟨Z811,Z4826,Z811,Z811⟩,⟨(R Z1813 u107 107),(R (R Z5580 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2646,(R Z6406 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z247,Z3873,(R Z7703 u24 24),Z247⟩,⟨Z1060,(R (R Z5012 u106 106) u107 107),Z1060,Z1060⟩,⟨(R Z1948 u46 46),(R (R Z5742 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6604,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4251 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),Z5887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3118 u108 108),(R (R Z6829 u24 24) u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z625,(R (R (R Z4619 u63 63) u107 107) u127 127),Z625,Z625⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6120,Z2402,Z2402⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z7381,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4855 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1829 44),(R Z5623 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2665,(R Z6452 u24 24),Z2665,Z2665⟩⟩,⟨⟨Z296,Z4006,(R Z7751 u28 28),Z296⟩,⟨Z1108,(R (R Z5056 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1972,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1972,Z1972⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6666,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z460,Z4375,Z460,Z460⟩,⟨(R u91 Z1391 91),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u126 Z3199 126),Z6858,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4688,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R (R Z5384 u90 90) u107 107),Z1659,Z1659⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6172,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3456,Z7052,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R Z7529 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4885 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1857,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1857,Z1857⟩,⟨Z2694,(R Z6504 u24 24),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z4098,Z7822,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),(R Z6737 u24 24),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4466 u63 63) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1476,(R (R Z5268 u106 106) u107 107),Z1476,Z1476⟩,⟨(R u44 Z2258 44),Z6022,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4739,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5413 u90 90) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7140,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R Z7241 u24 24),(R u1 Z13 1)⟩,⟨(R u80 Z798 80),(R (R Z4790 u90 90) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1762 u106 106),(R Z5557 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2619,Z6368,Z2619,Z2619⟩⟩,⟨⟨(R Z190 u84 84),Z3829,(R Z7642 u24 24),(R Z190 u84 84)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4948 u90 90) u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1908,(R Z5715 u106 106),Z1908,Z1908⟩,⟨(R u62 Z2777 62),(R Z6552 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4182 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5153 u84 84) u106 106) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6778,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4584 u106 106),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1577 u63 63),(R (R Z5306 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨Z3376,Z6929,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7322 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4837 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5588 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2651,(R Z6411 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z270,Z3877,(R Z7713 u24 24),Z270⟩,⟨(R Z1074 u117 117),(R Z5023 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R (R Z5753 u106 106) u107 107),Z1953,Z1953⟩,⟨Z2838,Z6632,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4278 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),(R Z5185 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2128 121),(R Z5910 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3123 u108 108),(R Z6834 u24 24),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z635,(R (R Z4647 u63 63) u127 127),Z635,Z635⟩,⟨Z1637,(R (R Z5369 u90 90) u117 117),Z1637,Z1637⟩,⟨(R Z2426 u63 63),(R Z6128 u24 24),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3427,(R Z6996 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7494,(R u65 Z62 65)⟩,⟨Z866,(R Z4862 u106 106),Z866,Z866⟩,⟨Z1834,(R (R Z5631 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2670,Z6468,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z303 7),Z4026,(R Z7757 u28 28),(R u7 Z303 7)⟩,⟨Z1114,(R (R Z5064 u84 84) u107 107),Z1114,Z1114⟩,⟨Z1976,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2936 57),Z6682,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z467,Z4392,Z467,Z467⟩,⟨(R u91 Z1427 91),Z5239,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2246 44),(R Z5990 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 Z3203 126),Z6864,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4706 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2490 80),(R Z6190 u24 24),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3498,Z7095,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R (R Z7578 u24 24) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4893 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),(R Z5678 u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6512 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4119 u63 63) u127 127),Z7835,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),Z6743,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4498 u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1495,(R (R Z5273 u106 106) u117 117),Z1495,Z1495⟩,⟨(R u44 Z2262 44),Z6030,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4749,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1729,Z5519,Z1729,Z1729⟩,⟨Z2576,Z6248,Z2576,Z2576⟩,⟨Z3530,Z7153,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7250 u28 28),(R u1 Z18 1)⟩,⟨(R u80 Z803 80),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1779,(R (R Z5565 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2630,Z6380,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R (R Z7689 u24 24) u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z4982 u107 107),Z1038,Z1038⟩,⟨(R Z1922 u117 117),(R Z5719 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6572,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1235,(R (R Z5159 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2078,(R (R Z5856 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z6799,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z605,(R Z4596 u107 107),Z605,Z605⟩,⟨Z1581,(R (R Z5330 u90 90) u106 106),Z1581,Z1581⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨Z3385,(R Z6960 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7327,(R u65 Z34 65)⟩,⟨(R u1 Z830 1),Z4842,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1821,(R (R Z5608 u106 106) u107 107),Z1821,Z1821⟩,⟨Z2657,Z6424,Z2657,Z2657⟩⟩,⟨⟨Z288,Z3974,(R Z7721 u24 24),Z288⟩,⟨(R (R Z1097 u24 24) u30 30),Z5040,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1960,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1960,Z1960⟩,⟨(R (R Z2874 u117 117) u120 120),Z6644,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z440,(R Z4291 u90 90),Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z5195 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 Z2194 44),Z5956,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z649,Z4666,Z649,Z649⟩,⟨Z1643,(R (R Z5374 u90 90) u106 106),Z1643,Z1643⟩,⟨(R (R Z2448 u107 107) u127 127),Z6142,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3443,Z7024,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7513 u24 24),(R u65 Z66 65)⟩,⟨Z877,(R Z4868 u107 107),Z877,Z877⟩,⟨(R u44 Z1838 44),(R (R Z5642 u63 63) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2675,Z6488,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),Z4054,(R Z7766 u28 28),(R u7 Z309 7)⟩,⟨Z1119,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z5789 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),Z6710,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4416,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1447,(R Z5249 u107 107),Z1447,Z1447⟩,⟨(R u44 Z2250 44),Z6000,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3207 126),Z6871,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4715 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1692 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6200,Z2507,Z2507⟩,⟨Z3505,Z7101,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3782,(R Z7589 u28 28),Z158⟩,⟨(R Z941 u27 27),(R Z4904 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1870 u108 108),Z5691,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6524 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4146 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5125 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4536,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1499,(R Z5283 u107 107),Z1499,Z1499⟩,⟨(R u44 Z2268 44),Z6040,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4759 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨Z2585,Z6260,Z2585,Z2585⟩,⟨Z3564,Z7162,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7281,(R u65 Z22 65)⟩,⟨(R u80 Z807 80),Z4819,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1790,Z5570,Z1790,Z1790⟩,⟨Z2642,Z6392,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R (R Z7694 u24 24) u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5000,Z1047,Z1047⟩,⟨Z1928,(R Z5734 u117 117),Z1928,Z1928⟩,⟨(R u62 Z2792 62),Z6592,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4203,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5168 u84 84) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2082 u120 120),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6817,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z618,(R Z4614 u107 107),Z618,Z618⟩,⟨(R u91 Z1591 91),(R Z5350 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2388 126),Z6108,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R Z7346 u24 24),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z4848 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5615 u106 106),Z1825,Z1825⟩,⟨Z2661,Z6442,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3994,(R Z7741 u28 28),Z292⟩,⟨(R (R Z1102 u24 24) u30 30),Z5049,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1966,(R Z5766 u106 106),Z1966,Z1966⟩,⟨(R u56 Z2881 56),Z6652,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z453,(R Z4308 u90 90),Z453,Z453⟩,⟨(R u91 Z1387 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2202,Z5964,Z2202,Z2202⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6846 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4671 u63 63) u127 127),Z657,Z657⟩,⟨Z1650,(R (R Z5380 u90 90) u106 106),Z1650,Z1650⟩,⟨(R (R Z2452 u107 107) u127 127),Z6158,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3449,(R Z7042 u24 24),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R Z7519 u24 24),(R u65 Z70 65)⟩,⟨Z887,(R (R Z4872 u107 107) u117 117),Z887,Z887⟩,⟨Z1850,(R (R Z5663 u106 106) u107 107),Z1850,Z1850⟩,⟨Z2681,(R (R Z6496 u24 24) u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),(R Z4082 u106 106),Z7798,(R u7 Z317 7)⟩,⟨Z1126,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5796 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z6720 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R Z4431 u106 106),Z493,Z493⟩,⟨Z1464,(R Z5258 u106 106),Z1464,Z1464⟩,⟨(R u44 Z2254 44),Z6010,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3302 126),Z6884,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4730 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6208,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3510,(R Z7126 u24 24),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z163,Z3803,(R Z7594 u28 28),Z163⟩,⟨(R u91 Z958 91),(R Z4915 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨Z2731,(R Z6530 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z334,(R (R Z4154 u84 84) u107 107),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R (R Z5831 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z574,(R (R Z4554 u106 106) u107 107),Z574,Z574⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z787 80),(R Z4768 u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1744,(R (R Z5541 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2602,Z6276,Z2602,Z2602⟩,⟨Z3570,Z7172,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3606,(R Z7227 u24 24),(R u1 Z7 1)⟩,⟨(R u80 Z795 80),Z4782,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1759 u106 106),(R Z5551 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2611,(R Z6360 u24 24),Z2611,Z2611⟩⟩,⟨⟨Z185,Z3824,(R Z7634 u24 24),Z185⟩,⟨Z980,(R Z4939 u90 90),Z980,Z980⟩,⟨Z1898,(R Z5710 u106 106),Z1898,Z1898⟩,⟨Z2744,(R Z6544 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4172 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1210,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1210,Z1210⟩,⟨Z2057,Z5841,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6767,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4570 u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1555,(R Z5299 u117 117),Z1555,Z1555⟩,⟨Z2334,Z6068,Z2334,Z2334⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7309 u24 24),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4828 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5582 u117 117),Z1814,Z1814⟩,⟨Z2647,(R Z6408 u24 24),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3874,(R Z7704 u24 24),Z267⟩,⟨Z1070,(R Z5014 u106 106),Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R (R Z5746 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,Z6610,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5178 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5890,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3119,(R Z6830 u24 24),Z3119,Z3119⟩⟩,⟨⟨Z628,(R Z4636 u117 117),Z628,Z628⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2422 u63 63),Z6124,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3422,(R (R Z6982 u24 24) u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7489,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R Z4859 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1831,Z1831⟩,⟨Z2666,(R Z6456 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z297,(R Z4010 u106 106),(R Z7752 u28 28),Z297⟩,⟨Z1109,(R Z5060 u84 84),Z1109,Z1109⟩,⟨Z1973,(R (R Z5775 u106 106) u117 117),Z1973,Z1973⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z6668,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z461,(R Z4382 u106 106),Z461,Z461⟩,⟨(R u91 Z1392 91),Z5227,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2243 44),Z5984,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3200 126),Z6860,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4691 u63 63) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2484 80),Z6180,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3458,Z7066,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,Z7547,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),Z4887,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,(R Z5673 u107 107),Z1860,Z1860⟩,⟨Z2695,(R Z6506 u24 24),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z4114,Z7824,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5107 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5805 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z6738 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4478 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1484,(R Z5269 u106 106),Z1484,Z1484⟩,⟨(R u44 Z2259 44),Z6024,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3318,(R Z6890 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4741 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1723,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z7144,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7245 u24 24),(R u1 Z15 1)⟩,⟨(R u80 Z799 80),(R Z4793 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2620,Z6370,Z2620,Z2620⟩⟩,⟨⟨(R Z191 u84 84),Z3830,(R Z7647 u28 28),(R Z191 u84 84)⟩,⟨Z1023,(R Z4950 u90 90),Z1023,Z1023⟩,⟨Z1919,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1919,Z1919⟩,⟨(R u62 Z2780 62),(R Z6559 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4184 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5155 u84 84) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R Z5852 u63 63) u127 127),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6794,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5308 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2344,Z6082,Z2344,Z2344⟩,⟨Z3380,Z6931,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7324,(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z4838,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R Z5589 u107 107),Z1818,Z1818⟩,⟨Z2652,(R Z6412 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z271,Z3878,(R Z7715 u24 24),Z271⟩,⟨(R Z1075 u117 117),(R (R Z5025 u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,(R (R Z5754 u106 106) u107 107),Z1954,Z1954⟩,⟨(R Z2851 u63 63),Z6634,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5915 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3124,(R Z6836 u24 24),Z3124,Z3124⟩⟩,⟨⟨Z644,(R (R Z4648 u63 63) u127 127),Z644,Z644⟩,⟨(R u80 Z1638 80),(R Z5371 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2427 u63 63),(R Z6130 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3428,(R Z6999 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7495,(R u65 Z63 65)⟩,⟨Z869,(R (R Z4864 u106 106) u117 117),Z869,Z869⟩,⟨(R u44 Z1835 44),Z5632,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2671 56),Z6472,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4042,(R Z7760 u28 28),(R u7 Z304 7)⟩,⟨Z1115,(R Z5066 u84 84),Z1115,Z1115⟩,⟨Z1977,(R (R Z5784 u106 106) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z6684,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z477,Z4397,Z477,Z477⟩,⟨(R u91 Z1430 91),Z5241,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2247 44),(R Z5992 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3204 126),Z6866,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4707 u63 63) u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1674 1),(R Z5395 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2495 80),(R Z6192 u24 24),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3500,(R Z7096 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R Z7581 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4897 u63 63) u127 127),Z917,Z917⟩,⟨Z1867,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1867,Z1867⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6514 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4133 u84 84),Z7840,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6745,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4510 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1496,(R Z5275 u106 106),Z1496,Z1496⟩,⟨(R u44 Z2264 44),Z6031,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R Z4751 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5522 u106 106),Z1734,Z1734⟩,⟨Z2579,(R Z6252 u24 24),Z2579,Z2579⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7252 u28 28),(R u65 Z19 65)⟩,⟨(R u80 Z804 80),(R Z4816 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1787,Z5566,Z1787,Z1787⟩,⟨Z2632,Z6382,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R (R Z7690 u24 24) u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,Z4986,Z1041,Z1041⟩,⟨(R Z1923 u117 117),(R (R Z5721 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6576,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4197,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z5858 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3032 57),(R Z6807 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z606,(R Z4598 u107 107),Z606,Z606⟩,⟨Z1582,(R Z5333 u90 90),Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z6100,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7331,Z35⟩,⟨(R u65 Z840 65),Z4843,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5611 u106 106),Z1822,Z1822⟩,⟨Z2658,Z6428,Z2658,Z2658⟩⟩,⟨⟨Z289,(R Z3978 u84 84),(R Z7732 u24 24),Z289⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5041 u63 63) u127 127),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1961,(R (R Z5759 u106 106) u107 107),Z1961,Z1961⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6646,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z447,(R Z4294 u90 90),Z447,Z447⟩,⟨(R u91 Z1379 91),(R Z5196 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2196 44),Z5958,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z650,Z4667,Z650,Z650⟩,⟨(R u80 Z1644 80),(R (R Z5375 u90 90) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2449 u107 107),Z6144,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7039,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7515 u24 24),(R u65 Z67 65)⟩,⟨Z879,(R Z4869 u107 107),Z879,Z879⟩,⟨Z1845,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1845,Z1845⟩,⟨(R u56 Z2677 56),Z6492,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4055,(R Z7767 u28 28),(R u7 Z312 7)⟩,⟨Z1123,(R (R Z5075 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),Z6712,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4418 u63 63) u127 127),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1458,Z5251,Z1458,Z1458⟩,⟨(R u44 Z2251 44),Z6002,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3208 126),Z6875,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z703,(R Z4716 u117 117),Z703,Z703⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6202,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z7106,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3783,(R Z7590 u28 28),Z160⟩,⟨(R Z942 u27 27),(R (R Z4905 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1871,(R (R Z5692 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2722,(R Z6526 u24 24),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4150 u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5128 u84 84) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5824 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6753 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4546,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u126 Z1530 126),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨Z3333,Z6899,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),(R Z4762 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,(R (R Z5531 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2586,Z6264,Z2586,Z2586⟩,⟨Z3566,Z7165,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7284,(R u65 Z23 65)⟩,⟨(R u80 Z808 80),Z4821,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1791,(R (R Z5571 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2643,Z6394,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R (R Z7695 u24 24) u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5002 u106 106),Z1049,Z1049⟩,⟨Z1931,(R (R Z5737 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6596,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R (R Z5868 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3071,(R Z6818 u24 24),Z3071,Z3071⟩⟩,⟨⟨Z620,(R Z4615 u107 107),Z620,Z620⟩,⟨(R Z1603 u127 127),(R (R Z5353 u90 90) u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2390 126),Z6114,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z6971 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7348 u24 24),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4849 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1826 44),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2662,Z6446,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3995,(R Z7743 u28 28),Z293⟩,⟨Z1103,(R (R Z5050 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1968,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1968,Z1968⟩,⟨(R u56 Z2884 56),Z6654,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z456,(R (R (R Z4311 u63 63) u90 90) u127 127),Z456,Z456⟩,⟨(R u91 Z1388 91),(R Z5201 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2206,Z5968,Z2206,Z2206⟩,⟨(R u126 Z3195 126),(R Z6847 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4678 u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1651 80),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6160,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3451,(R Z7043 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R Z7520 u24 24),(R u65 Z71 65)⟩,⟨Z897,(R Z4874 u107 107),Z897,Z897⟩,⟨Z1851,(R Z5665 u106 106),Z1851,Z1851⟩,⟨(R u56 Z2683 56),(R Z6498 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4083 u106 106),Z7800,(R u71 Z318 71)⟩,⟨Z1127,(R (R Z5081 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z5797 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z494,(R Z4435 u107 107),Z494,Z494⟩,⟨(R Z1470 u30 30),Z5261,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2255 44),Z6012,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3303 126),Z6885,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4731 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5406 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6212,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7130 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z164,Z3805,(R Z7595 u28 28),Z164⟩,⟨(R u91 Z961 91),(R Z4919 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1893,(R (R Z5701 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2732,(R Z6532 u24 24),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4156 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5136 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R Z5833 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2963 121),Z6758,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z575,(R (R Z4556 u106 106) u107 107),Z575,Z575⟩,⟨(R u126 Z1542 126),(R Z5294 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2316 u46 46),Z6056,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,Z6915,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z788 80),Z4772,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1750,(R (R Z5542 u106 106) u107 107),Z1750,Z1750⟩,⟨Z2605,Z6284,Z2605,Z2605⟩,⟨Z3589,Z7175,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34617 ok34617)
