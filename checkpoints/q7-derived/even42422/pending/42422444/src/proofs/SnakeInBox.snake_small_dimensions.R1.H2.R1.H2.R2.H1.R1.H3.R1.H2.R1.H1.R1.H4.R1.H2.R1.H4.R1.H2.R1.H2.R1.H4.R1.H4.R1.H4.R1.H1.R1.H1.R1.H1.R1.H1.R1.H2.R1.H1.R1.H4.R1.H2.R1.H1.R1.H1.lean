import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29872 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139652607492186) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 891813890416492552) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 69826908110910)) (node (node (lf 253969) (lf 1130485979774369812) (lf 253969) (lf 253969)) (node (lf 16577454231) (lf 7674737328758622568468) (lf 16577454231) (lf 16577454231)) (lf 105785658228184424664121374) (lf 3227943)) (node (node (lf 86871620378770) (lf 134703462531104) (lf 86871620378770) (lf 86871620378770)) (node (lf 13624713411) (lf 101166210138144) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 119856968712216)) (node (node (lf 6375596055) (lf 138003608961118) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035271) (lf 7674755366246876266558) (lf 128107132035271) (lf 128107132035271)) (lf 811091) (lf 1867876))) (node (node (node (lf 1409359877) (lf 1130480481410842632) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 6272559594774731063308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709085524113) (lf 17249018081)) (node (node (lf 139277) (lf 1130517865612050452) (lf 139277) (lf 139277)) (node (lf 34638576050203) (lf 891795194289324054) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3350935)) (node (node (lf 828746454143238280) (lf 1130507971080994852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571876035) (lf 999913472794427424) (lf 125907571876035) (lf 125907571876035)) (lf 1908841) (lf 7379562406379015110684)) (node (node (lf 87046201075363972919787536) (lf 1130512371275055172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500821782594) (lf 8781695123058330501190) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1859795) (lf 7527172396562072010796))) (node (node (node (lf 13221798021) (lf 1103489669972656136) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7674539165976971395084) (lf 12819226791) (lf 12819226791)) (lf 794649) (lf 3326217)) (node (node (lf 3422773267) (lf 1130511268676403222) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 8560145016600784257046) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3260753)) (node (node (lf 102814874558611) (lf 1130507971215212582) (lf 102814874558611) (lf 102814874558611)) (node (lf 1468229558448218178) (lf 1071957877524906022) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 136355080077512) (lf 1409068)) (node (node (lf 6778298403) (lf 1130534361642156102) (lf 6778298403) (lf 6778298403)) (lf 130306155323595) (lf 2039929) (lf 8486484160886587736122))) (node (node (node (lf 42334217805837) (lf 1130494775330652172) (lf 42334217805837) (lf 42334217805837)) (node (lf 409636) (lf 8781325800401094754324) (lf 409636) (lf 409636)) (lf 120410684874907) (lf 3293463)) (node (node (lf 86321931657363) (lf 1130512368456482842) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114325167) (lf 8781695096670051434518) (lf 17114325167) (lf 17114325167)) (lf 9003056068993060733092) (lf 85772107743256)) (node (node (lf 121506572181645) (lf 1130511270018580522) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 999907981276201030) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452495) (lf 125357211287616)) (node (node (lf 1324114368627269666) (lf 1103512766159634536) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 6376005711) (lf 2105589) (lf 9372062987713613070400)))) (node (node (node (node (lf 548883) (lf 139653010145376) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 7305766411889671651336) (lf 3020201997) (lf 3020201997)) (lf 5436465225) (lf 141304358953151)) (node (node (lf 647215) (lf 1103472078591655956) (lf 647215) (lf 647215)) (node (lf 1107989974287270038) (lf 8781559987581718446100) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 123710025195679) (lf 3195179)) (node (node (lf 1677910037) (lf 134704133701664) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 114361557975072) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 9371927857734559154200)) (node (node (lf 14966579355) (lf 1103489673596534846) (lf 14966579355) (lf 14966579355)) (node (lf 114912455598217) (lf 7674737355146901635140) (lf 114912455598217) (lf 114912455598217)) (lf 2023669) (lf 126458467762266))) (node (node (node (lf 2483134469) (lf 1130485978969063432) (lf 2483134469) (lf 2483134469)) (node (lf 385063) (lf 7305577262904345001996) (lf 385063) (lf 385063)) (lf 1008921229322190992) (lf 3162371)) (node (node (lf 5435957257) (lf 1130531059751780372) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 1071939182068498454) (lf 102816351084699) (lf 102816351084699)) (lf 1153045214564942032) (lf 3162439)) (node (node (lf 101165338640520) (lf 1130514568150859812) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907571875973) (lf 1071984262045827104) (lf 125907571875973) (lf 125907571875973)) (lf 8121032805) (lf 112160655638556)) (node (node (lf 2886000675) (lf 1103509465208782916) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300482) (lf 8781650092559614853200) (lf 981897982156300482) (lf 981897982156300482)) (lf 2040053) (lf 136350985551916))) (node (node (node (lf 1188989885118226436) (lf 1103496267042521096) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4362461229) (lf 1071933684510359564) (lf 4362461229) (lf 4362461229)) (lf 8120770585) (lf 3260685)) (node (node (lf 12013707411) (lf 1130517865746268182) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719620923834398) (lf 8560172038198548529174) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1876069) (lf 3342681)) (node (node (lf 981871590655615122) (lf 1130512369261789222) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 127007486189767) (lf 8560181056392919564330) (lf 127007486189767) (lf 127007486189767)) (lf 7382777930) (lf 126455380754476)) (node (node (lf 125905692565637) (lf 1103509465611436106) (lf 125905692565637) (lf 125905692565637)) (lf 121510062301325) (lf 1153058410315284712) (lf 7527172407557188288576))) (node (node (node (lf 9887797121271134814221) (lf 1103489670241091596) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12819308723) (lf 882786895388737556) (lf 12819308723) (lf 12819308723)) (lf 9224362949183415074970) (lf 3244315)) (node (node (lf 85772108734610) (lf 1103509462390210586) (lf 85772108734610) (lf 85772108734610)) (node (lf 4362592289) (lf 936833390257373210) (lf 4362592289) (lf 4362592289)) (lf 61029942616135) (lf 109961363914776)) (node (node (lf 990895282651873420) (lf 1130525563669954602) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416069) (lf 1044946176573243466) (lf 5436416069) (lf 5436416069)) (lf 131407076245678) (lf 1638472)) (node (node (lf 1400875) (lf 630578716770140168) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 2007277) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 7674737322161552801800) (lf 103915460059277) (lf 103915460059277)) (lf 6510223433) (lf 140203773386943)) (node (node (lf 1695889) (lf 134702523645972) (lf 1695889) (lf 1695889)) (node (lf 12953526425) (lf 8781650059574266019860) (lf 12953526425) (lf 12953526425)) (lf 1008928926708908190) (lf 3211569)) (node (node (lf 18143619751945) (lf 134705744511008) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 999903577189629984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 1277980)) (node (node (lf 35736342749213) (lf 1130514569895690302) (lf 35736342749213) (lf 35736342749213)) (node (lf 8560226109437932765320) (lf 8781587035567761784900) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007219) (lf 136354743648356))) (node (node (node (lf 10000343173) (lf 137997836353544) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 8559955859918876213260) (lf 4228243499) (lf 4228243499)) (lf 745555) (lf 3252619)) (node (node (lf 9731940489) (lf 137998775877654) (lf 9731940489) (lf 9731940489)) (node (lf 9224218816401005428890) (lf 8781415873493153955862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 140752589668560) (lf 3293511)) (node (node (lf 50029859659795) (lf 1130525563267301412) (lf 50029859659795) (lf 50029859659795)) (node (lf 8412634141899923931268) (lf 828755801064947750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835916005) (lf 126454307012636)) (node (node (lf 15235063971) (lf 1130514570432561222) (lf 15235063971) (lf 15235063971)) (lf 119860593516738) (lf 8121147495) (lf 9371954890327439704108))) (node (node (node (lf 110511187370117) (lf 1103512759717183496) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 8560181039900245147660) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 3244303)) (node (node (lf 14161207443) (lf 1130534358420930582) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 8781541974282720559126) (lf 12953575583) (lf 12953575583)) (lf 57181383442468) (lf 3318163)) (node (node (lf 1286173) (lf 1130517866820010022) (lf 1286173) (lf 1286173)) (node (lf 126457663258823) (lf 8560226092389193351210) (lf 126457663258823) (lf 126457663258823)) (lf 15906676909) (lf 119859250413626)) (node (node (lf 125355399856260) (lf 1103503968455868496) (lf 125355399856260) (lf 125355399856260)) (lf 8117504253868195217548) (lf 1153058410180968632) (lf 119859653066816))) (node (node (node (lf 95118293049477) (lf 1130514566540247052) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819308695) (lf 828753600833699860) (lf 12819308695) (lf 12819308695)) (lf 15101305037) (lf 3211553)) (node (node (lf 1237015) (lf 137999715434528) (lf 1237015) (lf 1237015)) (node (lf 140750441922748) (lf 936849887898239002) (lf 140750441922748) (lf 140750441922748)) (lf 65428391780423) (lf 136349643374616)) (node (node (lf 2214846491) (lf 138001461477438) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 1071971072872398928) (lf 57729259970569) (lf 57729259970569)) (lf 7449944145) (lf 136352864600136)) (node (node (lf 102816082665643) (lf 675614713043927048) (lf 102816082665643) (lf 102816082665643)) (lf 14027448523) (lf 1941693) (lf 123158993305676)))) (node (node (node (node (lf 1597603) (lf 9150612004428334268512) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 5682263784414951669772) (lf 846771849111306380) (lf 846771849111306380)) (lf 123709085573321) (lf 9408965512754617893054)) (node (node (lf 113261375897744) (lf 1103490770289606676) (lf 113261375897744) (lf 113261375897744)) (node (lf 136352328261784) (lf 8559982887014198624278) (lf 136352328261784) (lf 136352328261784)) (lf 1144036915530023070) (lf 3211583)) (node (node (lf 84122774184073) (lf 1130494776941264932) (lf 84122774184073) (lf 84122774184073)) (node (lf 6778593349) (lf 936857579513495584) (lf 6778593349) (lf 6778593349)) (lf 8781695141208057757862) (lf 9150359765465805717532)) (node (node (lf 53330676293657) (lf 1103509464806129726) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 8191291226307494019142) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 7084387488397454164012))) (node (node (node (lf 11074117765) (lf 134702523547656) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 7674521151578461880332) (lf 7449600047) (lf 7449600047)) (lf 565269) (lf 3211529)) (node (node (lf 1204243) (lf 138001058545686) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 1044936278686892054) (lf 12685107357) (lf 12685107357)) (lf 6778806339) (lf 3342667)) (node (node (lf 10404368998033204142098) (lf 1103475378334548006) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1630279) (lf 909828290939273254) (lf 1630279) (lf 1630279)) (lf 1117020816129425608) (lf 9371981903129110954012)) (node (node (lf 12013887651) (lf 1130525565549002822) (lf 12013887651) (lf 12013887651)) (lf 42336231399437) (lf 2040055) (lf 109963645616186))) (node (node (node (lf 109960827576452) (lf 1130488178260787212) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466531) (lf 675621310113693716) (lf 1466531) (lf 1466531)) (lf 50033282596890) (lf 3162391)) (node (node (lf 1220629) (lf 1130496975293464602) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 8191291199919214952470) (lf 12819325103) (lf 12819325103)) (lf 128108474179749) (lf 3252619)) (node (node (lf 18143888187405) (lf 1103512761730449446) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 999906881764573252) (lf 4899528773) (lf 4899528773)) (lf 1040495) (lf 112163071557696)) (node (node (lf 161631296610338) (lf 1103512764549021776) (lf 161631296610338) (lf 161631296610338)) (lf 8707854109071898083468) (lf 2105595) (lf 8486484164185122619456))) (node (node (node (lf 774704907479523460) (lf 1103509461450686476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819259559) (lf 1071957876316946452) (lf 12819259559) (lf 12819259559)) (lf 69825498701915) (lf 3195173)) (node (node (lf 152834129723415) (lf 16845832224) (lf 152834129723415) (lf 152834129723415)) (node (lf 4765294659) (lf 7674737332057157451802) (lf 4765294659) (lf 4765294659)) (lf 131407277777123) (lf 109961363914776)) (node (node (lf 2080595991) (lf 134703731900490) (lf 2080595991) (lf 2080595991)) (node (lf 7047028745) (lf 7674728344649111994430) (lf 7047028745) (lf 7047028745)) (lf 7382827088) (lf 136353133035596)) (node (node (lf 95669055742114) (lf 828753600028393480) (lf 95669055742114) (lf 95669055742114)) (lf 13893198023) (lf 69826975227967) (lf 9150593979034708475980))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 936849886690279432) (lf 3020251173) (lf 3020251173)) (lf 16040845519) (lf 69826907979838)) (node (node (lf 647185) (lf 1130488178797658132) (lf 647185) (lf 647185)) (node (lf 16577257623) (lf 8560181044298291658772) (lf 16577257623) (lf 16577257623)) (lf 12913288357932668928030) (lf 3260711)) (node (node (lf 1253401) (lf 138001997414432) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 936839987327189024) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 123155503644696)) (node (node (lf 6375858207) (lf 134705745166440) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614601) (lf 8560199081786545356862) (lf 114912455614601) (lf 114912455614601)) (lf 811059) (lf 1884262))) (node (node (node (lf 2483101701) (lf 1103463281693196296) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 828743704692031500) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1008921229322191048) (lf 17249018049)) (node (node (lf 5435957261) (lf 1103503964429336596) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 936831191234117654) (lf 105015911276715) (lf 105015911276715)) (lf 6510223393) (lf 3178821)) (node (node (lf 84122707067016) (lf 1103489671851704356) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311491) (lf 1044949469739221024) (lf 125907840311491) (lf 125907840311491)) (lf 7047274597) (lf 8043645193033766928412)) (node (node (lf 1335331) (lf 1103496271069052996) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 8191291228506517274698) (lf 113813212455107) (lf 113813212455107)) (lf 1859763) (lf 109962706092076))) (node (node (node (lf 1122313) (lf 1103490769484300296) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 882782497342226444) (lf 16040452263) (lf 16040452263)) (lf 991305) (lf 3178765)) (node (node (lf 5570256915) (lf 1130512368188047382) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956063) (lf 8781505945485701529622) (lf 69823350956063) (lf 69823350956063)) (lf 15504007363) (lf 3342673)) (node (node (lf 120409073885339) (lf 1103489671985922086) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468229558850879559) (lf 7305793449980110340134) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7449894987) (lf 119858310889516)) (node (node (lf 6778363941) (lf 1103496271471706186) (lf 6778363941) (lf 6778363941)) (lf 114912724082829) (lf 8121139304) (lf 9371927876426256826426))) (node (node (node (lf 9887652997286160605188) (lf 1130496974353940492) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 409620) (lf 7231817312605183361044) (lf 409620) (lf 409620)) (lf 9224371956933029675210) (lf 3326231)) (node (node (lf 86321931657349) (lf 1130514567479771162) (lf 86321931657349) (lf 86321931657349)) (node (lf 17114325151) (lf 855768595756744730) (lf 17114325151) (lf 17114325151)) (lf 9003074083391570215076) (lf 8264843990133075312664)) (node (node (lf 846763051944411276) (lf 1130512369530224682) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047028807) (lf 1044943977549987910) (lf 7047028807) (lf 7047028807)) (lf 140203773452463) (lf 136352327729216)) (node (node (lf 15503515811) (lf 1130534363923857512) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 2105581) (lf 119860189937736)))) (node (node (node (node (lf 548899) (lf 126459138850916) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 7305793433487435923464) (lf 103915460059301) (lf 103915460059301)) (lf 6510223439) (lf 141304358887647)) (node (node (lf 1216014783430770704) (lf 1103473178103300116) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1107986675349635222) (lf 8191291198819703324692) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 140202833862863) (lf 3244331)) (node (node (lf 18143619768329) (lf 138002668584992) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235342531) (lf 122058139484192) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 9150593950447406153752)) (node (node (lf 12819095703) (lf 1130511271360757822) (lf 12819095703) (lf 12819095703)) (node (lf 128106595131529) (lf 8781541999571487998020) (lf 128106595131529) (lf 128106595131529)) (lf 2056437) (lf 139652607492186))) (node (node (node (lf 4630618117) (lf 1103466580228128776) (lf 4630618117) (lf 4630618117)) (node (lf 516143) (lf 7453151215494289850380) (lf 516143) (lf 516143)) (lf 1008921229322158224) (lf 3187075)) (node (node (lf 270353) (lf 1103512760522489876) (lf 270353) (lf 270353)) (node (lf 9224227824150620029098) (lf 828753600967917590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709958095056) (lf 3211591)) (node (node (lf 101165338624136) (lf 1103496268921569316) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311429) (lf 828753601907441700) (lf 125907840311429) (lf 125907840311429)) (lf 7047258185) (lf 9150503880653881835548)) (node (node (lf 11208532131) (lf 1103512763743715396) (lf 11208532131) (lf 11208532131)) (lf 113263389532354) (lf 2007269) (lf 8265123224305089069100))) (node (node (node (lf 1188989885655097348) (lf 1130517864806744072) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 532527) (lf 828753600296828940) (lf 532527) (lf 532527)) (lf 1549304248956157976) (lf 3326221)) (node (node (lf 14161191059) (lf 1130525562327777302) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832476190) (lf 8781532967083465801750) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 55531981545509) (lf 3162463)) (node (node (lf 981886983952629915) (lf 1103492970520854566) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 113263121064130) (lf 8781541985277836836906) (lf 113263121064130) (lf 113263121064130)) (lf 7382777898) (lf 136350985551916)) (node (node (lf 94569074278532) (lf 1130531063375659082) (lf 94569074278532) (lf 94569074278532)) (lf 130306155323533) (lf 9445854497302812360888) (lf 109964048269376))) (node (node (node (lf 95118293082253) (lf 1103490769752735756) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606375) (lf 936830091722489876) (lf 12416606375) (lf 12416606375)) (lf 15101305051) (lf 3277083)) (node (node (lf 83572884127876) (lf 1130531060154433562) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115624304824) (lf 1044919782924877850) (lf 106115624304824) (lf 106115624304824)) (lf 61029942616103) (lf 112160387203096)) (node (node (lf 8117414155484147122316) (lf 1103509463463952426) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 1071967774337515594) (lf 44535120437257) (lf 44535120437257)) (lf 139654017433774) (lf 123158724870216)) (node (node (lf 3959791659) (lf 5534689829625983565832) (lf 3959791659) (lf 3959791659)) (lf 6375989319) (lf 2007261) (lf 136352864600136)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 8560181037701221892104) (lf 130303739125901) (lf 130303739125901)) (lf 101553310987325458780586000) (lf 9445881521099734106334)) (node (node (lf 1433759) (lf 138001058529300) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 693636808134836246) (lf 16711688377) (lf 16711688377)) (lf 1144037465621479582) (lf 3244337)) (node (node (lf 2214797333) (lf 138004279394336) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 936856480001851424) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 125354795368476)) (node (node (lf 18143888220177) (lf 1103496270666399806) (lf 18143888220177) (lf 18143888220177)) (node (lf 1044945627757707400) (lf 7674755370644922777670) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2056439) (lf 139653278580836))) (node (node (node (lf 11074084997) (lf 1103472077786349576) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8781316788803793485836) (lf 7449468971) (lf 7449468971)) (lf 14698569923) (lf 3318163)) (node (node (lf 14026940557) (lf 1103473178237517846) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 855785094336987158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140752589652176) (lf 3342663)) (node (node (lf 50031738740763) (lf 1103509463061299236) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026930679425286276) (lf 855785095410728998) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108608659657) (lf 136349911810076)) (node (node (lf 11476983971) (lf 1103496271203270726) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 8523800679) (lf 105565599039546))) (node (node (node (lf 110511187435657) (lf 1130534357481406472) (lf 110511187435657) (lf 110511187435657)) (node (lf 483379) (lf 8781541968785162420236) (lf 483379) (lf 483379)) (lf 50033349713947) (lf 3260687)) (node (node (lf 12013756563) (lf 137999044313114) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 7674755344256643710998) (lf 17114341567) (lf 17114341567)) (lf 55531914428452) (lf 3342687)) (node (node (lf 18143888236565) (lf 1103503965637296166) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457663250626) (lf 1071961177267748926) (lf 126457663250626) (lf 126457663250626)) (lf 15906480301) (lf 123157785346106)) (node (node (lf 1026915284114751620) (lf 1130525566220091472) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8707800064226900869260) (lf 2089211) (lf 123158187999296))) (node (node (node (lf 112710479093893) (lf 1103496267310956556) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508055) (lf 891813891221798932) (lf 12416508055) (lf 12416508055)) (lf 15101304989) (lf 3244321)) (node (node (lf 1252017190694215698) (lf 137999849668640) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140750441922744) (lf 1044936278955327514) (lf 140750441922744) (lf 140750441922744)) (lf 65428391780391) (lf 94568200896536)) (node (node (lf 2214846487) (lf 134703329247300) (lf 2214846487) (lf 2214846487)) (node (lf 7047094345) (lf 1044957171689521246) (lf 7047094345) (lf 7047094345)) (lf 909417) (lf 123158993305676)) (node (node (lf 102815948431523) (lf 8559964864919107715080) (lf 102815948431523) (lf 102815948431523)) (lf 14027448519) (lf 1810621) (lf 125358016593996)))) (node (node (node (node (lf 106663500726404) (lf 9371981940512506298464) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062952877763674276) (lf 666609712812425228) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 123709085556937) (lf 17249067257)) (node (node (lf 1187857) (lf 1130512368053829652) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8781343815899115896854) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3244351)) (node (node (lf 101715094462613) (lf 1130496975964553252) (lf 101715094462613) (lf 101715094462613)) (node (lf 6778626117) (lf 1044943972181000224) (lf 6778626117) (lf 6778626117)) (lf 9076843046387410583718) (lf 7084387479601361141788)) (node (node (lf 87045020344130017658339344) (lf 1130531062570352702) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6107537483) (lf 8560226107782356140102) (lf 6107537483) (lf 6107537483)) (lf 2056419) (lf 8043618180232095678508))) (node (node (node (lf 13221601413) (lf 138001058430984) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 8559964867118130970636) (lf 11745452199) (lf 11745452199)) (lf 5503483924) (lf 3227913)) (node (node (lf 1543675923) (lf 1103486372377247766) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 1071957876451164182) (lf 12953559213) (lf 12953559213)) (lf 843875) (lf 3178833)) (node (node (lf 10404369013426501156891) (lf 1130496976098770982) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 56630151028807) (lf 936849888703545382) (lf 56630151028807) (lf 56630151028807)) (lf 136355080093924) (lf 105564659515436)) (node (node (lf 15235113123) (lf 1103509465343000646) (lf 15235113123) (lf 15235113123)) (lf 44535388872717) (lf 17114783975) (lf 8043699252721969889338))) (node (node (node (lf 109961364447364) (lf 137998104789004) (lf 109961364447364) (lf 109961364447364)) (node (lf 1466515) (lf 7010438369321756573716) (lf 1466515) (lf 1466515)) (lf 122610245066955) (lf 3211543)) (node (node (lf 1946329107) (lf 138001058578458) (lf 1946329107) (lf 1946329107)) (node (lf 12819325087) (lf 8560226081394077073430) (lf 12819325087) (lf 12819325087)) (lf 130307497435301) (lf 3187075)) (node (node (lf 86322065875085) (lf 1130534359494672422) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 1044942878038360132) (lf 57729259987013) (lf 57729259987013)) (lf 909391) (lf 1572928)) (node (node (lf 1324114368627269666) (lf 1130534362313244752) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1695823) (lf 2056429) (lf 9371927879724791709760))) (node (node (node (lf 918820095555379332) (lf 1103512759985618956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819259543) (lf 7674701299961603538964) (lf 12819259543) (lf 12819259543)) (lf 69825364451407) (lf 3227941)) (node (node (lf 152834129715218) (lf 138001460477984) (lf 152834129715218) (lf 152834129715218)) (node (lf 5033730115) (lf 8560181047596826542106) (lf 5033730115) (lf 5033730115)) (lf 128108608643271) (lf 8043681219631762702360)) (node (node (lf 4228112411) (lf 138002266783818) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614661) (lf 8781532989073698357310) (lf 114912455614661) (lf 114912455614661)) (lf 974947) (lf 139651667968076)) (node (node (lf 102266259734699) (lf 7231871349203642138632) (lf 102266259734699) (lf 102266259734699)) (lf 14966972619) (lf 69826975096895) (lf 9150621000632472748108))))) (node (node (node (node (node (lf 548869) (lf 126458870415456) (lf 548869) (lf 548869)) (node (lf 3020251149) (lf 1071957875511640072) (lf 3020251149) (lf 3020251149)) (lf 8781650092566125297862) (lf 69826371108926)) (node (node (lf 385055) (lf 134700106776596) (lf 385055) (lf 385055)) (node (lf 855785096216887446) (lf 8781541973183208931348) (lf 855785096216887446) (lf 855785096216887446)) (lf 12913288357382577569822) (lf 3309863)) (node (node (lf 18143619768341) (lf 134703730999328) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 107764488110112) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 126454038577176)) (node (node (lf 10671579287) (lf 134706147819630) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 8191291221909447508030) (lf 128106595147913) (lf 128106595147913)) (lf 679987) (lf 2031736))) (node (node (node (lf 4630585349) (lf 1130484879457419272) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 7010429357724455305228) (lf 1433647) (lf 1433647)) (lf 8265082710607389065360) (lf 17248821441)) (node (node (lf 2214731785) (lf 1130525562193559572) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 999881586956828694) (lf 105015911276699) (lf 105015911276699)) (lf 123710025212113) (lf 3195205)) (node (node (lf 101165338640532) (lf 1103490771363348516) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907840344261) (lf 1071971067906097184) (lf 125907840344261) (lf 125907840344261)) (lf 66527500755045) (lf 9371810766343270563868)) (node (node (lf 2617548835) (lf 1130517868833275972) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 8560226109981379395658) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 119858310889516))) (node (node (node (lf 1188963496839159812) (lf 1103492968507588616) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 16040583343) (lf 936825693675978764) (lf 16040583343) (lf 16040583343)) (lf 598041) (lf 3195149)) (node (node (lf 10134659219) (lf 1130514567211335702) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935505438) (lf 7453367393773962166294) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007331) (lf 3227993)) (node (node (lf 120409073868947) (lf 1130511269750145062) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468229558850871362) (lf 1044936280029069354) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 7449698347) (lf 123156845821996)) (node (node (lf 10773348923200854310916) (lf 1130517869235929162) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 112713566560397) (lf 141303956300009) (lf 9371954898024021098554))) (node (node (node (lf 9887797112474236461060) (lf 134702523580428) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3355738132) (lf 7674539170375017906196) (lf 3355738132) (lf 3355738132)) (lf 9224371956933029675162) (lf 3162395)) (node (node (lf 702645114753925252) (lf 1130517866014703642) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9371810785588751483038) (lf 882790193923620890) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9003074085041038983332) (lf 8412417942723020161048)) (node (node (lf 990878240020267148) (lf 1130514568553513002) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528713) (lf 1071965575314260038) (lf 4899528713) (lf 4899528713)) (lf 139654017630414) (lf 139650862661696)) (node (node (lf 15503581351) (lf 5460866824533992112136) (lf 15503581351) (lf 15503581351)) (lf 5302214727) (lf 2105565) (lf 123158724870216)))) (node (node (node (node (lf 1161964990027153412) (lf 136354743648356) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 7674728314962298044424) (lf 95119232770189) (lf 95119232770189)) (lf 5436448841) (lf 141304358756543)) (node (node (lf 1302673) (lf 1130494775867523092) (lf 1302673) (lf 1302673)) (node (lf 1107989974287171734) (lf 8560226080294565445652) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 140202833862815) (lf 3309867)) (node (node (lf 2214797335) (lf 134705073340448) (lf 2214797335) (lf 2214797335)) (node (lf 14161633475) (lf 127555697704992) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 9371981900930087698456)) (node (node (lf 14966579351) (lf 1103490773108179006) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035209) (lf 8191291225207982391364) (lf 128107132035209) (lf 128107132035209)) (lf 2007267) (lf 125359358771296))) (node (node (node (lf 4630814725) (lf 1130488177992351752) (lf 4630814725) (lf 4630814725)) (node (lf 909359) (lf 7674512144379207122956) (lf 909359) (lf 909359)) (lf 1008921229187940496) (lf 3195139)) (node (node (lf 5436088337) (lf 1130534358286712852) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029082) (lf 7674611229068567592982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140752589668572) (lf 3227975)) (node (node (lf 1269787) (lf 1130517866685792292) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 936849888569327652) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8121032777) (lf 119857237147676)) (node (node (lf 11476967587) (lf 1130534361507938372) (lf 11476967587) (lf 11476967587)) (lf 119860593524939) (lf 2023543) (lf 8486484153190006341676))) (node (node (node (lf 1188989885655154697) (lf 1130525561388253192) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 532525) (lf 936849886958714892) (lf 532525) (lf 532525)) (lf 1794139) (lf 3162383)) (node (node (lf 10403111059) (lf 1103509462121775126) (lf 10403111059) (lf 10403111059)) (node (lf 12953575611) (lf 7674737329858134196246) (lf 12953575611) (lf 12953575611)) (lf 57731139018789) (lf 3211615)) (node (node (lf 981886983818403986) (lf 1130514568285077542) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1035941177416278210) (lf 7674755355251759988778) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 6577274922) (lf 139649520484396)) (node (node (lf 125355869642914) (lf 1103512764146368586) (lf 125355869642914) (lf 125355869642914)) (lf 130305886822541) (lf 1153058410315284664) (lf 8265060184905422045248))) (node (node (node (lf 112710479126669) (lf 1130512367516958732) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606359) (lf 999880487445200916) (lf 12416606359) (lf 12416606359)) (lf 14832853197) (lf 3293467)) (node (node (lf 85771907383428) (lf 1130534358689366042) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 1071941381091754010) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 57731273252903) (lf 1245208)) (node (node (lf 990895282651824268) (lf 1130531061228175402) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7047028805) (lf 999913478834339920) (lf 7047028805) (lf 7047028805)) (lf 1144045712428351662) (lf 125357748158536)) (node (node (lf 32438747488291) (lf 5682263782215928414216) (lf 32438747488291) (lf 32438747488291)) (lf 7449731143) (lf 2007229) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 139654620758136) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8560226073697495678984) (lf 103915460010125) (lf 103915460010125)) (lf 114912858317001) (lf 9445881521099734106302)) (node (node (lf 1695903) (lf 1130507970007253012) (lf 1695903) (lf 1695903)) (node (lf 16711622809) (lf 7010456384819777716246) (lf 16711622809) (lf 16711622809)) (lf 9371954918371161129118) (lf 3260721)) (node (node (lf 1677893641) (lf 138004682096672) (lf 1677893641) (lf 1677893641)) (node (lf 55530505150531) (lf 999906875724562464) (lf 55530505150531) (lf 55530505150531)) (lf 9076870068535266394310) (lf 126454307012636)) (node (node (lf 53330676293661) (lf 1130517868430622782) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044949476249747592) (lf 8560199086184591867974) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2023651) (lf 136354877866086))) (node (node (node (lf 13221568645) (lf 1103473177297993736) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 7231799293808627335180) (lf 4228243495) (lf 4228243495)) (lf 14698569875) (lf 3350935)) (node (node (lf 14026940553) (lf 1130494776001740822) (lf 14026940553) (lf 14026940553)) (node (lf 12953559227) (lf 891813891356016662) (lf 12953559227) (lf 12953559227)) (lf 6913040483) (lf 3162443)) (node (node (lf 50031738707987) (lf 1103512761596231716) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026932878448541828) (lf 882806693175001126) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136904835915977) (lf 9371927859933582409756)) (node (node (lf 12013854883) (lf 1130517868967493702) (lf 12013854883) (lf 12013854883)) (lf 44535388921925) (lf 17114800375) (lf 8043645209526441345082))) (node (node (node (lf 83572548509828) (lf 1103463281961631756) (lf 83572548509828) (lf 83572548509828)) (node (lf 417811) (lf 8560226075896518934540) (lf 417811) (lf 417811)) (lf 51683154083914) (lf 3293455)) (node (node (lf 14161240211) (lf 1130493676758532122) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 8560199059796312801302) (lf 140200686117039) (lf 140200686117039)) (lf 128108474425509) (lf 3309929)) (node (node (lf 18143888236557) (lf 1130525563401519142) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 891820490707484740) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 126456320278586)) (node (node (lf 125355869642884) (lf 1103509466014089296) (lf 125355869642884) (lf 125355869642884)) (lf 8707854109071898132620) (lf 2056411) (lf 136352327729216))) (node (node (node (lf 112711552835717) (lf 1130517865075179532) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577405095) (lf 936849887495585812) (lf 16577405095) (lf 16577405095)) (lf 14832738461) (lf 3277089)) (node (node (lf 1252017190694215698) (lf 138000118136864) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140750441906360) (lf 7674701303260138422298) (lf 140750441906360) (lf 140750441906360)) (lf 61029808136231) (lf 8264916047727113371672)) (node (node (lf 4228128799) (lf 134703463465030) (lf 4228128799) (lf 4228128799)) (node (lf 5436416009) (lf 1071978769453793374) (lf 5436416009) (lf 5436416009)) (lf 909393) (lf 125358016593996)) (node (node (lf 102816082649251) (lf 693629111553441800) (lf 102816082649251) (lf 102816082649251)) (lf 14966989007) (lf 9445858999802391134396) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 9372063005305799114848) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 6051198665889813790732) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 114912724066449) (lf 17249067233)) (node (node (lf 1140957193) (lf 1130514567077117972) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115755) (lf 101165136347158) (lf 34638576115755) (lf 34638576115755)) (lf 6510338129) (lf 3277119)) (node (node (lf 101715094462601) (lf 134702523777060) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 1071965570347876384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266164902) (lf 7527109337371195686940)) (node (node (lf 87046200935750735069642768) (lf 1130534361105285182) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107553867) (lf 8781587036667273412678) (lf 6107553867) (lf 6107553867)) (lf 2056403) (lf 8043645201829859950636))) (node (node (node (lf 11074183301) (lf 1103486371437723656) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 8781325796003048243212) (lf 12819226795) (lf 12819226795)) (lf 794697) (lf 3260681)) (node (node (lf 1812111379) (lf 1130507970141470742) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 7231979443291280621590) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 3211601)) (node (node (lf 10404369013426501148690) (lf 134702523793446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1468216364308684866) (lf 999900283486847014) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 128108541542600) (lf 109962706092076)) (node (node (lf 8338730055520019054755) (lf 1130531063107223622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912724082885) (lf 2089207) (lf 9371864826031473524794))) (node (node (node (lf 109961364504713) (lf 1103472078054785036) (lf 109961364504713) (lf 109961364504713)) (node (lf 12550824099) (lf 7674521155976508391444) (lf 12550824099) (lf 12550824099)) (lf 122610245066907) (lf 3227927)) (node (node (lf 204821) (lf 1130507970409906202) (lf 204821) (lf 204821)) (node (lf 17114325179) (lf 8781587010278994346006) (lf 17114325179) (lf 17114325179)) (lf 9003074085041039229124) (lf 3219847)) (node (node (lf 103914386186389) (lf 138001058709546) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 1071964475802632260) (lf 40136939708425) (lf 40136939708425)) (lf 8523735143) (lf 119859653066816)) (node (node (lf 161635054706722) (lf 1103509466953613406) (lf 161635054706722) (lf 161635054706722)) (lf 5436465227) (lf 2056413) (lf 9371954901322555981888))) (node (node (node (lf 918828891648401540) (lf 1130534357749841932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12013854871) (lf 8560145015501272629268) (lf 12013854871) (lf 12013854871)) (lf 12913288357932669026382) (lf 3162407)) (node (node (lf 10268893331) (lf 134703328296992) (lf 10268893331) (lf 10268893331)) (node (lf 5033746499) (lf 8781541976481743814682) (lf 5033746499) (lf 5033746499)) (lf 128108608643239) (lf 9371846792941266337816)) (node (node (lf 6375596059) (lf 134704134553680) (lf 6375596059) (lf 6375596059)) (node (lf 128106595147973) (lf 7674737351848366751806) (lf 128106595147973) (lf 128106595147973)) (lf 974931) (lf 1785946)) (node (node (lf 102266125508770) (lf 7305658325498614562824) (lf 102266125508770) (lf 102266125508770)) (lf 16040714443) (lf 69826438225983) (lf 123159932829786))))) (node (node (node (node (node (lf 286739) (lf 136354475212896) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 7231979435594699227144) (lf 24741897609229) (lf 24741897609229)) (lf 1712209) (lf 141304358953183)) (node (node (lf 647199) (lf 137998641659924) (lf 647199) (lf 647199)) (node (lf 1107989974287270054) (lf 7674755343157132083220) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 140202833862875) (lf 3326247)) (node (node (lf 13745439023113) (lf 138002265882656) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 108863999754272) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 136349643374616)) (node (node (lf 12819095707) (lf 138004682702958) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035269) (lf 8781587032269226901566) (lf 128107132035269) (lf 128107132035269)) (lf 64877763379250) (lf 2080894))) (node (node (node (lf 1409392645) (lf 1103464381204840456) (lf 1409392645) (lf 1409392645)) (node (lf 385067) (lf 7231790286609372577804) (lf 385067) (lf 385067)) (lf 941365585509941392) (lf 1157564758855778496)) (node (node (lf 139273) (lf 1103509461987557396) (lf 139273) (lf 139273)) (node (lf 105015911211163) (lf 1044917583901622294) (lf 105015911211163) (lf 105015911211163)) (lf 141302345490641) (lf 3227973)) (node (node (lf 828746454143238280) (lf 1103492970386636836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342661) (lf 1071978764487606304) (lf 112713432342661) (lf 112713432342661)) (lf 8121032807) (lf 8043681221830785957916)) (node (node (lf 2885984291) (lf 1130525565414785092) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 8781587038866296668234) (lf 120410282221763) (lf 120410282221763)) (lf 9224480056518695862450) (lf 123156845821996))) (node (node (node (lf 9740205143287027277828) (lf 1130514566271811592) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071961176664260774) (lf 999876089398689804) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 991257) (lf 3244301)) (node (node (lf 10403094675) (lf 1103496267982045206) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608856825886) (lf 7674728322658879438870) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1035953273856082082) (lf 3277145)) (node (node (lf 837756402579759250) (lf 1103490771497566246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127007083520195) (lf 7674737340853250474026) (lf 127007083520195) (lf 127007083520195)) (lf 6644391979) (lf 125355869110316)) (node (node (lf 125905692565667) (lf 1130525565817438282) (lf 125905692565667) (lf 125905692565667)) (lf 114912724033677) (lf 141303956185273) (lf 9371981919621785370682))) (node (node (node (lf 9887797121270329483268) (lf 1130507969470382092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 294932) (lf 765693303332274196) (lf 294932) (lf 294932)) (lf 9224371956933029609626) (lf 3195163)) (node (node (lf 702645114753925252) (lf 1130525562596212762) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 891797393312579610) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 9150287705672744402968)) (node (node (lf 990895282651873428) (lf 1130517867088445482) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259986953) (lf 936859785516154954) (lf 57729259986953) (lf 57729259986953)) (lf 139654017630382) (lf 112163608428616)) (node (node (lf 126455515504802) (lf 5682227753418909384712) (lf 126455515504802) (lf 126455515504802)) (lf 6375989323) (lf 2105533) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 8560172030501967134728) (lf 130303739125925) (lf 130303739125925)) (lf 6510223437) (lf 140204310388927)) (node (node (lf 1433745) (lf 1130496974890811412) (lf 1433745) (lf 1433745)) (node (lf 1107989973884518550) (lf 8781587009179482718228) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1144037465621479630) (lf 3178801)) (node (node (lf 1677910025) (lf 138003608223776) (lf 1677910025) (lf 1677910025)) (node (lf 15235375299) (lf 936853181466918944) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 94568469331996)) (node (node (lf 14966841503) (lf 1130512370872401982) (lf 14966841503) (lf 14966841503)) (node (lf 936859236700815496) (lf 8560226106682844512324) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007251) (lf 126459138850916))) (node (node (node (lf 9463472261) (lf 134699301470216) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 8191020978444014092300) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 3227907)) (node (node (lf 663569) (lf 134700240994326) (lf 663569) (lf 663569)) (node (lf 9224227824150619963546) (lf 8560054944608236683286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1153045214564942032) (lf 3260743)) (node (node (lf 50031738724379) (lf 1103503965503078436) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 1044936279626416164) (lf 918844288368394372) (lf 918844288368394372)) (lf 13282196222757368004680) (lf 123155772080156)) (node (node (lf 12013838499) (lf 1103492972668338246) (lf 12013838499) (lf 12013838499)) (lf 119860459299010) (lf 8523817079) (lf 9371927868729675431980))) (node (node (node (lf 84122371432581) (lf 1103509461182251016) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369129474180087824) (lf 1044936278015803404) (lf 1369129474180087824) (lf 1369129474180087824)) (lf 52232909905995) (lf 3211535)) (node (node (lf 12013723795) (lf 1130531059885998102) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 8560181045397803286550) (lf 12953575599) (lf 12953575599)) (lf 57181383442500) (lf 3277151)) (node (node (lf 981886983952621714) (lf 1103496269055787046) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 126457260597442) (lf 8560199070791429079082) (lf 126457260597442) (lf 126457260597442)) (lf 15906676941) (lf 1523770)) (node (node (lf 1026915284114751620) (lf 1130534361910591562) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8707854109071898132676) (lf 1121531563521933496) (lf 9150503900445091135552))) (node (node (node (lf 112711552868493) (lf 1103492968776024076) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819308711) (lf 1044916484389994516) (lf 12819308711) (lf 12819308711)) (lf 14832853149) (lf 3178785)) (node (node (lf 85772108734596) (lf 134701180551200) (lf 85772108734596) (lf 85772108734596)) (node (lf 1153027620231151800) (lf 828753601236353050) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 61029808365607) (lf 123155503644696)) (node (node (lf 1302559) (lf 1130534359763107882) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 1044949475108126800) (lf 4899512329) (lf 4899512329)) (lf 1144045712428351662) (lf 126457259802696)) (node (node (lf 10994520702001000833058) (lf 666607513789169672) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7449862223) (lf 1941725) (lf 9371954905720602493000)))) (node (node (node (node (lf 1597587) (lf 9371981937213971415130) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 5534689831825006821388) (lf 130303739076749) (lf 130303739076749)) (lf 123709085573325) (lf 9445881521099733975230)) (node (node (lf 1695919) (lf 1103489670777962516) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 7674539171474529533974) (lf 136902151184537) (lf 136902151184537)) (lf 1144037465621381278) (lf 3309873)) (node (node (lf 2214797321) (lf 1103473179177041956) (lf 2214797321) (lf 2214797321)) (node (lf 5167980613) (lf 1071964470836232224) (lf 5167980613) (lf 5167980613)) (lf 9076870068535266394278) (lf 136349911810076)) (node (node (lf 35736342700049) (lf 1130525565012131902) (lf 35736342700049) (lf 35736342700049)) (node (lf 1044949476249731208) (lf 8781560015069509140550) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023635) (lf 139653412798566))) (node (node (node (lf 10000375941) (lf 1130496974085505032) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 7453160222693544607756) (lf 7449468967) (lf 7449468967)) (lf 119860928987282) (lf 3178761)) (node (node (lf 114358941221000) (lf 1130496975025029142) (lf 114358941221000) (lf 114358941221000)) (node (lf 12685107373) (lf 936849887629803542) (lf 12685107373) (lf 12685107373)) (lf 827491) (lf 3195211)) (node (node (lf 10404224882845128286226) (lf 1130534359360454692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1026932878649892996) (lf 891813892429758502) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835899593) (lf 9150611967044938924060)) (node (node (lf 15235080355) (lf 1103503967784779846) (lf 15235080355) (lf 15235080355)) (lf 44535388921869) (lf 16712130791) (lf 9371810782835944980538))) (node (node (node (lf 900803498022609028) (lf 1130484879725854732) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1532083) (lf 8781587004781436207116) (lf 1532083) (lf 1532083)) (lf 51683154083866) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 1130494776270176282) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 8781559988681230073878) (lf 140200686117023) (lf 140200686117023)) (lf 125909316706469) (lf 3285391)) (node (node (lf 15944730714125) (lf 1103509463195516966) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 936856486981271620) (lf 44535120453701) (lf 44535120453701)) (lf 909415) (lf 139650460008506)) (node (node (lf 1368103) (lf 1130531063778312272) (lf 1368103) (lf 1368103)) (lf 8707854107422429315212) (lf 2056379) (lf 8265123235300205346880))) (node (node (node (lf 112711552966797) (lf 1130525561656688652) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405079) (lf 1044936278552674324) (lf 16577405079) (lf 16577405079)) (lf 1826911) (lf 3326241)) (node (node (lf 152833727062034) (lf 16443179040) (lf 152833727062034) (lf 152833727062034)) (node (lf 1597507) (lf 7674728324857902694426) (lf 1597507) (lf 1597507)) (lf 4353927054535982596166) (lf 105563317338136)) (node (node (lf 6375612447) (lf 138001998348358) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874249) (lf 7305793463174249873470) (lf 57729796874249) (lf 57729796874249)) (lf 860241) (lf 126457528238156)) (node (node (lf 837765199746654370) (lf 1044909887320227848) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040730831) (lf 2089087) (lf 139651667968076)))) (node (node (node (node (lf 872488965) (lf 1103458883646619656) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 6124985642184786214924) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 123709085556881) (lf 17249067201)) (node (node (lf 2214731789) (lf 1103496267847827476) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 855766396733489174) (lf 34638576115739) (lf 34638576115739)) (lf 6510338081) (lf 3309887)) (node (node (lf 101715094446217) (lf 1103486373316771876) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342723) (lf 936859778536783904) (lf 112713432342723) (lf 112713432342723)) (lf 9076870067985174806694) (lf 8043618171436002656284)) (node (node (lf 87046201075363972919820304) (lf 1103490773510832196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6107521091) (lf 8781650087062056714310) (lf 6107521091) (lf 6107521091)) (lf 2056371) (lf 9371810775139363586092))) (node (node (node (lf 13221666949) (lf 1130507969201946632) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 7231817308207136849932) (lf 16040452267) (lf 16040452267)) (lf 991329) (lf 3293449)) (node (node (lf 1812127763) (lf 1103489670912180246) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 7674701301061115166742) (lf 12684992669) (lf 12684992669)) (lf 15369789635) (lf 3244369)) (node (node (lf 102815008792731) (lf 138001058676774) (lf 102815008792731) (lf 102815008792731)) (node (lf 12027736546106405347394) (lf 1044936279760633894) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 136355080093896) (lf 112161729380396)) (node (node (lf 1351717) (lf 1103512763877933126) (lf 1351717) (lf 1351717)) (lf 121510062301387) (lf 2023655) (lf 8265123232001670463546))) (node (node (node (lf 1155085) (lf 1130493675819008012) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 8559964871516177481748) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3277079)) (node (node (lf 237589) (lf 1130511268944838682) (lf 237589) (lf 237589)) (node (lf 140200551866543) (lf 8560289131788860375062) (lf 140200551866543) (lf 140200551866543)) (lf 9003074085041039229092) (lf 7526974227183351070744)) (node (node (lf 103914386137229) (lf 1130507971483648042) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436416071) (lf 936857586492899398) (lf 5436416071) (lf 5436416071)) (lf 8523735143) (lf 123158187999296)) (node (node (lf 161635054764071) (lf 1130534363252768862) (lf 161635054764071) (lf 161635054764071)) (lf 5436465223) (lf 2056381) (lf 9150611986836148224064))) (node (node (node (lf 918828892453732493) (lf 1103464382010146836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819161239) (lf 8781505944386189901844) (lf 12819161239) (lf 12819161239)) (lf 12913153249393756454942) (lf 3211559)) (node (node (lf 10671562903) (lf 138001863180320) (lf 10671562903) (lf 10671562903)) (node (lf 13356277955) (lf 7674755346455666966554) (lf 13356277955) (lf 13356277955)) (lf 135805726957799) (lf 112160387203096)) (node (node (lf 4228112407) (lf 134705074077790) (lf 4228112407) (lf 4228112407)) (node (lf 110514274869385) (lf 8560181067388035842110) (lf 110514274869385) (lf 110514274869385)) (lf 974899) (lf 1835104)) (node (node (lf 102266259726498) (lf 882806691161735176) (lf 102266259726498) (lf 102266259726498)) (lf 14966972615) (lf 69826908110942) (lf 136354072559706))))))
set_option maxRecDepth 524288 in
private def p29872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a662c57512cd330e045864d0ca218ac31886370d5a325e64b80489983022c19f8651197f1b643564cbd841a07ea65dc1a303fd32e61388980996f06a40ed4c4d8baa313265ac59f0b260a2a659c2fd068932c62ea85d3093132be27a833e993b08f40ff48f997f626e246dc0b9017e102446c48b9982e09bc12085df0bb2175c2e982f505ca09fc046816f031e061c45c88f911b63274081810500aa00c44494cad91c22fec4714cab808a00040794ca980662f42348c063049e191436e8690994f00c402a4ca587e20262651cca10115316636c865c91b708b445c88f911b602fc05580f318b2328632e8c9f8db2194264ec83b045a029c47c88db18b2042c05f8c688d2f18cc34b4c9b8aea239264cc17902fa232a64bc005067d196636d8658992b0114649c08b186b30d431b4c5993020fbc045466b8dae19aa19dc5df048217642eb85d3067530a62ef85d90bae174c0468c2883d7175c2e981eb0eae157c3aa4c17982e06da623cc810cdd06de0db893712b6069462c82010bbe176c2eb85d3188e0204042816f043608f41728c8f85ce2fda643c65118c718c43408c3c988f06dc49b895b034a31642ef85db0436318c6238c5298c708f464383db185a02640c789de98a708a4625cc4b011506de6478c59041a25bc11381b702de063c4ef8915185a02ac04586510c621a0460b8c3d12b506de2ef85d90bae174c0db824106770b9413782f4836f245419d81b710a53106629867c8677323c19d815118ba23b401c8c87130e015408f891502a622b261dc17901e50cee19d8914984314cc0e8433b8baa174c62080ab0676025c63188531926040c4c3827111a2308407986590c5619bc0ce849b093e30ea631c33b048206de4ad8c8f18b208344b781a9044e318c0db4c93991e00e4643805497ef093c5fb81d899231b6c33e433b991e3164106896f0072321c2ef85d90bae174c17282f505220cec02a8852991f322462c4c8d8dba199a644c5df0bb6175c10f8223047a3222643cc590bbe176c2eb808f190e087c645c223191306b40ff4c8798b2175c04685d3011e0b9417382010bbe176405989db122a0bd4620826f12b608a46194c858baa174c5fd83c5078627044d689db05f20d5c63f89df19070fec24c4c818db61aa263fc3df02fa31f60458c7b8ca231e631886ad0679316662c898698ef18ac63ac66f0339312e625865498e7066c638c08b18cb30d43374c5d8bae17540a54c59989e25bc3a08203126e081443e8039044e31642eb85d5122a310463288530676054403c808d029609c413788ed11a2256c05f81a918b90cee0558c41044e0cec0c7818b030e277c46888ed185a31be0858c6d817e31ae0458c698ca2319e318865d01e90cee11385d70ba60b94138826f05ce23444ad810b03520cea632c0390bbe177405881cb00f2015400a811f02ce10260c38c1c867702ac620819b0cde19cc31586310c9a19f431d808b03b6013402284e70676102401289c113b62f144d64c59811e313c4b78741040624dc102887d007201e4120895b03520894049827118b22342631c1d90cfa18ac31b80a7188231740858c618002011262cc0390396005460e88ed02f202fc62c891518ba214c62fc11f00a9317608580f303b2316e32f86d70d0531662ef85dd02cd315e079804518ab1964629c6db0c6d31461d983a0989f175c0ea4c4d87860eb2610c0b9017e3082625c1d9189318cc3424c4781562452622c685011618cc32a4c438bae175461b41d5847a07ea0e6c1cd00220752620c16f0bae17540b8817311da30dc4684c3f810a30f60d481d8987712544ef4c398932277a0dbc1b711a130de066814e8d1f093c045868f186b1b6c3264c338baa02bc127868f0c56193404583dd07be30aa618c15102a60554456887d185f00dc03c4c2d8baa0fac1f38c2b93822fec4e74c2985ea0b92613c2ff069d309600980190395308e01a8bc2984330744764c1f8b66180260ec5d70baa053a60dc3ff093130662d785c2982f09bc4c341b784e2261a0dac1b5036e169a60ac06d07b1304e2d786029823025c24b4c0f8b7216a431182930b9930360d8801a981706b401c81ce9813174c2da8614855f175c15682af04ba07e2263c015002e131a603c06d02d1301611e81f6885b08ec0fc4423884602442164c03801e005c1974c01835e06b41584bff855a0ac40d68bfd847a07e25e5c30717952fee1fc830707611fee29185290ff5174631085d097f3284c50a836314212fde33e86db0d1d0ac62eb82b097eb0234048849097e70ffc0c6849097e30aec2fa4a1386e60d7c5094bef8d5e2fb636b865e97d70d345f4c4fb0a0a169a5f3c5bd091d06c60d781b10b4d2f961fc834a97c70fec1d84be18b9216dc1a94bdf880602625eec0cb086d2f6e23883d497b3188c2e84bd78b6e173a5eac01701d91b2e36d86ca97a711c41ec4bd1871a01625e7c5a90b6a17325e6c38b00b12f2e1fc83a8979317642ee84b2894f129c25285f4978f211c228884c977b0c045de4bc587e60dec249c2ff0699123e2498095091d2ee61f98bb8978702d41c4805897830fcc1c1834c977f02d41c48056977b0ef41f883a897770fcc1c1834a97730e0c2154bb788ea0afc2fa4bb588ea17d25d9c39b08a92ec61cd8458975f032c5d6c0d502cd2eae20c84210131) (ReplayFast.packedGroup 6 0x240c47f8caf89ea362a3e2c0950baa19840c583ef02de022c32986d70d3a35641d882f717f6194436c86ad0f8a23cc485890306c232ba3e2cd850cc217642ee84af0baa02540c583ef02de022c32986d70d3a35641d683b317f6193436d86bb0c86174c2eb8d810bfa0a8416387c70f8a06542508cf709ea25426c0c995131e12841b084129ab305bc69b8d518a8a264269bc5fd11830a8416546619b0a19840b780930bae22d44658d591b02230445b81ff0032354446882371a6e029c6224d37812a139c27a83531185311662281da9183198404a80930ba634dc33088b5045e36144658d811182151446248c182de02542ea8bfb0762230c17b830109ea23041ae833f0d5a1b64328808b014a22c26c2c59f0b26063c6bfc18d051d356604985d7034606a40ff88b69a7717541f483ed1b0932ee049856a992f08dc053808b0ca21b64340855703b5198664b82070cc2234a65ac34d06aa0122330ccb5192e025404985d30cc208dc6ac466181e205bc0218cbb0d0a1b443308d3b1ac132d64798c979afe325c07880950126174c65a856b0c61363e01180449aff03c46964d51812a024c6864d2f8126175c0d181a91a5d23c608580a511e134fe273856e992f042c052816f11e308a46c442078b3e164c6218187051e025404985d31b3a364c6ad818702de081c4af88f5014a325c478808a992f356c04a80930ba608e42b5896e91e3325c6ad88f5014a061c6bf895e840f325c0c38c4302de17542eb8d8f1b46354408588fb1b42221c118801f018e022c0a6864d02a21b6c32180630402081c69f88f09b4b03cc1188ca29b1f02746c74da380863384113816f0116325c0b78d9f0ca1368642d8d25110d363e04a80930ba60294054890b10b631346c789069a7f06ac69f81ca9b3f1b6432e80f89b3b356c64b8189030e05bc4cb890f12d202941188d9d011635fe32686510db61b64337865d05d235fa6cec189012a024c2ea85d31b36271c5fd89b907da15ac4ef4d9b812a024c2e983e507d226e44ef8d998a2615ba6cbc01f00422184692888c9b2b00941b880469a2717546894d9387de15ac6164d91847225ba6c7c5451ab1362e1ae833e992f310c0c488cb1b02061c45e8d8b116a356c45b8231116202940b7808b0ca61b5c34e86510db21ab432686db0c6e325c46885fd05d20b226c6c4e703cd325e04a80930ba615bc2898d8d09ce230c4678367192d363604a80930ba6140c2b74d8b830e310c2cf859303ae0a3a65dc0930bae30f40ec8cbb11e9362665586d10d0a0764003800318ad32ae31f86611955361e1f78c2c993f327c0ef4d85920e2fec4814d838dae1a726bfc16f0baa175c08580f3033602e46bf4c65811631940d04d818baa0f9c1f588c517f6230a6bfc151029935f61f3808a9af73164334468d8da21a326bbcd7711d935e60c681009aef0a844b74d7382f635ca353c6d90d4d35d60d6821e8d671a843594d73858a04dc34f866d8da219b2667cccf011535c601c820d1adf06b40e54d6d8c9e022a6a8c1071aa135ae672819a9ad309bc1784d67807a220a6b2c09d00c6011c6b1c63b0c8d358605f80f29abf34f40454d5d983a031c0b64d3f8bbe17742ea85d7001e00f401c8d3e9ab7175c6a24d598ad624526abc0a502e635560cd8d5381e6348e62c8672910330740638c431a4622046a8c1111161353e36186a10c9535361f98d4b85fe0d2a6a4c03d01d5351e1c083509a8b06cc11d81fe9a87126c2474c3586c2022c61a80469a83003c0178d3f82da053269ec6d70ca534ee69d88b1022e20a269dc10f021a20c269cc08d194d34de2b588d09a6b19540454d3391ba310c45e4d3184a6098a697c1ff12bd34b62cf8593051d34ae65b8d2989ce1592693c5d703fa07ec00a80931839310e0c28c429a4b17542eb80c702b60532691c10b020e221a690c5d3048a347e1fb856a9a3b23642a288e2978f2f1c4164d1b87ee026268cc227045224ea46dc96911b6345e0c080fa9a2b0bf40064d1387d60f9c6744d1181623332687c2451a1b174c2b548838356072a42ccd0d1106215c0a98858910705640aa88829a1b221c469815710b5342e2e98055012215aa684c0950ad5341e4838173118934161298260923705bc47a817102e6236462188b690bf246c42f88629a0702c402a4d018aea271267fc18f093133f62ea896517f6258a629c1a918a533ee27a85590f2d33e611e85d703fe068c6294cf78baa0eb467183b3003e019267acc3d03be13d44b14cf38db21a02678c8b7111e20dc677c10701e5246e1048205123533ae2ba890a99cb19cc31dc6d90c7518c613888b919ca22d4318817311e5339605588f28c6322e445a8c1719d608b404586510c621974479810d19ca03ca676c545129933ae2ea83e907da33a64a68bfb129132860458ca101f5339605c80bf19c9339e057808a99cb102446b4ce38baa2fec1d6886d078626d2670c0ab014e20c242fc20310bd337e010804499bb253427a89b099b71b743224cd98baa235c47184f517f6238266bc0b3007201e266ac6dd0d11327e64f868099a70ffc6584cd182e205540458065199f193436d8642999b00bc03c4ccb8bbe1774017803102d531361f88c4c8c6b0fa41f689b08c671acc04586350cad18ae33e86850c5618cc31b86b1192d33263188cc78ca2)) (q (ReplayFast.packedGroup 6 0x24420089b106c21ef432281ee9a2b174c68f8d149b7708146974d8d8bbe176c2eb81fb03fe02640d68dcc9a2b04cc2e98135046218bc2e9856b08a22714054817d07c2022c32886d90d5a193c36e86890cce193436d86bb0c6e081c048840113620d843de81ef0c8a04dc05c800119a3011c438c10302011ef60d1800b03520cfc6c6894c8c8b05442ee85db0402191403c807f00760f3a322c9c507c217742e985db0bae0f5443880610f7a11e4209413588a205f409a8dcb03db334467e41358bae27144b283e11ab607fc49481a31b8d04ce099812f026a07b468a8dbb048a19144cb4dbb9196081c2e985d70c8a265c17282e71aae243a68ac12f026636ec68a84071ba60894122823f1b0a257c3e2809d003e081466780629bab0fdc6864d159b7617742ea85db1a2a0ff41d683b105ee0c041ec805f1ba608941228d8518fe368a6e9cdd11a2b36ec22881ed026a04bc10385d30bae36a44c8824505ca0b9c6ab890683db04d409981ed0c8a32e44cb4c2993a60f746148c5312d130a64e983dd19f119162e985d7054225a46ad823f1b9607fc4aa89c7034606b411a89310046191468f89d28c8b174c05483dd188a022c273864f0ade1b74200862d1a2a26e20f6cdbb03da368c1228dd28c5f0ff42b541ed9b76114409a812f026617541f58c291baa101c1fb8d211b0a264404e801f075a0ec41d982f700ca191c32286d90dba18bc327800d03da022a6eac4511b7617742ea85db12f60ff41d683b105ee0c041ec805f1ba608941228c7f1b09374e228897b1ba30ff46864dcf848a15aa614c20712f60ff46e5895f048a09c4614809892f72644138897a9b77114409985d30bae0a846dd8da11ab608fc0ff81a31b9626c46e383f30ad5373605982229b97175c11f81ff003237262ea83fd0761371e2e989b1138a253420080a907c208d42b78dc589ce31126ddc2a1026633461f584510baa174c6dd840707ee37044b288f51b5a0eb4052801f076633446e1c2250ad537061fb8dbf8ba636f611f856a9b770fac22885dd0baa176c2eb892907fa0eb41d8801905ee0c041ec805f045631fc6d68db9847e07fa63fc0a906c231fa494c5d7120e25944e280a51ab608fc0ff8361129a06b411a89291b6f022c0118db58ca236ce31d8048900317542e9895f12d225bc2fe88009b6321dc62689d29b5f21f462689da9b0b265c4ca886708a236126d6c96910c6259c2288c4d12c9081e05382069b572704481863507c6055467146578cae022a6d4c8cb08a223126d3c8d107d223126ceccb51b3930ae2ea8c2a9b4717544c7899717f611444c84da199fa11444b44d9d92be08cc4ce4d9987660eb26c8c10b01e934ee06280ec9a3b34744764d3790e2151443e47358baa174c2fe84510e6932d61188d9098df194436c86ad05ee00641ae8d8d067d2606137898098cf18ec35f49878ba636621cfc2a100120e7c09e48bd846234da103c0950126174c2b582068cc30d9c6614207917a24541038661117a22e46ad8caf11f605bc47a85451a76022c32886d90d5a319c4c388d298cf34ec04a85d50abe241c5fd83b112060bdc180833f06ba23fa4c3c2a102de25c604586530dae1a7416548bd8cc2356c04a80930baa174c2b588b9195e261c174899d12be25c42b9899b117a00641d88d50917b198410388dd02de024c0f3850704e6263c45e83ed18dd261e33080950ba6024c2b588b91ab632bc65a8d9d0cc2356c1038d7711da05bc4c38273058a234434d810b017e319a6cec16f0ab6022c32986d70d3a15641644cb5840e19840b788dd133a156c65a808a9aaf042c6ab4cb58ca232d436c88bd0cba042c6b046358c6a27041f289ce9b1719340454d85989a2642697c2e905421e6265ac27312e132be113822b12bd198604a80930ba615ac3304cad91b2325e0d48c44986317541f383eb19591f162ea83e707d626445fd898e8cc319840c587c5185b30b411b8239128130b64ad823513391f160538661031636140b780930bae1f144ad8915133a277c616808b0ca21b643408c3112de07fc0d181d89863081c476816f185a022c32786dd0d12199c04a808d0baa0a840d481ef040230c409b813b0012000422889cf17f60eb41d889c107660c0466889ad10fa0d746268c7f13b51f160538d850baa1f144aa8c9707d20fb447cc8f9138d325e64b896902de02542ea808b0ca21b643568545138e2fec1d889b905ee0c0427a8d8b134d325e0b78095012617542eb81ff0032068c0d683b11262271c01183e9188a022c27384f50c9a26e436d8cb48f8b029c330818b02de177c2ea85d30bb20fbc17887c5192e022c32886d90d5a32bc69788f3128225342fe8d9c9b030ba43ed4d2f9b0217642ef818b05e2024c2ea85d30bae068c69781ff0bfa23d44b28d9d85d211443ed4d8187de05bc6254c9787de081c0b780930bae235c46c81ff0346325a3e2c3ef040e05bc3e288d70352325a65ac637196935662ea85d312be25942fe8451102d32be04a80930baa175c1cc83b100320bdc18081ff12c224ec6578cfc8f8b0fbc053816f0116194c36b869d0ca21b6434086ad0c9a1b6c3218661031602542ea859b0b2635645fd83ad0762147c1d982f70f8a0c042038c4d1b0236746c9886d02aa33da6cec94510c200940aa80649b2713d465b4d8191e6) (ReplayFast.packedGroup 6 0x13be0bd8239053e04d427984ef0b0d04ce09881330d1618c439c87c7013a02a445c8d848f8f1a2c09881330c621ce44b882331b0e05f42ea808b0c9a1b6c32188b90aea26544368d848eaf08143e3473982fa0a8405387390bfa174c2eb87568e73361c118808b0ca21b64356864d0db61aec32185d517f6174c2eb89c112ba1ce43ab495d8baa36bc4ed886d840a0fc43e3cd99190918c6053868b02621f1c2ea813317f6361c0be886d1b0e05f44b882330116194436c86811b262504318893e90db314c4a447c78262164c2ea813317f6166c28f868b02fa174c2eb82a110da17f43e3486d90da02740548dae90db256c0d482310baa2fec6c3808b0c9a193c36d86dd0c6e1a240f78c6f040a0c0443e83c5075d1ce61b085d508f20cf420982f707660eba345c1310d161ce46ad88b912bd1ce6098868b12e204cc6c3817d0baa257439c8097044a08f41d88da312820c0427a80a71b8e262a39cc95d02621a2c4b88133014e08b42ea85d703fe00641d783b307620fc40fd82010b262fec2cd851f1b0e05f4045864d0db6190c642886d078a156439c4971982e26724aec68b0262361c0be896f1276257c11b80a71992197446d88b704e22572345c1330262361c0be85df0baa176c3458097044a0eb41d883b30032004c17b830112e2356c6d0896118fe00941ae80a71b5a022c02f864d043e1b6c32186a300ce0c7442f84c9039d25c609985d50d16025c1d88019044a175c4b881fd014e080409885930baa04cc5fd859b0a3e0ec418083ad1b0e05f42e985d70116193436d863718de17f439c8407189a1f1c045864d0db6190c2ea83ad076604bc0348cf710c2327e27a81348e7317742e985db0bae0f6403b8c9f0ba61ce2637c9c1135a00941ae804892e304cc2ea868b012e0ec417b8225026236844b78c7f12e202746d6468b826604c46c3817d0baa029c3458d5b1b4232d40458db5177a0fc44b08c6f076136d66ad8d4792ce272e2ba896e8d1704c41608c2d0b2617540998bfb0b36147c6c3817d0ba6175c045864d0db6190c34585fd12e207ec0ff801907620ebc1f889cb193f04bc3e3c5570f8d321600f806693970ecc100808b0c9a1b6c32185930b36147c2e9806910da01dc39cc5570e7121b643a886110da0d8427a8cc292e317f40988d8702fa0b04616808b0ca21b64356864d0db6190c2c985d502662fec2cd851f0ba6175c6d0893b09ea1f1c097897112ce36b41f8801f1b3201924b8c36106851a2e10385d50bae25bc0fd81ff040200640d683af126e0ecc642802300ce21f2099c4510262361c0be81330d1625944b889910482029c614497188a21a2c4b28133044a04c44e78d8702fa0a842fe80a712e11a2e0988d8702fa04cc1128451014e356c4a689cf012e1a2c09a84e709d633746a389ca826b327c0454133826211444e7813312ca08cc6c3817d026a029c0454135826211444e7813312ca08cc32886d90d0204d44c88c3d1172253209ac6530dae1a7409a4133814e04ca614cc53129904d609a89ce917b30f44a6468b8262114468089ce826b05f445e4133826211444e78d8702fa175c6ad81ff129a068c11b8c4a82631754099813502622fec1fe8dcb076226e44b48301134e00941ae8c2913a6313443b809d1ba208941218955040a06a40f780490c761a2a614c0a907be34341128245132e05ec68a4131826a271c0988c29044a090c122823f12aa265c4b480a7035205ec1ce83f71973174c3224c299baa04c24d2c0a707ca1982098c135138e174c4e980a907ba04c404b82250486091411f8955132e25a40d4817b0c8904c62e981310ad524c61ee82fd03db0d8419f4131826a271c4e9840113720bf41b081ed132e04c44b4893112f732e464c4945987a0b1c31549318ba60d8409a89c705fa0f744a289c707ba02a435686d90c531944113808a8263175c4e980a91ab607fc4aa81a3035a24c401180490c6e1b6c314800d026230a20f6c135080226e41b082fd07ba02a42e9817b03da25a4118808b0ca21b643568945867e0b1e273856683db175c6ad81ff12aa06b411a8db7126104d62ea85d302fa114409a8097044a090c122823f03da0b1c4af8da313220eb41de83b1014e0bdc6948944858f07b42038135047e090c112809708a205f409985d512f62fec1d683bd07620bdc4d280a70ba615942738945058e25224a2c3eb19921ab4340833f06ba32dc4a249a588a205f46d68cfd12c2027400f83eb1b6925ee11f8243044a025c4b2894d014e0b1a23dc0a707d613b433042c78352174c2b284e703b63114340847b0db21a2c34d81ef049a0b1a0f6c135048a089404b84510baa07b46d18991132a0ec417b8c7e83db04d41218225012e11440be85d50ba607b44bd8bfb07620bdc1808d29134936d61ae8d159b6a022a4d2c17d1a2a26d44d280a707d6371e1ae8cc29a2b05f405483e118fe325c4a4497b8ba627144a680a907c21ef60d486459a5231120f6c135047e11440be81ec826b174c68f85d30ad604d4322845102fa0f6c1fe897b138a36a405480bf044e3282322c45102fa174c2b583db07fa26444e289650152356c67c894c826b174c68f85d30c5e04d41188d1508a205f409985d31b52271405f80a907c2022c326864f0ca21b6c36e86d90d76199c34486ad026e15ac4e283e10152))) (q (q (ReplayFast.packedGroup 6 0x1b6c36c86370d0215d44ad80491a53000c0ec4c998d52174c6e786a91992081c2ea85d31bb60d8464c82270116193432786510db61b7436c86370cce1a0446d82a1187a250264ccc99045608a44a04c998d520d842e9808b0f8e372c11f8d3f1b551f1e2e9893b1a5236ba354c7c71b321aa46ad87c71172272e6ce83610116193432786db0dba18dc33389cb11b60a8467b48db826204f400080488f8f1aa420187c71ba209fc64c47c787fa100c3548d5b06c21f1c13f88db044e0d8404586510db21ab432e8dd291b7259445b82fd11b6198c359833c8f8f0ff404b85d31bd20ff43548d5b012e174c6e6895e8d531aa43e38d9982f633da3e3c6a9128a1f1c0f483611b3237862ba895a9b33022c32786dd0cce193436d8637026204b46d7804909ea00044b88d7702792516616822d036d1f1e2ed85df012e175c20386a91a8e07ec0ff81ad0446006419c808b0c9a1b6c31b8945080a15d43e34945867217541d783c50aea31ba354c09706c2081c2e985d708061aa4042817d1ba2255417282e7117a25144b448bd812e175c0ff81fb034608045fb46a98d5207a468c86a9012e0ff404586510db21a0445e89218116194436c86ad0ba63662354c5d7012e174c49083fd06c237840ff81ad1bd608a44a689190046012431b86db0d5236626f5c0970bae0d8410385d305ca0b9c6f08de383f608043474de18ba624ec1148de09b6f0a843a8492187fa025c1b085d71bd6378c0ff81ad1bda250449082291b6d37b62e98dcd845637326f5c3fd012e174c6f4c2271b9b37340454de3812e174c4af893b045637861638dae8e4f334c3934cc5998a377c6f08de31bce37946eb4de7932a0fcc4c74de58baa174c2eb82a10bfa1f0a6f1cddf13b60fcc4e04de192ce0fcc4b14ddf87ee10044da4ddd88060fdc4e940c1854203026edc4991ba1375e2ea89b912d2277c5fd8dd69bb31264345c9df12d21a2c6ebc545138d25de20089769a47348c0d04dd3867a002417e80fb118903063e1808b0a8e17ec32786dd0cce030409e4dd182f605f44cb4dcd858e36ae32886d90d5a193c36e8667126207b46c28990934308bc61e47278baa0f6c2e98207092a04c409685df0bba18d44da83ad189a2ef420d8169134236ac1b787269b8f0ecc21440c382aa1cd2060c0c30182161a6e1c6ab1b6b1b7435b4db18baa0f841ee88f89b5f022c32686db0c6e01240018c449b5b17f424e8480890b17f42424da3928225c46d0c4f50ab2205a6ccc2c7126136160bd813100120bf409e82a109dd21b66878970826304c42ea85d3040e21b424c4d018ba6370a67dc5d5076121b64368131080625c467d8575198933ee4368131080625c41ff83f50b36164c2e98d01132a22e44a8851f19f53406098840310da33de2ba8970998b0fd41ff89b490db029c4364c1b938a15144ed486d8baa04c42e98207190621b24c3c36b082521b609882070baa174c43683db093124a6121898690db21b409882070baa174c4948cc50a8a306a662c9290262081c2ea85d3198a1262664c5d3199133161ff8403138124a609882070baa174c24c886d1252151409883f51a0124a609885d3198a24a44e78cdd88063326121856a998b21b4118817b0116194436c86811252253465b84bb0a9124a6436823102f6022c32686db0d7604c4662839b1251331610385d50ba6126465ec3f50806276a494c5d50ba60d846a1841290db04c4494886c98a717541fd83b10602174c1038495075a0e64160812d0bbe17742ec8cfd12c20f7c1ae8967189a106c431816911ea0bc40aa872185d21c82494c5d50ba6081c641486d8262081c2a1892910da04c46298d5b18fe0fd46624c7f840e32c2629c86d026225ec63f8c529837306c4d84c53826205ec6298c8f840e17542e98c1b1291314e11c808b040e17542e98c530bae07fc0d186510db21a0411c81d898ff08e40bd808b0ca21b64340833918fe253466e81de98ff022c10385d50ba60bf44ce89a718a7025c24c49a78c9e1b74316864d0db618dc2eb81ff002200540d181ad1232008c0068045017a040c075888c933b081c2ea85d30bae13d424c809703fe26060d18c4492f708e40bd808b0ca21b6435682070baa174c4b2893b12f6306c4b1497b840e17542e984f51262259c4aec3f5093121b60988543040e21b4494ccd30c6921b64b78d5b058230b40bd82070baa174c045864d0db618dc3e38c1b13811f1e1b282070baa174c2eb8049003e008c24c887d126e025c65e473987ca0f7c4b28dc113891a762eb894912c608fc0ff81a303b5150e2ea85d3040e04ca277c9651b8224a2099c403093104c62ea8131026613bc5fd89b90a861ce4345899712f6277c34e823307da06a427a8c448d171ce40bd868a8e7302740548db08d17277c11985d517f626e41f6808b0c9a1b6c321857513a631341f8875710ed150e098813313be17542778bfb13720fb44b48d5b12aa08dc27a80a70d16265c0bd85430baa2fec66189b88a8717545fd89b906ba0d844d38bbd13a513be05381310266277c4e384ef132e1a2c2a1469d93022552345c2070ba6175c6ad823d189e25540ff82e5040208dc318c1a3191d13be098813313be13bc6ad85438a8a25a2277c13312aa04c44ef83e902f608e404586530dae1a7422984ef0ab20b2a279c5430b0d) (ReplayFast.packedGroup 6 0xfa439385d511f119562ef85d50bb225c4178891505d21d722a1c1b708f6257c32a8cfd07ce150c4b4465587d61ce4629896888f70f6c6df41b7826206dc23d84ef982e17542e985590f1511ee2e981b7048a030423d822709de347c4a8827f119202fc0bc8ca089df11ec11385d3036e09140608c3d0d0a1b4432a808b02fa37742b5447b818206dc1228d21040e174c2eb82e505ce259c6ad8c4f03fe254410081a304522fda0dbc4ef08f6030446d81b71ab632bc045864d0db6190c2ea868b132a25c42a28991189a0fc43ab88668d1713bc23d80c111b606dc6ad8caf0116193c36e86890cce04c410385d50ba60a8409e813b000e02f40a881ef04020814101869d0d161aa46f28dd88d5322b443e8937007a1ef2345c5d70baa04c415085d30f8602441fa83f10d1634dc2fe8079115a00f449b469d8ba6175c2ea87c30ab2276a330c3810a0e0d42277c4ef036e11ec09882071ab617542e98499100113be0db8d5b0182259c4af847b12de236c657808b0ca61b5c367813107ea1214345447b8182236c0db8d5b195e022c32786dd0d12199c2e9824308f613bc4ca83f70ade24a42738503131e19844cd44ef8486030409882a1027a04ec00380bd02a207bc1008205040637544508875125a332401e809100f111ee1218d5b0ba6259c1fb856f1252139c28189630cc225b20dbc8db0baa13bc616808b0c9e194436e86d90cce1a24340847b036e1a744c7897117f6354234ec131018207a46628c2d11b60a8409e800703de08146718c3d19da256a0dbc47b0182236c2778c2d0116193436d86370262081c2ea81b7132a263c6f3894112be2fec6c68991011e1a745e2898b004a1f0234ec08b0c9e1b7435b859b0b26139c28b8c45070225da0dbc47b0182236c2778c2d0116194c36b86cf0262081c34e895b129224ec647895107e625546c685fd036e120234ec47b11b613bc61681310baa174c354869d026a025c27387c70aba1e2a3e3c08b0c9a1b6c31b89c113621f06024835506a11aa623d84ef0262177c2ea85d30bb225bc67e839912f6375c2fe82f11b0223d234ec5d70d3911ee06088db09de30b404586510db21a0432786dd0d12199c32686db0c6e04c419c86a908f61f0415089411b2625c23e0c5930b36147c09885d50ba6175c3e1813d02761f0400380bd02a2157c0f788ad18de0804102803f10fa1ef6059807888f7164c277859b0672147c09885d50ba6368c09880c109de1aa446d8c2d0116194c36b86cf08f6256c49d87bd18fe12144aa47bd812e0fc44d382fd129911ee09880c109de1aa446d8c2d0116194436c8681040e1ef43e38d8d011e164c2cd83390a3e04c42ea85d31b4204c406086a90672022c32786dd0d6e193436d86370baa31fc63789df177a11ec4e789e305fa0e1c40b47c7867233d44b747bd8262030427786a90b26166c19c851f11b630b42eb809707ea0fc43de869d8d3a07fa3dec96f0d1613d46ac46a98b26166c19c851f0baa174c4a88da113b513be06088db0ba613bc6ef86a9044e1f1c48c87bd12812466045864f0dba1a2433380c11bbe04c4150813d0276001c0a881ef040208141018cb912311f1e06088db0d52089c2778ddf0ba61ef44a846a98182236c2778ddf0d5236fc4af46a98d52030446d84ef1bbe08ac6df8cfd12761f1c1aa808b0c9e1b7435b80c11bbe04c42e9856b0aca023c6e28977884e002c62848db82f605c447d44ef89de236c11381310116193c36e86670d1225dc4a082a1027a04ec003815103de080410282031233218466b891892ef194436c868107ee25862e98d2a91b7030409885d50bae36dc4ca44ef826217542e986a907ee3704680895f02f6022c3e3864f06aa0d7436e89610cce1adc5de8d850ad613bc047881787420ecc21346a98182175c4a88967132a08d411f81ff02f61a760d18c4a836f126c04785d50ba60fcc2cd85930856155c1c08517102d030606083df07c60f746d885431855030606081b70aea030434e8d5b1b3a04c43548cf702f6022c32786dd0d6e199c32686db0c6e04b446d469d92ee081c2ea85d31bb615d40608c2d0116193436d86370d521a744bb895b136201241aa836b1a9626b24d8c003189525de06089771ab6367467b817b0116194c36b86cf0c9e1b7435b86670c9a1b6c31b8d5b01821aa4098812d0d3a0ffc6eb8dad11b525de06086a90d3a0ffc6e880c1185a33dc06080970bae25dc0ff81a3189637824bbc08b0c9e1b7435b86670c9a1b6c31b80c10d5204c4096857511b730ac4b78d77073e236c20683a08d3b15d44e040c18d52030434e8cc904de25da34ecd0f080610044a489b9045205f467c808b190e258a060c6a9026217542e985d70d3a356c6648caf08060ff42008dd1136226e44c780c112c51a7635482070baa174c4e58ddb0d52272c2e9869d128236fc11487bd12bd1a76354822b0116193c36e86b70cce193436d8637139604c42ea85d30aca1a7415088db027a0024003840d1b8a0e84674469d8ba61aa44e5856509ce15ac11f808b0ca21b64340869d0f8e14041bb896c9397174c04b8403080237444a4898f046a022c32886d90d020b1c4a48cb70d391aa664c86a9036f22e42ba81b68d531aa410385d50ba6376c64c8d3f1ab6272a69fcc99185a34fc6cc808a9a7f30b41b0864d0ca2)) (q (ReplayFast.packedGroup 6 0x17542a18bfb11c20e640db808701020214083859b0b2618bc60b851f19b207ac3a48cb7191218ac626836111c918be08385d3048a18ba2a1c107040e17542eb8543029e005464e85431886041c3188c17036e246c2a28d068c63041c10385d50ba6175c12282e505ce04cc2adc5d50bae081c0a780b918ba054462181b70ab6355c0c0890e8ab722c40bb88ca8a8706dc0408085020e030410385d30bae235c2a18c4f047a07fc100863105c9150e06088e3036e041c2e9875d11b2091461f86850ad6159c36883f70802139c35888e5126223820dbc107036e029c2a1869d1171150e0db82070baa175c2ad814f002e0ec404b83db07fa25142a1455b836e17545fd81070182235c47082290cfa305c1f684f519f232b20dbc107036e0cee103833a836f029c10385d50bae06dc112855b029e00540ff8d188ab7030411488d6836f06dc083865d0ab6305a32ec1b707b6343c08341b7820e06dc2a1823d048a305c045864d0db618dc3de85451851150e2ea85d7040e053c05c8c5d02a2310c08385d305ca0b9c440808b0c9a194436d86d90cde19740cd80f3116106de08382c10182238c46b81b707b60fa443641b78182041c0458cf90ca2318c46c41078182081c2ea85d7036e23746998c43029e029c00a80170172031c08389910762025c1ed83fd07e20fec0ff8d9d12e2265c0c0868a820f03040db8d3311ba17542eb8207029e031c44a81070172029c2a189411ab6257c657854512e2161c6358181132e19162018cc88b0f0f6c1f28929131d150e06081b71a66150c0b988fa8a8706dc0608d3311ba17542eb8207029e031c44a8107014e337c31b86db0c9a08a42e9808b07b60f9c2a141b78182081c2ea85d30b0e19146ad8caf0d3a06dc2ea8bfb0732030410385d70d5230ac470814f002e0ec41f8857513691aa62ea82070bae1adc354814f014e005c05c80c707620f6c1f887390d17022c32886d90cba15d434588c88e73234445689db0042041c61a46a9818223b405383ed0116194436c86ad0d5233ec17b830111be0d7419e46b78182081c62188ed014e0fb4045864d0db618dc3548cfb002e0c0446f802506ba3342354c0c111da0fc464d469d87fa3322322c5d50b0e030410385d30c8a06de64181b68c8b08ac2ea858717f6030410385d70c8a23844a480a71886053c06387c68c8b161c2cf85930ea208ac33e8399018223b446b8cd907da029c656864519f60c0446f835d1b5d191606088ed07da0e6466c864511ad19f62ea8bfb0182081c2e983fd1b9633ec00b8301183a237c47088d711b200941ae80a7009218dc36d867d1a55161e2c3869d1ab61d7462186b70b0e1a746ad875d0baa175c103814f018e02e40538c43196a174c35488c5113a041c634808b07b6361c24c89c68d53161c34e8d5b0eba17542eb8207029e031c05c80a7188632d42e986a901160f6c1f383e918711aa66ad86a90086194436c865d0e72151467847398c9a1b6c31b87c111591a762c38c2d0d3a1c9c060820711da238c47088d707d21ce466981b68e73029c2ab81348d3b161c34e8d5b0eba310c05386b7196a1ce23abc2e903351ce63ae85d50bae081c0a780c70172310c19c86350e72022c32886d90cba1aa43ab854519de22b23abccef111d1aa635488d08e73231439c889c8d3b161c61687270672164c2cd851f0c6a0304476875d11ae1a740ba88d28d3b13d406080a70ba6267447385fd0f2d191606085d7012e07fc0d18c4503b606dc31583610ead161e34e8cc90d3a1f1434e82070baa174c24c869d0b0e310c10380a70baa175c0a780c7045619146cb88b5111a25540838d131929191634e878b0b0e310c10380a70baa175c0a780c71a1a08fc00b822b0c8a1f1c1a987c310011f1e46187c711351f0e0d484e71b8a32dc1f386851196229436881071955191644787c7116d161e11580c1040e17542e988d7093203046df88d90352029c2e981b711ce30c4322444f889e161a3c5c69d19921a743c58c430f8a029c2ea85d7040e053c063822b1a1a08fc3e1894d1003231444e87c7820e36223e2c0c1040e17542e98499036d1f0e1f2822b0baa175c103814f018e02e4621808b0c9a194436d86d90c6e197434087bd187a22d4677888c8f7b17542eb8207029e031c621888f0f8222da3c5c69d0182238c66482070baa174c24c80c111ae343411f88d903520f9411580a70ba606dc322469d8182081c2ea85d7012e0f6c1fb840308021a740db878b1886053c00a80b9018e07fc65787bd11861ce444d47bd8bae1754103878b029e031c62180c1080606dc1fb869d07b608ac045864d0db618dc3e187bd118a1f0444e47c38d3a232445087c1820e337a3dec3db0456030420181b707ee1a7404b89208f17030420181b707ee1a7420083db012e238c47288e1045624823aec0c11a391d5e04b80c1040e17542eb83f5197a0fec47289c5029e151400a81ff12cd1d46621828e8e73041c6354727988634b235bc17f11a22314354c545116d1a7605280a912151a2e67788a089df320431b41b782fe060c4658c4311cd030605380c08263323435540c18262030427780c1036e0f6c687465585d21ed2060c1b707b6081c2ea85d301821f142a1c499132d030606082a10bae04c42ea8750818306dc0608131040e150c6c3865507da) (ReplayFast.packedGroup 6 0x73a0cbc5d90bbe0bc46ad8caf12de356c47a82e9032e25a405583e902f617542e9808b0c9a1b6c337839d03f6123a1cec8f505d2065c4b485df0bba17542e981691a860e720cbc5d50ba611440cb445387ba0fa44ed41e181820e7c0f0433b811a024424c41e19ab617642ef82f103c217742ea85d30675078622981e10542243c1748206873f03042e982431a3e0e7a279c5dd0baa176c2eb8031005e332c01a885907ae1c7c1cd871c873f030412185d90bbe0bc4163817b1ab632bc2e98cc90122100c2fc8453005e156c32786510dba1b6433386ad073e159c17284e70a0613cc1aa805889e718bc19f89b50aee26f2163cd5b09e61914163462f87ca0f744da42e5880224a2060c0c111ae238c46e822b0bae234c0ba82e9015618bc1728d1d11da0fa434782010aae26040fe462f818223742ec85df05e2235c11588d3015605d44738c310116193436d866f05d20204416862f0cfa347447686310ae623aa33ec5d307ee15ac2b2823f09ce32b2317c8e711a602ac040882d11c617742ea85d90bb6239425784a10fae06841cd81030f9a041c1ea4199806a2efa060c0c11322066433e8971010220fc31785450c62257a33ec9710ae6266a318c0b50bbe176c2eb838d19520164008802f044607f2317c9710aea26520ccc94105ca066223dc23f0add113e019805885cb100c2e98cbb1961066647d8171132e0f9c0cc8dc107ee02ac114808b0ca21b64340895f045225820ccc8fb02e202ac114899707ce022c32986d70d9e11444ca80c3894211fa060c0c10456177c2cf85930bb20bc40cc80c3120e0ba4055844f1afe271a061c1990b3e164c6bf80c30c61081e2ea85d70f6a11442a289de833317642ef82f1018208ac0bd85d50ba6066448382e901560b9422789c709320f6c103444f920e273c0bd85d50ba6175c6c385fd01161f6c3db864d025e1b6c337849f033d0b9648382e9139e17642ef82f10ba6175c4b282a10ab21eda0ccc0c10baa174c22780c30332245424c83f519d5066611580ab05d205ec2ea85d303320fa424c82078bae025c6f1419985d205ec2ea85d3033212620fdc49b016200bc0cf81a102a2040c03d841b00ad06662eb8097197a07ec1008c32818717642ef82f10182030c31780810baa174c4298831178e213417481978bfa1f6a061c5d90bbe0bc42ee81690332023c06181970bbe17740b480c3122a243c39a82e510b200c462f41978baa174c2eb82e908f60fa40cb820710ed11ee2ea89df10fa11440aa8722818702044298831018621320ccc5df0bb6175c64581fa832f08ac0bd85d50b3e164c2e984510bfa0b943ed828f023a1c240cc81970902022c69e86ce889f0304115817b048e18c4163844f016202641fa8d470542306c2a1864f0dba1a2423d81a90a8a256a23dc0b1005e17742ed81ef0402151403e83cf179a15dc4f1444f818217642ef82f10bba176c2eb821f02d2113c33e86310baa174c4ae80c10bb2177c17885dd02d2113c0d4822b02f611ec36e864f0a86306a23dc2a10d1215140f7820510f9113e2ea85d30bae25bc47a886305d2081e0aa87230e36081c39242c78102214c2a2883681830b1c2eb823f03f60804115817b0182241c17480ab08f61a3a060c2c7047e174c68485db0bbe08fc2eb81fb03fe06b411181a3040208ac0bd847b0182100c04c80b10d3903062ec85df05e208ac0bd85dd0baa1a74058809907ee12bc060895111e6113c4aa40c182f608ac2ad86510db21a042e980c08d3b02044188ce105d21a3a163c5d3058e025465d468b8706016233ec8f31b762182163c2c712ca0a842ef85d905e2241c174865d8bae1eca163c2c707ee17542e984990c610e760bd85d510c623d40aa80a105d2067c3918675073a357a32ac653011518c62ec85df05e213cc2fc862f805e167c2c982e5051e17ee08e8d028bf3177c2ee85db0bae087c0b485f9054217ec228890f1b7621da2fdc5d50bae1ed43cd82e9040a216a2fcc5d510c623d44b4815505d2114439144f3810217542eb883710622f1c1508654858f0b1c49d82a10bbe17542e985d90bae0bc447982e90f6a1144099895485cb167c2c98286858f0b1c11585df0baa174c2ec82f105ca04cc058817b08a60a840d4855b0c9e1b74333868903de080466684f302a204ec09b80bf1b51156e2a1890b13a602ac6be454387ba339a279c0b10bbe17746668167018a046408044538bb2177425785d511ea25a44b3844f85d2114425087d685cb17642ef82f10bba17542e985db07aa05a409985df0bb6087c2ee85d50bb2175c257844f05420b94228871f0f761efc3da879b00c2065442d444f8bb21774257886311ea25a44b383b705d212843e642c7810220dc15085d50ba604cc16340c3818620820f0c4511bca078219dc4b3091d0b962eb8877121e274c0aa83b70e390b1e2ec85dd095e02042ea85d7178e2134425883109421efa14fc3f501310a766678066840f0a7c22985f909e507ae2fd829d089d07864ef85dd0bb212bc4ed85d50bae0a846f287bf094224520dbc11900a9041e0178d0281830b1c0f04081820e0cec08382070baa174c2eb85430102053c00b83b1012e0fec17282e70ab502062a181b70102021408380c1040e17542e985d711ae07ac46c823d05ca07fc1738019117a0ec20f5c0c111ae)))) (q (q (q (ReplayFast.packedGroup 6 0x122440c0a1077200ac033487d88e605b243bc02506ba0cfc43ac4ef008d21b6017807a90cf0614066814690c7154c1eb44b18122023c2b544ab89621794255486180c61f140ce485f806a2f3242dc2e902ea17e242cc0a300560eec0334853828e052c06a8462909b008c024484b889a1242423c3f5092d143e00b80c901960d4c284c5090a1e169a185c30b0612169a41fc305065d20ee24d842a906f0df41a6483187c21a3a36cc18b01311a8601e86d90d4120b600f836b077620a602388259ac60192410c49b092104de150817b026d205e0c787c09003128c20947cd85f20cf2318c18b0c611f1e00b834a8f8b336c33847b388061eca3e1c3ff06a51f061228bde8f7f0ffc1a847bd83161b223ddc37509460134672819c8f6f0bfc3dac3ff06951ece30887228f3f0eec032479d816a2f423cdc01903a11e661f9834a8f17128c0ce475d8a020d4a36ec4d90db91d461f984248e73316433043c9842e08542fa4161816605841e4807a8e6b127c6a9819c8e4f1a3c63a4725899a0712391c2450ad91c7e07a8d7b02711c7630884988e37012462089a089271004249470985f20cfa10ec3f306a5086610e85f104311b7617f837d06651b6e35d84128db3005407646d781660f1c03e46d585fe0cca182c3050606169a1e6c039042e0f3403e46d382fa1a3a368c61b179d1b3e69c81008d23028401482090d211b260628100851b08042c34285850a166414646c7821e1982362c01317a91b0e0548986890b0fbc24246b987ce32ca35bc5a917c11ad62908bf88d5b175c5ff439f82e60e7a354c1731b211a960b988f083db0f7c0f646a1807a072a34fc37514251a7636c86c48cf71b6433d468f8db6362a344c6db0d691a1635086d28d031a84364467d8d421b0a33cc6d10da919d636b86ce8cdb1b5c36346678dae19d2006c6dd0019199636e86a48c5b1b7433c400d8c5a00322fcc0a50bf1198605f8c3a82cb05c40b2465f87e619822e8c5a90ba119762d48bd68ca716a45ec4651816a2ee226fc5ab09bd18662e986188c2b174c30a42ad8bae0ab2309c5d30c25185e2e986168b9316a42e444658baa1192233c5d508cd11a62ea846888c7175423144dd8b561372272c5ab09c913862d584e089c716ac27145cb8b52172a2e7c5a90b9d17362d485cc8567175c15942ab8bae0aaa327c30717c9193605a8ca88103020441b46458102208231ac61d0be918c61228d1a8c5f153c2fa45fb822e06722fccd6b0089162e10081ca82cb02f40a9813682c705942f981628b0f08ac05582e9049d13ce01785fa88a705ec6b042f3806e0392175ccab05cb1b4434f42cb8cda1a12103c23502f60a8461e82cb0d021b6434d41eb85e6179c17541e18d421ae20dbc031036d030636d866481170304045859f0b26310c14440c3814208240148062811703040968081040e356c65780c31a6620fc4c888fb02e613cc05588950176041404581890c5e31aa045c0c1025a34cc47d8895020a02ac4c88081107e07840b98d5b195e177c2ee8c5d02a205b42a180b1132a01645e1838306aa114c4c5898f01160bec63d40c38bb2177c17880c1010217740f58847120e13cc05582e9018606244e384ad093e1f4a061cc43118a227405d8081108e030c08189071a0e31740a88d5483d7081c6ad8caf0bb2177c17880c103d6078427980c302060b940bf8587011a062402c83550c5e17e444380bb0b1517e60bf80ab05d217e2317c3e71b3517e62ea85d70bf205340a88c728bf302e4079865f0dae194c055808a8b0f03042ec85df05e2356c65781eb0186040c172817f03c217742ea85d718ba053c0b680b9016201641aa84530b0e162e07a865f0dae194c357858b17860e0c47f890305f60cf2229c3db0132090c22983830c69161e0608c5d02a217642ef82f11ab632bc0f580c302060b940bf80ab0a8f0ba463942e59ab632bc0608c430b0e0f946d382e5118507ae621808119c220a4418817f05d207ac41280bb020a151c0c4884d07ce31aa2a3c0810baa174c62e8151033619d436b865301160f6c1f38499109907ae04088370bbe17542e985db0bae34940638821043e3074102879d03121e7c3cc854703d621322a1c0ab0a86128c63b864c8b17150c04580ab1215161e62188b102ea02ac174808b0c9a1b6c33781a10336127c0a888cb03123172061c1e10bbe177402a8d03011a030a279c0c7023e34e460e439f81760414079439d802e0cd2163c0811075081e39380c083c300c42ef85dd0baa175c6a040c382da3172060c0c11ab6030c4718d1d05ca23841f282fd1ab62374469817505ca238446c82310156022c32886d90d5a0ba42ec85df05e2090c0f081ab03ce139c1a241e19ab623642ef85db11aa086c101873a832f006419a40c38182356c0cb899112be030c2a289708187174c1218d1f0b0e23ec0b880ab1ab632bc04586530dae1b3c4ca8cc90806265c22880c2832f17642ef82f10182356c0cb890712ca0ba4150865c832f03042ec85df05e20b1c1cf81e1032e0a84279839d058e0a8427980b51ab6177c2c585d50b36174c2ed8bc300b20e3426e82070ab6086c03e841b091d156e0d581d0840f0a84103854505d224521cec5df1ab6176c10f80b50b16166c5e18059071a13740fd85450bbe176c10f85d7122a217c69741fb8356) (ReplayFast.packedGroup 6 0x2a2a34fc6b50d3d340600981d081df16a40774cfd835a138a67cc51f0a2e14d41a544a9883612a2193c32707b133de19581c909c533d60df826699e3031c0764b8d887a10fc3f54a8b887a1be2486c49d09462432536ca8b093a128c4ae843914d92a2e5458b8d093e2c4a545c4391516127c5354be581522f9243ec47310f9218604f88608e6b05dc39a47bb81521eea64ec3eb193931ce0558c7289ef16cc27b4c178152305a2fdc0a50bf5120e1f08482928302a44a048c184622302287c4010a1d31860148c6088ab156422a4bcd82fa2f3248cc0b3123125961f689648f3f028c3cf488f804e223a416c0a3105912160c1848499df007c6b24ce388de338a654c3dd195112560c4849499db06246434c69804e31a2618c475186125a60598968990b02746424cd18c3e33425e7c189179d310e30d8c42968b00bc5a24161806e0582604c61b181133ae66f807d0022004c0fc8ce9812e0eaa673c4f50c55338e0a1846699c3050c23285a50561337e047809103f200641d54cd98806335e11f809899a7095c1434cd185a62f4a667c015001e0742666c10b0a39332e053862a998b16941454cbd98aa011a441c033110532ee17c834080ff02cc03f4cb98406161a452c3fd047e15a2315c8a50c5532de30e8616996700f4076452b8a5632ca61cc5bf097a14523b7c5270edd1ad661c86b48d3f30e434f8a1498730d9461c4cb58eda32ce29687908ecf0c6c18c87668e1f007c3874bcf81aa2f3a3e0c0b10f8132c60d2823503b121b6058886c995f00c4062811901cd073e0d681ce995b131400d4ca985f60ed41d04bdf8a022f7a494c0b5071a015a216c1b308591c3e04e8929008912561fd845f0929159e38781c30e2515962b280970acd328e15e861f05dd32760be863317f1326e01a838b00ad326602e805b0122004c1a54bf189ea2fc2639c15918e5323e323867b0389322e62481da990f117c0a4496f8396138a346c1ef0d1a25ba3e2c09f0f89320e5f7834498ff18dc64881de98f70ef42134c77830203d263ac3bd065d31ce104806298df0dc44cf4c6982b2027c0324c618412019a62fc4bd09b913de2ae84f698bb0ae40a44c5398a628041b78b5498a70d941ac89fe98a306940ec4c4d814e08a43478c6b0c6e3182117c22f196d310e2da85c8987f04340b981a0987b095c1564c3b8afe098a61cc37506f22e6a61ac4bd09bd147611a8d888a3314742ca8518986708d44764c318aa601dc1ec49ed85fa0e824f4c17918d9279e4f389ef13ca05544f649e793ce27a40ab89f493cf05640a989e6914b002c00188a4985b00940238c2b863a199431c48b191620192614c5510be921de17c887696eb14dc0e84b6196c213d45ba48e1857e238260dc4bd0a35305e31e86af06c20cf40028046858b05d4162462b8c56076a602c1ff03f2095c5ffc2b705592fe617c835906792fde0d28bf1846e076a5f2c4131b661afa5f0c02f0162015a5efc40106992f66283896c97af0f145eac30107512f4e2de861497a308b40508cc6979f11740a74bb585722ed25e6c45102792f1e18785a69787117c5e54bbf807e0cd25dcc179017e054c082871e968b02c402c4b15807a138a43ec2bf02d221f4063814e94830ff418783aa91cb0ad44724a358c4a2fc210ec393043a0e5a509c03100b5278e25b84ce932f16f4169899688ab11542c0854893bf17c42f7816902ce00dc03e49c1897a27024edc4df09ba010446e49d38ab212dc2a4445588f211524e7c2bf0aa601dc10f49cb86420ca400d439d801e0e724e3cb31167215145a049c5968a081452749c18a6613724dec9bd14720ed451a49bd876e0ee456349b9883612ca4d8c47507a926b61cd8548934f14c40e8499d803e01124cbc61f0c2d265627c85a6915b0f94456499188f2115a4c7c01f008e358c642498b82b2054c520423b847606cc0f3498798aa03ca4c0c03b00f925ee2af8c1e92ef06e40dd85a692e3179c2f085d904ba169c0dd82b092df089c69a496d8356079a4b4c8df057e01ea41bc2ff106d259e1f482fd09ea0d124b2c4f50685258e1f3868e92c308d40c18cc692bf043c07c4483893a120a4aec49d09462c524adc187054e051a4aac40106a125460d681f6929b293c0138a7689a712dc2694949876e0ed4513487590ea0cf24a2c10f142d25061ef8361113a0d0a49dc01f126f0edc032492d88a20e82494cd6300c5248611e8098923702ec05f8a1892330f2c214491581a6053a487c041120f13640e849038082006a47fc61d0c2523ee26188f98b7e169a47ac6110ad523ce1f684e9067d23c604b809103ce004402c433787f20cda476c173194603e2475c2a71809239e2a582c103d20aaa472c2cd11c7095c15548e188ea01dc0b640ef8c4617d2074c0ef001e03a219bc30706990cb61968013066d237e059807c91bb0c0419748db8b42137c26e804106060cba46cc46f0286119246bc4c1003523562bd84ce91a7130425f801a91a30adc2fa48cb835a07e2464c4b70a9911662188458918b0fa434748c3801e072a45ec46d08d11f160cd87c500c522e601d807a916f0eb41d8830117a522d601e81d09163336c35548ad85fa0d9c452c33f113b13bc024489b804e027c4478895873e1964321488f82b2018a162c22b05d20b12446c5ab03a1221e01280a706e2)) (q (ReplayFast.packedGroup 6 0x1bd44908295074a173c2e68ce30a42178c69c831313c51bd60a182b90c0e18342d282b103d211bc6b086ad88ce0e6446441f583ea18360a182b9117a23641d28d61092d172e11f8c088b8f0ae43d58bfc8abf0fec24844e587fa2f1c1d84459882a343a195c5d717fa0ac400a832a881f0c2c1a9432b803210dc4bb42af91be05a20b5c16b0fc9099629b8c4284a30fc41d6416b888a1c0a0a0c16b052605020fac14308de0ae437a414182d6181c0fa814102860ae43fe832b04ae0944356414183ea0504157816b04ca103a217c9cb09b9103e15c825708b204b4207842f0f5e09343ed442f8fb2157c12687ac881f2644207426584be153c0fa82af02d6099419284e484cb09942dc843d0882173c14a86fc84cb0ae42a782570d5a04b412f842f0c1a16e426f84dd037e0c4c13280dd087a1bec14a85ce885f11e43068457085e3542207cb850fed05060b585b7097a0ae42d585d704ae3544207845902821d0c2e385e30b96334c21b826f0616146a3a1c4bd1aa216dc46d85e30b91103e25e854f04be13741918c1e83eb05ac0fa85370a420abc20786038eca09343a6440f8ab215e420784110f9209343d041f582d60abc0fa8b8d0572050c23b85310a6e095c15682c11a7a180c21e85b30fd107d60b58531055e0ae412b81f50f121d344c887428f131e2412687648f13157c4c887888f57004400a81ba83eb04b40fa82b904ae2ff46a8875f802a006421b42af82d6181c15743298652138237ac5a5086a2ff400881ba8c0f0b7466942af82d60a4c3d882af02d60ae430388150ff9181e15c845984ae16e45fe801912dd10c62ab881a8657153c15c8d3f0656181a157c16b0526050c096845908620aba2e3ca8b064210da218c43117621fc222cc16b0f62153c0a1825f1abe04b42ac87ab086211641cc85c70dea09343af46f5886216e430684dd062610ec06e85cf052a1bd22e3c4750a9e148429b85c70af2101c1e783d50626056c5a2843b0256037437747ab82860abe3d5824d0fad094615c8d6113be024424b416b82d6050c696816b0572050c1288d5702d61ff423b881d0fc2156430282c1055d207612687a8902b11dc2ac8c3d0c091f761fd83aa84a305ac0a182b91aae05ac3fe8477087e0942157c2b90286358460882ae84a309443d8c7dd049a1ec2128c14308de0ae460982c1055a094413180d902cd1ff60a1846f19c2119a22ac4771a6505ae0b587fd0ffe0ae421884551aae04b46bf4455886220743fa839b08aa205240ec7f9103a354c5d947fd980210fc3fe47d98abe1f62600c16b087e300268ec4bd09c1300612b843105721fc41cd8bb1025a0ac40f4854d0af6160c15c85c304c6148406c86ad0bde059a5c2c43117612c560088019065d1ab60fa86ad09bd23e62d584bd11f1264621889908c1b130425f8b848c0f0ae40fa854f09ba137c1918c011709139626e84e50982072a12fc4750a9e004c039832b1a3907d62d184c117f906ee0758d8482d7357c23a854f057207d40a18b8d0376183415685a50b46097c234860700e60cac58a816a83770ae40fa8143171a358423a854f092e0e941ff84031a7222f419183250656165c2d085a5086a006c158842d0376147c29f4d3987ea0e941e74b8d8a9e350467141f583ea0c94304cb8d0c11307e5c2896f802a10dc60f48e584ba0aaa304cd39100d07d62a788e512de357c23a854f057234746c680730b3218240fa82aa9b1b11d42a78d1d1b1a01cc60f8b8491cb153c4b788e499fb040414248e59abe189c23a854f1a3a01cc47281f599fa07d45c24d8d857216842d2843709c60504356496f8032004c25f896e9b170eb41fd83fd1a6d361e1fd84969b0b0ae40b34d8184ba0ab25c2c2b904ba006c0a08bfc962336045c284a31621360624f849d161d097612e825f003535fe5d887f49a3b34741eb4d7d816610aa4b8c23f0c29181e0a18d5f074e181c4b8801a9af70c041d54c1f8b56175c12e84c10b4d239e2ac85fe8abf12ec2af88e7183d35de29885ce9a7f137469f84e49ad7146c28b8d6588020d2a6b0c093031e0aba681c54f1a05357e2d5854f176935661608cd38b72095c15c8cd29aaf095c16e82ac987b0b0461e4ce188de3384675854f1a81334e15682ab027e05042168cd2875f0c041d74d378c3634da669c28f19a60a54080474583861d126aac1c30e95354e23c880697fb0ac45fe82ac9aa316a42eb82570b72169a67eccfd03f1351e12b82b28e77070c39d4c1588ea305267ec4c119f92ed62eb8bb49a87157c2d985fe84c315fc13042cd8b12163428a429384ae239416685b9052610b414348d789ca137c19588d69a830ae4236814308ca16842d286ad09c60f140b44d3f8b461ab269ec43d0fd934e622187e49a6f16d43094d338c2615542a445258b621492670c46f057233825e3c30d178d34be21f880299d733ac15c814302d134b615a8257059a0ab2132c2650b0a10ea695c0b300f5149629285c29a4b175c12b88fa9a430c1c1fc83aa9a3f0c3406a801a91a3175c4684d07811e02446834d1d87620fc41ec40ef857603ba68dc093012a341a68cc0b500b1344e00b801301d5343e20e80989a1b0c3c1d84d098b76147a0ddc1bb035a137a683c1ff00320ec2681c3251381317e0c280cd029130ee61d85c2951714c462f46b58882) (ReplayFast.packedGroup 6 0x200a6eac5ab0b5215026e9c5ab006607440d681cd0bda17a45a2821e9ba309c41784dcd89de3042645c9a9008236ea358c6b1034a08a464549d1834a0772486c4ef0095242648689d112111a8e64086a293a3127c25189d09b970f1419a4db187260e546d88dc5878e22e26e0c37b070226a2458c0a318220edc45844cf896a133a6dfc0a9136136ee2d586d49b6f16ac2d487851b6714a43c04db1816602c41ca4dad8b7e0a3a6d5c5270b8536a60638cec9b4f1e8400d4da383861342385c5a704f2147a157c16b05260abc3854da18aa2137a56fc17902fa2b7a6cec4a1033d366e05382270ca91a46174822b0d2136660d588b49b2f11ac239814891bf17bc2f9821e91b300bc46c47eb8072237a316c7eb0602022a25cc4b7062b0c6c26741c58806373a005c2090016001433f8cdb0c5a223c0e284b9062a133a6c9c23503bd1eae2cb87aa99cf0fb46734c2b804a0bec1dc8c2b1b2302740244d8d82ea02b432b4d878aca15a420186169b0b0fcc1a84ae58c3e0b5430b4a438a52278a51fca3f02ae054c5214a3f947e05645724a6980260162531ca6302aa29a26bfcd7f0f22148c3ca4d559aaa1e426bfc5290a4e1e3a647c0290412323c4474d738046011a6b0c19f0d2b199c34a4d5f803e018a6aec0bf027135664bb81f69aaf0fec22f8bd49aa70fec5ea4d51821a1b826a1c1b30a06079a6a0c47f017211340a44d3f8456319254ac175152934f61bd8d4c9a730bf41f2833e9a67007c0234d2d811a02542134d2387e235ea687c1731a4603ca67ecc23096533ee01981d10396154426e4cf98c4212ca3c5c0ad0f15204e066881299ef00c40754ceb87f20c1c1a94ce38c660cfc0058c4490030d7c40047dd86021f72232c46b090e1192268c5c30af613420e9c041032e074a187c5a108ca11a418787dc99c30fec1d446cd88fe04e464686cc99a7144c1c94ccb80821fda656c6210b9131ce1148cca98c3008405e8153014a04e44618046989f09ac13a840e8fe306043f84c3d87d62fe260fc3df17f1305e05a8c13831e0a7a608c3e505fa0cf2603c37b0f6d300605e8171027120a61b783b910512ff624f81770bf52f6e0668cec912b22546344bb181660fc41e1807b00260ea25c6c0a700912e16052819b19ca011a545c23f12ee30124efc5130f6112a623884a893b7009c63948c182f623023b2c0770ec9107e238841e9373154c67b47c1831e1f02447c0a118c121f604f888e8df7154443e44098bae10221e9c5b90c421bea1e8c3d30bde0f424d8c36b004a011a4c8c6830c7a21d6022800303b51aa60858c1706c22fb43548009000221d24b8c033181912be30e846b095d25be01f883e8ac716ec2b1861485af00fc19742d585ae0b5404c44af890e12ba473c0fd05152366058807c9193168c2ca82889187323431c48bd8a22169a45bc5bf0a3521f626081c709bd1f2e0b68169018e3522322c4430f9502060408644903b0eac25f89da902b17d46ae8168902706140804081989e1d0410280808f3f00ac3cf47ff830e053a3fec0151185183630687fe8fef0c0400d47f1817603d2204c019002a17540a78409012a1fae67d808a8fd30c341d444d38462134a3f0c24103cd134e15084d28fb70e9c1e747d98b7e1ee42d347d78042011a3e9c0d10b4d1f4614387b984b21ee236bc03b0dad1f260c681288f7703f409147b984b6006a3d8c24303cd1ebe08b87ba8f5b01dc4d847ab8b4a0a1a3d3c4430f711e9601f80ea8f47063414247a18192032c2d3478984b60a1a3b2c47510c51d3604c806b10f91d0e14c8cfc8e1f16c440946f78f96111437b4701888e1c02381c43307551bce38384450fd50e8e5ed88b707462f8a224c7a308921bca37ac4430f451ab622187e287830f042fa468d84121c3a306c39b0fe9181e2df85168c0b36d435e45c78b6e18842a6c5350b91107e31089b885bf0b7c4b882aa882f107c20b809889a702f46b9432b898632b20a0c77f087e0cac0a04143852207aa0a0c14102862032218cd4f08250e96113868c8657050c3d481c309a610e41334293888e1c0a0a1c29302861f4c12687a68563156421842af8a6a310a0fac1c30e99050e149814283770374133414382860ac40dd82af0ab2356430241bb856207d40968143049a06ec3e884570afa239a15ccd6d1b6a32a2158c6070c0507d60a182b90b5207d2157c4790f4907d612b85b9065506ee23c87d08287181c0dd846f02860ae42a685a517fa0ac400885c71ac2125c048807d02d106ee0fa846f0286181c0a082b90c1a16942198bfd00220ccc0dd82af1ac2125c3a18d38855f0ae40a186070c1a169415881e903ea0504157843d0fcd0abe23781430d5906ee15c81430c0e18342d28bfd002210d423781ba83eb181c0fa846f0286050415c854d0b2e16942198bfd05620e94008842d02ce0cd42e38d61055e125c14a83ff051604641c745c788de050c67584668a9b11bc0a182b911b211a46b08d86874b11bc0a185c683eb181c0fa860d0dea0ae40a185a5055a0ac42378c070b2e05042a68921052a0e942e78ce30a6a11dc4058d43101d15360a182b90c1a1694158842d03d2165c21985a108de050404a8d611b7a119c67c83990a9a12ec3c747438b2e178c37dc2950b991bd615c81430c0e18342d282ad056207d42cb846f180e))) (q (q (ReplayFast.packedGroup 6 0x6824c8ce5d0a3a285c50d80a5031a28bc1758a1f046a05bc33786670d1e26441f584e717b228a228ece5d05d6287c0b780a70a390dc61b880a514351c4e11a8a2519061c4c62a804c86e339741b84c83831625121b8c37112c30bac50f8c83145e0de402686370c7619644b087131449315e4bb81fe86e302540468083190628bc1f38a2b18ae0d541b88e1298af020c6418a2f07d628a462b86371cba0132641c2eb143e05bc0c6818f142e320c5124ccd81120bac50f84ed03bd315e648808905d6287c62b84e703bd315e04182eb143e05bc62b8a2517b228bc0c68a171907333450d4c57831e28bc5ecc3e719d628aa4afc0ab14351c4e0b7818b030e285c48d80f485d738743898a1714360bac086895e85d728c41758e4c92bf0bac5198a17011a024c4af8a291906139c0f380110032315c02c495f812a024c715874f8a0e079a389ca1702de024c4f28e5d143602944af8bed0c7a0134022837906ca008c5188a2917b22872175c2eb0e26285c1a6c10d14350bae046801105d60d3402a42eb9436279450b810b05d50d36081809510ae2154092826b04ea1d3c715830b0e260d34714ce1714651d3e0928103142e286c5148dfb0cc61acc3a78a2f07d6127c7148e2f89561dfa3a7c26b04de024c0c4874f036630123a7c1891432289451082b305421d3a64dc6630d660d0a641c3ed011a217c5138a1b193628b41c68c83144a02ac72c4c9b87da0be405683571cb20cfc51286af030e063c5f6891b1a2e28ba62bca1b10be0d341c68a27145228b46fd8bef183d311611c8e548e27024c0f385031462277c51484e702de0d8c37680ff142e03e43318bed0d6618f41a08cbb0686001451383df009628b461189e485d727940b781ab143a008c1758a250316061c50d8a171236029462b42eb943606cc5108231058227940d58a1d004605bc0528c950e26396c5178a31031a0bac50b471387d637f451441939436043450b8a231c5e39744f28a1b021a285c0c28a1902c6040c04680550066287401a816f046a069464d8a311b02397c62281930e26347438a4e5f9cba2794081808d00aa286c0868a17030a286411a8c9b1462004c04a84e709da0d4c5144c9d8cea1aba64dc11713ca040c64d8a2700ba0e141c68a29145a02b464e4e5d822e286a72dc0950126140c2b44e598472395e1f688ec85d715cc51989e5144a05bc04a809304560b242fb856a8593029417482eb059124362748367121a0d0a72ace1b1449305e0bf8c169ca706ac4834e5184fa169c18280d1086d320e12080b5143605cc6118059144e004417c81e709ce320c07c4e4f85fa0cfa726c57314652f061c18a691781392e4d08e498d0e1acc65d4e47870628b2709ce13084d39160bf8cc7194233cc00381da9c8705cc7214e419c82285a3e9c0cf0fa5390e50b81751c8309fc5124e3f8ae228c2620cc41009138f65158ceb145138ee1388a229c731abc5f680f8869b0e1428388f1069938ce0a881469b2705d4115868e982f08c466347d19b26215c42a87d1145a38e4512827b050238cc51483ed182e09145194e3386162eea3e8c11d07be0f741f18a29145628cc1838ceb0c9e38cc2df851300a21f426c9c12b04e6287c4f2810301060f6c42b8855025609dc1368271144a38e451683df06ea28a4026840f0c6e139c6c94e39943638e405a812b05d20a443ad4e3981fe040c04183db10ae215470589e5025609cc13b826d143e38e4514840f0616139c3cc837b0702289c5188d950c6e364e6488d929c73020c04483db06ca0fb45198099047e28840d48e3783b231040264e35860e2eea719c3db07be0f841f18a29145e28cc183834b00a6205a718ca231c5f09cc50f4903860a240a6c7c85710aa363c0228a1d003a06ac012801b060a289a70fce1f144538b62bb8a309097212c6544d43844a089c114822d1442287c6a18a329c5700640f18352982f0fac60b8a2e9c532fe46118a269c4f0e3402e4e258aea28ca711c5751459388605480489c3f09cc50b4e1d84e6288a70dc26f144538661bf8de09c2f15cc5184e15815e08dc1b08ce69a470ef469148f587ea091447a4c1787be305c5164e13877a289a708c5771459362650b89451b11383e511811d06ca2792706c05d1c1704745114e0989ea0be41f683449ac3161c17481751ac1265627f89949c0f0df45ef4e05954612745524a59821e045408b8a589c07380c54383b91459380e1dd83b5145538064208dcb108937f62008dfc9bff16ac2ad4dfd93be144c00c83529bf705cc07c4df993c226ec27a89569bef010419a498f813a263a6fac03701d9372e01d85ab1b9537ce08182989be300fc0764dcb8602372a0cbc5ab0022065a6f7c5a9053222426f6cdb7113137ae20083529bd337a427584ed137d37a64ac84e9128d379e1e18d209b7700ec6dd463398d618cc6f2c0090679378e06981468e771cec3b04de1806a01626efc0df04c52ede2a98bb69b0328742668a2693a711ac23446b982aa0672098c6b902622f3246bc54f11ad23962a784dc8c6b174c31a425587aa0e644e94145856e05140f988e4828b006c0a28d8081b7095406d82629bb7213c6ed89d49bbb358c6424c8b86c20dac64589ba9bb70d844dd4dd989ce14ea6ebc0bb01ed1e6e020879b066536de2d58781087236dc4f147458e8a) (ReplayFast.packedGroup 6 0x331a165c1e103ae28cc1218a1f047e28840d4895f048a289404b80cd14320344067823110ae215427385091452264416581da83af38c400b81d707c60fb45168a2906e320ec70b41d783ae257c0f0809701a2033c00b800f10ae215432b89e50ae615d45188a2d0c9a0e344948a1d17d60dc232bc56f0462078404b80170cae327c514465786a60d2c27383551b5d15be0668a1902e2286a242c36519cd07860f08e3b144907860668a19019e02e400a82c103c21a0c335848508060ff43ff8a2e890b1a0c33581e1090a033450c82c11c3a287c06880cf002a215c42a856f09ce14245148657132305ec11880b9002e0a8464b8965827a0f9422683b1145515be0f080cd1432033c3418d830582005438e856f144217dc46047ff94562f3415086568f3337ac5144683819e07840668a1902f608c470e8a1f090a19541ed8683058200542b484e713211216003809b106e02641fb8a2c83c3033450c8e1d143e001c51981e1013620dc04c8a2d07e60fd41f88a29145e28ac22884848caf1c74510448592ce327424241e194661e640668a19046205ec70e8a1f0ffe195c0f08d351892005c4b28a2f136213d42758a29146233ac1a7883b14560df451684511952289a4d8c2c11c3a287c06780cd002a264638e822f144125963ff80170f8628a470e8a1f09ea033450c823102f634d462482c1002a08bc6028a208fff0fb41f48e3c8f33139c51980cd143205ec1608e1d143e033c11880150e3a28842a28a2b192e005c00383db07c60fb41d58a2d145211643cc471d83fe2ffc0fc423192ca08c46228a3281f71ffc07d4231817208c41fb840108060ff45168a29145e28ac1af871d142e345c3ffcbef18211c764b2885710aa0334068828304fe289454587fe8463259411280150e3a07fc51082311ca91c761128965002e003c00a885710aa097438e81e7117b142c45e471d802e003c12e829b12ca089405c8015000e10d406a83b1143228ac4c884e70a2628a44d881310e3a28ba4d8cbff085a0aca4c8c56f05ba30146a349658452287a4a4c177143523d600c835319d637ac1a78a2b11ea28ca48dc1810306390247ac3ff145e0f6c71f8355070a0df44f28a27129212740128be490770e043cc42c98bee286c0b9810b144609bc512822b059117e608581730172000448d8e330bf11ffe1188a208e271acc5138713183e28a2389c5770aea28c451986818a0233aa2a1c837080e28ac70183dd0825120e50d810d02ee0f842518837000e08a42a1865713d231ac0a886851a8228621b8ca1f034a28a45f8868719e61acc1f6823709ea040c7048343144e00d41b88a2f03160d7c5164371943605dc663809b00b10c2605282eb822e011a11acbcf0e15062e05a83f5031628a450d8007046a28c404c80ab1c5223d4121823f144a287c510817505d213b411786830cce20ec0d042359846193405a83f5031628a40038a2705f20d6404c8a231a86286c0558a1d17b2285c0b98c7d07da28cc11f8a210432080c39e418b8f6a004c0c58a310f3a064e6a18a1b01560c1c51582ff144e0c2400b8855145a380c1ee84a306d2104c35e86bb1b6a1a3c6c98ca902e228942268a190f7e34943ff418b9c221ed405a8a68800f062c4f2800706aa0dc4516808d1bc20da4513418b800e0dc41ba8a2c800f0dc4516800707c228bc0c78a25031a285c50d8189123620dc251810d05d2343a003c371145a20dc1758a1f02de286c0038a250316061c0c78a17123628bc250810d18d603d411b86630d021a1422584830b5e1802003c371145a20dc3898a1b05d6287c0b782350caa199c0038a17031a28bc25082e9034206340c98a2e800f0bac50f8371145a20dc0b78235198e33cc0ed800712c304346354837815a286a389c4e712ca28a41b88a2d0e26279450d883706fe289c2518965145233ac1b88a2d05d6287c0b78e0308261aec114868e906f2594514809506a11c4e41b82eb0e26287a41bc4e712ca28a404a8e5d1322289c41b89611461264672e8371145a05bc64989b092cb25941b88a2d1322285c50d818d145e1284255835f0fc925961b88a2d07be264450b816f05d6287c50d80ad0316289411a86550cea331c65f818d145e0254049835509060d0c4b285f709ce15b4519499194360dc451683df05d6287c0b780ad08a631641148cc68a3b1abc5f68453821a37ea1b8c45314620dc44f28a1b05d6287c0b78229015614741aa8383071228a451384ed05f2338c66686870d660d0228ec37113ca023402c8013001e113c2298a31184636045138d2d11ae0db43b6445394360bac50f822901560dc44f2838d011a114c02ec10300b9114e1b889e5071a114c51789910a39114e229818d142d114e0c48a19031e28942298c5b186526461f58991145130ce51282eb143e0dc44f2864d1962287228ec37113ca0e340b7865517da30cc28e8a16986702347064bd9823a017228eca1b05d6287c28e891b030e30cc512451d82de03d21b8c2eb143e05bc1b88a310a3a28940c58187031e320c50d8a17123628bc0528bd9189a28a44c88d4d144e08a40128c9493230fbc1f38a33132228aa626c51d144a063c517818b142e320c1758a1f02de0fac6264bd986aa0e1c5138025197a31da4c8c30717bd147672e851d142e286c052818d145e05bc1748991093e)) (q (ReplayFast.packedGroup 6 0x287c114895f00ba27942428961144a0f8c40b8a328caf001c0418a290d3628cc1f48a2b07b60a7c50f822912be01744f2848512c228944908a2109ce08bc3278c910c6e195a34dc683145e0a7c50f822912be01744f2848512c2205c5124683853e287c114895f00ba27942428961144a001c1f083ef07ce28b45198a2b048a3292242c1d7000e1a0a041c1d7000e121404380830d071f4408045f987e220da242c29f143e17e4516819300ba2794114895f06ca18aa0c9c4f509da20ec51940838bf228b414f8a1f045201744f2895f142e1a0c2738485146620ec0c983eb010628ba242c05d13ca0a7c50f822912be1212341c29f143e08a44af8683146613d41f681348d0717e4516829f143e08a402e89e512be20ec2768367134a28ac4528a21045e324431b8945009917e619c829f143e01744f280071c2a1a6c51985f919ae28822fcc29f143e01744f2822907be257c1b0862b09ce385451983390d3617e4512824510e21a0c36c8a168d0706043414871853e287c0d483df0452257c62545f9853e287c0d483df0452257c625805d13ca0d8414f8a1f0452257c0eb800702fe285c0ec8c910c6e21c4026429f853e090c51985f91c45197e0ba8a1a8bf30a7c1218a331c2e17e432f8a288bf301744f2829f048628cc4948a2285cb1514510429f800e0b945168ca5145617e414f8a288bf30b94516800707e6026214fc2e5145a001c2fc829f145d17e602e89e506ca0f941728a2d12be01744f285f9107628cc116891b19863454273802312da28722fcc05d13ca001c04c83f7146613a4116894913490b9671682e50a063892172c2e51452001c2ba81e70bf20262172c50705c90b2e21382cb0856154c51a4837870e31ea3a7c3611c41076e4e88023188106d60da81e683270d9c315405d80ba28c43a781db145201745188837143e13b40c98a33000e15dc51683f718460264513823f06b6392c5104837832628cc02e8a31000e090c41b809907ee384241bc05d0e9e28c20edc05d1462076c3a7c0b51c21076e0c98a33080201745188a1b000e02641128243047e091450f8a21144a06a43a784e703b633cc3498cb9143a15dc723844e8e9f01745188e11016a2f02241c22d198d064e70b805d80ba28b43a78a1711e228cc41b8a29070a14045ef83370032064c51589df145e120c50f48379a860174516883714361d3c50b88f587be05cc086835f0c6523c602e8e2283170e1428388f106a101766a1895f0a4220ec519838d0e9e285c50d80b500ba062c51783ef11d91d3e0eb80071c160402384c3df06ae1c2234dca29143e08a441b83db0aea28cc1fe8403145628bc17e835f129231f22fcca3307fa28ac2018a2f06be0bf441b83db03662884113891b18f90b9647a874e858b2594721895f03ae001c70d8a2505d20b14511827304ea09ac50b8d8f0bf2261a162c9651c86257c0eb829b04ae0b1434d82e50c7632ac6c78283142d25960858e1e92c709cc095434d845218ec679834c92c3285c0bf8d8892530fb4116895f06ca24a46738a1e92530d941378a2504e6285c4a2817f0c6520ee20385550af107860ba81e08fff0d643b4466985fe381a165c42708e210aa164c36711e508c60bb896283c30ba40d04083943627940f0810b0106021c1ed86a5143e08c451282e905920b2c24d8d0f034215b400086730a2618ec514836506110b2e1ed8007092d08c650d89e50d4a287c1ed800703c2184424b8a1b13ca042c07880071756048c3d9851314520d9437c41e184861a9450f41d7802e0b2c51481e11432075c1ed83eb07ca28bc515845f0761075e50d86690ffe28bc41d81d7142e08c405c817312c119a63348a1f059628a40eb8a17046224a44af8965146613d47228a25047a28842ba822f145a1a1c35989671c1228ac5de8a2692cb075c50b823101722592494c1d7142e08c405c895f125228cc4b2c245144a05fc650492992be078450c87ff145e117c5158669143e0b2c51481d7142e08c427a8e45144a151411e8a208cd324a44af81d7142e0904512817f0cd124a63ff8a2f03ae285c11880b9107632840b98a1a9077001c04d883701320fd451647ff83ae285c0c082310172257c4b08a1a8d071ecc51741e183c2257c3ff8a1f0d060b2c51481d7142e001c1ed83df01321c4e51680b513ca1a9450d41e192be1c4c51987ff143e075c50b8179059628a411880b9002e025c122823f144a288415081e112ca1a0a389c95f05961c4c51447ff92be04b434182cb1452075c50b800707b60fb41f583df146628bc51682430132096c05a80d713ca10d4164833a8f33184419d471387da1a0e0eb8a1702f219a605c82311941150e048834a8597075c50b823101720b2c1ed83ff07e628bc5168181106e3282165c0170696075c1aa82cb17da18f42a189e5128a257c026465787020dec4a28a311b2a289a2a1c2cb0cc619f41aa838306fe286c5168a2709461c4c2a1434d9a522e32165c1d7142e005c42b8855059605e450c80d301aa0d4c1a68509145a28cc2b7c3811c2d0d3600b885710aa0d4c2848e248597075c50b80b9069a03ca0f0cc630cd1075e00b81d714660b2c3cc81e103ae28cc1218a1f0ade08fc4d08a208adf07840eb8a33019a28641228a25047e2884150895f0ade025c11880b9002e19fc6798c8d12ca) (ReplayFast.packedGroup 6 0x5cc1bf8355035600cc0798c590ce6277c57d84a30f161ae40a88a5101621eb4594c32503a1277e05c817301e6198c35980ad03560f7c4ef84e70685147628e8342964700cc0d58c4a95d7032c4cdc8f903a1244e489899b158209bc55c499b806637fc13f80c504fa0a0c4cd8134922700cc6ff82c1122606dc062827d050602443168134922722f4174822b02ea02ac1bf8c23006637fc0d588cf15b62b3c1ef8ab9122622d44b6827504d612f43d081348d9f046406286ce922700cc0478055036e040c5ef8c64917b22f408f8b0c917b0dfc58d8c2316460f7c48980331bfe06ac02a808f013625b462580b904b6031406380cb154e2bac45e8179165208b46504c4b93960742622cc450ab5312601981d094fb29f45468a83045623d22adc0330ab5311661c837f1381238e15b88e29883032c6594c378c3a12b2571ccb31be2138a54fc5b11b552a5601c81d0918728644618bc09527182c24b4a6985d229a2383c70702f205cc0bf8ae28e0f1c1c0b8817b153d1c1e54a8a9284cf037c13342b38e0e0aca619c01b03ce10d447c4c2987fa1ec45ea8435117930362998c3898170ff41d54c01830e0a946f14bff86c231ca5f8c4790fd92fbe1da854897cb0a3c1488d7897bf128c56d4bd98062369a5a8cb51040a29525e6cbef0cc12f0601080a5022201125dac9ed1b863042389c5e70ac6105c389809897130ff45ea4ae78b7a121c65b476d8eda147a4facae706ca27d2389c06f0be617c43894ac58a6630d24f5c10d13d510be37d842e95171ce4339462b8c5609044b246dd80821b72534c1750d2b02ac1278695034128d66018df0933b02744ce4a33816a389a373c0dd01be1b9a518c09f00cd28be2bb8573164906d62d181b4945b168c12d842e945717cc2f8830f09c5167e2cc85910b3e169462b4a298b46166428b82790c291ae60b886b890e305c44384855804a2152513c3eb068523d605688f4944b029c02649ed87ca27b2511c42109551c7e14a871e9443083460540819912020250fc09d1a65287600f8d9094370ff46de47f182121fc250cc153180112a631084a88c2718743094a17830a30da2c9c5d30b26166c2b2851b080217545fd8dcf011528460598dc48fb7029c456446d88da1f6a387c5af0e1d1bce35a86f29417193c6a683d48abf117c2af49e5807a303235cc09f0d71277e0f3822518d526c61f383b5094232a430286c2934b11c425985e3079d26861028d5e93230fc463d4987830a2eaa4b3c187124108fe11f88ca8e6b043439a49658b2e33124b0c96106ca0d7c1ac8a0c92c325841b78369142125865c483751415257e2a98bb4929319cc62c839e928b132429d492d8aba15e2177c2bd05dd24a625e8c1b19ba14520dec1e303791be60598cf88c6b0f4c080445788e218d2097c12f08ad0e9e2d58c2881b714d432e400d88da153c1d3832307ad002e0d280290cfe002c66d800d01b6030a35ac443088e1be20b5c6b502d5246e23984b2836b0a2414582410369042e5808aab021627e20e2c61103891aa61ef86a891e305cc0ce489d82261e2a438c11118c1184e2dd848b0ac2184a42bc9bd15891d9e3b383170ee91db6185834a8667005400c8b1511ae0cca18bc767062e1db2177c29105dd21561b78bfd19ca0c2241dc3e7125920de44e8c10855711ec39182aa9063031c0a447d1806e34aa3d6c03700f5016e019805a8e3f16e42e74329897a14cc194471387b20f5418083b08e0f3174155469b802e004c0724683888e1a0a348c5e30be20bb2341c441100d197e14987068abf06242af465784ae2452149c43f052518ae2cb85a5051115be2a9842689071544271434d817e1c7a172c31307321d92162c18f092d0a7e2a987ac84ef168c2ca8286845f0f840c1868e83bf02ac24141d782b21a420c9c2bd05e1020e056883080bb00ec3fb400780ba287c0ef8007142e1c4c041405d80ba27941628a1a826b06ac48140079c6204d4514808300ba001c0c980b6800f08a402e89e5026a28a40eb800702021f44041809b1c1e18aa09ac1d7000e04043e880830136024402e885710aa286c095827304e209dc1368a1f144a103c114817509ce04d20efc05d080e02dc041c083145208bc0ef83ff129228ba0efc22f05ca28b40ef8a1702fe06045128a2f102e38920efc29f143e08a40eb80070202040c1a68637192226840ef8a21013208fc2ab8a32869b0b945168083145201744f2895f06e2013451383551a9508be1728a2d045e0a7c50f822900ba27944af834d144e00941b58d14869b08bc0418a29053e287c114895f05fe0d34663448586aa193a1a6c08314520d341a582e5145a020c51484011c490d3602e89e5053e287c1aa834c86e300941b58e2085cb08bc0418a29053e287c114805d13ca257c00383f305ca20ec04c823f14420dc46638c970c76139c4438bc5144d0dc6172808314520fcc0038099048a15ba172c371145628cc0418a2907e6001c242856f12420b92242c657010628a424284e71b09195e117829f143e08a44af81348adf197c51244859466020c2b78a2886e328cc0418a29060e0dc2117c08314520a7c50f822900ba27944af800707b612144b08945144a24845108683145a1a6c32b8a33178a0fa45138a2b004a0cdc02283810c6e28c464884eb045d1a0e3418a2f053e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30340e840e180660154047896d011606ac2868cfa81170e2c216808b0066015404781ab01c225b42df837f026a04c42bb8156826b0154047859b1a161452098c03300aa023c4b685bf1bfe06ac09a87a1097a0742070c25b189503560d587e1047600cc47181ca811706ac1c5842d01aa1c7c61187b11afe272c05c80330fc2079c04b8a5109a60dfc1aa808b0e0e15dc07040f38932187430a40e1945e038407982fd01f61f12079c573174d03862b98b9c8117031c04540d5871610b42bb81ab0ab6272c192813110da038426980d504de049206ac1ab0716156c4e5803306420c94098886d01c2134c06a84c302a2308c1bf862d0396083405c81e509b60ea4273810306aa1c1c079865b0cc6323435981371a722c641d78a80826f2bfc5c08137169904c61ed8215006606ac611838b00a60dfc316855b0642272c3dc81cb03ca136c19283a90a1637fc10f8d5b0a3a02e40f284e703561c746dc826f102e0a6c5af8b6716da04c457843db871615dc2164215871610b42bb8033035637fc2ad838b06fe18b428585df0a3a134c61185bf0642272c0e58bd9024a09bc38382150172079426d832507520d5426183db150203ec543474b887e1dfa261c4d31846130c52e462d835630e40e8458b87be0f8c1ee8b9689a706ac01984d289af12ac4e9849889a7074407e89ca898706ac1c580d901aa130c0818c2300662ca454b8abf0e0e2a8c2c580bd02a60ba405588d9041a066c5568671191a04da261cc2304fe135a1edc3af02ae03541bf8c230066040c574890b16322c3c52280a1045627a41f28913163d0ebe06a8c23075e058c4c58710875f00cc61180d503562ca446c886d041a05441d78a97157e2ab417484d2875f0d54611837f09ce03540ab810301561c1c4a4819b05d20e7c57a8b7d0cc62ee4359844d18220d0c5c083db17ad055e06a8c230066041c0b183af0986162c0ab810513161b820abcae9148a055c08486e08b1706ac54b8a39154605c4089858b05d22afc26bc26f156d130e0198055012216fc6ff81ab04fe09f4316813501a2266a1d7c10702c6308c5328a6b000e05546a88a5d04e629d206ac355184610b406a84c314ba0dfc54083af114200cc6ff81ab03a2135c28e43af835600cc0f387e10f62023c53d8a8f00aa05fc27483ed0206326c07c40d5984600cc6ff81ab075e074426b8321139603543a580551216023c3ec896c8e9706ac01981d11396034c06a84d7075e130c6118dff1216049413a85a68a231d2c1268762875f220c261837f006637fc0d585110582022c02a808f012225b431683af0a1614740e843af9872156a045cdff0356074409284d709b60c9451689cb04ea03542d385d5075e022a288c4c306fe308c1aa889b13be144455f8b7d170202ec0b980fa8a2306ac3d8850b0a22090c0198dff04de09e40928d0b0b4e035409a489b8402308c45e8add170e226c1378a57024a041a45ecc2306fe06ac116855b1872272c3f080b9157e043455f8b7d170e05cc05583ed18d51f165668abf15ba23cc0ba83ed197e077a261c1ab006622f2216cc23085a130c3e28ada917b033462547c5984609cc5b7458b82a6009c2c587c4898700cc0d581d10986090c0d587b10a16139c2888a5506aa0dfc45e842d13ae0f7c0198dff0642136c19288cf1ab628b4619851d1ca2297c56a8a991c9e02bc3558cdb126e28ec10688d8926f009c0ab8936919f136c19084c303561ec42858a5506fe10b44eb80331bfe28b44e588cf04fe034404587d8919f0c843d8850b09ce090c1ef8355119e2b545578c330a3a393c0578227153232fc663816f15be05ec20184990c222b02261c42d006606ac26181e7011e01540e889cb01fa15d45704a5593be2952528c30114a1295618081ab0066130c0f3809703a2294619283aa93bf0c0401981ab0fee37fc1fe8cc90f7230a4192855a875337241d449d7959e09cc5b1442d917a0dfc6118355006637fc0d5842d151a2e6c4eb81091bae0744331832109b60c943598c11174a1fdc5168c29187233a40f3442d86fe0d540d58033085a08ec0f387e10f62023c04b805502060744190832513960eac05c89df17422d245bf83e3015e05fc6d249df81ee0f7c3318c590d6630445a78b83015e305a216c35509ce277c21686630d662bea216c42d117a29bc05d810901ed277e216837f16350ea61fe83a9145a30ca28ec321139603543ec442d917a0dfc1aa8173085a277c11d84e70a3a0e7c3318c590d6619cc52a889d02a20564528820d1a2129562738afa8a3b2a0c1ef851c93bf220c1aa8c2306fe10b44ef896d098616fc27380ad02e603c445e80330ab60c8426d832514aa0154081812504de29f405d839f0cc61acc591891307fa17541d44b2395f62d245bf8b9507ba369257dc3df0685295610080b100a6087c2f382bb0b920a64527889b14ed130e2df837f006630e4622851503f6154c261833493bf0dfc2168225048609040568173094623d45bf8ba105d20f8c6388c3e885b308c1aa837f173622f4546839f0cc61acc6088ba513ae03c40198913020e295444d8201085a2d42489c1ab0fee096c6ff81d1024a135c19282750b4e10d41d748bd984622f44898b23021a277c57d811f16dd2bee4eb80cb04b606ac0198055011e266c4b649df9646031c05c88bd1226) (ReplayFast.packedGroup 6 0x2df407982e908be343c05f8af881f300cc02a8059011e25b402d862d01f602d405d8acd16320214081809b11d902ee02a8b45017615d452940bb8066015402c808f12da18b407d80bb0aea2b4205dc0bb0aea2c7205dc03300aa2d1402d8059011e25b43168e53010a040c04d80bb0aea2a1408f8b64817705cc05d889518d60f8c09e40e18e12038435584c919b607ec100885881c30eec015835705f21c24351831c810b00cc02a8059011e25b40d5862d134e015404280e100660164047896d035618b427e8883041e082c2df80b5168a37fc044843481ef06ac019805500b2023c4b685bf00b637fc13f826f04f2079c09240898122023412b83a90c1212ac19d82dd01e50216441803300aa0164047896d00b606ac31684e7016a03dc1168089010a040c07c86630d660d0c5fc835f120e2e4207bc22d0066015402c808f12da18b407b8d5b04020224115813104fe09cc5a941318066015402c808f12da016c0d5862d09fa16fc27380b501362d146ff8add147a2b0c1af826f04f21c2c0928bd903ce0bdc1818ad7026204d44408aca81ef00cc02a8059011e25b427e81ab0b7e139c02d8103016a02446ff80f7045a03ec1138ab081f700cc02a8059011e25b427e81ab0b7e02d4048808d1bfe09fc13e81d1075214c407984ab0c1103de044808501f2198c359834506860bdc17e835f0f720ea41d88ba704662d3202ac033035603dc02a8225184225b2070c227045a2d2a045c1811c72289a02ac0f7035600cc02a8c210475015607b80330356308407080f7031605ec07d8181071a015408f810301160d540d580330f62085414183e1075e02bc31943af815e0f840c08c6d0aea2bf2141c10316e22d7c0c080f90cc631643598282842b08540ae815b039607442a8821e861b05cc0bf8b0e842b031c362801a83cf169c1868bd8827b2e2c1dd8a52826f2c5c1dd8a4881f703dc1c6805501c2047c0d5803301f604f409b87b116e104f607d80f703160154070811f02f603c40458033035604dc11d81e70fc21ec4049862b015e047c081813d042a031c159845f164e23d45cf42b38cae0acc0a74215815e03c4383821507be2d9210acc6b198e02fc62c845315d904f608f80f11192040c188858b003602e4063870718d503ee07b80330356308401981ab02f603c407080f70fc2015408f88c90316079c3158097012608ec2aa838d0206022c1aa8dff01f6174c2de861917b203cc188844d08be15d40788707027a2bc207dc05501c2047c0bd80f101ee062c0d581e70c56025c04987e104760e34081808b06aa00cc07d821509561264226845f0e0e15d409e8af915ee2ba41f682f9015631f209ec0bf0cc2196c3318c59191a1acc09e8283168e0a845be428387da1f340ef8b12842b125c2ba8b6c81f7047c07888c906aa0c4400d80b9018e1c1c26b84970aea2e6407d8ba281ef0154070811f02f603c404581ab042a1f841d740d787da0d0a06acb9d19762e4202ac055050606fc06a83da80ab06ac14187b10066079c0478055020608943f0817b01160d5406b838d0316143426980f716f62e440bf80af07be18ca269cdd701f205fc53f40f78cc61acc21c8c1f151d035e26981ab05061ec401981e7011e01540e88103012e1f840bd80f101160d546ff871f075e09ac67d85a10b36234c62780b901ae03dc286ca8508722e2a07bc0f70cc61acc608850d16f62c5c17480ab0faa10fc687450d987a10e45448a9108be3432269c1ab050600cc0f3808f00aa1f840a144c387ba0edc2098d4f00cd11b617c8274885b1a0c32f4283835600cc610821482f7022c070817b050606ac01980fd03a2234c67d428382f6038404581ab05061f84216811f075d10b60bd828303561ec4045842d0ae62b2421c8a5e885b2b2c21c8a6087b7155c6828754875f232467d428382f6085213ac3ed198105ee0d584d302f609d414187b1071a10b20bdc283075e06ac26981e7012e024c3d887e10476062c1c6808b006637fc0e581d10aa21354261817b04d60ea4079417b8936025c049862b0512124424b87b9089a11b42fb861506220f6c2f3855f043e21b40a8850d02f62a5c2ba8a9a82f705ec46082a10d32323409d450d955a15d455844c3835600cc07084d30fc20a0c5ba83af071a14342618b1105d22a92286c1ab0fc2050c21f87d485070ebc0d584d303ce025c04987b10fc203841c6808b006637fc08c828304fa03f40e888d3075203cc53643af8356134c0f3809701261ec43f0838d006637fc0e884d5075e0a0c13e83a91c5e03ce0798490875f0384269803303560ebc0f382250fc2040c045851d03960804534850c8a3b134c0d587b1071a2a8c2ba8aa8885b10b455b450d94b610e455e43af8356134c0f382250f621f84070818b071a040c08c811f156a2a7428683af15ba2afc1f680ab02ea34fa286c2e915650ebe1ef83af015a05d463244d3806604da261c477093e381221acd45043d0ea62ea83a8886718742b143a98b4e10d41d4442d8aea2aea1edcabf075f15d456143a98866006a10ac08b0356055e01981d1097a33ea09bc1ab184104c64de8857026e28da070c03300aa023c4b6808b03560384281850b19f50386098818b01c104c60198055011e25b40d58130826f0eec56941358c8e192c65f867d067e104c2518aa08263)) (q (ReplayFast.packedGroup 6 0xbc2119c7fd184a10dc3ec41e580a216f43a5861d0c2a1c1c04481210b8214840078041006607943a18dfd07261bca0f2c1211b66148425e804109ba17bc028874b0b7a32dc243800f0b56174c00984370b4e1a4413586331ad5058e2de85e30aa2185c3fe8c2503961ee40f1828717ca0a62044cdb3097a048402885bd0ba616ac290808902c60104190828b0fb21d2c28e84d30c3203dc62087ba82c736cc04484bd00a214840b184dc811336cc25e812100a216f42e985ab0a4208cc26d804103f2078c0f280550112072c3a5861d0c261c1c65b848704fe300c41f825704d61d34351427f8c26115a119cdb3097a048402885bd0a4213742a88c251ad601543854121824a36cc0908521186a01440b1c5ef0a3a1d2a090cdb30a42347461a854f00a216f42e985ab02c61ad40fc8279024200d441f41f9897a306c17f8d6a824309bc13f827912de04820b1cdb30a4230d468e85ef0bc61d2c67e80511b66148461a85f1097a36842a78d1d162a178c2b181f90d6a16f430b874b090e18542b08c030bde058c04c82b3096634f40598c1b02d228d416d416380a212343a541278b7a143430a8243051d014602881258a4e1e0a028c131024a36cc0938551184a136c2f885ef0a2e340c0df84bd0e961484028839708321fac21787b90396078c11983491b9e36b408d8162885f04946d981270aa2145c0df8d0309b6014401e8521072e1fac2f885ef02c705b43b64127824e04c622386ec824f145c6d989c10642049402087b90a4212f43a581270df610bc2df828b00821eec57585d90bba15ac5e44127824a145c093874b1b66270419080410f72340c0df84bd0b7e16ac29087fd039604c411987131836164c1bd8509086e12ac22e84b11b9e26046d6811b02c61db61338710824f36cc4e0832100821ee425e85210eda1bec093842e8edb270419080410f7212f42908349039514b606587a4824b04946d985210b7e1d2c3aa84470a5a1ba2092cdb30a4212f46d0812505221d8e3ad824d0e811d5661a85ef0bc63474259856b895a0dec49441259b66049428bc52d0ed104962908c350bb612f468e85bf0b560ca419087b90692272c07e87a102490d262df81e3046615ac1228286812f023c04b8428823b14b43b740518a4212f427085bf00a2015460d851706920d1c6e787b902391cf62e086088e2712f42df81310466100460d42f59ad20bd2385cd6705b7258c09142c78a42272c46984dc81ff03fc16d828485170dfc02a8c1a824f03f42df828b00aa049c1638aea8e0f16f4171848d0c2d1c1622387048e07049409480311a311aae092812901c60162351cdf102411a6623185eb0b4d0476143811d051d1a0e170809885b30b6416d80988cbf0a1c14582d90db1196e17f8d648c97086c54a821e8c6718942698997091a18b228ec4d30a3909f6148827c88af1c4c22b451d8c3a1474316cbab0965122623584b3095a12245d5425b84b6239a315c48d1755186630e8473093214745d5460790260a3a2efc0c5051515ae2df8517116e0d242b545bb9452169a2cfc0c701cd11e63f184790fc9162e03b847502d1064e31281928ab7189417a4543843e06c454a451d891a12b2286cd870c29142e2dd832b0b4d13f62ba8a0489af070c39e44d385c210ca110c2bf044113062d085a50ed9126623984658c3a12ca21ac48708ca1c0c23343db90a6119a13ac46b04e90ebe2dd861315c90e8e0ff8db9047a1852129c2530872098a110c55300ee08821a2cc3b0b8610e446a433b8166109a186c4510fc50a0e24388fe84fb0b4c6514275890e30da11ac2a7029508ce0f18606842b1f4c080420f992218dc5c6420b817e079a0fdc3df0679079e2268138830316e4656417b857e01dc2a9822282af3154330413d82ee067209bc5a70552356209ac23d0b3d04c626081ab09bd03ee1db8c8481f300c402c40f788d610da070c0bb130503565278159161902ee05d8529196902ee2958770810b0bfc1bf854280ab00cc0d5805500b2023c048896d010a062c6a58156810b01540198059016a0214047896d0a16140c0d58dff03a202ec01981ab1bfe015402c805b011e25b42df80850a1602d40488cc90a06055c04481d109b6072c0468b4501aa0c142d38bd911b6049414a8609074612aa06ac26b04ae096c32e812519661d3430440bb8b7e0ea4135865d0c1212ac2578928811309f41d48e50810b06ac019805500b2023c4b685bf09ce016c08180b5013602440468b451bfe18b427e80851ca603ec05d808901aa15d451e80e1159503561ef835f11ea022c1a18cbf0d7e03542098575026d03566ff81ab093603e452380e112b902262df84e70206026c048808d01aa2a8c5898b2512160be41ac83ed011609d44f48b21061a2ba407c870b07a602245e740d58b7e139c081809b0122023409880f701f20f4c5e48089026a114c33186b31cae2e441ac80d4826b139c56e8ac706b211b40ba8171157e08d454b40f7895603dc1f587e506b223b456341318936127c07c80f795b2395c5d440bb806606ac6ff805500b2023c4b6862d0b7e13f405a8091011a02ec58c80f70936127c5cc80f98922125c1d4860904d61b4207bc03300aa016405a80bb173a2c644da808f12da016c31680fb159a13f42df81030136024404680f907de0fa45cc8b9301ee) (ReplayFast.packedGroup 6 0xc9a148cd6314390a1e20e8c148507279413ec0191a0103f60e680fc84ef1a2436d412f84b6022409787f284b702240978d2f001e30640978089101e170c2bd825a84d70c6c21d412f825e003c383872884b715f42de861d05061df41cd8455176508ce18d81f991aa170a0f2c4770bfd059e2398166826f349c09b41e385a607920dec5d50d31064e1ef8bfe81fb003c07e819305a6187c13541938326368c3a0419381121e0207ec00f01fa30643bd812f8636290a07ecc1901121e4a04ac5290e8d022604a84bd0112120c2a88ac5001e16ac0c980fd037a17cc15f873d05061e9c3568c370b8611dc2be812f0c6503f604a80890aa22b1407e41bd844600ec181821a8327025425e80890906154456285bf0b56175c12b82b7107e00ec1114089832602243a58095158a17bc28e40898112003c60c8602812b1d2c04a81bd056a075600784730c3a12cc20385790aaa2f4c1708618837b025423982b50ba6187403781938112191412686f482c7095c30382ac8243028c26140fd801e08ca068c497058a1e8a04ac00f0b8616c43838730811303f404482bd01a212f4382853306522b142df8da10242050404a81d5037a0c842d587b903f2272a04ac5ef0bc6176c19085bf097a0af42d582ef0fb21ee429681f902ce0eb44e5809503c60a3a090cac50bde176c38283210b7e0ca429984bd057a16ac3aa81630fb1034609080d10e960b44167808901fa1704312847317560872090c0d10112064c14940d1811209f415a408981a20224169800f024106d62d0859b0369022606880fd0b8202242168ac505221a42044c0d101fa1704044825b085902260688089001e170a090cc190241096e66885bd0c3e0a446c382430d2209dc143825b09c609644e540d181fa0344169830f0b7e1c2a187c0d105a60ad600782b38e1e170a068c0d101fa2b142f8862505e103462e0814301a2334414185550e020acc22384bb135903460a1800f1832034207ec0fd05a617040a186f281fb003c2e080fd0c120af42ad8c190d0503f62e086090b820ad437986250522156c2f885f3096612b438183f510ce03f437e830f15c628ac611812a856b0ad4304855b0de51c363d08ae2860716fc58a832f06060bfc6928d451b72147a0dec25903791bfe3c48d790509156e148855a888f111c37f470b8a661d52119cc1904651c1e06f8c3a8e0b14cc68e46fd8c4a12b467f81ea8d9b37744ce469584560ba434a46b5968a0862354c5f304451a8e0c4809881a32a7c06846838886111c37e4095842a204c6bc80950756119a319c72d17661ca22eec50319a50b8e1718682848f0b8412345bb820e087a030c0610e2d142e2e9850a8747174c4bb83a28b5f0c6c26740618f5201843fa459390321cdc0ca87de8ad71d2c3c24563947e298c00341878fa212ca0a5c14b030e062430b456180461d3a293c5b1101510ce21983ce8a2f145c5bb8365140d145e1b78359141114262848b7906be2dda284c35906d22df21d6c16d00fa02340a743118b4a0c421d4c08f012215b2009c01300320ea41d644ed8c421732275c3f5084d136e26d837906da0dcc50644dd86de279a26dc4db06de0da450a44db941e0dd45c7444988921ea2208c411081a1dca1b0c36113f10cc60208330890f27f41ac89fa88f311e427584ed16c911e659b84e9168111ae009834e86c32cdc1b08b3a886b029c114824f0d2618ec679887485db11e43f18bf10fdd020604082ec8623168c18843db8f7e255469b428386ee16f423584db090e0a0c1ed83fd075610d400b814689b70b7457344c191f60cae19587d8811316c42d78088897f2d144fc44af968a088a22bc4430fcd10ce675838e885f00f40e743d597c2284c0b6429f98621fdc14f4333813a0cca1d8c09d13410aee1aa82ba851702b41454289815a0a221d7c0a50d510e9e02888d6846b061c11a43778c3a1c1a028c4bf00a104d6151813486930fb44864333805620a20bec17d0d990c5e011885a860b0ecc18b42db80220cca16ac0ab1b25020e0bb8082858f02ac6b042bb86ee322a159c70510210a2e1ef8800851305dc6ce427f887e1cba13cc597098108ce22187ec843b12cc21641f98bde176c2d387a11759072e2f185e70435058e0b18baf095e10da0b1c41908420b541d7848d08662eaa098c4ef1a71049609580c50251048621f8808823b3484691839281a3111c3864089887e206a037c2bf074d014619188e4801f04943a5800f00a2022417182e1024216f42e98db30b56148425e8613013204742a886fb09ba01bc51682c7051623e43d080d1024604c2037c521097a154426e86fb013216ac0fc8279060a0ea441f83b108e2105c03783d4823b16f42e98521184a072c11981ab090e288c6b5400f8242148400980410066003c10e811c801f36cc29081210082014404485ab097a13742f185ef0e960b8417186130132004c00785bd0ba6148413a8c370f3210dc2dd4089824201442de85d31b6616ac2e08521011204740b1874b0c3a32dc24386150466154437d8a2d058e1ec4143828f01fa09ac14c42338ffa30940e58437036107962de828717ca265a0b1c11d0a42004c02080330439022609080510b7a174c6d985ab0b82148425e80890e9618743838cb7090e08540f2816304661bec1358299051228b4379426b8576))) (q (q (ReplayFast.packedGroup 6 0xf8409f809b012224f400c84130aee15d41d98b3f1682004c5988629028632fc07740139482302c45284ff0025050e58080b113f204fc002830881df04fc0318b3b0aea2d041f0809b08260ecc5208b0102ee02c44fc8091127a24fc0f684e7114a0ea459885f71b3619d4240844d0fd203ba00ccb0100c62cec35f8cbf02f602c44fc80631676024449e822b045a089c5998b411662050c1d58cdf1482006417b8013042236e40f6860f09ce0aaa0a1c0b113f2018c59d83c50335021659e8143010a059459c41c982aa2bba042c06316760f840a786bf0d7a18ec6da8cdb027e018c59d822b044e2ccc59881c9149607c459a8a1d010a27e20f8cca90f3e11342288151046a2bba0e4c13f016227e45808a251782040c08587bd14e1066e1b88b34829f04fc0318b3b0136104c1da8b35045a053a0a1c06316762cf40a18a4b016227e40cd85750aee05945a08b3f167219a42618b3483372c040318b3b02f7020c35d416580c62cec2ba857716821a0459f414382862c020a7c577168219a459f414380c62cec59e83e1010604fc0318b3b013618dc35d841307760edc59a8b390c9e0dfc4fc801f05d504fe0318b3b01220d541b4835f166a352c59b406794e2071c59c4063813602cc05a8a4b13f2007c0338b41027e018c092804680c7019c5a080b513f2018c092c36f06f20d9459a8b3f0cd22cda031c06716822c04031817702ea2cf40e28b3280c718f4333863919b618dc060813f016a27e458080b31496026c047806314e205644ed887d03360ec4595820105d22cc44a881ad16660a6c475816515dd018e31c8cdb0c6e320409f8067168202d44fc80b31496007c580809b011a050c0a78b3703220ecc092811d070e2cd461e8b3d038e018c06183b1040205ea0e3c15102aa2bbc0638c86824b019c09284070a4215e2092c0b3149602d44fc8067168204fc31c8cdb028606440a7863b1602026c3748125038e2cc431483b107a205440aa8ced15dd071e1d980911a46337c59a83050aa220720c8c98f111e0804102817b965608fc598414f8c9e02d41c0841d0239050e31c8cdb016a27e40598a4b1672373459b876906f62cd41dc88811856223c100820509922cac2178b30827f02d4079c9f916020234081810b022203ca033c13f166a08b405a89f90166292c00f8b0101360dbc184863700ce2cf41f781770d1d019e04d80b50166292c580813f166a27e400f836f0612050c31c8cdb011e019c57781550762018c59882011195019e31c8cdb0c6e04fc59a822d016a27e40598a4b003e2c0404d814f05aa1a3c59981731556033403383b91672117c5ed8a1702a20ec41538b3080cf019c032820502a2256c598414f811a023c1f683e9166e2ce45e1845f082e2fd20a1c63f0d2e18e466d863b045a2cac4ed888f0186082453883b902a205541278b3915de06440638bd119da0fbc59e413f845a02d44fc80b31496007c580809b127a24fc69e8b3707da0d9418486370c7218fc16a868f19b61a5c599817702e205cc59e8aef155604fc59580c304120644127413f819a09ec1408903036211743af40f38d9229c2049c8a9114e17d2040c4b705c901ce2db85c880a3248466c80f2801b16ac15f80770b1600344af8bb7064e102404981ff139d00364e780510bb2238415f858b018e01dc2d5817b0a520c8c0068765178e0aa468d891480a3176447082bf0b16031c2d585970b2a26e402883a70906171419283230fb214fa028c9cf11c20afc2c580c700ee14a4191800d0eca014468d814e80a3238415f858b018e14a402885c500ee00340e389cf0b2a26e42cc8597010216ac0f8813f03e601cc313850b0a7d03be2de85a6810305ec15f88e10b16031c6a4817b057e0a7c26c8c310c9a01dc23a855102860a5c07786230101050e03b817b11c20afc2c580c70a5200340e481c7053e13643b28c3107e216ac2a882ad050e0afc2c589cf12ce050a156c765057e162c68f88e1018e30c41f8853f139e0ca416582ad1a0d0ca62eb8d1b18390a7e02882bf06522384063858a80e7154c22c8073053d152e2a5858304c515ee05287268adb140c121896c8ab72dbc4a68b690242293a070c54101c115561ac8c3d0d5e19b4225454988be3382299c671191a02fc09c844d091d0c860aa8a4e857b0af42d585d30c3e0c8212fc5b71aed07ce0f881f304be105c14f426184c2170a296c3ad0ec1134e309837709a60262294c1c9038e006a13fc27f0e650d5e052804c83b308a462841a586ae191c3538cbf05f21c2418e84e71289002e0d2800b04520762286c1a500160772276c16d02d2031c67b42ad8bae0ab2271c10d021e27da10bc4c30c0a32a201cc03912d21fac10b84a6898f14044aa44c387ba0ed436142a5854a2452260c65919020fac6f28c76897700940238dbf014a2c0a1e0c75f03610efe1df83c08213296425d8109022627c225dca5913d627ba22ac7bf1b0a12aa223c0b5096510f62dc84ec81cb1a6c07287b90bbd10b61fb856c87a32cdc1f58b3c875b09343a343298df6006c0e483a6864f11d42a78814864311d4317430f81be1c62172c9e305ca1522181c43d0ed10bbe2d98782800f08240034101842a131c08042df84ae0adc16f82dd0a190b4e3278a0b07ad0ad62218768855b095c26042938ca20f42039c47500e6) (ReplayFast.packedGroup 6 0x392001c069149602c44fc8003167a2c040bb80631676128403383e1002604fc04d808d01062cc4036820106ae1a5431b863d1666199c15281a115de092c369408382ee0f84314863b06ad01b60018b3d160205dc0318b3b09420f84009809b011e06e40fb82a316660ba469f405380d2014c525406980062cf45808063167612841f0813f013601b420986bd0d761b0466d8667010a0a24041824900d102160428a711602019c046815102aa07b2036c06316760eec0368b34810b018c59d8003167a2c0425083e1027e026c013815900d62cd4036843100c901b60338063167602441d983b717aa2ce2033c44d00ce01b45778085149605545804085802611340368aef00ce0544580815314e203246fa406d80ce0544009808d01a6095c0a340679602018c59d8003167a0f84009809b094205dc0338b3304f62aac23f86850cee04340ce406b877610c43cf406780062cf40318b3b00ce0ba4144406780062cf40bb8063167612841f0866f0d9612042fb85fd09622d02029c0631676000c59e801301362c04029827b16660ba41158289045e19ba029c0631676000c59e8b01094202c404d8aab021623c4339863b00cd000e009813f00c6026c58081af00062cd402989f901e612ec01286370c7a0304333812115de01ac0368b8480d702145258b0102422bbc0a98a71002603240358df48243000c59a813f00c6014c07989f9097618dc344806b00262cec04680d3029233b411f408580062cd409f806300a603cc4fc84bb0c6e1a240358b0100262cec046815503362bbc59c80d302921134654405380d62c0400980b11496014c0aa815915de29c4069805d806203b2029c003166a018c59d80b1149601ac0098b01035e1e7c32180c10aea2d04029827b18021e64555820b15dd014e03580130b3204fc02e80530dfd01ae0018b3500262c040d780631676026c0a8806b0162292c3cf86490cce15d45a081c516660ba4251819e80d701ac577815100062cd40098b01035e04fc031809b13f203cc25d80250c6e18f45c280c10cce01b60ce849b05d22fd4599844d04f604e405f8aaa80d705440018b3500262c040d785a30b32169409f80631676026c047893d024227e407984bb105a18ec525808500d601b409b8bc316622ce41ee8628824305440018b3500262c040d780631676026c0588a4b00560eec3cf81e10c92199c2ba8b41038a2ccc174822b033e102c14e405d96022ccc0f58720800701744fc80b11496004c58081af027e018c59d809b011a128c095815102aa066c5778b3903c2378c1ee812105360aa400183a5166104ae095805d13f202c45258013160206bc0318b3b0f1619dc33e825b029e0bfc1808b3716720edc145425b80c62cec0958b01002606bc3c5867119b6128c02e89f90162292c04d886100ca09741db8301167106be0ba8173166609ec555414f8162292c00985990b4a24f449f8029004e2cac53880c912e104ae58080130b461664046893d127e040c08682151555017658080130b32018c59d8091011a010c079812b155605cc09484a3075e2cdc17f834b06fa173c03386370c7a1904333867d0bf605440a78b390336292c02e83c5035e1bc412d86ea833705640cd414f80c62cec04d83dd029e1a3a02ec013027e024402e8bd70192034c2268a7104ef21c4577412b8086004c0678d790256004c067827b16662c0413b81511be109de0ba80630f5e2cea12ec013011e0804104820516562cc40d7804104ba07da11fc44d047d078600985a30b321694047893d040208140f0423f99522ce20f0c1371661019e4fc813f06ad004e0318b3b0286019c4fc8b01022e04fc1ab80631676019c4fc8b01022e128c009809b0c7a199c0e281e1166508461a581f386fa00620f8c3dd1671066e0e38a7081732ce422683dd04ee32a2033c0631676019c59b85750aee2d0459f8385098d019e0588a4b1602004c0318b3b0136066c59a806707660edc59c83011aa615242268aef02aa05c40f88a19027229c405c80bf155604646bc41f187be128c33580c10caa19bc125819e80cf018c59d83df1602004c09f828b0d7e1af465f8db519b6019c002833c80cf02c45258b0118d229c404d808d00ca019c0a88155089a07b64188aee83372c040588a4b00c62cec1dd828b02f71afc65f8c1e82cb2bbc6ab8b3880cf026c0468c6900ca27b40334085816227e40318b3b166e0f7c04d8091011e21dc27385750ad22d02009c06316762cf424e8012803315dc59f4013967a021459b801914962c040318b3b07c204fc04d80910026020c35d841307660edc1dd8b391af62cd2009c16500c62cec1f0813f0456089c5998b3100261afc35e8cbf19b605ec6088b3882f7018c59d809b011e05ec4478b2b035a232c6dc8201054e0724034417b87660eec0bd4013827e018c59d809b012224f4209857707660edc59f8013167105ee59a8301181505965a0806301df15d459d4019810a2cdc59e80631676006407781438aea2d02077cb3d16720bf4580817700c62cec1f0813f013603bc5988c790c5103be59c80b113f2018c59d808f01de050c10688ca828727e42b08b2a81df018c59d8091011e18dc640893109ce15a200cc06316760f8409f809b003218dc3208c810cfa03bc209857505ee0ecc6058b4080332c040bb80631676)) (q (ReplayFast.packedGroup 6 0x2cd402580ef02a2034c1d983c3149600ac08589f9071a0e0c0db8b3f166e2aac17c813700ca191c3218cbf18b213044798661167a2d04577815d092a182c1df41378002034c02583c31496044604f8b008217287c04e882481a70004069804a81df012c000800301de0f0c3d640ef81de27e4580800d00020e34388856b0efe194c0ca875a81df0034525800100960fc4077800d06aa014c000804b07e2000c21483b3131e080435040ef86aa292c0298a1f0c72336c0018b2b085203061d9888e809701ac59a8003009606dc4fc8025001a0d5407380ef1496000c02581b713f201ac59a8b3905f618dc31e86890cce03040c68185167a2c045778bfd107605441d987ac818318dc0778a4b009603d406080030002012c0db806b001a0e4c1f98099044a03bc525891902c227e459c8b35127a24fc0a8815f02b62c042fa8aef014a21540b888c5167a2a4c5a040f5818a37d2077c0c1167e000c02581b700d600344fc8b3516720bec1aa8053013a0ee44c78c2d040213242668b2b007a073c1028b308183000c02581b713f22ce4000800d06aa014c1c08b3701de2ce4006800107022cdc1f2806b166a000c02581b713f200941aa80c102a2056c5808aef014a0c2442a81710c6e2cf434783f5031a03ce1128098818300dc69d804b967201ac59a8001001a0d540608381071a2cdc4fc802518221acc320804a81832ce40358b35001a0d5459f80c1006e00c401e8a4b13f22cac2668c2a81832aac59c80c1001a0d540008383166e30443578bed08a62c02060caab167201ac59a800d06aa014c4fc80250182039c31b86590cc20442073c9f90097014c02540c180d62cd4012800d06aa014c0a883331496056c5808aef02ae0c22035c001001a0d54029838906f627e459b806b1556030459c80671822292c3578a1117da051a060c9f9166e042c069406b8002000c03583bd018101ae001800d00022c041bd8b37071227e41aa80531672039c0c280f302a2056c0358a4b167a287c1fa863709221a242268dc713d903ce0298a1101df019c52540e7801a00041c38b01018a00fc57780ef1422039c52581550e3e09fa077c003001a0004580837b166e2ce41c489f906aa05440358b3d07ea063404c8491092e0b8423787ab08d101ae0778bfc80032cec079800080330edc525400180d62cd459d800d0002004e1c580188013320432c833d001203d2000cb3b160202b40a78b3d00d62cd401f800d06aa014c4fc800102d6292c09b8a1f027204a4320818d0cfa071c59c83dd002505ae056805300061eb40b2c3b3078a2ce41ee80b9082500064fc8b3b160202b40a78b3d00d62cd4006835500a6054409c8a4b02b62bbc0b8878b0cce18f46b98b2b00022aac09483af0a662cdc15782ff0f8504e60568053003e287c31c863d19b6199c032893b0d720ecc0b2400182a227e40a78b3d00d62cd459d800d06aa014c001893d127e056c0af83cd15de05c43c586730ce218ec6468309000204e42268be717e60e5426c8a21039a0f04325414f9676050624e877e826f014c2cf81c90dc502e635f863b009901ae59d800d06aa014c00180b9167a12741f08b0100d62aac0db89f91b7e215432081510cfa03e4361406b82ee02b41f0849d00a601ac57780bf0cc21cd433181510cfa03e4209406b80a601ac07c84131b3e1afa035c15102b601ac52540b996020c4c59d800d00a6000c49e893f094602e455581b713f20e3c1cb8dbf17e618dc31e844d0d12199c10b813716722bbc1838ceb08b61ae45f48a4b006e1ee205ccb3b094602b40068355029e03e40a08aef018e062467680b902910506029816b1676128c35c8a4b015a053c07c800d028227e4078835503321afc20983e316821f04142419980a61ce20b5cb3b001a05044fc8673197e307c59b83850031053e0b98b3b00a605443c586730ce2316466d879f1496051e0ad8068828303c459d84a300a6010c09486ee826f0ffc2af818910962ce2090cbcd183d03e600183b307761eb4525400d8c12003459a80030da204dc0b58121167603e4247844d00a627e46df86370d1232a459c83fb0f92125a09bc137167904fe07c89f8826f1b442e08b01001a2cd40298003093e155459b864f16720bec1f3813713f200941b780a5008e0bb431b844d0d1226c41d08b3b07661d4209bc00d166a194459d808586d21da2006c003007e00340428b3682570d7c3b441218da2211c0c68702822333c4577410b80a60f1c1de8a4b00da2ce2077cc47182102163b483650109003601f893d127e1b540068df1184e12f43d085b70c11003601f86d505fe0cbc00680ef0ffa005401f86d505fe0cbc006810b097a05040fe83370926271a085c03f0daa0bfc197854f127a24fc3d084df0a0a0d3a077c03f0daa0bfc197801b02160b6c3348b410346132459583b3191e292c1e380ee8217000c36e8b3f1bc227e41bc83030ed5041601f80c7020a1aac0754105807e039c6f0812881e7128c58040e5870627e2069c00301830fc4214408580b227e2041c119033101b61b2806680d3198457740679b9a287a029c0531601018e2b88b4080a7040c001811713f2014c5558105194e29c2029c053022629c2029c11713f2000c0db4013876e104a001c0130b322c040348a4b016227e402981510006040c0888a71006e) (ReplayFast.packedGroup 6 0x12ac02f812901d1017e018868a80af03c400c8b3700122cd4006800307fe0624676883101322ce4226822501d22c040948173006201641c18b3b07ba02b415c403f804a0c2200cc00d0032292c01f80f5155500fe01f8003001a00645258c2f0aa600042388009166a0d64029876908362cec1e7812115de031c67684aa803300fc0048b3506b2000400c8b3b08361da201fc00d00a6000c3d68a4b007e2ce402b8aab195e01b44fc4057807e2ce41f28003001a1eb45258009166a0ee41ac80530f9a019c5da86af13f211345f68ca70cc22bbc063883101fe053201fc003001a1eb452583390002126c0298057155600fc1e88b0100be36a4577405f95161ae202bc009166a0d640068053195e27e450f8637190230f459e8bdb01a500fe0068009166a0d64000849b00a61f343578bed0cda19842258aef025e031c659401980122cd41ac800d0002126c1ef80f9014605ec209400980122cec02f8b37184627e41b280091676308c4fc800d1422292c01f8053143e18dc32c80ed018a031c0348aaa8013017c59b800d00a6000c1ef835f00321afc35d863b00fa2ce402b8a4b143e27e40db8aab160205cc0044057878a1eb200cc05f166e00641af83df080e00fc00680010936014c05f89f90152015c2098a4b0766287c16b83350c7a0e5433684d9025e112a05fc05f166e0d7c1ef80010936014c00181b715562c0447a8173015a002433780b9849630fa00cc35f07be00340018301167201f435f80b913f2378418f8b011172006414540b98002126c05480570032104a03ec35f197e304202fc07d00be27e203ec07d1a7a2cea03ec07d14960bfc04183b716720fe4108408380a60dd450f86410cfa18e466d809d0002126c20983e303222d0203ec00d00a6284459d805f13f202a41ba80b900ad017e01f800306fe016202bc00d14222cec00187ad0002126c054837500c900e6029835506fe27e40548164806f2cec59f83f317d50036000800d149600e4029805f166a00dc59d8b0102b62bbc0b8849b02a202b40ce86730cee19f465f836900fa015c60f8b3680af015c5e58413076a2ce203ec05300be2cd401b8b3b001a292c580815b15de05c4000849b02a202b40ce86730c7636fc4fc8671191a000c2268d5d01c9015e1ee8d21167100e6029805f166a00dc59d800d14962c040ad8aef02e2000424d8151015a0674339863b1b7e27e433b867d0ce2323423983b3096612ac4d28369051618742098b3707c62d043e08a1b16662cc4150813b089a2fea01bc05f166a00345258b0102b62bbc0b8800102a2126c029803713f20094052819d0ce618ec1b78046806f0034525815b15de057c01b81510002000c01c83f30706015c08c8aab084e02fc24d893d127e0f0c1e58b39094e2cf422883e702f900e602f8b35001a292c0ad8aef02be0004239893d127e2cdc1ac80390786106c1e58b39094e2cf4233830c8073017c59a800d14962c040ad8aef02e2057c01b81510002000c03e82010936014c001893d127e02ac0ce8673197e19ec61e8b3d00720fd42538b2b084e084c016838d16622cfc0d3872480bf00345258b0102b62bbc0b881510002017c69e8083010f308c4fc4083966e126c02980a5033a19cc333863b01062cac1b28d7281071b5c1e3893d127e083401c8b3107a2366a02fc00d14962c040ad8aef02e20544000849b00a62cec056819d0ce618ec02f808313f20d841ab40839676017c59b83df1602000424d805302a202b4001835f01c5017e001805f1c3227e202fc00d14962c040ad8aef02e2000424d805302a22cec056819d0ce618ec02f835680cb0ecc1e281f10825017e1ba8b3a801b000423981510936017c0068b35010627e458080651676021c1aa891b06c2178c17f8a0b05ad021e04e8053143e04e431e8b3d0cce04f2032c06515de2c0404189f9001a2cd4000809d02a2126c02980031a7a2cdc1b28a1f0c7218f466d8667033a2ff40ba8b3d16660fd44b383b116610196580808313f2007c04e805f000211cc0a8849b00a6000c09686b902d219cc33885e70c76336c50f806506aa0ecc48d84eb0959020e5808083167600040068b350222000c0a8849b00a612ac0438b3706be0f7c071c0e301cb06dc55540e382e623c4004866e810f0dfc3db40838002003459a81110006054424d80530712020c5558b0111e219cc62c810500d1012e1168b40801b0444001800d1556012c04380d395de000424d805306de287c31e86670d722c02025c00d155605440018b0100962cdc1ac80d307660eec1dc8b3b167206dc4fc8855167a117c12840d38056014c001810b010f06dc4fc404b9602003455580c500560544000849b00a6000c49e893f00960ecc03286490cce06740bb8175167a2ccc1ff87bd04f60a0416c80e3081e0c2c5e7832a80972c0401581510002126c0298003009601943248667033a05dc0ba8b3d16660ffc5e1896700d7205c4e3404b87760ee459d806b16710036000802b02a2014c02586af0c9200343cf8065166e2cec1d983b916722f2c226806b15de05e41a6406b87e605440018bc3167a2c0442a80e5084d012e0a880010936014c33388f11601003617c83590056126c0298341067a3044273808707da2ce45a08b0110c208144528b308003014c001893d127e00341aa800100d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1abc65f86670d7e011c3c54037802e2ce417e800d004e2cec25080ad07ce0ed420986bf197e07ea01ac1511171009e02e800114e2009c555839f17da18f46118bc113f1009e0138c2313f200d45778185014a005c59c800d07ce05dc0298003093e017c079857a806b27e40008a71002e2ce40068451118500be010830919ca17ea013c00114e205440ac8a111495003600b8b39167a00341f283dd166e2cec02b8c071669003659e800d004e00dc59d4027804e2d04006812513f200bc6118b34805f009c5a0800d06aa0d641b68b37098e2cfa006c045166605d40008a71001a27e401080a50456019a006c045166602ac1158045166605d40008a7100a6000c347866f001a292c01782e90342128c02c8b3b07120062006c175000229c402981590019009e0228b3302ea0004538823900ae2cd40318a4b004e027c009803500ce021a01ac057166a2cf41aa803f13f20d9401a403f80c6292c009800114e2027c02b8b35008a2ccc11c8175167a301c59b83631ada2cfc66d864d007e21f2031c057166a2cf4001893d127e018c1aa803716760fd436b8a11078e0192031c045166608e40ba800114e2018c4fc8021014a019e649830880c7015c59a8045166608e459e8003127a24fc0318b3b07ea1b5c50883c70712019615f856f094e1092031c17500a6000c05684a31b1a1c9c33e804782a2019445c4045967a01140c7800307ea248400b806a808b2cec59e8003102e050a01bc35506d20d7c59a80358f6e2cda009c00114e205640094017802e292c022802f006a015c59a83c506fe237201ac01714960114017800114e2000c01a806d00f500d60238b3d07a201140008a71006e2bbc05e80171496054421c8b35078a00d459d8063093a1da40be838b089a2cfc5c484790a3212ac4024045808e2cf41cc89f9014e0112023c0171496011c1e2805c808f1f7402e4037802e292c01b8b3d08be0fec5eb805c806f011c59d801714960e64029849d00ce2c040bb8037015a0674339866f0d3a015c59a83c500c601a41d54067802e292c1cc80471676019c0008a7102a221b4036c3c50031019e4fc80a90089011e00b8a4b07860fc41d58037800229c41808018802f00045388b0102b2005c0098b3d006e2bbc22f8bbd003100de580800114e2056400980bd02e210e401b8b350ce22ef464681e6802f0e64023800114e2014c04f817702b2127c009819d006a19cc59a8cbf187a005a023c9f9013a011659c800114e227e40108053008a2cec1ba849d07c2011c31b863d0c823204336867d08260ecc0348067166a30f46908b3680d3320424e8b3900a60fe41fe8b37168215c406b84f10b86112a033c045167612744fc837507c2014c0008a710042011c320867d08260ecc31b86590fe22aac31e866d00062f542268067013208943698aef019a01a41968b1519960224225406993f22cec1ba800114e2014c01080470c6e1b2c640849d07c207cc59b834308fe11f40c1897a80cf0004538818504ee2c02022c9f900060fc40228429000229c4010805307660f0c1de8a4b166a0dbc0858159160101160008a7113f2008402980450c6e196436587f11556006424d89f9177a113423b800114e2008402980030bf2264459f837b166e0f441a4847f1682060c3188b3280bf0004538802100a60fc41f98b39166e0d946e68046807f0824595401380ba2cec0008a71004e014c02f830100c6004c4fc810b19de0ecc1008067007e01040e9832f09b20e52033c00114e2009c0298b3b00be018c00989f902160ecc69040139676017402f806300261da2031c35f090a2cda02fc05d16760004538802700a6000c59c83b700be27e403183551bc1018e02e8053000229c40138b3b16720edc02f89f9000622c470c8b3680bf0dd4085405d966a015e000843914e100fe4fc8b2b00a61a3201bc00114e2054c01b843913f22cd401ac301006a0e2463a4037800229c40b8889d16762ff421c8b3d166a301c5de8b37089a0d94438401988722cd200bce35166d00360558756801336fc63384c2800300340048b35002e2aac0628001167603e465789f90106017a000c001002e2aac0628009166a003465789f906de019a000c019166e0fcc000834b001a1b12000c6390cca006459b8009166a0034000800306aa0e0c20d838113f21eb459f85d1004a292c01b82f7060e0d1c59c83b90ff60c7201bc019166e0e0459f80010ba2106c00b8aab018a002459a800d127a24fc01b85a50b32168c4f28b2b09c204bc2668790806f006459b838313f2000c006800108361eb4525809d0c7a199c31b83f3002e2aac24d805316021ae45778c5f10ce261c112803f167a00dc1188461167100fe3e185bf0cbd00de00b8aab000203140c28d97001a317c00c8b3707020e0c20d811d08c5005e0048b3500a600fc0638aef006e005c4fc802502ae039a00bc03f00322cdc49e893f002e2cec02b8385167e143c031405780322cdc00084ab07fe1f1a00bc03f002e00645dd8b36806f032c064801700322cdc0048b35127a24fc1aa836906da00da01fc009166a000c01f835506de04fa01fc0f1001a015c577803f00ba27e201fcb0100122cd400680010936014c021803f025218f433386b905e6292a033c00d00a6287c02fcdf51495015e02b80f100322cdc00680010006) (ReplayFast.packedGroup 6 0x216c2c38151040201fa016c105108200b4419408b8b5616a45e2808b070e14e2045c035126626644dd807b909e008c11585eb0b5617b42f085e9122205d403d83e51392372c18083bd10f22efc0eb809280f7213c05383651a2900d607c803480f337a46fc403580f203141608cf5011600d41aa807b0b5216ac6bf84e70b12164414781210872210203cccf501b2022c2f585ab0bda01e400780df02da0392062ccf5011600d403d85ab0b5203140778d7f06aa139c09040ef84e220f2062ccf501b2048c062409b8bd61784122818f0c5a026a071c5ab01c5031e2738d7e818b022c06280c701de208c089882e81df16ac03240c78b5601940628117022a2212062c5a901dd022e01a835500f617ac2f685e10bd2022c1c08dc1109e00940788093171a18dc32c810f1a92031406388cd0d8e23a2087c11b119a16ac6cc89570d4a2442078c035011610e46e0408b806a043c04583928153192c0e6408b806a0d5403d85ab0b1a16242c885ed0bc216a4667853b09ce046409382991a92022c17a82f10a3e078c16782d101361224099408b81e237b46db80a90116228a093c0f1024616ac66781cd0bd616342c485910bda17842f48d99116a32cc28f8083035a273c1fb80b3085212b4092c817051d04662d485ab00f614ec27381cd0402333c2f5858d0b1217b42f085e9024a01946cc88b519660464081851f1166020c0d689cf115e0fdc21a80b3085212b41748817117504962d485ab00f614ec273803506aa049444b887f004a09cc088888a824b16a403d85ed0bc2049414c8dd1087222fa092c5a90b5601ec29d84e7006a0d540918121804209cc21c81111285043e01a835500f616ac2d488431082213c17c853b09ce043c41381190872208a08cc5ab02360192087c5ab199e07342f685e91b6e0d0441186af00ca22d46598bed0206020c330815b105500d63b48dd5006a16ac1f9827d069501ee03d897301f301042d585ed0bd2073413e888d066a0f1c041407b837e16ac2c685890b52073413e8839021e260c2a0853b07020d54273897500f6000428f8c7307ca25e42b5841b181501ee05385eb0bda17842f4856d01f2261403d83ed022a21da088c22918fe2e32087c2010b5616a4443863919b6003c3c8831b04ce1de4642871700ee219207fc7691a7a042a021c54113a900be02180ff005d042e1bc836f135104160128023124500d601a80ff81fe31bc42140ff86b60d9c42040bb8b5616a405d40f9807a37fa07acd2f101903ce2d4856a81df003c37840e78a3635fa072c5a90e2d038e2d48d7e81af355444440d593aa213c3b48ddb09260dac4d440d38a2e1e7428440cd8142082412740cb88221da2064c1750456151a05fc5ab0e1902e61398c528137100c30882c4809f2d5c26c8b2c8057122c028401b98ae1d7c0ff4005968a293c05f808d0122026c05a8b6f019a034c081804f019604640648b0d157205cc2518a4f0056054400d88310c9e11345b483dd076e001433880b91ad900166da8cdb07420014518402b82e621840158d4b16b5032e05f80d3009e033458680b5168a29dc06580d5149e29dc43e86490cce2dbc251889d02ee2dcc3db864f16b60da42ad40d3993203365b180bf016a04ac5b740cb949e03261008209138a35bc59740bf9bc22d6c02c8031087229da05ec083189102ae1fa86a28153208c087887e814709d46c5409f913e15d4455409d89ea1432044c72b0f9e06543fc40878a86086a041cd75044502061d182dd0c2901b6271806c80fb0c443dc407b9122224c2fa407983562a52039c7b507fe1f0c29a86b680df03a408384ec80db27cc08b8aa680d70c542c0826a80d313742b140678d3e309c26d4065999e3522031c48706de0d945a1400980c61d2c0078065068a115c2e182610a4e06fc004851c80cb018c0078c19068a203a031c06500c6003c09781bf04c1018e3a5800f08861da468180630565019615a80650e96003c2e182610b5a1c3c0df870a80cb1d2c239800f0ba6187403780650dea09840df824d01120af4322406583aa1d2a031c4710836119202fca33021101762db854c80af0b84093405388e601ba025c58f0095011e2ca80468097167413c40478b1a06d2022c38b0d6900fe1aa84488073008c10781d8806f186c2da82de806b213c017c9bb06ba26a2013c53100e5006e5798321161900662ac8080802f0b740b1401386fa309a001c00d0a5a000c2688510801b144400687450e7609342968003002607e418c84d7083630ec60c80df03ea12642b3401384661cfa006c43f0a2100262388473025d000e007851080032c04006802716761284056801716720f9c0bb800114e2014c00c8cc71ada1c9c62c8cd502a2054c577803500122cd4006800114e20bfc00187f11555000e00180270026292c0048b35007601e410080cd18be219c00d814505360a9c0d181ef166100660048b35003200bc01a865b009500d60138b3b166e0d7c00b8b3905fa32fc01381fb167500be013800d16761284056817700a619cc12581a08013006401380131496003459d84a1002e2ce40298009097d00660008a71003200dc59b8355004e004c525800d167612840bb800114e2000c1bf89f9005e00e401a403786aa009c0098a4b001a2cec25080ad02ee005c59c805300060bf401b8b3503f6)) (q (ReplayFast.packedGroup 6 0x4c45c6403f8aea24d44e68023171a00d62778930803f00246aa400f8a42139c006800f0ae615dc4ec851313660d9c3b48391003e00a60208dfe803f029c2d585ed0b5217a44958023115a270c6e588730446082404a8d54801f00342bb8848801b00d4006801f001e00fc014402f899a00a62d58780801f0034036801f006a00b41aa85ab0b52029c0248637192200a46bf84e70ad6106c00787910ef20c6c49189d1128500a60368355006a007c01680a7001a012431f8679005e139c2ee8573126a26ac266800f0a5d007e2f68035003e0034290806d06f636c40a880b30b5602241ce806100f200a403d83550142008c5c6809b0c7a199c05280ab136e2ff448040ab87ea02ac0b38428814b054405987a50206240418b8bfd131a304c4db40a1814e0544059837b00f60d5449283e50136008444487a5020623bc51280c90c7a247c3338c1317fa24ba00fc08900c201e401a800d00da0dec050892510ba007c04d40a18bd217b411185ab073a0d542d48023171a18e466d809b10d6082406181511be204bc1878898813716ac2d480c70fb502260308079006a0034036837b005201ec1aa83b3082a0f1c044408b8a4603d2044c0a70112249442e801f106d02260118b8d0c72336c447886b0fb6139c274856910f5018603c806d06aa00d403083b3077a0f1c493808b10dd018603c8035001a01b41bd802900f60d5429085ab00c202cc6d88dcb007605444d78927066a008c5c682f70c6e18f46408667059227341fb84290132126c0b785fb1209018603c803500da0d540448035025e17a42f682230b5616a40308d5510b9018601a812f0b520182044c0a702a20224493886f109a358c06140898bd616ac2f68301177e05b203cc035001a01b41bd802900f617ac2d585ed00f221141808dcb077a2efc0b6808880f714842c6858904861454071407980f20034036837b00f614842f585e1013602cc6d886d7085202640a88201093620bc25682c7031e20f204dc07900da0dec421803510660d5400685ab0b52207c04481510186191c65f80c71a710226419881f041217a42f682230b560e742d48df1025e0c3c411407980da0dec42182fd00f600d4419802906aa00341d983c7103e223c3238cbf11e634e442884e7048615a2036c0bb001900fe41984cd108100be071800c8053003429085ab0b1a16242d480e6801b00bc006841901e5003601f802f001a00d403c806d01120e1c01680a506aa2e3431b8c81192202841aa89d10052250c17c8c3d067e254c1f6809b12b1029601a802f001a00fc03c806d01120e1c016835504de2e3431b8c8111ee029408b897512e621dc61e83ed12fe026c4c240a186aa249449182f9187a0cfc49783ed013624d2044c35512660e4c4dd80a70046012431b8c811a72348c4e4406d80f200fc0178355001a00d41c0837b126600b405380490c6e18e432c8c9119b627444ab806d12d637f404489e10a8a2722036c241126617b42f481b300da02cc488822310f223ac061815511d101b636c8967119a01b433088e881130e0408e8de70766223c43c4079807e00bc1aa800d006a17ac2f685e10bd2139c03c838106f6370401680a7009218f43338ceb06a603144e485eb0b1e344c362810302a20ccc43c815b122223a4234885502e227742fd818f104101fe49985ab0bda16a42f4822310f2000c6aa80c101f901e6017807f0726139c00685eb01e6106c0cb87e100f21c8c3d98c3680ff139c044403f8b5216ac4278dd9007d01ee2c685890b2216a42c783f107ea105420c8845037a1d2c306403f805e213c1c08843070e210401a8833007e20d43588355197500fe006826f107100be01a85ab0b521504427893301fe00fa014c9d1128d003601784e7006a01fc0148355001a20cc4998925070e00b449182f9171a18dc640833f07da24d42818111122d00360068029109e0e1c420802f00fe210c1aa84e700f620d472489d080f7210c1c3884105f220f41aa84e70a0621441f6833f197e03940ef882e801b00a41aa807f0b5617b42f085a9004601ec4c680a7009218fc34b82f112020a34006407b805202841c3807b13310286011802f00fe00a41aa84e7072602844c480a7009218dc64889d11286140c4d583ed05aa23f2050c2f900460d5427380a7009218dc6408340805301fc01a876901b21da401a85ab007e20f4421822b06b2210419683bd078e0ecc422881f07ca00a40508209053a03960ba882e807f1da42d585ed0b5217a41b78365133e0cb41e383b3044621ac10486cd020600fa06cc83306ca249203fc03500fe16ac2d483810a8101fe42780ff06f603cc4998023014e0d54024863f0d2e18f4333841b00fd031621c809280ff008c4cc85ed0bc20bc403f8910805f00bc01a85e10b12185c04489dd1332060c4278933004608ac05380d913762f140858565018903661b283eb1a2903164278933133227744f080a7004608ac0c183ef1a29022e148888e805f022442780351266029c4cc808b005a16ac2f685e10b522444178802f018a18fc34b85870402000a062c04906aa1efa017c1750456029c4dd802f0092345431f83ed07ca1a5c4f089c9197222944b540898b5616a429d407f822e029c2d585a9045605d4174885b034203340a8849b087e01fc2c9808909960c5203fc98910d2) (ReplayFast.packedGroup 6 0x30240258135003d009661b848d0916017404784d30c4230dc245848d00ba023c01282750b6a014411085d300c2028c0388053188614f467c838107a6174c01c805680c3188401285d300a630dc246848b00ba023c62184d30a7a0e1c48d402587a6009202ec6f90131009661b848b091a09d42da8621020e12cc5088bb10166014404c805d06aa15bc012842700ea03a426985b50c4209d40a5835518861b44607845500c202e4138806301a6019417486f680cb17dc4fa86ed040e0374533406186aa1154310805780fa015a02ecc37091a188425985b51886041c2e987690a6e017420d81870072015608486ec809b17bc354401b8ba6000e001801a8093000c04340438006020201fc003078100e60018100806b000c141402f80060852016c003132900a600184e4804b000c468402380060f22010c0030361007e00185a6803b0b4c1f98d7c80230e6c3b9400d82ee1c9a003c40d0ed1000e001800d0bd617b403780070bc216a410e400d800600442f585e1023e0074003c007001a000c2f585ab0bda17842d485e9071a0e0c1668d7f0041007625980f2801b000c00f8007001a0e342f085eb095a00242d48909100d00360068003002217a42f6801d0b560734019888d035a16ec08f85eb0bc200866db8092801b000c00e85ab000e162400f85e10bd612b402a80090b1a16a4290800d0706146c0458794803f000c00885e90bda00742d581cd0066223404184f3016201542c48591024900766db8007000600741c6800d801a03ca00ec0030bd617b400e806f0bd217b400f8223001216ac2d480d6803f00740838002803b002400880030bd616ac2f685e10b5217a408f888901261e44266889719fa03ca003c0030bda17a400e84af000d00766e98002800f000c5a280030022007408f8009003e36dc0038888803f16a43d4401d8012004400185eb0b5617b42d485e900b62f841ea82230dce035c001811f01d10046079800d000616ac2c685890b5200441c683831306039c0018011071a260c1c4897300aa00bc48e40118b5616a4070400f88021d72006c5eb0bc212ca001c5a9003a003c2738003001a16ac2f685e9003e073466782010c9600440d18025014e00844a7822903ba33cc64886930c6e093c173802906aa14ac0214021814e17a42f685ab039a192c0d180110402333c27385eb0bc215dc016802305ce00d4024804d0042040c075888b0126027c0c98501113100d631b863f19221a5c0ee824f044e24e2011c02d0ed216a42bb85e90bda16ac0e6864b0346004410f827d199e139c0148637192207740008df3004500b62d585a906aa150415d402980920134010810301d637ba012c01d0bd217b42d5801f039a192c0d1821f0b52003c2738003001a212441a85770aea077442788510d0e150428086b306aa00a2011c35512ae139c01189431b7e18dc6408709128e14042ba8958804716ac36e8dcb1bee251c4a58077126203b4359888b0c821f5a00ec01f1ae200340d6888d008200742d581cd0402003c00185a90046212440f88410aee15d442c83bb109e21440d285011085008e2f485eb07b2139c2d58023129e268c3b383550221008e27385770aea008c4d489431356064c280899e8047139c1b886370c72320466d870910b221e443d850110d5007e2d48003001e139c00685ab0bda17a40128023109220d42bb857513a2213c42886870a82007c28086b306aa088c014c8431a721c247004023801e16a4001802509ce00342d585ed0bd2029c011894f0aee15d44ab89590a82007c28083550446251c4268637190224c4384894b1b96250a011c00f0b52009401184e7001a16ac4e8867f1922336c31b8b8d06aa14ac01f854113aa01fc1b88dbb135100962738003001a20cc48b892b032615dc2ba89251266140449a401f801e139c2d585a90a820d54012800309ce15d400f8833122e24d40c985011249007e2d585a9003d0096001800d1092253c49580a703b5003e001800d0b5616a429d8d7f109e27544ab857513c203541aa8025114a272400785ab039a35c41008879143a358c07d40258b5216ac6bf853b0452029c2f585ed0bc217a44b581a9001e1c6c71b802102060194049400f807224ca001c5ab0bda16a42f480030a7635fc11d800f004a24cc10d8d550e9214943a340258b5617b42f481ab0151003e2d58201039a24cc101896a8007003c0068029001e00d401f8025001a000c016403f801a16ac2d483550a82376a001c5ab039a139c001850313aa26ec49980231281000e2d485ab00060b9c0e684e7007e15d449a8023128226fa01fc9d9136624ac1168023171a18dc31f8c810d2e34e406689c31b9621ca016c5a90b5600d401281cd001e139c006803f0a061504016835500c226ca01fcddb07221da2016c02d09ce16ac2c685890b5214542a083550aea26fc03689aa806b003c00685070a2627542ba89e0804b003c00680250053213c42485030aea2142012c00f001a00944d989bb0a0615d44df4025801e139c00685ed0bd2009428189d51bb61da41c88029044624cc6e58023171a00d44e4402589ce00342d5858d0b1216a428a854106aa00fc030857513560094036c7090d6619045c64061814e27644d1822d08da25f41378273132605fc463403f8bda17a401482231b9600fc49589c30046))) (q (q (ReplayFast.packedGroup 6 0x12740008433002610141e28255100500460068041003a003401d8005003e001c0208059002e33ac1c283f306fa002c24e82b116d628145ae8011042d003600f804b000e008417785fe800b009c015802d003e00ec02c838d0016000600f803b00b20e140038041000a0004006804712ca006c014838b070a12743a9825316aa00bc5ae400d803e00ec02c838b070a001c00280010d9e008c018843901ba037c5aa8b5d160a2d641f58237015a0032018ca7914e600be27a8782805b0104002801701a100ae01d8059003e016c00380570bce17642f18005002e1c8c23d87ab0091009e01d8059003e016c3c080070a420084013878280532d843c14023894612745854005800a00ec02b85e70bc6016402080230071001601d8059008208ec02e8004804f12d449684cf080e0c4c27b83390055008e02d80048043005c3c3401f8082001200ec005000e1e0c021801d0282002a00ec007002e101c04b842d003a11e44968786803b08ec4b6803b0396015a003c05d00c5001600e801f0846002c01480050042013c03984a3000e1dca010c01d003e108c0058029000a04ac0428b55098e15d403a401f803a2d1400f802700460082013c64f0525008e5a2812b0ffe009c0058b5b016a1934215804307e201344314021803a007c5aa80850046002c002879d006210e4539401f9846378400580911a9601cc251877e803b0074010800b0066007a010c0171b0a1e0c2b2855716ca00bc502401d80c2015c2f285e300c600b4280801d0016008427e402d80c2015c036802d0f3601c4005802d0bce178c03b83c7008901de0658423001501d60428b5c806701d40958013006501d6042802113fd00b603a8a01005a2d5203ac7ff005e27fa039c12b160d009601286ec80e300840958a0080df1dd40e1873e80130154376400380a2000c0044037806e14b2036c25f001101a601b873a80cf107c004406589520022031c65d001101862db800880bf00dc3ac405d8a6a002202dc537001101662e7800880af17340044055852a0022029c18100110146220877e809f217c0488d4a8017002400586d101b6012c2b28b708097002436885590f0d00ee2dc8008802f1b44004400b8012002c2db825f0b9a178c2f3803b168a005c022c223008700dc3b14017802e073201dc00900161974501802f16be141c000802d16ae19a45b8825f09ce010c36e86d5165a00ec5fb8a4d192218dc4ce400b808a002c0288a0280170114025804f0002014c0058b2c80a701141a88091089d013e004818b0e3d002e0048b45149a1b4402783a916e215cc005404f808a11ac02c404596be00bc5018b450012009c0178a030ffe1b445ab8a4d1bc200dc5b78b57075214f45b8804f09b20274000823b008a15643014051805a309c5ab404b8dda010e0218a03022e2c22021cb09021a044c55b86cf14e9010621e8008807f15642ab8796807b10ec131858317dd00e632581ab0395007600e8422806f303c004403583d2152a019c021140100be1b28768805b0dbc3b4402986e61da2013c3630ed10096222876880470db43b4402186ea1da200fc0670ed1002600487848037175c12b801e802f2d1405e401587c20e92007c2b70435000e60787630ba61884001800f002a0144011401580061b446218027199e005c69b8c09031e09d400785d30b6a0094137848b094a09f431a8be3005200b400a862b047a091a00acccf04fa14843b48021007a048c21b801b02920052010c1d10042012c29e402d870e0cc2014c0171a6e000c3688c43004e09f401b800f094a30241378553083e0f5c29e890f098a3422013c017001e174c310805318863024368829504e203a402f86ec802f003c0128003188609d42e98621002e1294016802704ca154402984d509b20fdc36885b50ba615a4047842707ae00a405f829504da015200acccf006a048c00a402d8006333c13e82750b6a174c0168bdd006900b60018017091a333c31a80250246015200bc00f07ee16d465b801708420b8a00bc621095a310c2da8cb70006005c13e8ccf11be174c29e813501ee00b200bc621095a310c36885b5196e237c2398275046a17bc00180250ba6099426a84d90ed202fc034829504e2005a007c02f0006310c019827d006e003c69b40378c4201ca019c621004e09941ed402f804a00ac0018041188613640e882750b6a174c01f402b92c20e3c3b44025800609d42da85d3006600fc0e8826507a6016a00dc2bf0f95005e08486e0800716d40018219009a005c61b8275091a00aa00bc003009a188422383d3002e1084621800304320134047808d01221b4461b8025006e16d413a801a804b16d43108025005e1844137804b008500be2da85d3181213e4281802f1b59009613a825904d2195c6024017800602da00ac0e900d2042437284b90dbd000e01285ef0be6086c02883770006015c24584aa800700941bb85ef08e217cc10d847310da00e413a808f00c2005c0018c5f0c6a0054067871c800700942f785f308e211cc10d886d0072023c0308017047609d42da85d30246058c001401784ea16d402e801680c30f4c074405d84e21b4200bc23b0ba6048c00b800280af026449085ca80a316d405984a5196e34dc1fb82e2807318842e38613004e0cb419d85c70ed2184c62185b50ba6258428084fb0a0e) (ReplayFast.packedGroup 3 0x342d78036800f0024001878700021bb400580050a42017402d803f0022004c003857f0b66377c00c8714800f0014005855300ba000c01f80010dda06fc06e8007006a003a003c0010dda110406e800700061e1c00ac1e500c9004e22080670f19004629080030f0e000437680dd040200342d9801100be1dd40e08d310af218042ff854b015e0b0c00a401184c615e42c2803c801b1e3c0358776801700040dd86ec80130004012400580021bb4029805080030154000400380060012003cd310ea5001600480018086005c00f80070aca00ec02b800500b2007c02d80070bca178c0208021001a11dc00884150016)) (q (ReplayFast.packedGroup 1 0x40018007004a1e1c376805d00b600340e18749088216cc2ae80150e8900361d680688013001c00086ed000a002402e805b001601bc002852101ba) (ReplayFast.packedGroup 0 0x480050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29872 : (runProg 6 (evenMask 217) (s29872,get4 s29872 0) p29872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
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
  have u42 := (R (R (R (R (R Z5148 u20 20) u43 43) u84 84) u106 106) u107 107)
  have u53 := (R (R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107) u117 117)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u154 := (R Z3566 u209 209)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29872 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5795 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z6841 u28 28),Z1076,Z1076⟩,(R u71 Z2022 71),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z304 7),Z6104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1386 91),Z7153,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2425,Z3501⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z6322 u80 80),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z7413 u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,(R (R Z4868 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z6560 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1850,Z7782,Z1850,Z1850⟩,(R u57 Z2945 57),(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z6889,Z1127,Z1127⟩,Z2074,(R u126 Z3302 126)⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z6152,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1461,(R Z7195 u80 80),Z1461,Z1461⟩,Z2463,Z3613⟩,⟨⟨(R Z593 u80 80),Z6368,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1741,(R Z7480 u80 80),Z1741,Z1741⟩,Z2666,Z4979⟩,⟨⟨Z783,Z6604,Z783,Z783⟩,⟨(R Z1893 u5 5),Z7832,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u121 Z2961 121),Z5247⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z6927,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 (R u42 Z2255 42) 44),Z3359⟩,⟨⟨(R u1 Z404 1),Z6204,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,Z7263,Z1553,Z1553⟩,(R u121 Z2542 121),Z3692⟩,⟨⟨Z631,Z6416,Z631,Z631⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7596 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R u26 Z873 26),Z6652,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1953,Z3071,Z5561⟩⟩,⟨⟨⟨Z267,Z6052,Z267,Z267⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z7052,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,Z2339,Z3428⟩,⟨⟨Z467,Z6268,Z467,Z467⟩,⟨(R u91 Z1597 91),Z7292,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2610,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨Z696,Z6464,Z696,Z696⟩,⟨Z1825,(R Z7751 u28 28),Z1825,Z1825⟩,Z2868,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6710,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u7 Z1986 7),(R u126 Z3200 126),Z5652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5801 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1088 24),Z6849,(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R u56 Z2036 56),Z3244⟩,⟨⟨(R u7 Z316 7),Z6114,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1390 91),Z7162,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2431,Z3519⟩,⟨⟨(R u44 Z550 44),(R Z6330 u80 80),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1700 65),(R (R Z7448 u28 28) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,Z4882⟩,⟨⟨(R u71 Z746 71),Z6570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1857,Z7798,Z1857,Z1857⟩,(R u121 Z2949 121),(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5964,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z6894,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,(R Z2080 u120 120),Z3317⟩,⟨⟨(R u7 Z341 7),Z6164,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R Z7201 u80 80),Z1490,Z1490⟩,(R Z2501 u108 108),Z3642⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z6380,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1754,(R Z7488 u80 80),Z1754,Z1754⟩,(R u56 Z2677 56),(R (R Z5003 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6622,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u69 69),Z7847,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5283 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6010,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u24 Z1184 24),(R Z6945 u80 80),(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R u44 Z2262 44),Z3376⟩,⟨⟨(R u65 Z421 65),Z6216,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1578 u27 27),Z7270,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2560,Z3732⟩,⟨⟨(R Z647 u69 69),Z6424,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1797,Z7671,Z1797,Z1797⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z909,Z6666,Z909,Z909⟩,Z1965,(R Z3118 u108 108),Z5587⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6070,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u91 Z1368 91),(R Z7074 u80 80),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2346,Z3445⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z6286,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u24 Z1614 24),(R Z7302 u80 80),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2619,(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R Z702 u80 80),Z6484,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1829 44),(R Z7757 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R (R Z5129 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨Z1023,(R Z6716 u80 80),Z1023,Z1023⟩,(R u7 Z1993 7),(R u126 Z3204 126),(R (R Z5675 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5809 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z6864,Z1110,Z1110⟩,(R u56 Z2047 56),Z3257⟩,⟨⟨(R u71 Z322 71),(R Z6130 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1426 91),Z7171,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2449 u107 107),Z3546⟩,⟨⟨Z557,(R Z6342 u80 80),Z557,Z557⟩,⟨Z1706,(R Z7458 u80 80),Z1706,Z1706⟩,Z2657,(R (R (R (R Z4912 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨Z761,Z6580,Z761,Z761⟩,⟨Z1867,Z7811,Z1867,Z1867⟩,(R u121 Z2953 121),(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5972 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z6899,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 (R u42 Z2089 42) 57),Z3322⟩,⟨⟨(R u71 Z361 71),(R Z6176 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1498,Z7237,Z1498,Z1498⟩,(R (R Z2505 u80 80) u108 108),Z3649⟩,⟨⟨Z612,Z6392,Z612,Z612⟩,⟨Z1761,(R Z7568 u28 28),Z1761,Z1761⟩,Z2694,(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z6632,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1923 u69 69) u117 117),(R u57 Z3020 57),Z5297⟩⟩,⟨⟨⟨Z182,Z6026,Z182,Z182⟩,⟨Z1235,Z7020,Z1235,Z1235⟩,Z2310,Z3385⟩,⟨⟨(R u65 Z428 65),Z6232,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1585 91),Z7277,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3756⟩,⟨⟨Z652,Z6432,Z652,Z652⟩,⟨(R (R Z1816 u67 67) u107 107),Z7680,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u126 Z2816 126),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6678,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1972,(R Z3123 u108 108),(R (R Z5617 u43 43) u107 107)⟩⟩,⟨⟨⟨Z290,Z6080,Z290,Z290⟩,⟨(R u91 Z1373 91),(R Z7097 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u126 Z2388 126),Z3470⟩,⟨⟨Z493,(R Z6296 u80 80),Z493,Z493⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7357 u28 28),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2630,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6536 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R Z7762 u28 28),Z1834,Z1834⟩,(R u56 Z2884 56),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z6749 u80 80),Z1051,Z1051⟩,(R u71 Z2007 71),(R u126 Z3208 126),(R (R Z5718 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u88 88),Z6885,(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2061,Z3263⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6142,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z7186,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2453 u107 107),Z3608⟩,⟨⟨Z574,Z6352,Z574,Z574⟩,⟨(R u42 Z1726 42),(R Z7469 u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2662,Z4935⟩,⟨⟨Z777,Z6594,Z777,Z777⟩,⟨Z1871,Z7824,Z1871,Z1871⟩,(R u121 Z2957 121),Z5222⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5990 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z6912,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u44 (R u42 Z2151 42) 44),Z3352⟩,⟨⟨Z387,(R Z6196 u28 28),Z387,Z387⟩,⟨(R u126 Z1536 126),(R Z7255 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2515 57),Z3670⟩,⟨⟨(R Z621 u5 5),Z6402,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1765,(R Z7591 u28 28),Z1765,Z1765⟩,(R Z2713 u120 120),Z5050⟩,⟨⟨(R u65 Z854 65),Z6644,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1931,(R u121 (R u91 Z3048 91) 121),(R (R Z5523 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6040,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7038 u80 80),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3422⟩,⟨⟨Z440,Z6248,Z440,Z440⟩,⟨(R u91 Z1590 91),Z7284,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2602,Z3854⟩,⟨⟨Z663,Z6446,Z663,Z663⟩,⟨(R u44 Z1820 44),(R Z7745 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 (R u53 Z2827 53) 56),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z6686,(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,Z1976,(R u126 Z3195 126),Z5627⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6094,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1378 91),(R Z7136 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2404,Z3489⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R (R Z6312 u28 28) u80 80),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨(R u1 Z1663 1),Z7378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2640,(R (R Z4840 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z6546 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1838 44),Z7771,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6808 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u71 Z2016 71),Z3229,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5796 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1077 24),(R Z6843 u28 28),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u71 Z2023 71),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z306 7),Z6108,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1387 91),Z7156,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2426 u43 43),Z3503⟩,⟨⟨Z546,(R Z6324 u80 80),Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z7418 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z6562 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1851,Z7785,Z1851,Z1851⟩,(R u57 Z2946 57),(R (R (R (R Z5160 u20 20) u43 43) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5958,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u88 88),(R Z6891 u28 28),(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R Z2077 u120 120),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z338 7),Z6158,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z7197 u80 80),Z1484,Z1484⟩,(R u44 Z2472 44),Z3632⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z6370,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1744,(R Z7481 u80 80),Z1744,Z1744⟩,(R u56 Z2667 56),Z4983⟩,⟨⟨Z811,Z6610,Z811,Z811⟩,⟨Z1898,Z7834,Z1898,Z1898⟩,(R u121 Z2962 121),(R (R Z5249 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z6002,Z141,Z141⟩,⟨(R u71 Z1174 71),(R Z6938 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 (R u42 Z2256 42) 44),Z3372⟩,⟨⟨(R u1 Z405 1),Z6208,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1563,Z7264,Z1563,Z1563⟩,(R u121 Z2547 121),Z3696⟩,⟨⟨Z635,Z6418,Z635,Z635⟩,⟨(R (R Z1790 u3 3) u43 43),Z7605,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u53 Z2731 53),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),Z6654,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1954,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5565⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6056,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z7060,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,Z2342,Z3430⟩,⟨⟨Z477,Z6272,Z477,Z477⟩,⟨(R u91 Z1598 91),(R Z7298 u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2611,Z4744⟩,⟨⟨(R Z699 u80 80),Z6468,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 Z1826 44),(R Z7752 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2869,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u91 Z958 91),Z6712,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u7 Z1987 7),(R u126 Z3201 126),(R (R Z5672 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5802 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,Z6856,Z1107,Z1107⟩,(R u56 Z2038 56),Z3245⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6118,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u91 Z1391 91),Z7164,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2435,Z3521⟩,⟨⟨Z551,(R Z6332 u80 80),Z551,Z551⟩,⟨(R u65 Z1701 65),(R (R Z7450 u28 28) u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z4887⟩,⟨⟨(R u71 Z748 71),Z6572,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1860,Z7802,Z1860,Z1860⟩,(R u121 Z2950 121),(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5966,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z6895,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,(R Z2081 u120 120),Z3318⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z6166,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1495,(R Z7217 u28 28),Z1495,Z1495⟩,(R (R Z2502 u80 80) u108 108),Z3644⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z6382,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1757,(R Z7491 u28 28),Z1757,Z1757⟩,(R u56 Z2678 56),Z5010⟩,⟨⟨(R u65 Z840 65),Z6626,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1920 u69 69) u117 117),(R u126 (R u121 Z2996 121) 126),Z5285⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z6012,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z6961 u28 28),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,(R u44 (R Z2267 u43 43) 44),Z3380⟩,⟨⟨(R u65 Z422 65),Z6224,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u27 27),Z7271,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2570,Z3750⟩,⟨⟨(R Z649 u69 69),Z6426,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7672,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6668,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1966,Z3119,(R (R Z5589 u43 43) u107 107)⟩⟩,⟨⟨⟨Z287,Z6074,Z287,Z287⟩,⟨(R u91 Z1369 91),(R Z7077 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u126 Z2377 126),Z3446⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6288,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7305 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2620,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z703,Z6486,Z703,Z703⟩,⟨Z1831,(R Z7758 u28 28),Z1831,Z1831⟩,(R (R Z2875 u117 117) u120 120),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R u53 Z1032 53),Z6731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u7 Z1995 7),(R u126 Z3205 126),(R (R Z5678 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5810 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,Z6867,Z1112,Z1112⟩,Z2052,Z3258⟩,⟨⟨(R u71 Z330 71),(R Z6132 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1427 91),(R Z7173 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2450 u107 107),Z3547⟩,⟨⟨(R u44 Z559 44),(R Z6344 u80 80),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1712,(R Z7463 u80 80),Z1712,Z1712⟩,Z2658,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z769,Z6582,Z769,Z769⟩,⟨(R Z1868 u108 108),Z7818,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z2954 121),(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5974,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z6900,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2126 121),Z3326⟩,⟨⟨(R u71 Z364 71),Z6182,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1499,(R Z7248 u28 28),Z1499,Z1499⟩,(R (R Z2506 u80 80) u108 108),Z3651⟩,⟨⟨Z615,Z6394,Z615,Z615⟩,⟨(R Z1762 u106 106),(R Z7588 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2695,(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6634,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1924,(R u57 Z3029 57),(R (R Z5512 u43 43) u107 107)⟩⟩,⟨⟨⟨Z185,Z6028,Z185,Z185⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7021,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2313,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z6236 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1586 91),Z7278,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3757⟩,⟨⟨Z653,Z6438,Z653,Z653⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7740 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u126 Z2818 126),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),Z6680,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1973,(R u126 (R u121 Z3151 121) 126),(R (R Z5618 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,Z6082,Z291,Z291⟩,⟨(R u91 Z1375 91),(R Z7130 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u126 Z2390 126),Z3471⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z6300 u80 80),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7360 u28 28),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2631,(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z6538 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1835 44),(R Z7766 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 (R u24 Z2885 24) 56),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨Z1054,Z6762,Z1054,Z1054⟩,(R u71 Z2010 71),(R u126 Z3209 126),(R (R Z5719 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5846,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u88 88),(R Z6886 u80 80),(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2067,(R u126 Z3291 126)⟩,⟨⟨Z334,Z6144,Z334,Z334⟩,⟨Z1447,Z7187,Z1447,Z1447⟩,Z2454,Z3609⟩,⟨⟨Z575,Z6356,Z575,Z575⟩,⟨(R u42 Z1729 42),(R Z7472 u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2663,Z4966⟩,⟨⟨Z779,Z6596,Z779,Z779⟩,⟨(R u53 Z1879 53),Z7825,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2958 121),Z5227⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5992 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6915,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R u42 Z2161 42) u46 46) u58 58) u170 170),Z3353⟩,⟨⟨(R u1 Z389 1),Z6198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z7256 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 (R u53 Z2518 53) 57),Z3689⟩,⟨⟨(R Z623 u5 5),Z6404,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1771,(R Z7592 u28 28),Z1771,Z1771⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6646,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1937,(R u121 Z3055 121),Z5534⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z6044 u80 80),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7044,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2332,Z3424⟩,⟨⟨(R u26 Z446 26),(R Z6256 u28 28),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1591 91),Z7285,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2605,Z3866⟩,⟨⟨Z683,Z6448,Z683,Z683⟩,⟨Z1821,(R Z7746 u28 28),Z1821,Z1821⟩,(R u56 (R u53 Z2828 53) 56),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6688,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1977,(R u126 Z3197 126),Z5631⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6098,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1379 91),Z7140,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2415,Z3491⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z6316 u80 80),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R u1 Z1666 1),Z7381,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2642,Z4841⟩,⟨⟨(R u7 Z719 7),(R Z6548 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1845,Z7775,Z1845,Z1845⟩,(R u57 Z2939 57),(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6810,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u71 Z2018 71),Z3230,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5797 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1079 24),(R Z6847 u28 28),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2024,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z314 7),(R Z6110 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1388 91),Z7157,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2427 u43 43),Z3505⟩,⟨⟨Z547,(R Z6326 u80 80),Z547,Z547⟩,⟨(R u65 Z1695 65),(R (R Z7445 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,(R (R Z4871 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z6566 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1854,Z7788,Z1854,Z1854⟩,(R u57 Z2947 57),(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5960,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z6892,Z1129,Z1129⟩,Z2078,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z339 7),Z6160,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,(R Z7199 u80 80),Z1485,Z1485⟩,Z2482,Z3633⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z6374,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1750,(R Z7482 u80 80),Z1750,Z1750⟩,Z2668,Z4990⟩,⟨⟨(R u1 Z814 1),Z6612,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z7835,Z1899,Z1899⟩,(R u121 Z2963 121),(R (R Z5277 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6006,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u71 Z1175 71),(R Z6941 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 (R u42 Z2257 42) 44),Z3373⟩,⟨⟨(R u65 Z415 65),Z6212,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u27 27),Z7266,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2548 121),Z3727⟩,⟨⟨Z644,Z6420,Z644,Z644⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7650 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u53 Z2735 53),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6656,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1957,Z3102,Z5571⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6062 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z7063,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,Z2344,Z3441⟩,⟨⟨(R Z487 u90 90),Z6276,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1603,(R Z7299 u80 80),Z1603,Z1603⟩,Z2612,Z4745⟩,⟨⟨(R Z700 u80 80),Z6472,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u44 Z1827 44),(R Z7753 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2872 u117 117) u120 120),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u91 Z961 91),Z6713,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u7 Z1990 7),(R u126 Z3202 126),(R (R Z5673 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5805 u43 43) u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,Z6858,Z1108,Z1108⟩,(R u56 Z2042 56),Z3247⟩,⟨⟨(R u71 Z320 71),Z6120,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1392 91),Z7165,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2437,Z3524⟩,⟨⟨(R u44 Z553 44),(R Z6338 u80 80),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1703 65),(R (R Z7451 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z4897⟩,⟨⟨(R u71 Z749 71),Z6574,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1863,Z7809,Z1863,Z1863⟩,(R u121 Z2951 121),(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5968,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z6896,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,(R Z2082 u120 120),Z3319⟩,⟨⟨(R u7 Z343 7),Z6168,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1496,Z7233,Z1496,Z1496⟩,(R (R Z2503 u80 80) u108 108),Z3645⟩,⟨⟨Z599,Z6384,Z599,Z599⟩,⟨(R Z1759 u106 106),(R Z7526 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u56 Z2683 56),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6628,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1921 u69 69) u117 117),Z3018,Z5287⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z6020,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z6996 u28 28),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,Z2295,Z3382⟩,⟨⟨(R u65 Z424 65),Z6226,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1580 91),Z7273,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2576,Z3752⟩,⟨⟨(R Z650 u69 69),Z6428,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1814 u67 67),Z7673,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6670,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1969,(R Z3120 u108 108),Z5601⟩⟩,⟨⟨⟨Z288,Z6076,Z288,Z288⟩,⟨(R u91 Z1370 91),(R Z7079 u80 80),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u126 Z2382 126),Z3447⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6292,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1654 u88 88),(R Z7306 u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2623,(R (R (R (R Z4759 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R Z704 u80 80),Z6488,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u44 Z1832 44),(R Z7760 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2876 u120 120),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1034,Z6732,Z1034,Z1034⟩,(R u7 Z1996 7),(R u126 Z3206 126),(R (R Z5679 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5816 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z6876,Z1119,Z1119⟩,Z2057,Z3259⟩,⟨⟨(R u71 Z331 71),Z6136,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1430 91),Z7179,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2451,Z3548⟩,⟨⟨(R u44 Z561 44),(R Z6348 u80 80),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1718,(R Z7465 u80 80),Z1718,Z1718⟩,Z2660,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z774,Z6584,Z774,Z774⟩,⟨(R Z1869 u108 108),Z7821,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 Z2955 121),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z6909,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2128 121),Z3328⟩,⟨⟨(R u71 Z367 71),Z6184,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1530 126),(R Z7250 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2509 57),Z3661⟩,⟨⟨Z618,Z6398,Z618,Z618⟩,⟨(R Z1763 u106 106),(R Z7589 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2700,Z5035⟩,⟨⟨(R u65 Z851 65),Z6636,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1925,(R u121 Z3045 121),Z5513⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6030,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7029,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3388⟩,⟨⟨(R u65 Z431 65),Z6240,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,Z7281,Z1588,Z1588⟩,Z2590,Z3799⟩,⟨⟨Z654,Z6440,Z654,Z654⟩,⟨Z1818,(R Z7741 u28 28),Z1818,Z1818⟩,Z2825,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6682,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1974,(R u126 (R u121 Z3156 121) 126),(R (R Z5623 u43 43) u107 107)⟩⟩,⟨⟨⟨Z292,Z6084,Z292,Z292⟩,⟨(R u91 Z1376 91),(R Z7132 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u126 Z2394 126),Z3472⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z6304 u80 80),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7365,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2632,Z4777⟩,⟨⟨(R u7 Z713 7),(R Z6542 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1836 44),(R Z7767 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 (R u24 Z2888 24) 56),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z1060,(R Z6764 u80 80),Z1060,Z1060⟩,(R u71 Z2012 71),(R u126 Z3210 126),(R (R Z5723 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5852,Z35,Z35⟩,⟨(R Z1125 u88 88),Z6887,(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2069,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z335 7),Z6148,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1458,(R (R Z7192 u28 28) u80 80),Z1458,Z1458⟩,(R u44 Z2459 44),Z3610⟩,⟨⟨Z580,(R Z6362 u28 28),Z580,Z580⟩,⟨Z1735,(R Z7473 u80 80),Z1735,Z1735⟩,Z2664,Z4968⟩,⟨⟨Z780,Z6600,Z780,Z780⟩,⟨(R u53 Z1885 53),Z7826,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2959 121),Z5239⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5994,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z6916,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 (R u42 Z2253 42) 44),Z3355⟩,⟨⟨(R u1 Z392 1),Z6200,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),Z7257,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z3690⟩,⟨⟨(R Z625 u5 5),(R Z6410 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7594 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z859,Z6648,Z859,Z859⟩,Z1951,(R u121 (R u91 Z3057 91) 121),Z5541⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z6046,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u121 Z1279 121),Z7048,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2334,Z3425⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z6260,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u91 Z1592 91),Z7286,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2607,Z3868⟩,⟨⟨Z684,(R Z6456 u28 28),Z684,Z684⟩,⟨Z1822,(R Z7747 u28 28),Z1822,Z1822⟩,(R u56 Z2830 56),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z6702,(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,(R u7 Z1981 7),(R u126 Z3198 126),Z5637⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6100,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1381 91),Z7143,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2422 u43 43),Z3498⟩,⟨⟨(R u91 Z522 91),(R Z6318 u80 80),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u1 Z1672 1),Z7382,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2643,Z4848⟩,⟨⟨(R u7 Z720 7),(R Z6550 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1847,Z7777,Z1847,Z1847⟩,(R u57 Z2940 57),(R (R (R (R Z5157 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6811,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u71 Z2019 71),Z3231,(R (R Z5789 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5800 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z6848,Z1082,Z1082⟩,Z2030,Z3243⟩,⟨⟨(R u7 Z315 7),(R Z6112 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1389 91),Z7158,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2430,Z3506⟩,⟨⟨Z548,(R Z6328 u80 80),Z548,Z548⟩,⟨(R u65 Z1698 65),(R (R Z7446 u28 28) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,(R (R Z4874 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z6568 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1856,Z7790,Z1856,Z1856⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R Z5164 u20 20) u43 43) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z6893,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,(R Z2079 u120 120),(R Z3315 u120 120)⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z6162,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1487,(R Z7200 u80 80),Z1487,Z1487⟩,Z2488,Z3635⟩,⟨⟨(R Z596 u108 108),Z6378,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1751,(R Z7487 u80 80),Z1751,Z1751⟩,(R u56 Z2671 56),Z4994⟩,⟨⟨(R u1 Z817 1),Z6620,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z7836,Z1902,Z1902⟩,(R u121 Z2964 121),(R (R Z5278 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6008,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1177 u88 88),(R Z6943 u80 80),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u44 (R u42 Z2258 42) 44),Z3375⟩,⟨⟨(R u65 Z418 65),Z6214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1577,Z7267,Z1577,Z1577⟩,(R Z2556 u117 117),Z3729⟩,⟨⟨(R Z646 u69 69),Z6422,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1794,Z7668,Z1794,Z1794⟩,(R u53 Z2738 53),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z897,Z6664,Z897,Z897⟩,Z1963,Z3115,Z5580⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6068,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z7070 u80 80),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,Z2345,Z3443⟩,⟨⟨(R Z488 u106 106),Z6284,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1606,(R Z7300 u80 80),Z1606,Z1606⟩,Z2613,Z4749⟩,⟨⟨(R Z701 u80 80),Z6476,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1828,(R Z7754 u28 28),Z1828,Z1828⟩,(R (R Z2873 u117 117) u120 120),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6715,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1992 7),(R u126 Z3203 126),(R (R Z5674 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5806 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z6861,Z1109,Z1109⟩,(R u56 Z2044 56),Z3255⟩,⟨⟨(R u71 Z321 71),Z6124,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1393 91),Z7166,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2448 u107 107),Z3545⟩,⟨⟨(R u44 Z555 44),(R Z6340 u80 80),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1704 65),(R Z7456 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6576,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1866 u108 108),Z7810,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2952 121),(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5970 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z6898,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z3321⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z6174 u80 80),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1497,Z7236,Z1497,Z1497⟩,(R Z2504 u80 80),Z3647⟩,⟨⟨Z609,Z6390,Z609,Z609⟩,⟨(R Z1760 u106 106),(R Z7529 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2690 u20 20),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z6630,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1922 u69 69) u117 117),(R u57 Z3019 57),Z5291⟩⟩,⟨⟨⟨Z178,Z6022,Z178,Z178⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z6999 u28 28),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,Z2306,Z3384⟩,⟨⟨(R u65 Z427 65),Z6228,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1584 91),Z7276,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3754⟩,⟨⟨(R Z651 u69 69),Z6430,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7676,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u126 Z2815 126),(R (R (R (R Z5106 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R Z913 u84 84),Z6672,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1971,(R Z3121 u108 108),Z5606⟩⟩,⟨⟨⟨Z289,Z6078,Z289,Z289⟩,⟨(R u91 Z1372 91),(R Z7080 u80 80),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u126 Z2384 126),Z3469⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z6294 u80 80),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R Z7322 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2626,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z705,Z6492,Z705,Z705⟩,⟨(R u44 Z1833 44),(R Z7761 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2877 u117 117),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R Z1044 u5 5),(R Z6733 u80 80),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1997 7),(R u126 Z3207 126),Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z6884,Z1121,Z1121⟩,Z2058,Z3260⟩,⟨⟨(R u71 Z332 71),Z6138,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,Z7183,Z1439,Z1439⟩,(R Z2452 u107 107),Z3550⟩,⟨⟨(R u44 Z564 44),Z6350,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u42 Z1723 42),(R Z7467 u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2661,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z775,Z6592,Z775,Z775⟩,⟨(R Z1870 u108 108),Z7822,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2956 121),(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z6911,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2131 u106 106) u107 107),Z3351⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z6188,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R u126 Z1535 126),(R Z7252 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 (R u53 Z2512 53) 57),Z3663⟩,⟨⟨(R Z620 u5 5),Z6400,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1764 u106 106),(R Z7590 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2706,Z5045⟩,⟨⟨(R u65 Z853 65),Z6642,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1928,(R u121 Z3046 121),Z5520⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6032,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7030,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3390⟩,⟨⟨Z436,Z6244,Z436,Z436⟩,⟨Z1589,Z7282,Z1589,Z1589⟩,Z2596,Z3823⟩,⟨⟨Z657,Z6442,Z657,Z657⟩,⟨Z1819,(R Z7743 u28 28),Z1819,Z1819⟩,(R u56 (R u53 Z2826 53) 56),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨Z917,Z6684,Z917,Z917⟩,Z1975,(R u126 (R u121 Z3157 121) 126),Z5625⟩⟩,⟨⟨⟨Z293,Z6092,Z293,Z293⟩,⟨(R u91 Z1377 91),(R Z7135 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2401,Z3475⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R (R Z6310 u28 28) u80 80),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨Z1659,Z7372,Z1659,Z1659⟩,(R Z2634 u179 179),(R (R Z4829 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z6544 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1837,Z7769,Z1837,Z1837⟩,(R u56 (R u24 Z2897 24) 56),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),(R Z6791 u80 80),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2013 71),Z3211,(R (R Z5724 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5954,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u88 88),Z6888,(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2071,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z336 7),Z6150,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,(R Z7193 u80 80),Z1459,Z1459⟩,(R u44 Z2461 44),Z3611⟩,⟨⟨Z586,Z6366,Z586,Z586⟩,⟨Z1739,(R Z7474 u80 80),Z1739,Z1739⟩,Z2665,Z4971⟩,⟨⟨Z782,Z6602,Z782,Z782⟩,⟨(R u53 Z1888 53),Z7831,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2960 121),Z5246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5996,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z6924,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R u42 Z2254 42) 44),Z3357⟩,⟨⟨(R u1 Z398 1),Z6202,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),Z7260,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨Z628,(R Z6412 u28 28),Z628,Z628⟩,⟨(R Z1788 u3 3),(R Z7595 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z864,Z6650,Z864,Z864⟩,Z1952,(R u121 (R u91 Z3059 91) 121),Z5559⟩⟩,⟨⟨⟨Z247,Z6048,Z247,Z247⟩,⟨(R u121 Z1280 121),Z7051,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3427⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z6264,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨Z1594,Z7290,Z1594,Z1594⟩,Z2608,Z4740⟩,⟨⟨Z695,Z6460,Z695,Z695⟩,⟨(R u44 Z1823 44),(R Z7749 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u53 Z2836 53),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z6708,(R (R (R Z942 u3 3) u20 20) u27 27),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,(R u7 Z1984 7),(R u126 Z3199 126),Z5641⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6102,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1384 91),Z7144,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2423 u43 43),Z3500⟩,⟨⟨(R u91 Z525 91),(R Z6320 u80 80),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1689 65),Z7383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644,(R (R Z4850 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z6558 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1848,Z7780,Z1848,Z1848⟩,(R u57 Z2941 57),(R (R (R (R Z5158 u20 20) u43 43) u84 84) u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6840 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u71 Z2021 71),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5794 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29872 ok29872)
