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
private def s40191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 6124985642184786214924) (lf 57349)) (node (lf 35736342732825) (lf 139646433312779) (lf 8191291225207982391364) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 918844280247222324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941351) (lf 1103464382010146836) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 110511187370117) (lf 3408225) (lf 8781325800401094754324) (lf 110511187370117)) (node (lf 837765199679471754) (lf 10469408796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 8265042170506912530496) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017630382) (lf 1103509462390210586) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 663569) (lf 83571944275992) (lf 1044936278686892054) (lf 663569)) (node (lf 16577405095) (lf 12885426228) (lf 16577405095) (lf 16577405095)) (node (lf 991317) (lf 1117004865827668044) (lf 991317) (lf 991317)) (node (lf 1153058410315284712) (lf 1130512369530224682) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165338624136) (lf 136347495333899) (lf 936856480001851424) (lf 101165338624136)) (node (lf 140200551866543) (lf 126459138850916) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 134701315481638) (lf 6510338129) (lf 6510338129)) (node (lf 3318163) (lf 1103512764549021776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335429) (lf 3522875) (lf 7674521151578461880332) (lf 1335429)) (node (lf 11208532131) (lf 112160387203096) (lf 11208532131) (lf 11208532131)) (node (lf 4899512329) (lf 7114227764) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757368004680) (lf 1130514567077117972) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3457387) (lf 828753600833699860) (lf 1155085)) (node (lf 1062952877763674276) (lf 7084387479601361141788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465223) (lf 8412697187890150195264) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 138002265882656) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 11543863340) (lf 8781541974282720559126) (lf 12013723795)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (node (lf 8120770585) (lf 1026940568519524436) (lf 8120770585) (lf 8120770585)) (node (lf 2056429) (lf 134704134553680) (lf 2056429) (lf 2056429))) (node (node (lf 8043492070650799079562) (lf 981890277923356683) (lf 7674737337554715590692) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1116987273641361452) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1103473177297993736) (lf 6778806339) (lf 6778806339)) (node (lf 3244303) (lf 5682263782215928414216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 891789696731185164) (lf 2483101701)) (node (lf 125905692565637) (lf 1116976278525083672) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 1144050653250650164) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133265261609002) (lf 1130496975025029142) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 8560289130689348747284) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 918820091528314908) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 8486421118188385828936) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 15435874315) (lf 7305649328194964455450) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 13422461000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1144050653250650196) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975227967) (lf 1130525565012131902) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 121506572230805) (lf 112155823800331) (lf 7674737340853250474026) (lf 121506572230805)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 999873891919446024) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162395) (lf 8191047997842755108872) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 7305793435686459179020) (lf 13221798021)) (node (lf 1400875) (lf 981868287690965016) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412697184591615311930) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 137999044313114) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 3539327) (lf 999881586956828694) (lf 1302667)) (node (lf 3959840787) (lf 1144000075715657756) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 1130512369261789222) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 981879282806915083) (lf 8191246166121964421146) (lf 18143619768329)) (node (lf 11732417495893935505438) (lf 15301640276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8523620447) (lf 1035951066711900256) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 1103509465343000646) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080595991) (lf 1026940568519524363) (lf 1044949475108126800) (lf 2080595991)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 65428391780391) (lf 1130494775330652172) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195173) (lf 891813890416492552) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 7231790286609372577804) (lf 548869)) (node (lf 35736342700049) (lf 7526974227183351070744) (lf 8560199086184591867974) (lf 35736342700049)) (node (lf 44535120453701) (lf 1026930672914726964) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 137998641659924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 900799099506311300) (lf 3375461) (lf 7674539170375017906196) (lf 900799099506311300)) (node (lf 7315234859) (lf 10469670940) (lf 7315234859) (lf 7315234859)) (node (lf 121510062301381) (lf 8043699256020504772672) (lf 121510062301381) (lf 121510062301381)) (node (lf 909417) (lf 137999715434528) (lf 909417) (lf 909417))) (node (node (lf 114358941221000) (lf 837755296490422283) (lf 7674701301061115166742) (lf 114358941221000)) (node (lf 12013854871) (lf 14630469684) (lf 12013854871) (lf 12013854871)) (node (lf 794649) (lf 8412724216084984234060) (lf 794649) (lf 794649)) (node (lf 1153058410180968632) (lf 1103503965905731626) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50031738707987) (lf 900822184887795723) (lf 936857579513495584) (lf 50031738707987)) (node (lf 9371810785588751483038) (lf 15435907174) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401457250336) (lf 138003608412254) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211529) (lf 1071978764957499486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3309887) (lf 6125012663782550487052) (lf 1335431)) (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 1035947767908483124) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 1103509461987557396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 1044936278552674324) (lf 80999653353768227677749252)) (node (lf 1062952877763625100) (lf 9150422815860589019164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989323) (lf 9371927879724791709760) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 138003608223776) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 12885426187) (lf 8191291199919214952470) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 139650460008506) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905947) (lf 1026943867054456916) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105581) (lf 138003608961118) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 105560230330379) (lf 891813892429758502) (lf 1286173)) (node (lf 5570650179) (lf 7379562415175108132908) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 138001058430984) (lf 15504023779) (lf 15504023779)) (node (lf 3424531) (lf 8559955857719852957704) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 828753600296828940) (lf 4630618117)) (node (lf 125355399856260) (lf 7527136356769936703512) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476249747592) (lf 9371810782835944980538) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893035) (lf 1103489670912180246) (lf 893035) (lf 893035))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 6272586621870053474326) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1008892084881096732) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 1008916274136907848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 1103509463061299236) (lf 1859763) (lf 1859763))) (node (node (lf 83572884127876) (lf 16644104312) (lf 828755800259641370) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 126457259802696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 9371954915616207143002) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529086) (lf 1103490773510832196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506572181645) (lf 112157300195339) (lf 8781650071668893925418) (lf 121506572181645)) (node (lf 55530505183301) (lf 94565114216492) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 1130531058946473992) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293467) (lf 855758700152094728) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3490133) (lf 8560181039900245147660) (lf 319495)) (node (lf 58827831861283) (lf 83569997938712) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 1008908578226700346) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960527) (lf 1130496975293464602) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433759) (lf 702645106632753163) (lf 7231862349700968775702) (lf 1433759)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 8486529204579442917448) (lf 5704818709) (lf 5704818709)) (node (lf 17114800375) (lf 1130517866820010022) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 94567060553772) (lf 8191291202118238208026) (lf 2214797333)) (node (lf 12953575611) (lf 17046683732) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451359) (lf 1144037459111002208) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249018081) (lf 1103496271471706186) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 7674728344649111994430) (lf 6375596055)) (node (lf 918844288368394372) (lf 9371981911925203976236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 1103489670241091596) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227943) (lf 7305793433487435923464) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 8191020978444014092300) (lf 548875)) (node (lf 87046201075363972919820304) (lf 8486204919017992585240) (lf 8781587036667273412678) (lf 87046201075363972919820304)) (node (lf 5436416071) (lf 112155823800372) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841))) (node (node (lf 106507) (lf 3506533) (lf 765693303332274196) (lf 106507)) (node (lf 103915460059301) (lf 126454307012636) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 9150503900445091135552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 16443179040) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 7453367393773962166294) (lf 1812127763)) (node (lf 855785096216887446) (lf 868404) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510256201) (lf 1026932872340865100) (lf 6510256201) (lf 6510256201)) (node (lf 1007707) (lf 1103512761998884906) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 981886982677020730) (lf 1071984262045827104) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 17046683754) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095056) (lf 1130484879457419272) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326217) (lf 5460866824533992112136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7305604284502109274124) (lf 1597579)) (node (lf 15235113123) (lf 7379472332187444281368) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 123152416636980) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 1130488178931875862) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112709673787525) (lf 3482023) (lf 7674737328758622568468) (lf 112709673787525)) (node (lf 516143) (lf 864776897476165660) (lf 516143) (lf 516143)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1130494776941264932) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 13690830855) (lf 8781650060673777647638) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 119859653066816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 125351439925332) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007261) (lf 138004682702958) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 1144019866924613643) (lf 1044936279760633894) (lf 18143888187405)) (node (lf 14161584323) (lf 9371810775139363586092) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130511267736879112) (lf 15504007331) (lf 15504007331)) (node (lf 3277077) (lf 7010438362724686807048) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 7305676342096147333132) (lf 10000343173)) (node (lf 1324083581831888902) (lf 900803493995544600) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829174317131) (lf 9150485882748046737466) (lf 58829174317131) (lf 58829174317131)) (node (lf 893029) (lf 1130514567211335702) (lf 893029) (lf 893029))) (node (node (lf 385055) (lf 3506557) (lf 8559982887014198624278) (lf 385055)) (node (lf 532525) (lf 8486484144393913319452) (lf 532525) (lf 532525)) (node (lf 1728595) (lf 1117002666804412488) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 1130496976098770982) (lf 958565) (lf 958565))) (node (node (lf 10256524826167014998022) (lf 17046683659) (lf 7674611231267590848538) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 119860458373196) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 9371972930014716657754) (lf 14832853149) (lf 14832853149)) (node (lf 141304358953151) (lf 1103509465208782916) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990895282651873420) (lf 123154631229524) (lf 999906881764573252) (lf 990895282651873420)) (node (lf 55530505150469) (lf 8486484153190006341676) (lf 55530505150469) (lf 55530505150469)) (node (lf 9003056068993060733092) (lf 1103463281961631756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 7231862342004387381256) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3359067) (lf 8781559983183671934988) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 981868288764755992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1035930175990972474) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1130512368456482842) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 774702707851493400) (lf 7305658333195195957270) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778263) (lf 9150620998433449492552) (lf 778263) (lf 778263)) (node (lf 2089207) (lf 1103512761730449446) (lf 2089207) (lf 2089207))) (node (node (lf 101715094462613) (lf 105557411659787) (lf 101166210138144) (lf 101715094462613)) (node (lf 12953575599) (lf 14630600794) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 1144039658134257764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 1130531063375659082) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 123152416636939) (lf 7674755366246876266558) (lf 14966579355)) (node (lf 1026932878649892996) (lf 900822184887795764) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777095) (lf 1130514566540247052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162411) (lf 8191246156226359771144) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 6272568601973985820684) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 10200973336) (lf 8560289160376162697290) (lf 2885984291)) (node (lf 57729259986953) (lf 1144026463994478644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 1130507970007253012) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155211) (lf 3309929) (lf 936830091722489876) (lf 1155211)) (node (lf 130303739125901) (lf 774704904928591900) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 105560230494272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007735) (lf 138001863180320) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 7453376400973216923670) (lf 10403094675)) (node (lf 1107989974287171734) (lf 109963645616186) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5704851481) (lf 1117004865827848268) (lf 5704851481) (lf 5704851481)) (node (lf 2056379) (lf 134703463465030) (lf 2056379) (lf 2056379))) (node (node (lf 120409073885339) (lf 1116994970222804999) (lf 999900283352629284) (lf 120409073885339)) (node (lf 140750441922748) (lf 94563637559340) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589652176) (lf 134699301470216) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260685) (lf 6051162634893771505672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8559982881516640485388) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 9150359763266782461976) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035269) (lf 1117018059967332404) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076801099) (lf 1130493676490096662) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 3375481) (lf 8560199058696801173524) (lf 95118293049477)) (node (lf 7449468971) (lf 900805693018800156) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1144019866924957760) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 1130507971080994852) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 1138772) (lf 855768595756744730) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 12885770304) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 1117019159478976596) (lf 122610379350171) (lf 122610379350171)) (node (lf 1810621) (lf 1130512370872401982) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 109956800512011) (lf 8191246172719034187814) (lf 1279038238836817932)) (node (lf 15235342531) (lf 918828887621337132) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103492968507588616) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 8191029983444245594120) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1044936278015803404) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 900803495471939608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1026922976333430842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 3408255) (lf 101165136347158) (lf 1187979)) (node (lf 3959857203) (lf 9150611967044938924060) (lf 3959857203) (lf 3959857203)) (node (lf 680003) (lf 981894677043822664) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 1130507971215212582) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 837764092583575563) (lf 7674701303260138422298) (lf 1253401)) (node (lf 69823350956091) (lf 136353133035596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1144034160576118874) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1103496271203270726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214846491) (lf 136347495596043) (lf 1044943977549987910) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 8412724198492798189612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 1130488178260787212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244321) (lf 7305658325498614562824) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 7010438369321756573716) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 9150620972045170425880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 9372062984415078187066) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773452463) (lf 936833392740794394) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 139273) (lf 918817891967762443) (lf 855785094336987158) (lf 139273)) (node (lf 12416606359) (lf 11543593004) (lf 12416606359) (lf 12416606359)) (node (lf 6375923735) (lf 9372062992111659581512) (lf 6375923735) (lf 6375923735)) (node (lf 1693419988264583272) (lf 1130507971483648042) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84122707067016) (lf 119852807651339) (lf 127555697704992) (lf 84122707067016)) (node (lf 140200686117023) (lf 126458870415456) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 9372063008604333998182) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227907) (lf 1130525566220091472) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459926) (lf 1144037459110920203) (lf 7674737355146901635140) (lf 999903581552459926)) (node (lf 98531217785703672605851654) (lf 981890277923356724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1130525561656688652) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 6272559594774731063308) (lf 90117)) (node (lf 53328528777241) (lf 1144050653250650119) (lf 8560226106682844512324) (lf 53328528777241)) (node (lf 126457260597382) (lf 109956800512052) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407143297191) (lf 1130485979774369812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110511187435657) (lf 3490145) (lf 6051225691885624573972) (lf 110511187435657)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8412616123096857378880) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630382) (lf 1130531060154433562) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731940489) (lf 1116976279532273688) (lf 1071957876451164182) (lf 9731940489)) (node (lf 16577405079) (lf 13422362676) (lf 16577405079) (lf 16577405079)) (node (lf 696345) (lf 1144026463994544204) (lf 696345) (lf 696345)) (node (lf 9445854497302812360888) (lf 1103492970789290026) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 136348770959412) (lf 999906875724562464) (lf 1269787)) (node (lf 140200551866527) (lf 15301689444) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338081) (lf 138000118751274) (lf 6510338081) (lf 6510338081)) (node (lf 3482023) (lf 1130534362313244752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 3211583) (lf 8559964867118130970636) (lf 1597573)) (node (lf 11476967587) (lf 10201235480) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 136347495596084) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 936830094205911060) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42333143965709) (lf 3506539) (lf 891813891221798932) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 7527109337371195686940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 8486484164185122619456) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 114357061681184) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 425995) (lf 7674755344256643710998) (lf 14161207443)) (node (lf 136902151184537) (lf 126456320278586) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449651839000) (lf 1035947767908483156) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056413) (lf 114361558327376) (lf 2056413) (lf 2056413))) (node (node (lf 8043618172539944263818) (lf 1008911876090232843) (lf 828755801064947750) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 7084387488397454164012) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130494775062216712) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 666607513789169672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 936825693675978764) (lf 4630585349)) (node (lf 94569074278532) (lf 7379535382582227583000) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 8043645209526441345082) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 138001058545686) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 8781650059574266019860) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 8043699236229295472668) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 918844282260521032) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 1103496268921569316) (lf 2056403) (lf 2056403))) (node (node (lf 702645114753925252) (lf 1106026) (lf 6272640667264605274138) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 119860189937736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 8412724223781565628506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826975096895) (lf 1103509464806129726) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 103914386186381) (lf 981896874993221643) (lf 8560181056392919564330) (lf 103914386186381)) (node (lf 46734412128323) (lf 981879282807242796) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425509) (lf 1103503963624030216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195163) (lf 738665108095631368) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3342673) (lf 7453376395475658784780) (lf 1105927)) (node (lf 58827831877675) (lf 1008889885857841176) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 8486484160886587736122) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 1130493676758532122) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1105931) (lf 1044917583901622294) (lf 1433739)) (node (lf 1532083) (lf 9372062967922403770396) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1008916274808094792) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1103492970520854566) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 1008900883591462956) (lf 8560181047596826542106) (lf 2214797335)) (node (lf 96114251527134608856825886) (lf 15435874388) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701903) (lf 9150621011627589025888) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249067257) (lf 1130531063107223622) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228112411) (lf 119853881704459) (lf 1071971072872398928) (lf 4228112411)) (node (lf 125907571875973) (lf 1026915280154820652) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1130496974353940492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227941) (lf 936849886690279432) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 7305577262904345001996) (lf 155655)) (node (lf 53330676293657) (lf 702645110390882328) (lf 8781560015069509140550) (lf 53330676293657)) (node (lf 4899528773) (lf 1035937872303685684) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1103472078591655956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900803497552822404) (lf 3391845) (lf 8559982885914686996500) (lf 900803497552822404)) (node (lf 24741897609229) (lf 119857237147676) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 8265060184905422045248) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 134701314785312) (lf 909393) (lf 909393))) (node (node (lf 1204243) (lf 864776894657298443) (lf 8560145016600784257046) (lf 1204243)) (node (lf 12819161239) (lf 15033172020) (lf 12819161239) (lf 12819161239)) (node (lf 991305) (lf 1008918473831350348) (lf 991305) (lf 991305)) (node (lf 2056315) (lf 1130525563669954602) (lf 2056315) (lf 2056315))) (node (node (lf 85231410240267290920763402) (lf 918836583665713163) (lf 1044943972181000224) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1103458883646619656) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 1130534363252768862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3350935) (lf 6272586616372495335436) (lf 1597575)) (node (lf 12013854883) (lf 10201415704) (lf 12013854883) (lf 12013854883)) (node (lf 7047028745) (lf 119853881704500) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 1130531059751780372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 7305793440084505690132) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8486511185782886891584) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 134705744511008) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 12886040640) (lf 8560226081394077073430) (lf 1220629)) (node (lf 34638576115739) (lf 109964048269376) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 123152416637012) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105565) (lf 134705745166440) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 909828290939273254) (lf 18143888236565)) (node (lf 6644392003) (lf 864785692092792876) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 1103486371437723656) (lf 15369789635) (lf 15369789635)) (node (lf 3178773) (lf 675614713043927048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7305658327697637818380) (lf 4630683653)) (node (lf 1026915284114751620) (lf 864774696976515096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249731208) (lf 900822185693216826) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742821) (lf 1130511268676403222) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 3416479) (lf 7010456384819777716246) (lf 253969)) (node (lf 16040583343) (lf 85769021194268) (lf 16040583343) (lf 16040583343)) (node (lf 114912656949392) (lf 1026930672914825288) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 16643981323) (lf 7010528444612839030810) (lf 85771907383428)) (node (lf 12953559227) (lf 13422641224) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 8486529214475047567450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 1103496271069052996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 846763051944411276) (lf 1144026463994478603) (lf 1071961177267748926) (lf 846763051944411276)) (node (lf 55531042054213) (lf 1116987273641623596) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1103512759717183496) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375389) (lf 891787497707929608) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3408215) (lf 8781541968785162420236) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1116976278525345816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860392116362) (lf 9150593969139103825978) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735143) (lf 138001058578458) (lf 8523735143) (lf 8523735143))) (node (node (lf 783713206245867654) (lf 10201653272) (lf 7305649325995941199894) (lf 783713206245867654)) (node (lf 12550824083) (lf 109962706092076) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1026930673317609544) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 1103503965637296166) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 1116987273641295879) (lf 8560226083593100328986) (lf 1677893641)) (node (lf 106115691405487) (lf 123159932829786) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249018049) (lf 1130517869235929162) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 7674737351848366751806) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643271) (lf 1103490769752735756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 8559955859918876213260) (lf 286739)) (node (lf 87046201075363972919787536) (lf 702645111867277336) (lf 8781650087062056714310) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1008918473160097844) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274597) (lf 1130496974890811412) (lf 7047274597) (lf 7047274597))) (node (node (lf 221195) (lf 3408231) (lf 101165002129428) (lf 221195)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9371864829330008408128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 16845832224) (lf 974965) (lf 974965))) (node (node (lf 3422740499) (lf 1008892084880637963) (lf 7674728322658879438870) (lf 3422740499)) (node (lf 1107989974287270054) (lf 16643981364) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120967253) (lf 9150611993433217990732) (lf 8120967253) (lf 8120967253)) (node (lf 1007675) (lf 1130534359763107882) (lf 1007675) (lf 1007675))) (node (node (lf 102815008792731) (lf 1026922976333217803) (lf 828753601907441700) (lf 102815008792731)) (node (lf 106115624304824) (lf 139654620758136) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668572) (lf 1103464381204840456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178765) (lf 5534653800828964536328) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3506497) (lf 7453178237092054122508) (lf 1335443)) (node (lf 8338730055520019054755) (lf 774702704428941336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 1117015860944044084) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080077512) (lf 134700240994326) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293082253) (lf 3359091) (lf 8560181044298291658772) (lf 95118293082253)) (node (lf 909359) (lf 9150449837458353291292) (lf 909359) (lf 909359)) (node (lf 1712209) (lf 9150611986836148224064) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1130496975964553252) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 13690830859) (lf 8781695096670051434518) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 123158187999296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 1117018059967332436) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007229) (lf 1103489673596534846) (lf 2007229) (lf 2007229))) (node (node (lf 10477894764999764770828) (lf 918844280247222279) (lf 1071957877524906022) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 7527172396562072010796) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 891787500862357512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326229) (lf 7231799291609604079624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 7453250294686092181516) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8043681219631762702360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 9371846811632964010042) (lf 58829979623499) (lf 58829979623499)) (node (lf 893005) (lf 936831193717538838) (lf 893005) (lf 893005))) (node (node (lf 647199) (lf 3539325) (lf 8781343815899115896854) (lf 647199)) (node (lf 532497) (lf 9371927859933582409756) (lf 532497) (lf 532497)) (node (lf 696403) (lf 1144024264971288648) (lf 696403) (lf 696403)) (node (lf 958549) (lf 134702523793446) (lf 958549) (lf 958549))) (node (node (lf 10268893331) (lf 94567060111404) (lf 8191120065332397817882) (lf 10268893331)) (node (lf 12953559197) (lf 125358016593996) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1035947768177016922) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887647) (lf 1103512763743715396) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414155484147122316) (lf 125351037141003) (lf 1071964475802632260) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 981879283881033772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 666609718919331852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 7305649318299359805448) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3391835) (lf 8191291194421656813580) (lf 1630343)) (node (lf 102816082665643) (lf 9371927857734559154200) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9371981919621785370682) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 909811794976522266) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 139277) (lf 774702701744422923) (lf 7674611229068567592982) (lf 139277)) (node (lf 1387172460461588500) (lf 123156845821996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 974919) (lf 9371981927318366765128) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 1130534359494672422) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 109955995041799) (lf 107764488110112) (lf 101715094462601)) (node (lf 12953575583) (lf 136354072559706) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 9372063007504822370404) (lf 140202699612319) (lf 140202699612319)) (node (lf 3187075) (lf 1103512764146368586) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1117015860944044039) (lf 8191291221909447508030) (lf 12819095703)) (node (lf 1630279) (lf 981886979388424244) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 936825696159399948) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195179) (lf 8560181037701221892104) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 7231799293808627335180) (lf 1106053)) (node (lf 2886000675) (lf 102264782405656) (lf 8781695125257353756746) (lf 2886000675)) (node (lf 5436416069) (lf 119852807913524) (lf 5436416069) (lf 5436416069)) (node (lf 8121032805) (lf 1103489670777962516) (lf 8121032805) (lf 8121032805))) (node (node (lf 1269899) (lf 3359083) (lf 999880487445200916) (lf 1269899)) (node (lf 103915460010125) (lf 9150359765465805717532) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1116998268757901376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 134703462531104) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1144000075715018763) (lf 7674737329858134196246) (lf 12013707411)) (node (lf 1107989973884518550) (lf 12482936890) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120868889) (lf 1144026463994724428) (lf 8120868889) (lf 8120868889)) (node (lf 1007725) (lf 134703731900490) (lf 1007725) (lf 1007725))) (node (node (lf 120409073901723) (lf 1144016568389681163) (lf 1071957877390688292) (lf 120409073901723)) (node (lf 140750441922744) (lf 981879282806980652) (lf 140750441922744) (lf 140750441922744)) (node (lf 1859683) (lf 137997836353544) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 6272523563778688778248) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8781343810401557757964) (lf 1089541)) (node (lf 10773132750418740527108) (lf 9371720692151699734552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455598217) (lf 1144039658134208564) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 1103473178237517846) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 3408249) (lf 8781559987581718446100) (lf 112710479093893)) (node (lf 4228243495) (lf 8043681221830785957916) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 9372062987713613070400) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 1103489671851704356) (lf 2023651) (lf 2023651))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 882790193923620890) (lf 83418980732527781374738436)) (node (lf 105015911276715) (lf 136352327729216) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1144040757645852756) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445858999802391134396) (lf 1130514569895690302) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279039888305586188) (lf 1026930672914726919) (lf 8781650069469870669862) (lf 1279039888305586188)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 8559964864919107715080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 7305766414088694906892) (lf 13221601413)) (node (lf 15503515811) (lf 9150485864056349065240) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 102261695610938) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1103509462121775126) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 3441023) (lf 855766396733489174) (lf 1187975)) (node (lf 3557187619) (lf 1035913683316555804) (lf 3557187619) (lf 3557187619)) (node (lf 679955) (lf 9150566955237920948296) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 1103489671985922086) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 864785690750451723) (lf 7305793443383040573466) (lf 18143619768341)) (node (lf 69823350956079) (lf 139651667968076) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338139) (lf 9372063002007264231514) (lf 6510338139) (lf 6510338139)) (node (lf 9445881521099734106302) (lf 1130517868967493702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214846487) (lf 136348770959444) (lf 1071965575314260038) (lf 2214846487)) (node (lf 125907571876035) (lf 8486511174787770613804) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 137998104789004) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277089) (lf 7231889363602151653384) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 7305586274501646270484) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 9371981900930087698456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531386380) (lf 7527172407557188288576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17047609574) (lf 936833393143447578) (lf 17047609574) (lf 17047609574))) (node (node (lf 5435957257) (lf 83571944095768) (lf 891813891356016662) (lf 5435957257)) (node (lf 12819308711) (lf 136350985551916) (lf 12819308711) (lf 12819308711)) (node (lf 12618104422855913029654) (lf 1008918473160163404) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 141303956300009) (lf 1103489672254357546) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101165338640532) (lf 123154362794036) (lf 936853181466918944) (lf 101165338640532)) (node (lf 12819325103) (lf 15033253984) (lf 12819325103) (lf 12819325103)) (node (lf 139653010940062) (lf 1144050653250650218) (lf 139653010940062) (lf 139653010940062)) (node (lf 3252619) (lf 1103509466014089296) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 125351439925259) (lf 8191246189211708604484) (lf 35736342749213)) (node (lf 127007083520195) (lf 1008911876090232884) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 1103509461450686476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326251) (lf 5682263784414951669772) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 828743704692031500) (lf 155653)) (node (lf 53328528777233) (lf 1144050653250650123) (lf 8781650085962545086532) (lf 53328528777233)) (node (lf 126457193447558) (lf 981894675969933364) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 1130488178797658132) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 684626317392527492) (lf 3514795) (lf 7231817312605183361044) (lf 684626317392527492)) (node (lf 3020251173) (lf 109961632350236) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849541) (lf 900825485704495168) (lf 121509793849541) (lf 121509793849541)) (node (lf 909421) (lf 1130534358689366042) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 10469212171) (lf 7231979443291280621590) (lf 14026940557)) (node (lf 12819259559) (lf 13690830900) (lf 12819259559) (lf 12819259559)) (node (lf 794697) (lf 8412697194487219961932) (lf 794697) (lf 794697)) (node (lf 1153058410315284664) (lf 1130514568553513002) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738724379) (lf 139646432870411) (lf 1044942872669356064) (lf 50031738724379)) (node (lf 17114325167) (lf 136354743648356) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 16443179131) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 1103509466953613406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3244351) (lf 8781325796003048243212) (lf 1138823)) (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 139646433132596) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659657) (lf 1103496267847827476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42333143932933) (lf 3539307) (lf 936849887495585812) (lf 42333143932933)) (node (lf 1062952877763674252) (lf 8043618171436002656284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747535) (lf 981890278997311552) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 138002668584992) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 12483387450) (lf 8560199059796312801302) (lf 12013756563)) (node (lf 136352328261784) (lf 12483117114) (lf 136352328261784) (lf 136352328261784)) (node (lf 1794139) (lf 119853881704532) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 138002669437008) (lf 2056381) (lf 2056381))) (node (node (lf 8043618171440365453450) (lf 1026926274868150283) (lf 855785095410728998) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 8043618180232095678508) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1130496974085505032) (lf 7181459523) (lf 7181459523)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1071933684510359564) (lf 1409392645)) (node (lf 125355869642914) (lf 837753099212242968) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560226109437932765320) (lf 8265006138411358617658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 109412288167125515646877738) (lf 1103486372377247766) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 8781695095570539806740) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 9150503880653881835548) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 9150503904843137646664) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 1103503965503078436) (lf 2056371) (lf 2056371))) (node (node (lf 702645114753925252) (lf 1138794) (lf 828753601236353050) (lf 702645114753925252)) (node (lf 9224227824150619963546) (lf 123158724870216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1008926170412744794) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826438225983) (lf 1130531062570352702) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230797) (lf 1008918473160097803) (lf 8781541985277836836906) (lf 121506572230797)) (node (lf 55530505150531) (lf 1008900880974118956) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 1130525561388253192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244315) (lf 747672307484590088) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3424597) (lf 7674737324360576057356) (lf 73735)) (node (lf 32438747488291) (lf 1026904284635758616) (lf 32438747488291) (lf 32438747488291)) (node (lf 112163810721930) (lf 981886980462428218) (lf 112163810721930) (lf 112163810721930)) (node (lf 7449960551) (lf 1130494776270176282) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 105562176487435) (lf 1071939182068498454) (lf 1302663)) (node (lf 1466531) (lf 11543150636) (lf 1466531) (lf 1466531)) (node (lf 119860928987282) (lf 9150593976835685220424) (lf 119860928987282) (lf 119860928987282)) (node (lf 1040503) (lf 1130514568285077542) (lf 1040503) (lf 1040503))) (node (node (lf 1677910025) (lf 1008900880973791243) (lf 8781541976481743814682) (lf 1677910025)) (node (lf 11732696719620923834398) (lf 868436) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8523604059) (lf 9371981940512506298464) (lf 8523604059) (lf 8523604059)) (node (lf 17249067233) (lf 1103512763877933126) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375596059) (lf 119856096428122) (lf 1071978769453793374) (lf 6375596059)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 134702523580428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 7231979435594699227144) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 7453151215494289850380) (lf 155659)) (node (lf 87045020344130017658339344) (lf 8264843990133075312664) (lf 8191291226307494019142) (lf 87045020344130017658339344)) (node (lf 57729259987013) (lf 1117002666804314164) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803498022609030) (lf 3424613) (lf 8781343814799604269076) (lf 900803498022609030)) (node (lf 3020201997) (lf 123155772080156) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 8412634137495366893632) (lf 114912724033677) (lf 114912724033677)) (node (lf 893033) (lf 137999849668640) (lf 893033) (lf 893033))) (node (node (lf 1543675923) (lf 918820090991050763) (lf 8781505945485701529622) (lf 1543675923)) (node (lf 16577454231) (lf 15301640244) (lf 16577454231) (lf 16577454231)) (node (lf 598041) (lf 9150593979034708475980) (lf 598041) (lf 598041)) (node (lf 1040507) (lf 1103509463463952426) (lf 1040507) (lf 1040507))) (node (node (lf 85232590831888008332066826) (lf 102260219002891) (lf 1071965570347876384) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 139653412798566) (lf 4362592289) (lf 4362592289)) (node (lf 141302345490641) (lf 1130480481410842632) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260681) (lf 1103512766159634536) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3375425) (lf 7010456379322219577356) (lf 1204363)) (node (lf 15235080355) (lf 136349643374616) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 1117012562409111604) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 1103512760522489876) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 7453367392674450538516) (lf 81000834017446539126980612)) (node (lf 385067) (lf 8043645193033766928412) (lf 385067) (lf 385067)) (node (lf 6375989319) (lf 1008911876761583680) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 138004682096672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465171) (lf 13422878792) (lf 8781587010278994346006) (lf 29139004465171)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1117015860944044116) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105533) (lf 130854232694894) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 936849888703545382) (lf 18143888236557)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130507969201946632) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 6051207670890045292552) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 7453232280287582666764) (lf 4630814725)) (node (lf 125355869642884) (lf 9150449835259330035736) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 8043681238323460374586) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1103490770423824406) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 3441021) (lf 7305604289999667413014) (lf 647185)) (node (lf 1071961176664260774) (lf 1116978477548601372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734800) (lf 1035937872303784008) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85772108734596) (lf 16644137080) (lf 7305676349792728727578) (lf 85772108734596)) (node (lf 12685107373) (lf 136352864600136) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1026940568922259546) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544365527102) (lf 1130517868833275972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990878240020267148) (lf 119852807913479) (lf 891820490707484740) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1144008871808499756) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1130534357481406472) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440925) (lf 1044909887320227848) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122439) (lf 3211609) (lf 8191264172823892541452) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1143997876692221976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1130507970409906202) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 10200743947) (lf 7674584207470803320854) (lf 1187857)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 680007) (lf 9150611991234194735176) (lf 680007) (lf 680007)) (node (lf 2040055) (lf 1130525563401519142) (lf 2040055) (lf 2040055))) (node (node (lf 2214797321) (lf 1144008871808172043) (lf 8781587012478017601562) (lf 2214797321)) (node (lf 106115691405471) (lf 125358956118106) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248821441) (lf 1130525565817438282) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 8560181067388035842110) (lf 10671579287)) (node (lf 1026930679425286276) (lf 1144008871808679980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608643239) (lf 1130512367516958732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309863) (lf 8560172030501967134728) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 8781316788803793485836) (lf 548883)) (node (lf 1335331) (lf 9150287705672744402968) (lf 8781695123058330501190) (lf 1335331)) (node (lf 7047028807) (lf 112157300195380) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 134702523645972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 3424615) (lf 882786895388737556) (lf 352267)) (node (lf 130303739125925) (lf 7527046286976412385308) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1008911876090396736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 138001460477984) (lf 958563) (lf 958563))) (node (node (lf 82814444134824463330082835) (lf 85769020735499) (lf 8560172038198548529174) (lf 82814444134824463330082835)) (node (lf 1107989974287270038) (lf 17046683700) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510256153) (lf 1035940071595622476) (lf 6510256153) (lf 6510256153)) (node (lf 2089211) (lf 138001461477438) (lf 2089211) (lf 2089211))) (node (node (lf 102814874558611) (lf 102261695397899) (lf 891813892295540772) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 900814488306352172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1130485978969063432) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 5682227753418909384712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7674539165976971395084) (lf 1597587)) (node (lf 1351717) (lf 8043555118842196099096) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1144037459110920244) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030211084363) (lf 137998775877654) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479126669) (lf 3391859) (lf 8781541973183208931348) (lf 112710479126669)) (node (lf 3154468903) (lf 9371810766343270563868) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 9371972915721065496640) (lf 5436465225) (lf 5436465225)) (node (lf 2007251) (lf 134702523777060) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465157) (lf 1106004) (lf 738675003700281370) (lf 29139004465157)) (node (lf 11585104751532957843482) (lf 125357211287616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 1144039658134208596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941725) (lf 1130511271360757822) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 109956800512007) (lf 7305793449980110340134) (lf 1279039888305635348)) (node (lf 13624729795) (lf 900814489111822380) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103490769484300296) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 7305586267904576503816) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 8191120057635816423436) (lf 13221568645)) (node (lf 1324114368157466630) (lf 8265042148516679974936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 892973) (lf 1103496267982045206) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 3359103) (lf 738672804677025814) (lf 647215)) (node (lf 1369129474180087824) (lf 1008892085552283676) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6107603027) (lf 8265123239698251857992) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 138001058676774) (lf 958517) (lf 958517))) (node (node (lf 10671562903) (lf 94561490010123) (lf 8781415875692177211418) (lf 10671562903)) (node (lf 12684992669) (lf 126457528238156) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 9371981937213971415130) (lf 15101304989) (lf 15101304989)) (node (lf 141304358756543) (lf 1130534361507938372) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990895282651824268) (lf 9060565076) (lf 936857586492899398) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178785) (lf 828753600028393480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3440987) (lf 675621310113693716) (lf 1122313)) (node (lf 102815948431523) (lf 8412724187497681911832) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 1116994970223198266) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 909811795379175450) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 864774695634010123) (lf 8560054944608236683286) (lf 5435957261)) (node (lf 12819308723) (lf 125355869110316) (lf 12819308723) (lf 12819308723)) (node (lf 581655) (lf 1117002666804592712) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 138001058709546) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 112155286732811) (lf 114361557975072) (lf 101715094446217)) (node (lf 17114341567) (lf 139652607492186) (lf 17114341567) (lf 17114341567)) (node (lf 139653010940122) (lf 1117019159479009382) (lf 139653010940122) (lf 139653010940122)) (node (lf 3195139) (lf 1130534361910591562) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1117015860944044043) (lf 8781587032269226901566) (lf 14966579351)) (node (lf 56630151028807) (lf 900825483422728244) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 1103496267310956556) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244331) (lf 8191291192222633558024) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 7305586270103599759372) (lf 1138821)) (node (lf 3422904355) (lf 105563317338136) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 123151745450036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258185) (lf 1103490770289606676) (lf 7047258185) (lf 7047258185))) (node (node (lf 1400971) (lf 3391851) (lf 1044916484389994516) (lf 1400971)) (node (lf 130303739076749) (lf 981870486713958428) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1144019866924777536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 138001997414432) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 11543830572) (lf 8191246163922941165590) (lf 14161191059)) (node (lf 12953526425) (lf 119859250413626) (lf 12953526425) (lf 12953526425)) (node (lf 8120967241) (lf 9372062994310682837068) (lf 8120967241) (lf 8120967241)) (node (lf 208915397509228) (lf 138002266783818) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 120409073868947) (lf 918839882200645643) (lf 7305793448880598712356) (lf 120409073868947)) (node (lf 140750441906360) (lf 1008900880973856812) (lf 140750441906360) (lf 140750441906360)) (node (lf 6913040483) (lf 1103472077786349576) (lf 6913040483) (lf 6913040483)) (node (lf 3162383) (lf 7305541231908302716936) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3227973) (lf 738667307118886924) (lf 872488965)) (node (lf 10773348923200854310916) (lf 83568521281560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595131529) (lf 136347495776308) (lf 128106595131529) (lf 128106595131529)) (node (lf 58830516477995) (lf 1130494776001740822) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 3424633) (lf 8191291198819703324692) (lf 112711552835717)) (node (lf 7449468967) (lf 8265042150715703230492) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 918844280784126024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 1103490771363348516) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 15301927012) (lf 891797393312579610) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 139650862661696) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 136347495776340) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 1103496270666399806) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 1026930672914726923) (lf 1044936280029069354) (lf 86322065875085)) (node (lf 15235375299) (lf 8412634126500250615852) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 1103496267042521096) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 693629111553441800) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 7453340366678639755276) (lf 11074183301)) (node (lf 15503581351) (lf 9371846792941266337816) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 1116994970223018042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130531059885998102) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 3473791) (lf 891795194289324054) (lf 1302673)) (node (lf 3557187603) (lf 9371981903129110954012) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 9371927884122838220872) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 1130511269750145062) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 918828887084204043) (lf 7453376403172240179226) (lf 13745439023113)) (node (lf 69823350956063) (lf 14630469716) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034767) (lf 1026943867457142880) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099733975230) (lf 1103503967784779846) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228128799) (lf 139646433132555) (lf 1044946176573243466) (lf 4228128799)) (node (lf 125907840311491) (lf 1008900881645305900) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1103472078054785036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293473) (lf 7305676339897124077576) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205143286557491204) (lf 3277151) (lf 7674521155976508391444) (lf 9740205143286557491204)) (node (lf 837765199746654346) (lf 1143997876692402200) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124496039062568972) (lf 900825484228100160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902830) (lf 1130517866014703642) (lf 16040902830) (lf 16040902830))) (node (node (lf 270353) (lf 83568521052171) (lf 936849887629803542) (lf 270353)) (node (lf 12819308695) (lf 139649520484396) (lf 12819308695) (lf 12819308695)) (node (lf 794709) (lf 1026932871938080844) (lf 794709) (lf 794709)) (node (lf 136905775456441) (lf 1130511270018580522) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828746454143238280) (lf 123154631229492) (lf 999903577189629984) (lf 828746454143238280)) (node (lf 12819325087) (lf 136354475212896) (lf 12819325087) (lf 12819325087)) (node (lf 139652943790238) (lf 137997837049864) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260675) (lf 1130531063778312272) (lf 3260675) (lf 3260675))) (node (node (lf 53328528793629) (lf 1144039658134208523) (lf 8560181070686570725444) (lf 53328528793629)) (node (lf 109964519030918) (lf 105560230330420) (lf 109964519030918) (lf 109964519030918)) (node (lf 127008828350631) (lf 1103512759985618956) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440941) (lf 666609712812425228) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 7010429357724455305228) (lf 286725)) (node (lf 53330676293661) (lf 85772107743256) (lf 7674755370644922777670) (lf 53330676293661)) (node (lf 1646665) (lf 1008916274136809524) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 134700106776596) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7305604288900155785236) (lf 7379382255801213173892)) (node (lf 3020251149) (lf 112160655638556) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 918839882737614912) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 134701180551200) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026940553) (lf 85765396856843) (lf 7305766419586253045782) (lf 14026940553)) (node (lf 12819259543) (lf 688180) (lf 12819259543) (lf 12819259543)) (node (lf 991329) (lf 981896876067078220) (lf 991329) (lf 991329)) (node (lf 1121531563521933496) (lf 1130517867088445482) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738740763) (lf 864793387331960843) (lf 1071964470836232224) (lf 50031738740763)) (node (lf 17114325151) (lf 139653278580836) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 138001460928574) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 1130531064717836382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3277119) (lf 6051225687487578062860) (lf 1204359)) (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (node (lf 5436416009) (lf 1026940568519524404) (lf 5436416009) (lf 5436416009)) (node (lf 136904835915977) (lf 1130525562193559572) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3285391) (lf 999900282278887444) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 837755299711893532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 9150566950839874437184) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 122053643190304) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 12886007872) (lf 8781559988681230073878) (lf 14161240211)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 1117012562409111636) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105589) (lf 134705074077790) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 105560230330375) (lf 882806693175001126) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 837764095804915756) (lf 6644359235) (lf 6644359235)) (node (lf 7181459491) (lf 134702523547656) (lf 7181459491) (lf 7181459491)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 7453223273088327909388) (lf 2483134469)) (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 864793390150582330) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 1130507970141470742) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 3375485) (lf 693636808134836246) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 981870486714220572) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734856) (lf 981894675970031688) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 85772108734610) (lf 16643981319) (lf 7305658335394219212826) (lf 85772108734610)) (node (lf 9224218816401005428890) (lf 125357748158536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529118) (lf 1130534361105285182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386137229) (lf 1026932871938015243) (lf 7674755355251759988778) (lf 103914386137229)) (node (lf 46734412161093) (lf 1026915279752036396) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1103509461182251016) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277083) (lf 101164196823048) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3473749) (lf 8191246158425383026700) (lf 188423)) (node (lf 58827831894059) (lf 1035911484024717336) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860459298954) (lf 9371927876426256826426) (lf 119860459298954) (lf 119860459298954)) (node (lf 8523735147) (lf 765696607303057434) (lf 8523735147) (lf 8523735147))) (node (node (lf 1433735) (lf 702645113813434392) (lf 6272631657866327261206) (lf 1433735)) (node (lf 1466515) (lf 102266124582956) (lf 1466515) (lf 1466515)) (node (lf 5704933445) (lf 9371954905720602493000) (lf 5704933445) (lf 5704933445)) (node (lf 974951) (lf 1103496269055787046) (lf 974951) (lf 974951))) (node (node (lf 18143619751945) (lf 1026915279751708683) (lf 7674755346455666966554) (lf 18143619751945)) (node (lf 11732696719070832476190) (lf 16643981396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451407) (lf 1117015860944126048) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067201) (lf 1130534361642156102) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228112407) (lf 1117012562409111559) (lf 7305793463174249873470) (lf 4228112407)) (node (lf 1026932878649893058) (lf 1035922479409578028) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108203214782563847118798886) (lf 1130507969470382092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 7305766411889671651336) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 7674512144379207122956) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8412417942723020161048) (lf 8560226107782356140102) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 1144024264971190324) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1103473178103300116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3457381) (lf 738671705165398036) (lf 1138699)) (node (lf 11068532857727317475340) (lf 125354795368476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 8486421113790339317824) (lf 121510062301325) (lf 121510062301325)) (node (lf 860241) (lf 138000118136864) (lf 860241) (lf 860241))) (node (node (lf 1812111379) (lf 85767544340491) (lf 7305793441184017317910) (lf 1812111379)) (node (lf 16577257623) (lf 15435874356) (lf 16577257623) (lf 16577257623)) (node (lf 991257) (lf 9371954907919625748556) (lf 991257) (lf 991257)) (node (lf 1007723) (lf 1130531061228175402) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897477251082) (lf 981886979388424203) (lf 1071971067906097184) (lf 85232590957989897477251082)) (node (lf 175926223028256) (lf 16643981418) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 1103463281693196296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293449) (lf 1130534363923857512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3408193) (lf 7231817308207136849932) (lf 1335435)) (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 1144034160575987764) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1130534358286712852) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098442) (lf 3457393) (lf 7674728321559367811092) (lf 81000834017453136398098442)) (node (lf 385063) (lf 8412580074508629049372) (lf 385063) (lf 385063)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1103473179177041956) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 13422911560) (lf 8560289131788860375062) (lf 29139004497941)) (node (lf 32439015923739) (lf 12885590080) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 1144037459110920276) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007277) (lf 134706147819630) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 1144019866924613639) (lf 999900283486847014) (lf 15944730714125)) (node (lf 13624713411) (lf 864785693569187884) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1103489669972656136) (lf 15504007363) (lf 15504007363)) (node (lf 3227925) (lf 828744803935240200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 828755799320117260) (lf 9463472261)) (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 8265042167208377647162) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742765) (lf 1130512368188047382) (lf 7315742765) (lf 7315742765))) (node (node (lf 253963) (lf 3473789) (lf 7674539171474529533974) (lf 253963)) (node (lf 532527) (lf 8412697168098940895260) (lf 532527) (lf 532527)) (node (lf 123159329702032) (lf 109958277005384) (lf 123159329702032) (lf 123159329702032)) (node (lf 991349) (lf 1103475378334548006) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 17046757502) (lf 7453250302382673575962) (lf 1237015)) (node (lf 12685107357) (lf 13690896460) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 9150612001129799385178) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953183) (lf 1130525565414785092) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 990895282651873428) (lf 119852807913483) (lf 936856486981271620) (lf 990895282651873428)) (node (lf 46734412128261) (lf 8265123224305089069100) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041039229092) (lf 666609718516678668) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473693) (lf 6272631650169745866760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8560199054298754662412) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 8412697165899917639704) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1026922976736215098) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 1130511268944838682) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140957193) (lf 10201686040) (lf 828753600967917590) (lf 1140957193)) (node (lf 1387172460461703188) (lf 11543412780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778311) (lf 1035937872572366920) (lf 778311) (lf 778311)) (node (lf 17114783975) (lf 1103509463195516966) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 102258474123275) (lf 8781650062872800903194) (lf 84122774184073)) (node (lf 140200686117051) (lf 126458467762266) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 1117018059967381604) (lf 123710025195679) (lf 123710025195679)) (node (lf 1157564758855778496) (lf 1103509465611436106) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12819095707) (lf 123154362876000) (lf 8781541996272953114686) (lf 12819095707)) (node (lf 1026932878448541828) (lf 9372062976718496792620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726957799) (lf 1103492968776024076) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326247) (lf 7674737322161552801800) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 6051207673089068548108) (lf 548899)) (node (lf 2617548835) (lf 94568200896536) (lf 8781587038866296668234) (lf 2617548835)) (node (lf 4899528713) (lf 1117004865827602484) (lf 4899528713) (lf 4899528713)) (node (lf 8121032807) (lf 138001058529300) (lf 8121032807) (lf 8121032807))) (node (node (lf 614411) (lf 3457383) (lf 891794094777696276) (lf 614411)) (node (lf 103915460059277) (lf 8486276978811053899804) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1035933474257272896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 134703328296992) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 1116978477548142603) (lf 8781532967083465801750) (lf 10134659219)) (node (lf 1107986675349635222) (lf 105565599039546) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120868937) (lf 9150621000632472748108) (lf 8120868937) (lf 8120868937)) (node (lf 2056411) (lf 134703329247300) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 102263910383674) (lf 936849888569327652) (lf 120407060603027)) (node (lf 1153027620231151800) (lf 918828887084269612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 1130488177992351752) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244301) (lf 630578716770140168) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3547567) (lf 8191048000041778364428) (lf 1597603)) (node (lf 55528894275619) (lf 8264916047727113371672) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147913) (lf 125351439925300) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564976683) (lf 1103472078725873686) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552868493) (lf 3252619) (lf 7674755343157132083220) (lf 112711552868493)) (node (lf 4228243499) (lf 7527172387765978988572) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 1035933474525855808) (lf 5436448841) (lf 5436448841)) (node (lf 2007219) (lf 1103486373316771876) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 688139) (lf 765696601867157530) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 126456722931776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 126450951569492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1941693) (lf 1103490773108179006) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635340) (lf 109960223162440) (lf 7674737338654227218470) (lf 1279039888305635340)) (node (lf 14161600707) (lf 8412616112101741101100) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1130512367248523272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211543) (lf 7674521149379438624776) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 936849886958714892) (lf 10000375941)) (node (lf 1324114368627269638) (lf 8412616101106624823320) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 58829979607107) (lf 981886979388637242) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 1103503964563554326) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 747680004065984534) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 745555) (lf 8412697192288196706376) (lf 745555) (lf 745555)) (node (lf 2040053) (lf 1103486373450989606) (lf 2040053) (lf 2040053))) (node (node (lf 711652314142883974) (lf 837764097751072812) (lf 936849887898239002) (lf 711652314142883974)) (node (lf 1564735) (lf 13691076684) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1117012562409242714) (lf 14832738461) (lf 14832738461)) (node (lf 140203773386943) (lf 1130514570432561222) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 7114227723) (lf 999907981276201030) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9371927868729675431980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 693631316683603980) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 7231871349203642138632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 828744804740546580) (lf 9739988966106397196292)) (node (lf 102816082649251) (lf 9150593950447406153752) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 1144016568390074426) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 1130514567479771162) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 900803497418096664) (lf 8781415873493153955862) (lf 2214731785)) (node (lf 12416606375) (lf 126455380754476) (lf 12416606375) (lf 12416606375)) (node (lf 7986733127) (lf 1144024264971468872) (lf 7986733127) (lf 7986733127)) (node (lf 8121147497) (lf 1103486373719425066) (lf 8121147497) (lf 8121147497))) (node (node (lf 828746454143238280) (lf 5637570571) (lf 122058139484192) (lf 828746454143238280)) (node (lf 140200686117039) (lf 125359358771296) (lf 140200686117039) (lf 140200686117039)) (node (lf 123160269373598) (lf 1144040757645885542) (lf 123160269373598) (lf 123160269373598)) (node (lf 3219847) (lf 999913474338046032) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 1117015862219309152) (lf 8781695118660283990078) (lf 14966841503)) (node (lf 6912811079) (lf 105558753935412) (lf 6912811079) (lf 6912811079)) (node (lf 128108608413863) (lf 999876090942701580) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260715) (lf 8560226073697495678984) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7453160222693544607756) (lf 1204357)) (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (node (lf 7047028805) (lf 125351037141044) (lf 7047028805) (lf 7047028805)) (node (lf 8121032777) (lf 1130512368053829652) (lf 8121032777) (lf 8121032777))) (node (node (lf 1663115) (lf 3441003) (lf 6272631656766815633428) (lf 1663115)) (node (lf 846771849111306380) (lf 1116978477548339228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 134703730999328) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 11543085067) (lf 8560181045397803286550) (lf 10403111059)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 8120967193) (lf 1008926169741606996) (lf 8120967193) (lf 8120967193)) (node (lf 2105595) (lf 114361558278224) (lf 2105595) (lf 2105595))) (node (node (lf 6862900449933387776138) (lf 105558753935371) (lf 7674728330355460833316) (lf 6862900449933387776138)) (node (lf 1597507) (lf 94565113954348) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130493675550572552) (lf 7181475939) (lf 7181475939)) (node (lf 3211535) (lf 5534689829625983565832) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 882782497342226444) (lf 1409359877)) (node (lf 125905692565667) (lf 83569997676568) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 139646433312820) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288176133265261609034) (lf 1103475377260806166) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552966797) (lf 3449251) (lf 8560226080294565445652) (lf 112711552966797)) (node (lf 7449600047) (lf 8412616103305648078876) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1103492970386636836) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657363) (lf 15436144742) (lf 936833390257373210) (lf 86321931657363)) (node (lf 102816351084699) (lf 112163608428616) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 139646433312852) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 1130517868430622782) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103914386186389) (lf 1144024264971190283) (lf 7305793452179133595690) (lf 103914386186389)) (node (lf 8338874188302428700867) (lf 918828889097732140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304034852) (lf 1130517864806744072) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326231) (lf 6272586614173472079880) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 8560145011103226118156) (lf 13221666949)) (node (lf 1035923583015338118) (lf 918817892505059352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 8265123232001670463546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130534358420930582) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 3506559) (lf 936831191234117654) (lf 1433745)) (node (lf 3959840803) (lf 1116978477548781596) (lf 3959840803) (lf 3959840803)) (node (lf 6107586579) (lf 8412724213885960978504) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 1103490771497566246) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 94567060373548) (lf 7674737332057157451802) (lf 1677910037)) (node (lf 69823216705567) (lf 15033172052) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099197104318) (lf 1130525565549002822) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 999913478834339920) (lf 6375612447)) (node (lf 125907840344261) (lf 9150593961442522431532) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365607) (lf 1130493675819008012) (lf 61029808365607) (lf 61029808365607)) (node (lf 3326241) (lf 882806691161735176) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205143287027277830) (lf 3318163) (lf 8559964871516177481748) (lf 9740205143287027277830)) (node (lf 837764100167843978) (lf 94568469331996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531337228) (lf 8043681241621995257920) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17047609518) (lf 1130525562596212762) (lf 17047609518) (lf 17047609518))) (node (node (lf 5436088337) (lf 1026904286984699928) (lf 999900282413105174) (lf 5436088337)) (node (lf 12416508055) (lf 12482723892) (lf 12416508055) (lf 12416508055)) (node (lf 696393) (lf 112157300260940) (lf 696393) (lf 696393)) (node (lf 141303956185273) (lf 1103490771766001706) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165338640520) (lf 125351036878859) (lf 891820483057057824) (lf 101165338640520)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 137998776573974) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1071971068376105040) (lf 3293443) (lf 3293443))) (node (node (lf 18143888220177) (lf 136347495776267) (lf 8781541999571487998020) (lf 18143888220177)) (node (lf 1035937878814244998) (lf 1116998268757737524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 1130534357749841932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522861) (lf 6051198665889813790732) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p40191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c4238e639cc601ea9b6c0d707f21e849b5c8b7108d4da63f6887f10914d9e034806b1dc14d9610a8280a6c70bf479453618436094a97ac0990e2e4bd29afc6c50d720c5a9aec7170e2a15f29adc5e307f14d1696782c300660a02971c2c305013a4e04d92e29c874a547af4e0d9c1a4c7c97b82fb1c863bd2735c7b902a1390e95b82fb058e01c4392871f0e321c5404a839d07120c2c06e81d703ee07bc7218e931cd64d140ac815b010a014470b53599ce24a5473b535782224d1a9aac077000a05429a9c05324d14d4605482d50f2a200e4628802a667014404252d9813e03aa706c2fb1c1a0b1c95b933b25b2075c0fb81f303de4cca9a5d34b01ad4d1e99f80d6a68322dc3dc533381324ccc71c9341268d4d3e38a8b390cce2cf29a6c667145d4d0602c8071010a0564735c2b31c863a4c7358067022203f40a8934126971ee49a4c8b70f414d1e71c8e43268b36a403382b301f23a4c735934102c2044499fc7a3250a0542996c4350c094b6616387250e3e1c6438a92d8a6171a2c6df48098f022022792c1e103ca3962731c00907f138e604980951cd1383616387250e3e1c6438a8e0d26591ed646187b49c1b1c9439082c701324ccc15092b701ba075c0fb81f303de4cfc04a82b91e4a01c471c8e631d123b1c07e84b1268a4c2c0ac815b02c238346cf805701094d1604c81a90356030402b8e0ca617019c985534380ee4b8606b92e10f0d3c9695b82c701324ccc99f821903de07cc0fb81d70e4a1c84150828505f63c929a0ce431e52019c25880d69e4b026438b868b1c863c94033877725ea3c7299fc2fb1de91f1e45387c68eef0ae404a8717095618ec5e9826d0fe61ddc3cf80d701fa39842958ea8a67b1c94163871f0e321c54996533b8e4a1c7c38c871501ba4b6299cc66b17214cde38c871504c62ca43388b22a66b1c5457c8afd0ce22bda999c71904520a02949c38b25254cc63bd87e925cd4cbe157806925e34bc406b532d87120bec1ce52ffa5fe1f92995c1e102a14ca63128248a5270b549498250a64f230c3f2532580da0212991c8c50f854c7e39287210e320a94154809d05864c7a990c2a9263f088c140531d88da1c5c38a9295090e120c7b38f551f06102498d92e49087230c421531b894201ac0f280d70f3a1dcc42e855b09794c66462879ea62f1dcc98ac7d5041d4bc697887a4a6270834988c0d7261f4b843ea530d8e321c5c0d1c09b03454b7e96f81ad013237fa985c11101ae1e743cf87730eee1f543e1820f0ab60632984c1ef259d4c1e0ba8084a60b1eec45387eaa607054403b93018f6a4bfe4618786a5fb1f5c97dc8c50f594be62368458a5ef1c64126c09d04994bd62418466a5e7027c23552f184a24bbe3c087eca5db236444ec8cb11394bae3f680d70f021e92971c7190e2e4b8a126c2c304f90916122802104994ba604d92e2a5cf086c12852e58afa3e2a971c11f034d200616a80d710024b86461879ca5bf06a40d581ad1c5e37fc02b80c0a5bb1c5c25684a925b73d9c94a8f74915f01b404547838f0622ba96cc39d07114b5e39086c10d62014c02a85d2a4ab01cc92a52d5804600dc12152d380aa494a968c6e325971d243c2c8d50f0a231e463871ca56f4adc96552cf8e321c5c966c09b034d4b2e72f87170e2a13c47c592c983ee15f2913c6dd244d4ade17e8f30845b4adc40b422b845608b436640b5816a1272963c18503694b1636e92baa58722ec406c8cb10194af638e8589257a2322960c6ed0dae1dac18f8704906720cc1c752bf844e00e295ec8cb11014aee386874aa573235495bc8d7101549f6177880f8e3a49f44074865917e2192438c87111ae1f2a95ac7150dd21d6a959c8d710e14ac638c8343068a0ba413d52af8f9a4ab645f880e8b6700cc01a85b2a557155c95352a984620b1413d52a7816a0742952c3530e754a8e1618278a5430b0413d529f8e1a1d1c34888d511ae22a294ec01f006a0fa2112c22504464a4294dc3432522027411182c304f54a661b78342a52f0ed42315295813e0ed423552878c26186c68b47098ed21c227fbd2871fee10547f752938fca230c40043478e320d341a352918e320d1a947c0dd0aed49e693c8706a51b07d42bb528b8e2a1d9c944c3510e754a1e21284111fe54a1645387baa5070ffc940c5eb0bea1b322dfc6510da216fc93fc71d111a49f645f88cc844f089411386cca4f701cc1fe52798dd215d293bc0730e021bac2025275823a1392939c553093149c63b58708a4df1bac383526d806a052a935c553093949a6036843f0111499e36b8708a4cb1b5c3748704a4c71c5438c8c76a4c301b421e808888c7027c231525f8e3e1c8c2cc525d8b1a162c39d525b899e03742bc52599b7614ac6e2524f813e0ebc927525780e610b492ac3ad07fd494e036810708760222928c06d086a0ffa927c48108c5493621a83fca49710d426752498aae0d5439d52478aae1cea922c71108a61934921c52f24831c74438923f91ae231a91ec2c504f948ee1148278a4731c4432684530c8548de36786f90b7a48d645d888b9196222a919c5530e7548c636586bd03da07bc18a522f8e22114c29a522d823a48ae09381cea453131407552278df21d2445c922591ae2352911c12703414886388855b09ae14ba90fc65308f1487625b84bb1a19) (ReplayFast.packedGroup 6 0xa92425c82b109550361b0818b10521f2643f87c8a6fb4df406b540b80b20a4ca04c2230485501e3cf80d6a80b02749ee53e982ba4fa2a01c78b0419500617d8398a7ff017470253fd80ca03bc054807927f719dc3cb53f9822205429fbc4d70ab614c29fac09504d54fce9e880d6a7971b3c9e553f1a59e04640ea53d381361c9439187170e32007c02e805927a54f7638c93dca7df19fc75653ed91b220664658818a7d7019407b81db041a05449cdd3410fb1380e96781191d264e6c70193e982ce38d29f3c075279d4f96431882b0f354f8e03983fd875a0ff29f0c05d02914f7e2198402a7bb08a41608280a7b74f6c097813315954f6e534813714254f662bf8574a7af1be438e88bb119623229eac01f009e4f4e0ea81a4a7a3229c3d153cfa79e38d40b68d94a79f05940b18d9aa66703740729332a79b19fc72f53cb8dba1be2931c8d910e7232c4394c758cc6181a45ec8bf11791e963d280d698e339b47498e468e971c64592871517221c9438f874b06ae0d6459c8397063e0c745c78b119456146c5b2474b8e322c9438b8b710e2a2e4438586e50aca1d2c46c88cb10322c42637c6d505b20bba634c2811df12ebe38b871924c6319463a8c6918de31c42af86151f0d2e9e38a8719174e2fb41ac8baea7931b1435c831aa78f09c43fa88b70fd24f169b093c38bae19ea9e0c6e50ac21d2a9dfc2d905d94eee79d84ab1e8d4ee604d871904fe09f401980e9259d3a4e0f68e92a73b026c38b871927394eb604d87170e3200f401f8de71c324e7608c81bd03494e6e0b0815d1c112c4619982d916214b16165867e91ab235c46a92c48f5b1eb44628788a73339a431d8e76a4b349646cb4569830e15a473f5339855a0abc76853359e1613e478052d7895a12a49d14eb382064dea702c221048537667598e051baa06ac6ec4e05836206b47024eb39c1239840d78dda8fe31b543f846738ce6377e1658be98e2a19fa476cea103b639423f8c2d927391dee0eb8e8f03b2076c7348e931c8119ce33993ad256d1dde13680d726321fca3b9c8c30fe119ce38a8afc81174adc70686c10d7219cc5f4860f0116013c029931f25ee4cd412cceb31bbe378a045ce0d0d721b0499c8673256e4d14476877300d203f4159809701ae2fa430787a10ef61fa403687210e321c5c38a86b1010a022c06e80df0206041c1c4931f063e4bdc9cd862d087a174c2be82430066085498482590bc63c046f682870eed2fa603692b717d202140458107086e4e6a5f4d2b717d210dc21a939a97d34b5c011806d1c1a1c6438a86c10d72023406e80df07120ffc18f86330c0d1dce33992b717d21a2c3b94be980da4d1495b87230e421c5c5f48f63013e11ac2338023075e1274997c10301093d8e3458f6a97d3383435c86c10c1e01b495b8717020e0214046801d0046013c029843f263e3d8c5f4846b273123b638b8715094a12ac25884af0ee64b247af477380da1c5c94a8f6b020e10d40464673a6724adc9a282fd0ce61dcc25584af272d1dce95b934505fa4ce433980fd0ee6369404a93a48ee71c6404e82c3050200cc10a9309265e024c6cb467381fa1c64339809d058609f4140931f005200cc01b93090ee64edc04988ed02c238c23b9c717094a12ac258846b1ed63db4082867583ee03aa339c0fd00d21c549dd93b9094a12ac25793bd0ce61dcc3c393bf1ca20584517867514554efe38b9295272a393c01e816100ed4ef638b8f05252a3c029ddc09511da058472053b981fa01a4159871501ae1e743d087730ef61e1c3f493a51c82058403b8a2f1456001c3388252a74b086c9975339a68a4adc70687170e2a1b0435c93a527264ce475092950c1e3a742f18b890cce2e3299cc0690566025c25580d70f421dec3f493391d1e4ede04e82c30e320a0410a932ea67301a415987150c764ce49b053b58e2e119c9ca846d007a02aa9d9c06925ce095c2f18f00a76322dc3f453af9c82384c6d2815d02a14e669cc8ec0a75b199c57c4eb3851a0a1c75953a580da4e9404281070d163a929d2c7250e46007c027805300a24c2498f8ddb03a23a247048e61035e0a3453f478b8fb219de45b878a8ce701a415987150f3a1f9406b93610ce619dc5c853978e2e36ec94a8db6a71f01a49c7534585fa38349a293a51c7a4e5c0ed8e8ca68b1c640478093012a399476881ef26894e9607e8e8ca72f383471e8067256e4e9415980d70f421dec3dc8e8d02c64e5c9d5c06702a14ea631d8ee4a74f058410653a58e2e12ac25793a39dca4a547705397821604449cb53a18e2e1c5427c857d1dd94e7e08080d6a73b0bb41168332902f235c40b539b8d161a247be4f638bb6178c7b1539985060a1497b8f04a72f4c2473253958e2e027c94a84671bda120c7ad539381fa03e46cd53918e2a32dc3358cb89bbf0a146ef538f807e01da7abcee50bc63d5a9c6c8c50f294e2e38b8e651cee178c94a8e70a47f1ab438e923f11654e263c2874aa70f48944445385820a01640605383918a1fca9a4d3490fd14e06034936097d31c545f3866717d14dfe0ec81ad01ae02ac9bec79d11861e4a9bdc099009e03029bcc7190e2a31cc3338c70a6ef1c94391804f00a2074a9bac4ab095e3d5a3c0c7e50fda1dcc3c087871092398a9b9c77b26e31e8406b536f81ae1e743d087730ef6)) (q (ReplayFast.packedGroup 6 0x4bd498d8f82865f03e41d581f3283e382438b832f1dda3d0473f83a91e160cb439f84ab095e31a67218f6c8e7f0ea4785821b1c1239fc04981d701c2019438b80d70f3e1e8446288b70fe6211c138863b1eda4a542358f5f073e0ebc2f194231e9d0ea67048e7f0126075c07480e501c2019438b8719050200dc10a822308d63b1c7b68041095635fc06b85d70bc61e747af88c307fd0cbe07c83ab03e6075c03287250e2e1c5438f84b107320cbc39f809301ae1e8445b8847075231a47468ed91dca1d147524ded871a32a2634cded0e3e1c940f9839901d2038438b87150e32085463482810e8a3a3c7828ea5871a14ac6544ded8962075c636c06501264bc239fc71f0e4a0eac0f98399096238240eb80e901c21c5438c8e651cda39847348745071a0a044d8821526bd0cbe38f8725075607cc1cc84b11c12075c04a832f1cca39b4730821b071a4d7a1ffc78707fd0ea607480e100ca1c5c38c844d08d600dc1cf83af05023bf4768873f27790cbe25880f903ae019404980d70f46229c41387a1116e1fa4423879f118a213c3f9879d11861e4c1d581f301c21c5c36086b9065e4a54233846b0c1e11b41cf83a9075e12cc97a8c6d26b63a946f681ad27694d6e0498edd1bc2010c0d680aa9d4b01946c3c5e326c131b60328e8d1d3a3a6439fc5e328450ea60708717075607cc25881d700ca024c06b879f118a1fcc42787a3114e209c197846b073e4a543d088b7108e0ea47468ea51d3a104c9ad43a9a83e0eac38f87230b2a038438b81f30962075c032809301ae1e7c46287f3109e1e8c4538827065e119c23692950f3a230c42e87930e2a1c641d48745065a0d8c6398c6d040e16149da85e31dd10ea679f8f390b0a104c25e432f812612c40eb87170e161c5438c93cd1db231a46c38f3b0a5618ec632826d1ab2117422f832f0e7e0ea29e6c74526970cb41b34e4b8c7631921d5d41f269638240eb80e901c2019438c8e311c7a396404993ef28320eac7208281006e4fa472f82bd1c9603e46bf4e4b81ca175c2f184051c9d35fe975825287574d2c0748715279a4d2c71e82b5283e3964a0c93ef1c1238c40498d7f03ae019438b870b0e2a1c647258e510a5618ec6ac8c650e7e0cbc71a80f701ae1e7c46287f3109e09b422e845f0753196c1d483ab247d392e7048e310126075c07080650e2e4a542358e4f073e0ebc2f18e4b081e0fe442388b70f42035c07b8e34a83f1b1435c81f7282f07d418d53ef81d2038438c821504360a0472053cf8e2e12ac257941ea72303a433f53658c763be29afc2bd00ca03e406b87a1116e1fa412986650bae4e429a5d34b1c124d7c73043ff87fe101c03d48b5919622d4356535fa6be4d2c074871526ca0af49f7536580ca053c0eb807526ca1fb443f87bd279e4fe29afce8d2697505c9a5814f01d21c549af867f26895076032804100ed505e0a793c8a7d303a45f44c6981d2038438c8215043631a29e9c16101ee398a9d6c5d70d054d2e0b080f703ae398e15793029c131b1435c8e9303de0c6c73180e90e2a5014a1a8e8928563822744c095012e13e49de4e09a80a07bc0eb80651c123be474780f726963a2406b534ba80a03a438a82bf0cfe3c4a744ce63280a3a3c07b81ef282e3be2704ce6303de3a4c0eb80e100ca1c5c38c942726964fa40b08e952872382415b803d0232035c0d2879d0352230c3c980a905060a2c9e98e88a697509c73181ef03ae0194a0e8005275a054415b934aa83b509ca1a8e6303de075c07480e501c2019438b8719283a0694019810b02a21eec45387a301ae0adc15c825f1e8e180c27c8f38a84f03bca13541d80ea4e4c15681a9286a075c03280d7283a0a1ca1b541d9cc607bc74981d700ca1c5c36286b90e2a1e743d087a3118622dc45387870faa1ee403c8151021a50e4a0e820f0ac229cc18a83210a3a356aa1ccddb273a3822a13c1830e9603a438a80f701f63a946ed92f5284e3a829e9c22127a6090aa1bc0ef286a398c0f781d701ca019405493fd0f2a101c462879f01ae13e415b82b91e723d1c3018402a86b501473181f103de075c0328f411d523c2c07b8095056e50d406b94178f3a1e8446188b70faa1ee41c69416a86b07c407487170e2a50cc7b692951ebe12bc33f8f8aa86703a438a84a709563d7c7c594318c061a0aa17c03d007e37849ce8e10a85b0194021842300f14b5e38b92d6a85712c433f92dca8530afc78954278c764fbaa11c40f07f1398e74981f11cb250640f78e47284638f4a028e41056e38d407b81d700ca025406b87a3114e209c3d088b7108e1e7446187871cc6397c3a2838d06c950962eb825e9cc703a403287150d06180ca1285d71c9e397420c8e62a84b03a438a85f30d05508e0f78e930d8a1ae4127831aa6cb03a4070871925ce09449b28e8ea60701949aa887f0fda0944009800726054d56032878f0f7a4d52a10c4b125b94d269a48256a83f3a8494a8e9ca83b1f6c3dd81d701c2019438b871902c20544085855b034a06a4107541b914e209aa0bc1d701c2019438b871902c20544106810b282d4c3e06b930f0425506638b84a9095a394494a8e4ea82f06a40d253198032035c98c87748ff321fc3fc5415822e504aa08d4111d09504e03781f502ad50461968f12a81b078c049940c907b22dc41e540f8446) (q (ReplayFast.packedGroup 6 0xebc7a78043081e3dac7bc92f51bf203bc5f482ab05923bb4143821b04d601ec9b1c6770fe93dae049806501f612845f482ab05963d040f18f4c9e4b0d8c132809300ca1c547b68be905560b2416582c51dda3d0478580f90436078c76e8455278d3b76032871527d5390e24f8065074a390a723c0651c87104c1fc4795a6c63c921b1c0930e2e1c540f2852b17d2038c15582c905960b143ca83631df24f9c79d8467090211ac07c839f27863b721b1c79509662fa416282c90556038c29581e504ca024c38b8e43252a119c240846b073e391c07c80650e2a19ec2eb8edd06c63b8276ec065095a4dcc03288470fd20fe420793611db9391e29581e5012601949f793bd1dfa03bc01e84ad2849390e16282c9055601947828ee501f20d8a2b3c0f9095a1774723436384361c5433d85d704a635fc3f48567116e1fd4412826b05a20d8a3cacbe905960aac071852b0e2e1e549f38f3b1e7e119c23694288f2b2fa416482ab01c614ac0f280930e2e1c543ca8f6b252a119c235846d075e4f0c7215425881e3d36a1280d69c8707940498e431eb63d3407c84ad284f103c7044e4383ca024c03280fb094650a47218ee09ed7019438a8f6b1dca03ec251821b27d74f0c6bf479597d20b1429581e50f294cee38c809d050200a499d537f850e4b7299dc7250e421c6404e827d050203ac111943a9e3b01e40ac81568f2b4dfc9de4265830a06241328f1d26760b2c3ca8f40a677396419787150e321e547a0838907164d7c7544f1d830a061c0498065284e3c742598be905560b2c16292df1df20eac077803d050e4df4054531b805603aa78ed42701261c8c38b87211e3a027c233846b08da0ebc24e80a117d20aac16592df26364f9a78ed4270a5609940c48185065e1c5438c93eb1e760b2c1c4838b26be3a82132c2650f2a4d8c7a047958e2a0cb4a158f0a84cb509c1328ddf27cd0996a13852b031206140c3809300ca1c5c256933b1e3a12cc6ef92df1e7603bc01e809f08ce11ac236839f01561e5c3ca88b7118a1de43cf801904ca035a78ec52b284e1c8c38b87211e3a027c233846b08da0ebc24e80a117d20aac165942925bd4cee037832f1e3a027ca1c8ef905960bf499d80ea9e3b3cec17e8f1ca84f1c54196942728564f3aa1dc105055150e638c809d058a0a0401b871708d550de2eb8d7ea84f0cb40c3937f895a14ac04980650e2e1c54a1384b328623c1474793ef013e119c07b803d08da4dfca1ac2ab0cfd50c638a942b858a19faa13c4ad0a56024c39187170e421c64a13809f08ce11ac2368037075e127405082b128524fbc1628280a853024c98dc0fb08264c6aa13c0650e323a847828f6b01ee02749ee82c50502104c772822305763b0406b8041284b1e8433b807aa847390427c8f0aa83f37e497a8f78a83337fc97a8f82a5bf3d0479f8de70a564b7a9f7cf0b1bc63c1c29592f51e090cbe07c832e8f4f1e9c06b421d865a1c2c38a87190c7614ac296845718ee09bc138845b1b121d0410e53eb9cb214ac72853e99cbe12ac72853cd9e624f3296dc71725b54f9e38b8f391e824a542958f3aa79f4ef42958f0aa79b3be415c8f46a73311b42335375822e052a27bc4f7247d4dbe3a593991d094d3e31d845e95a71c5c38a87450a562b4a798c2b728513ca63d088b7108e0e7c01b8065081e50941fc4ec785f63ca210fc67710c1087610f821d0cb648fa74ec7152861115e15b832d002a005c0c8845704e13a6615b93cc865f03a438a867f065d391e20c8e0980ca4dba58bc0d70f46229c4138360865f2c5c75680651c120cbc58b8e0d280a3a9474a8e3903ae391c747863b279e035c3d088b7108e3a647638e609d334f3c07080650e2e19c4750929508d63a741cf83af07f2103c74c4ec7865a382419794051c72075c0328e6b81ae1e8c453882706cd391e3a58e8f065a1c645924b17865e501407480e10e4a1c5c38a871f0e4219fc70683991d4a2c5c735838d1e8e3be478a86891e8a391c01b822108d60a8479d863b15f1391e1978e091cda501471c81d701d20394032825f0bee0bfc79c8e47095e05849ab4e6b865e1c54074867f1c1a1c7c3928399280a3a94763934f065e501470494111d0a075c0328f3105fe0d8472f882502c2044445b8e6aa69f382419794051c72075c032934f01ae1e8c45388270f3a230c3ea871706ca0d84333874b194a0cb40c28ef5041a0bfc9f34ec79c120cbca028e3903ae01947368f47269e3b1c06b534f8e2a19a43368cb8962f1c54074867f05a22c5c9a78f46962f0b4438c8b1705a21c54074867f1c120cbca02934f28214d7e0b093ea9d8f1e8476388b71c8e1ee40b093f8a6b74dd47b384a71ee94d663ce80d6a5bf4bd479d52dd871a0cb45d14ec785fe3c52752c2ad05623be2197c0e90e2a19fc1974c45865a16146224e8d9c7239a4721c21b1afd1cfe38b84a9095a4d621d5c717095212b479d92951e710cbe1d581f3065e0ea61d482bd057e3b621d4cef305763d1a197c0f9075607cca0f8e0903ae03a407080650e320cbc7798e851d5a3d1c7c592dd0126035c3d088b70fd20ea47898281042a09421d4ce091d0a024c0eb806525ba035c3cf88c50fe61f0c06e80e10e2e0cb410d826b05064b7c0c5818f000a14ac7ba929508ce11ac7b3846d075e4dfc7aa8dff081e) (ReplayFast.packedGroup 6 0x24c0328191000a01ea9b9c1e31cd54d961d482b3256d4d261968b1ca68b1c5c38a8719065a1d146334f5f81ae3e1c3cf46358c7218d491f4e478afa391a725c7170e323d7c7858f8b252a0cb47258f6c8ad315f405780931f163c2c2b4931d1ed94cd69cd8212a63b0e949a74e4783c607947a048478f4222dc423879f118a1f0c7218e471ec63cea98dc2b525cd279638b809d26ca279296fc46d09994a4e0d68ad29f0f23144274467813e119a7bcc7170946127c6344f7180ca035c3ce88c30f0e01ec0038d7e9ed7178c6aa86671aa53d8e0f180af012600541d28191065a08727a7cddf0a5102be13280ae9e8f1c54a1a4ec78e2e4bca74ec7150e324de43358c769cd71a2c2944e09883a12f26bbc2c91d392ca61c68c46964b1e2c1094aab8e2a1e52413c065286d1e56164867e8d0b027c38b846b075e1c54197857908ce11341ab81830e4a1c8c38f93bd1dfa12842078f0725ea12fc6f181d11d1e0e640d6838d1555178610a8d7e8bbf129c10e446980ca1c647708f01013a0b14140821504a5099638b8715065e15f210ed4311e0902be38b8265015e087494a8f5f08d217842b48f410f2a3e2c2ef82b9095e024c032821b0bc635fa2b4c5e10126078c2b445e181de03eca0f45699f160ae438b92951ebe12bc04f806501ae1e7446187930d163de497a8c731bf111a613280af1f161c5c10e92951ebe12bc04f80931e164f7477682bd0bc603e42348f4103c615a438b92951c123d7a2b4c717252a3d7c20784131e9e493c7bc421d81f209940578f8b1eda12ac10e8f4108d23c2c31d85690bbf3b1c776456984ca02bc7c584691e16024c0c187150e322e449d28569164911a619780650e2a1c6404e93dd05864bdc776828107120a0c15e8363842a4a4a10ec265015e3e2c255809300ca078c15f80d70f3e23143e187f3109e0d8ca02821d1e150d8e13280af1f1612ac04981e300ca0afc06b879f118a1fcc77683631e1618ec196821b04e10d8e0578eed04ca3e2c255809303c6019415f80d70f46229c413852d1b121c2c34586891ef23e1c1b180df08d23d7c21984cb08da177c1b384ab01ae1e7c462884f0cce19ac22d80171afd177e342809303c60afc19583ff0bc2177c91f44698956024c0f182bf1aed0d8e197933a815f0994057846916520d8c07780fb1c1a4b7a1b1c0af04ca0d8c2348b290a520ae404f942103ca024c032871701ae1e7446187931c1a1a2c63992de96530cb438a87190aca2ca2639c28727322b72234c0f9015e0994234871706c64a54a1081e5012631cca10809303ca14a415c806501ae1e8445b87e91b0e3b649a28ed498e74e94770446984ca1ae438b8363252a1b0430780af03ca024c38a8719065a11a43a28c7288d311a407780fb283111a6779821b056e1c5c94a809f2842019406b879d0f3e230c46287870fe609ac7948287075e37fc243846889ef4c6c23540af84ca02bc27b94051c1a3be227bc265015e14a41b1809f28420794049871709ee39ac15582c308d64f9c76c83af0bc603e4a138f349cd713dc1b18717013e1c6474c4adb8cce19ac9bc818515b514a695b8f4689ef02bc38b8363252a3be499a8e4105fa3bd2057c363013e0994a1081e50126019439287170e4239ac155846708d611b401b8023073e0ebc0579405279e3bf4a148043081e03e49f780d701421e7415288c30f2620e405683d504b216d412340af86c6027c38b8e6b08d600dc155871909ee09fc07c828304ca1ae438b8363252a1b04307809f08d60ebc233942103ca024c03287150e32035c3ce88c30f0e3ca43a2852909664bd4639809300ca035c3ce88c30f26027c38b846708da061405793b51bc235de2f183fe8a531c8c38a87210e32127405f8d770e2a14a2794c0651ece3d54021840f00f513de1b1809f0e2e39ac233846d055609949e78f13285213dc07793ee9cd70d8c04f82652842079404980650e2e03e47358071280a4f3c79880d71ec6493c77e8f2908d53d8ea028f071eaf1a2c7894e6b84ca0d5c1d4871706c6027ca1081e50126019438c80d70f3a230c3c98e6b09ee3a66140803708d535de0c28c7398ee19946394add807a02b2294cae10cca2b7227bc74504ca508404981e506ae0ea403280d70f4222dc423879d11861e4c35c871706c64a54360860f013e14a438587150e324f3c6c18ed10bc635dc63981850656192427b93ef007a4e6405544f79c8e0e9c27b4e6b813e024c19787170e323c4c13e8281050600dc11184691d9a11b498e8041015a37fa1b1c52b04ca50840f2809306c63a647828e6b1e760b1c07c8ec09cd714ac74c8f0506c60aac1328f75284207940498065065a1d1407c8e6a9d330994a10809303ca0d8c15580650a5603e407193dd1dca3dd40738e9907fe175c2ed8f5727be3dc21ffd34901ad0d8e132852b1eea0ffc78282b928420794049806506c603e406b436384ca14ac7ba83ff1e0a0ae43d088b70fd20d8c79d8f251c1a3b921b1c7a3114e209c1b143ff84ca14ac7ba942103ca024c07c83fe9d834e94772436386c63dd21ffc0650e3202749ee82811dca00a401b821504460af476080d700821e746bf88c30bae0ffc7ab4e9984ca3a62792c06525cd3a662958f631ee90d8e0f28e9884cb024c032871704ca0d8c792809f252a50e42358f5f1e16)))) (q (q (ReplayFast.packedGroup 6 0x1c5c38c809b065e069c08c8e931c2639043e18ed0908f02bc73b8aab065e1c5c38a857d015e39945f482c51cd2086c2538097056203e40328715043a4faa3e1c15d271d1a16057936e8bbf39049af8e8e8ad33a4c18d44699d264f2222bc1e71cbe39441fec63b1c810eae4218786843b079c0f58e591d2639fa057c0f9015e08741fe8ddf043909961c68c42843b087419787170e2a09941d5826b8afa3d02132c265065a1c6405787171639099610e80af065e0994a10826b095e12ac9ae871718d109ae39287170e3e14a41cc8ead071a2cc2132c21d28623be413593bd09520994785426b895a177c3428f0a843b02bc10e826b07fb4adc38b871516ea199c5b8426b9bbe08761fe80af01260cbc03287171c8e0874a028ea501ae1e7c46287c30fe6213c22b84690ad209ac79f85291e724a5479d89e50c764d3c22e8015002e11b40c6826d03520a0c1438de7020a031a135cea51c8e024c38b8719065a26440c8818f108e004c08781a904d60a0c143828518c64d149ae8e4a8ad311a422b83fd1c8e024c032821d280a3a9406b879f118a213c3ce88c30f2602bc38b85691e7e14a498e8f3b013e4bd46398de68ad311a422b83fd1c8e024c032821d280a3a9406b879f118a213c3f987c3015e0cbc38b87150e320cb44c88191031e004c08781a904d60a0c1438285108e318c9a2856898c738bc6ff8ecd00ba3552423c7150e321c5c6338c650cce3e0a234c45707fa0874a028f131e0e3bd42348f010ace1a24787456780e210cc2fb840288d3087419794050e2e1c5417f857d2845115e555821d87fa391c057809300ca1c5c10e83a901ae1e7c3d088c5116e1f0c3f9884f0fd2159c22b84691e7e3ce476c8529252a3cec9b0934f0bae0e8c92b8f3488d302bc1fe83a91c8e024c38b8719065a31940c8801304d60a1c9ca8f2527523bca22bc56707fa391c0498065043a0ea406b879d11861e1c057832f0e2e115c79f8f391db23be4039929526763cec06f846924ae3cd40218c6288d3035c3cf88c5109e1b0435c85d70c0e35fc2198eb088af159c1fe8e470126019410e83a901ae1e8c453887d015e0cbc2348ef31dc23b441328ee91dda4cec3a284570ad511a62b38e470126019410e83a9015e1c5c38a884708d20ffc07385d71b0e19ac5ba4d878126019406b879d11861e1c7b3937918c701ec2038402908f159c10e80af0e4a1c5c38a871f1e2609947258745073237b47474469813a1c64234456787fa391c0498065043a0ea406b87a1116e1fa43cf88c50fe61f0c3ce88c30f0e02bc1f988470ace318c1968ed91b0e14a2631c6b90d82183c05780930e2e1c5438c8c6518ce26440c8818f18c6004c08781a90ce209ac7178f2905060a1c02f8dff1aab041406045678ace09942778eec8acf02bc1fe821d108e391c04980650752035c3d088b70fd20cbc6f0933b01be1ae436083f30c1e02bc38b87151ed602bc1fe884707e6024c03280d70f3e2314427879d11861e1c38b82651e523e2c92785671eea3e3c1d284391aa937861f993b31e2511a62348280908f1ae436083f30c1e1c5c38a8ee91ed63e0a10ece4701261c5410e82ad108e37849cd8ed89bc3024c03280d70f3e23143f987c3015e1c5c38c832d132206440c78013035209ac1418287050a3b746f0484787fa391c049821d055a1c549cd8ee8843b0874a188ef8843b211c723821d056250c49de8ed12732101c049806501ae1e7c462884f015e1c5433f867b01be209c758c4cb002e4be2723c1e303b23a5210ec21d1c8e0ab4057809300ca1c5c38c80d70f3e23143e187f31dfa3b6419689910322063c00981a904d60a0c14382851bc337849c28eb09dfb1e8445b87e900ca39ae38a93c49c8f0ff405787170e324d2479f421d815e024c03287170e2a211ca188f471df2078c06b93990f3e101c20788c51dfa1f0c427924f1ec619fc10e80df1aab1164636c46d0995211e1fe87191dd23c1c79f82bb013a0b1414081e308d3085463644578afe037c38b87151ab21b0435c84cf0cca10cc3038d5487fb0ff425082651ef10ff623493730d1611a41fe9405279a024c03280af108e39ac0f180d70f3e231442787f30f861e7446187870306115a1fec32f0e2e1c54723868b08d20ea4049806501ae1e744618787108e4e8c0398ef326f201ec203841d07fa3d529bcc00718d94b6e03292f088af4b6c789941108ae4de425b8458a7471a2c7b344699bbe2aac19787170e2a391c049871508d23b64a1882af27363be2234c09300ca211c15880d70f3e231442787c30f3a230c3c380af0e2e1c5433d8469065a4de40c88015002612dc4138459274511a638a88470cf6175c33f82c50126019406b87a1116e1fa423493990be210a4787539b84363d5e413867a908f211c7ab93738d164ada7abc32f0e2e1c54723884726e650147ab5373908e024c03283a927364dcc06b539b8752104c3ce87a1118622dc3c387e90d160194779807b000e0942423c715258a2aac19787170e2a391c209809300ca211c15680d70f3a1e7c3d088c3118a22dc3c387c30fd24de419692e71db1211e42382b1055e3b62423c4130126019438a80d7273250e416293ad108d4e6604987151da24f0c7b84f57a79a104c049806501ae1e743cf88c3118a1e1c3e18f5726f20cb47355379815e) (q (ReplayFast.packedGroup 6 0x18d638b87150f7215f4104456b8afe040c027806d0422084c0d48159018612fc04342098e3e1c941cc87c304121ec405787170e2a37346cd92591b8a0e34293c7451951082638f872507321c8c38a81d104fa039c06f85270c6a0e34104856b00d226bc3a28eec8c6b1c9439181d10a4e3ab47548ad30c6a3764028930684131c5c38587150e320e342b584ab041236246fc832f835a2ab45508ab5065e2ac22b5c7171f1637fc29581ad1559149e0578dcd1b36149c6e2427d813a1c943908719264209f2104c2b103c6024c38b86c50d721c5429587450c6a32a418d817314e6082c104856b01ae4f4443e4847815e1c646e68da51b3618ec1968b288f8750c438a93910f851f9621a80888f871ee4782832d0e4a1c5c38a871f07323a841c6857d0e2e1c646218715189215947b647b98e2e1c542be826488ab078c04987171bc63a3c0d680f3071a08445588aad0fb611549f947418f46035a132c71f0e4a0e6413287410f63013c03686c50d7218d418d877b82e64cba3a0c7250e461c8438c82a503a21d04196877b0a563aa49bf8df88ef71c5c38c8c43174a0e341438dda8e831c5c6f18e8f1e1606b41c6852b1559099605787170e3236946cd9259065a099231ac6c50d720c4a2efc49f273d15a638f87230b2a1c5c7478f0b1e0e0e342958585193d149e9498d8c843b14ac9a2821c88d716642ba4457a6fa02b21b1c04f01110cbe195852d0e8218d2194c7430652149a10ecf8b0e461c7c2ca821d1f0509ae31d8e9c843b1c5c38c832d268a317c2c28eac834f02bc6cd80ff1b7d03460b780848197013c99740af843a15a419787170e32069c04f884f034e027c10e80af0e2e1c640658e6905863a62065c0af1cca1c5c0d392951ce2113413580d30196034410e874b00ca1b0435c846b256e183c9c5933715ee4d8498f878125ea104c73e41a7843a0cbc38b871906c6026c0d3803325c60d8c749821d08ae177c95b4685914e1ec22efc26b015e1d2c3bd863b11d9115e10e832f0e2e1c5438c82cb07120e2c2be87170e32026c19781a702164c340d48e9304d6115c9af81e91d51115e71a81df1cb10d8e13580cb01a20874057832f00ca1c5438c8e6508ae027497b82c305020a0c1b1838888af087438a92c50d0909ae10e80f904d62aac706426b84d6027c19787170e32213c1358717252a087405780650d821ae47328e71055e115c95b860f095e178c7468941276d09ae10e826b0ad30cbc99e426b81f20cbc38b871904d60aac2b4809b034e00cc14093388ad302bc1578e6484d709ac10e80af0e9611ac33492b688d7377c10e426b84d6087423582c30ad2025404b8f048ad302bc3a5821d04d611ac16182cb256e019406b879d11861e1c3e1863b1d8111ae38b871901360cbc0d3810b00664c340d48e93043a019438a838905020e2c70185df012a035c3ce87a1118622dc3ea87b9041a054471a426b843a0d5c0578e771cca09ac2558f4e84d702bc73b8097043a019406b93b70f424cc4734421d815e0cbc38b8719043a39b404d81a7006a09ac2358f3a84d702bc10e874b04d63b64a028ef90c762aac294426b815e0874638826b03b63a52135c21d015e31c473687170e32026c19781a7023238640ae80f9271e1e1c461879d055e025c032871501ae12a4135421d815e0cbc38b8715043a15a403894051d4a2aac4c88717252a027c057832f0e321f944278e708fcb1c5c04f832f0e321f94423884f834e00d42354847815e0cbc38b87151c6213e42be8e7e8fcb02bc19780651d2638e474280f9095e035c3ce88c30f0e3b1c01a83af1cde010c2078f1c8ad31c5c057832f0e2a26441588717043a4a5404f80af065e1c642b48e711dc203e474981a70232319a2b4c21d0d8a1ae42b482b108ae113405780651d0a39949c584af01f23b1c1d78e6f081e3dc43c0800f04a5115e38b9295015e0cbc032871528723b1c01a83af259e39bc7388e651cd2010c20780f900f61e1c46187e527890876057874b043a211ca0286851d26115c10e8847280a1a1438b871901360cbc0d38119021603e47498f3100ca1c544278e511c423c140ae809513ca035ca108c638afa3db24f2c065267d213e10e8847280a1a1438b871901360cbc0d38119021603e47498f3100ca1c5404b884f01ae12a425592e4909f02bc3a5940507fa019403a87a1116e1ee4427863b275d213e3ce88c30f0e0194717803f02ba01da423c21d075211a4057832f1d0a39dc73280970956279407c80af0e96019433283fe904f0e3410643fd87fa397a10ecaab18c60cbc38b87150afa087404d8e93065e03e438b8719034e04645f482c5056201944138ed1285e38f47088eed012a057496b9342904f211c10e809b1d260cbc07c87170e32069c013811917d20b1401a82b1109e319c202882718d1319e7278c671c3d209e10d809500ca175c413936109521fb472c8e2710fe05749aa484f9c26319c720421d856202bc19787170e2a39dc732857d015e50c4734821b012e03e438a821d1cfe1cfc7ab45278a4e48fa423caab108e3a4c63180f90e2e1c6404d832f034e04641588be9058a213c7728c699ca23884633c15d2605318e057832f13cb1c5c38a89918afa0872427c4a7012e0ac41978e9300ca035c3ce87a1118622dc3c387e90f863c949d08e3c8f87) (ReplayFast.packedGroup 6 0x100a4d7c0af272d269e1da927a9323041c9a948ed815e373243ec0af1b89214e0578dbe909f02bc6dd4847815e36da414c0af1b61200e0578da48fe702bc6d147ed815e367a3f4c0af1b351f960578d948f9302bc6c647c1815e365a3ddc0af1b591ee60578dc88f471d9439d47a18cba1cea3cfc16d041d1e76a0180768ef70a0c121474b8126043c0d5818a8e7f123426541cd81f24e3a0e5c1cd0e72072a358c661054118f615880fd071a0b5231bc04f00de1dea2f0c8030fe5177e33084928ad3078c03493f888ab015c0a1440580e610121fed355073721fc41443938f921fb21b3c2bb03c60cb497383670fd222dc412432f87361cb41c9432983ce4c0a135c74b0e2e1c541358e9d0e2a061456d8ae084d735643358d5282a320ac42940d180a20342065c8c30f81021606580850d8a1ae4749831481af0244079828d008e02a2042c0cb030602bc22a808518e236b42f080d703e213c47a040d78196060c6388e951c32056c79d80af1b5a0cbc0ed8067280a3a9403887250e464c340d481d50bbe040c79f8089086a13d479c408581963a4c0428e5101ae07c42788f6c81af3a4c72884f126ba3db2042c455280a3a9438f87250732032c19485e1010a056413583fd03e2054406b84f11d51035e0f380fd071a035a0a8c4a92865035e033809701361c5c38c80d7034a06a498940d780ce025c08581510f76229c3d180fd01ad0ff6065871f0e4a0e64a028ea5065202140ac826b065e01c404d8723261a075408180890ad20ff4278935d1d5115a603880eb059215a421a935a87fb032c98681a90e3e1c941cc94051d4a0ca4042815904d6079c033809701fa0e34989426b812e5014752871f0e4a0e640658e931c6a0e341fe826b094e4fa46bb8e4e87fb501403589a71c9e35dc1fe4329812e3a4c05793931b2a366c03381e7071a0ca46c8810d02b618dc0f88dc509524d1a31bc0af1d26365403380970e2e1c5498681a9041a1f6c45387a301ae12a42be8dc4865302bc6d28d7d0e4a1c5c38587150e421c649ce81191b1a0a949678287174e2eb40f88bb1174618dc31e83291b89177e07e80970bbe161c98b879c84d73a4c71a81dd01fa0e3406b879d11861f54109820d0b0606a472c81f126190216197806d0e4a1c8c042932f01ba09aa2f0c11902ea4ccc967456b821a056c0a84529806a0fba234c0af1b51115623480ca865f014404d87250e461c5c38c93d484d70754986421d80ce01a471e40cb8196501410e8aab26dd096601b83ee843b032ca028071015e1c94390821d1b5a3cec77c8aab0a5218ec1358107065e02240288053009e4ddc15082591bb22a62197c529015e36b421f88ec84d708740658aab109d087638f87250732032ca0287150e3208747508f05071a0cb46248c471556199c7ba421d8e3e1c941cc80cb00e2178439f821d020e0cbc196879f0fca032c38f87250732178439f821d065e0cb43cf826b01321784196879f020e501403887250d621c5c36086b90e2a1c849298089087e18142e684550a4e0a8406284bf0ae9149e110824888ab1ae438f86b10e020cb439187b90b262ebc31d838d1d5909ae39294050e420a94196810700e21ac436086b924a6022421f86050b9a0d8c13587250e420a9438c8ead04b24b721b1c221048d0cbe083871f0e4a0e64a028ea500e23c4c747838d08aa10d41b18e8f1b061c9439187170e161c5438c81d1065e378a22ad4051d1e0e342938f0b01fa12ac0f18e390e2e1c54780806b01ae1e7446187d508aa02642b5857488ab3a3c035838d0a4e3c2c39287230e2e1c540e893d908a9149e38b87150a56149a2b4c49f09563e0a10ec0cb0e7e0872235c0dd0af90876a02871f0e4a0e6410e87230e2e1c54235421d8ad208741968ea9071a1ee23cfc7230e2e1c8438c8051009e4ddc02a8dd909362a94553845315451cfe55580ca8bc350145558846841312a42558f8a8197082473280691cee025c73682b10e961c6473081dd071a03f406587a126de3a1404e84ab10020a0c33285e104fd18d604e923c81970824736871f0e4a0e6473282b11cc203f473b809703ba01a473f873f01ae1e7446187d5071a02bc6cb80cb0c6a4dbc742809d10fa1a24741463580d21c5433f867b058a175c74640cb9cfe398407e80af1b2e01b473b874b0e461c5c38f87211cfa16542c28c9f0426114c0ac8c8b01961262104c2091e76024c74a81d90c6a4eec4c88f151d2a03f476c8069055e035c3cf88c50fe614a40578dad00da213c083843f135e022477c801d10f926be15780af1b5a01b43928723043618ec1368283050a0a1c75c8de700a64dec9978175039d264629488ed8d123d1243ec10700da1c943908719087e4d4c0448021009e0aa413f484f8a521a2c79f46359db21e8431a47c3858a1a0a3d8c06d00a602223d0c71527224d7231ace9503b2024c7a084a9286203f403482af01ae1e8445b87e91df20abc0348e6a8a5b14b491f4265815e4c2a104c7c305621c9436286b90e3e0e6431a82091dca3a84034838d01fa1ec4a0b8f6c841318d436286b9282e082413247b98e2e1c646218c470a5618ec7c546358e3e1c941cc87c305621c5c38a86351dca3a84034838d01fa318c3d8cea11eea078c04987170e2a1c64a10874501ae32a4624879d030a230c3ea85830421))) (q (ReplayFast.packedGroup 6 0x41be329847aa0c716b42d580389fef0d3439d4f8b826e06e27c1c4b30b1d3de644c87a89eeb205c3e54f6d918e0b6440b83369ed7215c43b4f6385b20cda7abc22304f53d1e04b80911e8d3d5604b80951e7d3d3e45e889e9e8f12e423d4f418126024410381b69e7f167c3224f3b89aa14d279cc8570f9d3cd6034884926d64bbc9b8800f04a53cc604b84ab10993ca600f82429c6b083471a80a89e4b016c0614f1d88ce4bcc1d7926a9e2b01741244f13874a1064787c3f9075601ea783c04500ce03c477e856b1e031ed43c94efd836202a21b0c2b1071a0d8277cc6d904913bd602180f9084601ea58bc2b1071a2c5a779c0f308e601240564eed8aaa0752774c043081e0fe41d580789dcb15342a981a1003e030a770c04f01853b7604d856d01d6009c0d04ed983da047c0cf4ed18cc2126a760c53d13c9165e06f867e8b23165c39585909d7302a471a820e9d6301549304ead871a07743ce4ea981ea012423b80ac9d4b067c0d181270a853a8602b81489d3b010403d4e998a4a15da74ac0350236047420285f98bf217fc36643b987720edc3664e8fa5fe094a746c3b307d13a0e21784009cff128c4264e7d80de07cc0754e6f8db209126cdc05d1b36229a736c0791cd74fec0554dc980a23722730c3891ca30d3c7284e5f8afe15da72cc2b926e1062e19681e30315394617192909c9f0db40754e4b83ee38ba71ec587097938e601a927a9c6b4e343eb4e3187660fb2717c2cb01d5389e3d787969c4307cc6344e1f884e161c03f878b041d38663ab8dd89b2319dc3d78d9100f1384e16c83309c2311dc0554e09820e49a2701d0630bba41ba6ffc587041d36a62e48da89bf321e42974deda6822ec2247c29d05361cea0e4c1050392123c0614de7902e231a09cc7f10271378642693149bb716e411e4dd985961a026e6c4e90275089611282429b9305d49924dc5875a10126dfc7570af936ee03d92ff188536de33b807a9b63014c99242a387420fe214fc2a30e6e0a7a6d6c651110936a61d6842f07d9369642e84bc9b474ec41284d9fa56614ba6cdc0330295365e082848d018936561d683ec9b2313fc09d4d8da6c601ea6c4c71d1b0f20d41c743b387660ec43664d8383ca21326bfc07726022ec26bec76324c935de3c287469aab01449924c8ba666055a623c0f3008e0a346234c73886e1ec2638c859119131a608b815698cf05845d84319850618f2188c3110d7e0c62631d36907f1317e0b28bb09893008c9364c4781224d4222bc09108ad2b760348d7e87ff01a41ff48d78e1a4e22469c07325051e06035878086cf01a41b348d181f63822467c097269d233604893fc91971c3491348c58dae49da461c6d724f122fe3088ff6916f1c6494d456b83b615aa459c1db27a522c60488adc8fe31c4c3f848a780ba090a450c719253101ee032807a80ef019403b407d80ca01f203cc06500f101fe032807e8c871c3c32146458e1e1912320c70f0c8118fe387863e8a6f1c4429b45338e2214ca297c7110a5d062e049818a84a301a412840ad812202b2136c09504d90636049818c8323024c0c843f980d60fe2054c0910151116e04b845a831f024c0c7425580d20952129c06904a5095e034825688b3025c22c445d812e1172055c0910155226e25c921e85e31b5417842ef8daa0bba179c6d505e513ae36984ea85db1b541764271812a09c222fc09708bd1be636786f88e8f1c343a343318e260cc229ac7110a6914c63888530866f1c4c19b43358e260cd2199c71306651d2638687488e9b1c343a6426f812a09ba2ddc6d10b7516f636885bc81a301bc0684115917e045244ac8bf1129223645f888c910b232c4594779916e1de23f1c8b70fc51ebe45b87ae909b230c9ac477191861dc241bc8c3109920d641b8834904320dc4104815906e20523ffc8370ffd1f4e41b87d2910722144414879910a21e2434c88510d1216644288588fa322143e848999162228244bc8b1112d215e4588856911f22c444746ad91ae1ab2431c8d7113520ae4158862908320ac420487f90fe2262437c8a710dd1f6e45387da8eeb23143ba483b918a20ea3f0c8c50fc11c76469871c9193234438e48b391921c723d4c8cf0e391dfe466871c8d5b22cc35641158f52045200cc77f00311df63be80188ef31de400c47758eea00623b8c77100311e7607b80650f39310e034931a97630444033932a8e9707643a54baf8206013c9924ba78daa4efa5d1c71127ed2ca638693c095c302749544adb813a4a82569c09d25451c2636b8708956b1b5c9374ab18dae49c2553c06124c12a8e039924c9543041c92540c981320322062c0990189173e36c85ce88cb027c232425f80e2097a140c09d050109e604e827884f7027413d4a73813a48ea13fc09d04fd1d8638a87608ebf1c543af475b8e2a1d6a1a1c71906851d6638a87588ebb1c543ae47018dae1c022a2c7170a89151e38b85468a931c5c2a445438e2e150a043c06d010d0236036808c8187026406140c181320302063c099018d055e03781568b9b1b642e645d58db217522e8c6d90ba1174e36c85d2811301b404447038dae1c0a383c6d70e0d1c1636b870486931c641a443458e320d121a0c7190681279604d92228343026c0d0419f8136067a0d2c09b0349152e38b854a880301cc200440380e6) (q (ReplayFast.packedGroup 6 0x3e747e7891c914f01bc036840b09ea3eca407c95f004e006c0149489114e3be4407925c84f324ec7d38ff112be101c24594b324ba09e4013801b0052229c407c355029509e67d3893b1fe2122c20394b312be4974013801b04f20d3c0a54279891a09e47d384072966122c49d8ff112be4974013801b02960d5440749698dd21c024afc0e526b9255e0b181db042509e6073806d00520a0c13c89539f9e3e641428f9a901f257c4ab895312d21b4c3898c6f0c92203a7e7c287051a3f3aa59c02b00361b641f644898056006c24483e8a963122c26554838de2520aa56c69f05dd52560398071292a46da7d3c06d00e652b47d3806f20f605e40b294af89fe23eaa3cc40728f152b620b806d00de13d47cf54ab8b3e192c2de54a98b52173aa53c6330c6216a42e954a585764c0a306c5c91e29182630686bb0c1151ee2e4947a9c4f06c47135041a94a44f40d79040a94b06c40d59030a94701cc03790dd02ba425aa50c6dd0e8d527e33080bf093952761d284589f4320341764f959f2a3e8c7c881ad1f413e567ca8f97035e3ef27cac1b103563e52713c0ab1c4e04ea787c017000e3c3aa4dc04300f252661ea883b0f114a2e32f928aa8231bb418f9410a92f197c39d4ee987423ba2a4ac07300e201b420884271fb124ee49d84fd1269524e9f382ec9fe301cc037806d1f7213d47f854918c520922849c15b1f5d41de849816102ce41da849d09302ba4362a47d1d70bc64792a46c66b0e8d522e41a88e0a913006c014865d0cc2092a983c355260d521e1b7834b073152162a8873aa90701c4037837f05c60c6aa40c65f0ba951fe039807128fb16a4305547b803600a4124547981b6133a1b0c1dd06c11e063c08252a8ef0a0413d947585c651ce1a68342a8e3085ca37c2bd04a551b61fc80d504a536de25e8db710c151ae0278103010d214624f846f08b20f4c41e8850a8d317dc9c55467890e51961d78462a8c71bc43ad5461856603cc9b8545f8a7a4b32923c34f248d51762958190a8b70ef436654598a7e4a5aa2bc05f07dd51560818088a8a701742e9545186aa074477681192599513e1de8464a89b1ea444c863ea897226443b530d86964c32a24c07104be00bc075544790e206daa22c71906961ceaa21c6ef0eb14a263b69288a8831014223543f80a222baa1ec6a905e150ee2cf85baa86f15542ca53c78de20dd49e3542f8c92157ca1786a70d3a50d631f9433a5da1d1aa18c7151bb24adaa17c55f0c924c5463854298e6e1cd40e881cf00ae0312a01c5a92805509e3d4885708fd509632886670b3e4a6431f4c718abe14ba44dcc711135508e33285a30c7d507e1aa8661017e0a92a0cc3db07c600e2294c01f0a514f6636a93d8a82f468c8d5863b236522b644688aca8231dac3814e8f9d1e01eaa01c6250b99260e1ab875a9233260c09b8918a7fb027c04d85510a8d406e9fe902108de406a9fec47108e6444a9fcc3a526314fde25f8598a7e748943a453ef813200b400e809b0292074a9f5c55709314fa62de93e7911e20429efc35327414f7684781ad1ffd4a6e94d871ca7b3203c5d353d588a618fa9e9c4530a5d4f463118248a79f114c32253cd803a00bc12153c9807a01da9e3c7670eb94f162f486cca78712cc9e0c7a90f061a429dfc89910394ef63d4888f0b754eee44c86409e27129c78953b7803a00bc12453b59ef219029d9c71311094e5e3899396a75f194c46453ad899e12629d4c2d924f94e962af8530a74700f403c93fb11614e8604c809b0aaa074281ac1b1035640d29cfc7830f514e76160822904bd4e6e98093aaa7332d845a783c916814b46386864f0ce24b429cbc64f04c6231c40b8330845f08bc11886cca72b1cb4393871f05d24e4e366823125214e3e04a82ad0f494e2e110825ea7134a0c1aa80c2a70b15ec9bfc0dd09993a0e1d68e82a6fb025c254884ca6f70aec0f59370a30716042c39182a6f307bc19e819ea6ef1b8c3a45373844609e2973c65125cd235646a88b8a6df13542985235a46a1be29b4d34501d6026c948536388e211bc8044f4f9e9e19029b0c1651ff14d6e9318530a6b300f49a9c47101554d462958458a69f18ec22d5349a7f602a26e6c04b1b994d1604e82c301d51eb621084e90f5a01e299fc10d02223fea3d6c7ad02754cf624884cca6770494966533980c24cde2e48248a667018401c428b84320a2c9fa53318b5e4cbe37986cca657037c3ab867e8bc30ab416a85e127e94c861568219050a09b298ec4af0bb20fe2569c33d15a54c6e320931786ae09841a0531590f2237c43b88990cce18fc989c69b0e8d20c69568830a61b0da4985c2e306814c1e2ab80bf03a94be6589861b16194b9e2ce85bc829b1dac39d4147829a007c0a352e58cce1d22971c6290dda1c0296ec651118d4b5e44c9258a5531b4c3d452a3820a1332950c3b508014a6e3e981b8a53316ec949c88d113d0fc636a87a887cf0f9c01183f0a50704140625279875e0fa293bc869119149c63258f548a6f159429b52598c924962937c359066949b63298f46a4d3193c46388630c8549963d488990c89498636385cf0b9a01841d883e89037206c9568c6ea4b3199c32152538aa248fa926c7d11191492e4318854a47f06642a2523d8b5a00e291dc55f0a65489e1618388a44720ec42f521f8972) (ReplayFast.packedGroup 6 0x1ca4500899512c30dbc1cc495d8e6a1ca42c9428f84720a3a321c6470ffa257436a8729012e02544b38f550c864964a1186450cc6250435389c7288625842ac870f0f52491442b89e11e8e15b44f649618e52510c2ac870f0c8e197c3d4924510ae25847a3856d12c9271e4b6865f13f9259e323870f0daa3de24aec70f0daa025c04a9269012e024434589338f52215c23d47fd8daa1ca43238097012a1ff432f865d139225743878f790c864964a1186450cc6272c4a086a90dde1d6c1ab82d1133a4e5c9ae47fd8ffa1b543948647138e19844b389fb0e1e0b444d28f790e1e024c04b80950c864964a1186450cc627f44a086a9118e1bbc40b875b066e0dbc4c947fd8ffa247c33089328ffb191c04a809104720a3c3fe92ad0ffe1b5417686a50e394e061718312a6bb262c1b789caa69312cc2cc52eb86de1d6a961c37528c5488e274813ca3f700cc00f8248a3730d0c1a4834d15c146de0b094a4a2ff03e43c0515d8d960c5a702c0531c09031e08280c6a2b70a1431e4f0f858a19f23c0cf0f0f0145363b2875ca28f01740a551418c92194c3288d10a23319545e450eb8dce1b843728d789adb18748754cf78c3a186430f8d6c99e74464679866519ed4466335866719dd443e37985a90c092d2630b8b48a1e32d1c875c61f170943361e683cb167d41ee309861d0c3633c2833cced0c2e33a27dbc03d1f6d4186093945e9c5f01b40818e2ea0b7085c15d82509dc3040c770504b80a2045c0b78144848f088c123501d8d9a0ecc7f9c5b100713fc61d1846f08b13f862f8840095b708a456d4fb781de4d2403b4fb394fe2a3c11c8a809f270d4c4d5c767072d23c625083a1083611dc02480f50a0614241e992230979239e28185090a1e34b239fc8af004649ea244c6570b75018e2f1946e805700ac03189ab082e01bc03684070822102c20a8fb71f663eec244873f1f2651e447384ef1f71239e037806d1b261f94095925d02f23eaca3d816903623eb4473828d06aa23c27efc55703a922fe0d888be9f9f1e5c3f1823c9f6b1f9c1284fafa5de094a7d3c53f03413e7612185d29f374fd43fc938e9f3306c471ac0f11c69398e3c3932704ad26ae27a80628e7f036c39f491d8902132a475c48107d122fe14680a88723079ca52433988463d22031c02b1356018c09594a300da0a6e037817911d50a5e328871c80c7018c4d5802b02ce03dc039806f052e446c0ed806f00e6446c0388e63236d0a5e21389aa839b4e340544063880e039c07280db00e601bc03181db03b207740ef90fb219a441c88e81cd117e0e4419c83890ada133a0e6c06303b601bc03981df223a39344d5802b02ce01b4423812b080e51e492e858b052e05e448e81d511cd018e20380db099e26ac015829b0fb23e64031867702ce03dc01f807300e201bc0e690f1021a36420e6c16703993e664d5802b02ce03dc01f87d90cee1f5c9c6840701b63e6c7cc8c6d01553e6603980711f313e6e0b3807300e206c47ccc1cd20950a6e2bf89ab0056059c07b80e500e6009c1078213035206c40319041033e0a5c19c838d20b50a5e039802b1356018c0d88407052e12242109060852f01bc039901d1bd601b4423925d09e2419a031c1a900e601b442380db00de006c061848d0906124403184211e92443c92e84f123f5018e06d81a9003603040d5816701ee00fc072807300e201bc0318027052e0a6c1a6819f22ba45048a6915b228e43341d1941d021a3e643c44e278362389a7ccc09504361dd2713c0f1015536ce3d787c4935700ac036807300de3ed47e5815b025605e4a57495f808a03c4713491d81b6124426548e5851a02b246ac5a90b99179633585e4917f039401392cd0c1b0d3c0d04329902a0bca13cc2791fc210848e64279882e102c7ef402b80560ca43068278914f085c128460d80e601bc20b842709e2446a194c329082e00ac039807100de183427890f08c1b00ac194840701b601cc03780630052229c83d8421085603e4157910f223e183426590eb21ba1204020816d03be446403b937d0f0d229e1948165055e0ca407c802b03d24c0a25ac6f925860bba194c02b04f301cc037806d09de13c47da402b84f2105c01540af84362b72015c93b04f20ca42038073015e1084213802b23f1122e15a93808913036ca5840af84f2108403980af22fe01cc037910f00e222cc8da40af81b6101c265893b1f4e09e4244858b065202bca59848b0e7612d44538355123a0b4449348a79f4e009c00d814a8b1b0b444d544b5804e006c1a9814a89130ca420380730842109c8fd920d0912164a194c41700e601c419491b90b1a5252194c2af096a03e4215816506521da43b2894f101e252225ac07300de4474213858d223509e649d8fa7080e01cc037806d005209e445f88a7292a3fbc7da8ff308363fa43068fd3042e00ac3b687650ed23f2c07f88e5096a2352472c06d00e636cc4a789490d16232a46ac2af03b6018c1c6825111ca4baa453c06d00de104427a8fb6901f23549e5402b8b3200ac00d855307d109e6039806f00da09e47f084f51f5d09e620380db099624ec7d38ff104f2203a1fac2af042e0a3422b80ad07ea1e5c9d88252901f203c203807300de01b44538fb51f963fa40b1841f1fe6257ca53832111d5257e036807301ce00a4330849104f6))))) (q (q (q (ReplayFast.packedGroup 6 0x192c91a943aaa8b547c9769544aaa7359c9108d5695d308e457440b58aae02d2aa8c6d31109553e93f943aa9931c343698bd329922f72a5bc5ad296d55366ab85131a89552e36985132999491e38c9246aa9301841f655478c9e2322aa2c6710dc61d1aaa1c51317b955060c18344aa7f08e4a83523f8d5e1acc3024dd78e6a48fc6eb49c786de271aa9ec261261954ee171930d06d21bb418f8adb062554e61be9344aa6f15843a3553583360e0c2a286bd0eb948f62ea85cf07ca48f2a99c5071a514f9e9f382f2aa63158446b552f869e153c0cc85450d8e1b2c45b85d3090e0742a96c6c9116d54ae17195298de60c5aa93c4fd1acd549698b8748aa471ba43ac46158dbe1852a90c6d50e1a221445d93cb0c2211024b3c551069e259aa2dc3bb28b50ca6194871c829b0d2c0a64bbd8c962ef2a8fc5a30ce218fa5cbc64f0c9a2e5a42dc85b069e54760cc81d0aa370d2c17183690685344668886590cae2efa688cbe30cb634425dec64f0c9a2ef2a8cc0a71192216423e551780b2030aa89c2071b110bc6a8982f0aa2b04dc46486a305de21a4a89c6ab09d5544608280c2aa1f138c0ce85448c2b185437c46a390262054434871d0d4613aaa86c37f0de21d72900d20109d5542e38c82e3266154261da84649b0f361c47049c7938e1d72a83c70f0b3e192ca82d27f0b795136387859f0c965132a81c3bb25e53fde38c8ff6a9ab037ca6a55018aca14baa7fc6e50aca235aa7ec61b0c3a33d2a7dc351029930e636786d118710fd607983f4a9f31d8c94d54f7806a4bcaa7ac0e929a953ce0f78388a9e3237ca4654ef820e0222a76c1831ec553ae01a8023029153a626080eaa9cf1b5c3b4873a9e7f192c79f54e583260742a71c3bd25e5537e1bf94dea9c31d9c3ac54df8de21d82116c22d1c25537638993a98daa4ea2448c4eb10d22242a6dc2c529a939ee73d86950d2e1914a2585349cf7231c93292b31cf55366377860ea9af0ef41d785cca9ab0a0401b92f2a983306ca608c20a92b525446d52b9a5721d22a69c3df2805534618a94cf83da047c0d0475f86de1d7aa30c70d28c153366bd8d570e1a5322a60d4c1184952b6442877f11764ab4a5686f8a997167430986512779235631188d4a4ef49dc27554c9a48252f2a63c64924c9531644e94c391561a42931c55f297a498ca46c6e3291953069c48c1c996f19ac65b54bf8cd634daa5ec4d518e152ee01182488ebf1d9c3af414d8dae0532a5cc6651a7552de11185d2a96b183c303862724f552ce0738038a96312fc2c754af89820f861f0849ca94f496433394a3913223743a4549f87ca09042e95495917a4f2a7bcc70d1ef1522636786d3184551ee3359376a8f31aa419b546f846a0bcaa30c88511764f2a932c70f24c91fc61ac87f0a8bb14442898cec9ef349643248f78936f00ac4db54558da2460aa28c207036950e611482c105011d7e3af875d0dde3c3aa17c4330c1e18b294dc6e90eb9460e387864b2305480635582ee9edb1c4c7b651838b3e49928c0c6d3026e4a6a85ec6511add426e85e85810b0e460c274909aa17b42f49008583230142f627490bd0b0642626dbc0fb1b6d50a62aa94509d7303c475c4e1f81f6387a911c04b244522fe07e88be8bcb1b8c2f2485187462142a11c09128c14dee034937a8f3f03dc3cf534b856e4d2a76ec1f11db946e636491b89c5f026471748e5808e23929c4c667285d4cf60f2945ca62b041499e52e78c924c52708c0f51c213b962aa8ee49dfb011477e453789ae14da467c4ab119d233601e88cc91971b3c46548c38e12230a733c5511ccd3fc624f8ff09d0b07c47d34e27808a389a73bc557293d39c632494229cd3184c9734e65820a4e222b5c0670ad522c607788b091430d2c450464781261c5c04b8e77252a39c404a8e69280a3994a1c8e850d821ae432341a58e2e1c640d2803503464bcc0f78084a5871d9c961506183e241824b4c76312d14e3e0279454a56b07c476041c980ae0722934c763256929ce1608a7290b7216c7c180c4a47f119c2328037077648fc13f4f83804611927a3c5e30f0139ee35385349ccf06642a34dd78e6e1cd44b3c1990a8a1b2c948495d812602547b1485b81be09ec01b84648ffb0b1407546478bc6183c4a04643924625747a3885710b61f4c3218093012e15647c1853313c61b54323938f122a1ff44f8856d24d11ff632187fd08da1b543238093012212e43d48f550e1a399c4b38dd72852041473d538f8c86024c0489349837204dc4eb4f478c86025c3fe87350e52191c0488f469f07190c3fe87350e52191c04b809110ee215c7a3cf471f0527b619e839892cf190c3fe86470332259c4f68f4713e13e0e23d934913e1399e0498091012a1c4438989e3132a066473382991bad259e2b6819913352576491896712ba4e3c32187fd0e6a1ca43238097012227b47a3847b1f0627c24f6c85713d9257632187fd0c8e24544d4895d13e23d1c79c8f40a71f1ff42368735271e06642a2945f8a8e510e2708464a7eb1c3438889eaa71f190c36a86470126025c4f18711119221e479d89d6a6bb025c91089e292cf248c32187fd0c8e25744f88f4710ae259a934c7a90e1a28027aac6d50e261ea24f6c6d50c8e1ea4389899492cf190c36a86470f521c343898966938f1afc1a049678e6e) (q (ReplayFast.packedGroup 6 0x1b64ac3807100e6039c33f860e9f3b520c2808f9ca96f56348f954839a5a142c664497d813600bcab247518cba564c4be94830ea13e7627f8ce48ea335742ab865d069e55dc7ce809901761afc3a894b706813e762ab865d2aee3e7404c80bb2a9a47caacbc50519a1564e32e897d2b2556560ab8310ab2735743b785570cba55dc04c80bb261a52dea5b80e704ee47ca7cec34f0d8e1b2c27285d3032a22da4bec037004616ac7ce497b92fa25ec8f954b38dd255842bb80e1296556462d186650c8130ae388870f18555636073827a982b196c60a558b86860d1404e9584ab13026c04e8344a3e70d3cac2803922fb0654ab2517ba2f647cc2c3917ca2f7160c2c0917aab0b0ba41758038ab07026c04c81d2ab0316b411952b1868a0d0c04e86bf256149f636a927caaff0dbc1cb55798e221c3c6ab5577a5e6126aa59c1f11bf14ac63b3836f25620d149cac2c50eb51d3e0cc834f1aba11843a78755272a52cc9584ae186822b84366556d82764bf410755618ece0dbc3ae555b918e4acc9175553875e1192aa6c6d90e320ba42d686ccaa87114c9c4535780ce4d5aaa0c5612a5b1b94a90c6670e8d528633394a0aa33168c338931b26ed54563249596aa1f543c326864f1781543e5f5865b1a3154061309540a9a7188c3834bbf8c922efaa64c183068552f61b482e32ab551be3338453247227bc31f826106ae1a9c1a28183245d4f2e2e6952d0ba94da6095946ea03b49ec3054df981d207dc9584dd78cba534a6aec6d90cba491a638c35715a91a7638788c725661ea444c855f247631c40c186a70d3a191446b82612ac132e6113824297cf135ca804ad58dda0b8c1a7956c93df199c31f869b0e9127561688cb892671c343888d588a3b066423d4485830611ee171837f06850db6171837f068105360a6847b06da14745f383bb24a6121228ec557069e14740cc89670a8a1b2c1a19565058600a4953837d26d11476226814d17c611ec1b694c90daa562c36a870d118e4acca5e954d05a254ec6524485829a2f8c22684852b023562242c6d50e1a231c95994bd16e10db65f186d51a7e12142a8896706da216a242c70d089a5554692436d8aae27545e4834f0332259c2a286cb06864a9c9a2836d1bad11ee0a68be31aba4f2c6b3847b17ce0eec1de955c88f72f7411c86d5089a11ec6fc8d4488f7155c6b4834f033211ec2a28d610d961b943358e69068622241ab93f288f71bac2ab819912ce11842a28adb28561b1ca5a414d88f605343af94cd075e1b6438c809f13de0b8ca6f950d06fe1bc4395872d06861194979950f068215041f2901d1e1d0536a90847b07821b54226814d177e24cc5ee8d6915aa342c3869518829b548423d83c10cba12141ef951509fa1c645e48ccf0a3a34f4168814caa2b1b546958bdd1ad22b5432a870d2a29548623d83af17ce1974a9794f1875e4bcaa64d4c917d92f9e231855110b6259a23dc47b0ebe2f9ca66c4fd1792375e1688c9897cf34ac280957e88f7375c36a844d08f62f9c499c4fd177e2f2469f8cff15961c3425c80a712652f9e23d8be709fa44625f3c47b2b0613f432e86d51a7e34f438688d5118e34dc912958e829b053464c447b97ce375c36a844d1a562f746b48ad50caa1c344648859299a542468580a708f612cc25b8ce32a42359c3148440a99b1c642a7865d0a02359cac282d117b92f9e5f38466a4c713bc8054be7889a1974ac4926322325654a66865517a62fac2af94bd11aa21e4a788be6a99b446432a9542a4c71974ac4844d2b061b5493195932999498e69f8d3d11aa56426ebc34f24c6554c2a881990a8a1b1c36588b70ba619746eb555388ce563432e95792aa6446432a851317d5554e32e95792b1a1b5422695772aa6355aabbc5130daa1134abb8d24ab1b1d7c656cbdd05a232b2931d2632a9715444b3885b0cba54ba931d58d08ce56241a786d90e3219742ab873b2a964464931876b2b2f19545f55263ab2a498c3b755958caa2fb2931c8d5089a19545e9926317cd55b61a183410326065456d956caa971134aca876b2a9634f2acac6d5089a1dbcac9c8d52b16564636a870d118e4894959957b297a354cac7c561291955ee692957b1a6d560e36a95830a2634faac1c65d28c2185cac1851329a634daac6c5072b11562eabb8d58ab131b542268d4517ba19546fc55878e3200e4174901cab0b053465653cb97c62f746ae8d690472186c36e93caab07184430f86170b9a16a467755818daa55daabfcd672afb1d8ca864bbf8ca619545df557b8abe5232abcc8d52af1548e3b195229bf3135c3888d69119215946fc55798ec61ba494d8759070219f24e3c61b0c3e33aa3afc34b0ebe1d9c4e34be38caa19445f155778e2255529e5d3cb1f4348dc45d86a91f41524e34f9492aaeb21e4ab9c6571191554e38888c72566554aab8c20303691f3636a87cd0fa64ab438e86a505dd55be26b852eaadb0c6c9c0832102ad55ae11c8af2a87b4ab4a1e556984722beaab3c89f117a1852ab2d29106860b0c13d556384722bc2ab0c35706891096212841f082a47e291ac3c124694fa69f482f290671f44419555f85c60dec1a0551f8ce2547c9769376aabb1b5c38c82e30dda1b32a5bd4b704f5556e9c0831b063a055aaacc23916c1555e1718348aaab232443c9220a46b) (ReplayFast.packedGroup 6 0x306c3aa8bb304490bc643f8620844b275411286d524820bc449d4a37a832173249dc933177e231c43188c910f2221446c834f05c628dc0c18ba312762f5c1688ca89277328ca8c82d117a10bc6a5b865d13aa1d5411292410c920bc41ef957a85e30d3c36a82f105c630ac37685110a2a1c1c1908a5c85e30d3c32e82e3265e060c4be94b712661b5449d88c710c6343c64a86d50efe219438e88150dda173c2e6823507820bc4099851114a60c843834d0f97864b44691493b869e0b8c4be855f119224ec43c91f30a621344aae49d58eaa089492089d51767490437585a9069e1b6438c82e32aba2ecc51b81951a1e3514394870315aa139417d83b90c15343e2d4955d0dd64984394870099c30bec1a04bb3869e0b8c4be85a90cba52dc2e683dd2905275649986d5069e2ecc5df8a37110a23240c189d497670d3c171897d0cba52dc5d983df0b9a325649d91f297670d3c171865d265e060c3768bb32232144428a8707064229625d9c933110a23244eac8d910f2514c5d98bdd13a92ece65282d117a51d569208755192a18a43088225176632ae59e82d115f92ece38786d5177e221445586670d2212e425d8c7b05a22eca615cc2b17991d5664a9241044a1d547338649069e06642ac86230c520b8c948834304c20d5c65584fd0a0a334a655c4fd0cce1d3446c889d0c82168c5b14755a48232543118225069e0b8c3aa86490e1e1b5465588c910f2338457e8bdd15e1338636a8ce105a22cf2670c70f118e218c464887925a22f745b74cab8daa2bbc615cc2b0e1e231c43192d105a2325a64ad4cd04491d560c18755069e0b8cab2955d182b00cc01b84e493ab27545f64225a482258c1124bb987c617424b1c37f15a90896920953b04491d3e35e8548844b30541128bbb12c61b54920834f0e1a32b444288c711b2218c6448bb90ab2199c3a3874d0d360d5c3a74c89869e28de17186ed2aca00dcaa64225844a3052174c6651ac908969208963195a0d3c32e8649192a08947338559146d08961a7865d12c60894171932e844b52dc92089630daa32b4387834f0cba192444288d90eaa188c11286670ba60f74174835726ee32ac1688bda946f0b8c9488343265e09841ab86290c46199c3a688d9113a19042d184ff19c1258e920953b03324e940c186d512c62eec46488791912347c6878a372a41351646a83db09c9343e687959f1a91347e68f8cfb09ae48ba644c6d5274a2eec46488791a5635146b48a3789aa32224b1d241192a305432e8199296e32b49d286d50c92232443c877f10ca22144558d5d0306026c333952709aa3cec226954b12c60b44599496389aa1bb44b191f30b9a0f0427581330e0e0c8451b554b8aae197430886290dfe1a44259849309320f040de938f09d606040998a26992b2f141688c94aa4f0664a90cbcf05a2327a619cc2309fa30caa87c6671aed4ac61b792b0a8df1c343878d7aa48312140cc834f08f6121460dcc1b177130b65e68c2b85a2327260dc34f0332565a60accb118270b445f04bb983321544aa5854691831c3c442474f868a09843204485890a1d3c5dc8c2c912f230444b85e69773140460d474f890a2ee4611874f182e30cca4484d5187a156c9224bb98e9e1214a448bb91856304c2898c152a42304260cc18324823062609c51318412ee62808c1c8ea330c46098c15185623244638879244a218ca3744858e9e2ee42428d4709fa349a242d5792a1e1b541a788c910f2549cad095272af21b54a8788c910f20d3c2428750aa4f568ca9384d50daa13f46868d6b0aca4912ad1d5790daa543c46488791a5a34f4680845324412ee65dc95a2ab4b1ca42ea4ca3975a4b4465155a38a0e140468f4bb98e9e14045dc47718ee220e41ea55558b52174298dc5590eb94b4696886710b464c6a644c5650a612ee664495a31771340e4648879174532266448bb90cb61c4436a834f1a06548622995549a070b8c38886d51a7e1b742af88c911ae21e41ab9521068532265dc86d51912340cad1c65b0e221b544648879069e568623d952183062e8a644c7110cb6231c9128cff0dba157ca904bb98cb61c4436a834f19f623244638879244a218c5dc8d2f08f60db40c1826119112ee6695834f28dd196e5dc865b0c9a2f225dcccff0c9e2ee261fd24126dd30565cb8c15173d30665ee8f3b1832114c61f54c19822306c610845329811d4668687511a8e48bc6b3559f89aa48baacec6670d21566e010803707d14e96388870f1a893226acc8cfb1a3e34acacd84531cf531fe63f83c719114cbe3aa88b70b9d342e36c85a9265d24ce387893297bb13549d24bbb97ba19343278bba97bb342c32d8bdcab3733ec3268d2aa3e716b42d591f29e9f3d3c37c51198c924462accc7110e1e3492abdc5cd0baa16b412154b78aae197401180bb07ca55daa29d57b1a7d1d5636485ad2ac90ba61a78343068a009417494b68ea3351c26a8d2c8e9f35742ab865d069e1d440cc8e672b321d541a183450d961b24175809d0a921d3c05d83e528a6074aaccc34f0ea2066473395978af654be0708df89ccf1974a978e66a75b026404f80d927591d463a883df1f3923de01588f6804b026c012958a9f3b3e74ac9c4fd0a0e565aa41d54d23e6009c2729482aa9b00cc272954cab1b56141a05587805208cc13b80eaa907))) (q (ReplayFast.packedGroup 6 0x199c61d4d59869e064ca974d4f9af608946ab49d593aa231a5eacca705a22f5269ad48b0e91349e7c3885e985b1bac6164c9f869e06641a1837b06fa32c2616c7690db7189c38042318e220d3c61686db0dd6327c33385651a061d1c0c188d904624a4264fcbcd193e34ea616c5250dae0d3c5fd8183185a343e3338d038dca159426b935b0e8d32fe3b493f699630d3c4be81992aca4aac01480ea87070d3c1c18193068532be1e58cc4993f184c3328c3a98e30e049ca834097cb130c07542258aca08925ebd44b245d2f3e087940c978f18fca258532978b1c3caad469da92616f2298c5af1fe5089626b88c929fe21e41ab94c90a610536112814d0a022d7a31cc61b292a5282296c6ab0a6112163338c708463098444e8d44844b141c0a6c2e304620534112848528de35cc6af8d330da635bc5f2864f069e221446c8bc51a9e1a745eb86390a592f161a78199178d08c61718c9f179e05341188d67090a35ac5e286d128de0d3c44288c711b2218ca8c8d63261a546c3798adb195b064ca5e4c9f829a08c463acbdf05a232ba5f5c36917930c741974bc786860d5c594423189fa08c25e2c6590c962faa118c14d1a7a167c5e48d2d090a3504368946f069e08c4693852d0d3908c60a6848528de3504611834f03322f2c69e8bc90da22214463953f11b2218c30882e325225594a8c826115b608c469c8d450de631d2242cbc5044a121464f85011a51121664f8225178a144c5e38d310d9e0d3c24288790a3a56846904c9f978a05341128d33044a05345f28d6f0c9e1c3c6af86d3069e232443c851d2b42353a638c61b1877196436888c72a0e218c1428d44986b086c60ec2ad1f352f1661a814d178a14040a68b7c978b34ac6968bc5183a2f2461d4c3589fa30d25e4c6590c962f2261ac14d0a0e30d261dc2390b3e186c61bc6e1246d30d6368834f179634f432c870f08f6060c0cc8d031a4d304e4ea880a97c30f341e58cbe97b73dac23c428f9b3e22220a6c14d044a0a3c5bb4963a7e622a2147d53b029a32b4a9d828e916f1b9426b856526b64aea147c14d12c60a3c56a8357116d2f3e1a7803322f922de32586d1116e2f3ca7f8c12979f0b445e748b7996253fc64f485b8ec615dc94d44f7813e13da147c55103320d3c4b18d0f10b61b1c365897d2522559445b8adb254e0a3cac347ff911a39a2174c66705d10a3e0cc834f1a1e1b2c9488adb04c20d0c1ab897d0aa230d427086c70d7a05343258df91a6a07442a380a1089a3cfc45287ff051e2f84a8f8bda986b0664325814d069e258c68786cb06864a441ab8261186a1b947334c2f8c4e25a257ec23915f90536a9d814c97bb3514976874c8a5b231c959888511b21b945948ba317ba14b2613c3210e052f761ab818305ae0d0a0a6c225173205325ebc55f0da622145eb88d926252f5e2af8885118e236495988630e9a2f7432083572a0128ee0998328829b28ec112814d12c624cc750818317ae309c112856112c624cc3728ba310f2237c46487470daa199c61b4c27844a15844b189331a9a309c33386e50daa35da5ebcd51174621e446486d5187528ee750818312c605344998a3b17ae258c49982d118e21584368911917a52f5e36885611a061e148c14a3b94761b44750818312c605344998c2f1a062f5a617c6d11266231c9598d59174630ba6accba30da23564a9f86ed064218443834a3b9d42060c0a68a3b23e631c42848a34a3e728ec750818312c6053449982d10ac21b4444288d918e2460ea968ca498e32e8c43c88df18e22ca2654d4071f0e3fc251dcea10da2060c4b1814d126628ec1688ca89477142451d4ca99a0632a288cc6e52a1d3a860a6834f0dae0b8c3768bfa9ccf199c6a4d4a31a8b167c3204d35a85652d2688c6670c812f8e38c93932ac905364b1814d10b706641a78d0f0d964a44acb85510332216c2a3414d844a05345ccc64917c505365cc89631a1e05341a781990d960d0c1ab86d5044a13f46884d1f86421c12688cd350dca54c20a6c34f0332258c68786cb06864a442a892a72aca00a40a6934497ef1c3caa7414d83320d3c4b18d0f0d964a44130897d17321b542a88df90a8e11348c1814c97332fdc27e8b9897ef0b4427e8bf69a1f06641a7959724a5328e388870f1a993256162926899131ea42cf93ba906320c41774bab8ea22eaa615d45b25e5306ea25863e9833114c23c4bbd977a34425fdc7192aca4a440198bfa97fb0ee42024bfb806e13941174bb38da2541a5cec1cf1d420742570c71915c12e6e282850914a1295627f850314a908961128c1b0a3b0d3c28e44858e1e551a112c485044a0d3c9208b9b29662e725cdd4b317662e6a5e8c61112d12ece2888bb305a22e7c5ca4bb397ea2e7e3148968972f198c2ac952295631bbc3ad475185a22cba242c751090a54ec1128b9f05a22ff23a8c751090a0894a9d8ab092f70b445984751976608945cb8751296e121432e83df0c5217342d685ab12f51d465cb8225069e307461a86d30ea12e5e5d98b9707be52dc32e8485069e18a49e585cd013632525cbc485044a53043698b97126630646444bb3890a54ec1128b9d173614445ca82d117e92e765fd82d117392e6e5cc82d117ed2ac65cd82d117f12756959853092770c8c5584225a48254ec920896304491d5602d81d2844b) (q (ReplayFast.packedGroup 6 0x5c56e4e3d882238f27d0c54d0ada15122b1c66d0ac61d1a34ecfa10d361a727d0cfa10df1092e0308259049545f6363944f0a9128ce519917c915b12dc1e48691115a1222adfd2e506ae0e52adec603088d51863679460900304042518800aaf3167c44788992af216f2a62d4c50c7d4a8e24192a2ab771da43804c898da23222adcc52b228945fe157917eab6f09cc0a6477d874601343be4f4d80ca3d32adac09d01320a7c49055b3807e043c0d580f7031a541c03c55b185ee0c045fe4675820e01b433a55af813a0b0407555ad885a4f8aad5c10f03b20632736c42108e639b2ad4c58303be1e7aad3c11f1d091eb601f87acab470e8420595a189d20f4a780ce271e0215aaacfc1050906030c0118462ab2f12e495e531b86ae4c6aacac0f900f5226e329889aab0f01bc036817ea917522c9dd4063895e085c031557f830a2e8a93fc2d906653f3693f848882bb05740ad8fccaaf701c403786c90d760c5aabccd45046a0984150555b8c063a82a58c553296122fe02288bea697078c9a5552d8ece54b25f6c0bf17d932fe2a98cbe9e7f192c79f4d458c963512a60c76d286d527e330949ea877192ca1d4e2f83ee38ba472c0f311c93bf60788efca5371d8c94d41978aa2065a9a3c65f298131de3868c7698731b5461c4d1f8dda1da468f4f678e2e3d9c95b929501090fd603583f49b23057c6c84b1780ce4d1a24bc1dd162d125624b87350929318e27483d680c7178c6318062aa9f10740218078aa9b1fac3c6954b80ee001c12945958eca15342ca554780be3a3294dc6e90eb20b2c94d553f80a2021aa9dc6ef0cf21d6aa9cc13718dd54c61398344a58f4b1c957d2af18dd54be3ad82c518e20d1409281a086ef0de41bb80ea8b2b15b42ca552d869655fa418c8312775346632486531a31549e05982a8aa430154457551f8132027c24d4e6182a60c5a012c34f0136027407080e31cc20092a8cc10301892fc61ac8bf0aa1f1b2435d8314aa0f4c8c3c455018c021b32a7fc3531dd9533626a84eaa99315642c9438983ee0e22a61d22703de0742a60c5ad047e173a997c1d503a204649f052b980720654ac5509386b24ae45d3507786061b327e3c501265d3e9683b8fc721263e92339c6730f9152f616c949498ef1c4c3878c76a96b098470954b38136027494854a38e5a0752a44c09f291152860fb8342a92b0d641994a4b8af6151a0cbc19714954fc639d93f103a14bde0f681568ce74bdc3398287100538460248e10a92707bc9664f2980663ca2a44c3af0071520e23185ab075e174aa29c2c30501512e31d826ca81b00dc019930927e73b1c04253ed8776118a6a3c5650ac2351a7cdc6cb0d923e6a9f4c6d529112f3e15b8bcea7970b1c12f4bcf865a2f3a9ddc359071d4e962308492a72b1544271819708ca15229c9c15503f14c4e35e901ca5db1bcc7f986cca57700fc03c52ab85b24e5a953c31724e7048c366524186263fce1728ff295ab01c40738ad49b2f016c6cb51f383ea05fa8c1c15302f13fce17380389edb00ac4964ea18592097a70fc16d1c3d24ce1ac92bb27da0cd231cc6391265393e05f93ea9ab31b2c1894d4f8daa3db25cdc4fd173532c602f8148993f14045834c3b83ea0c4261bc55529cd309608d811d0d99303e173831297db155c7684bd58aa2150a5e9c32106252eae1ac947a95ab01bc07283890621293607580b32851292e2718544948f0d6457f49b7864a5652465c35911950dae1b58e4e92fb25f427f848492fb31f42868a4a9267293464d46398a022eaa2c6c50115a912162818a4684ef140c52e42259cce0892118c23927d108965cc858d1d420b8c368814d069e08c4112897d04ee4d6c25f89b6844b24cc5f6822517a509de4998d4e84632e64750814d046209dc9bb84bf0b2215642808639179909de280859f0c3612146128239186d08c65cc8ea10b1a24cc17186d1069e09dc1188bd5044a2fba118cea10b1a0b8c0a685550ed21bb43828321046232fc920423184622f0a13bcb9912fa09da2c6c2e3193d09de750870f05c61b441a782770b1a2f5461d93132a7e187467c458d85c60d3c0cc92ab25220d0c2c69538890b1c3c2424bab8a1e292a56ac50f14c109de171814d097e09dc75089b78b2235642be4277869e0664948956525da09dc658497d97323a841a782e312fa05343b486ed15aa1c043828c9f06fa0dec308832112662eac4db8bfba54e47ca4dbc6d1069e26dca9f8c0e936f15544db8ff297573a84171814d0aaa327c3768769173252c42ac834f0dae2fec0c18bab12661b4461f897a97570b445d54a5ba306140c52d4f1d9e3a49ca526c50314993a861a782e312fa05343b2836d06fe518c1c182c51d4128c6285850f146128ce280850f14654dde280850b17694d6e280850b199d4cbe2858c7ca6271b4411252ed829a0d3ca978590a5a30f2c5fb4c0fa5a213fc1128c0ea5a313fc60252a78a0613fc52c52418a0613fc51851f394d21434667518394d614346684a5b89fe296a8becbcb0a0628e2620c261188144661468fb6988311343224c3b9742303461d8c409d433a843b285551fe72f942cc4f9b877e561279fc59f0c7d3a86014827a9ccf05343b6834f1bf30da41cc4d9f8de6181a6b9c70d0e1e34fa657c3cd195d359e11c8aee9ac7222ca614c3b8c3a) (ReplayFast.packedGroup 6 0x10c01c83b320115a66b4c9004a6c71a3c809532b882203fc035849f012e01b4af1936326e207740ef81d9200e40447fd809b0d1640549958e4aad4f13bc8085363a6c6076c0ec8ff91ff659fc97b5363abc601ac04b849f01fe213442e83a526d60fe42eb80ff093e38f427a93630d163fe421e9521178a18c480a817301be35f434056a59d323fc2af1c2ab055a0abc15990032002578c80a56a3806e096c2025689895a5a2480856a1887e0232b4fc68b20295a76345900ead3703ec03d569985fe3fe2b4bc2ff20095a5617d9004ad2710c45e240af812a02bab48c095268a400ab16c25707fe4c9c001962cad1f1a24809568d82020af42098f46ad171204aa95689894e1284806900f013e19d2747c4812011003e001800f1d1d5a1e347900ead0b3fe49b093029fbf0d3c7ef5683a00a05cc20b8f90ad030234b3fc173200957c640d927ea78b18f41c681dd2be117be2f793c4acfb10bc7f056758e1e59d2694c51b0a3e34a2b3dcb5f165e45ec5b48359163559e686f858121c141d60b2816b02da41d29d3c0f7274d405e1428287202d59de1c68daaaceb1c443898c64a15f4d8c85750b7acea42dc239900eaceb11dc237900c9c6f38dc27a8ebcace736bcb148db8ace31b64293566faab6180c01b8404acdb043458b5083812a420ab35cf8d1ec2178c777566980c20fba9d1c0ef2745599e02b814aac53016c36c9628accb0564192566380be052ab14c3af2c51096636c802104b1598636b83251c29597e50c8a23026e281ab2cc6d72cb259765af965b8a022df2b2cc6d709fa141c5b3565796c214045c24e5789ea13bc72b4e4dac323932b2ad6550bb617747b256559de2176476f561d89065422546c05b2c392a0e0f885390345082eb2a8a8d0416080c5414a8d966608045465655944e28741038a06aa7f041ca9f544d89fe282a574cb0115d22cd2629c70d0e26314a613c6ed184d37b66f68796978b015404449d18c9a2f124cbc7130e1e265a49cc5010a0e2742477c8ef0a0224e29eec13724f94926100913591921f440da508f8aaa1e8a2f0c1010bc1306e229864d183614ba841c2b7162d40f6368944c929b1984924483185b220c2477c8ef129924ae9ee9082924340f489a81af211d23beb2a86ed0c2223bc490870291df0c8447785031271248604c809d0e521cb4152892b05a22482b2ac61128214fe625393f8a75b19749d683df2a3d594e17194b2a10f027404d82e3068d41068209086aca33ffc2dc9008ac9f15342a449f7813a026c1bf955693b727dc27e89daac9b06b4107564b813a026c1a68344a47b197491e56498cba1732b23c35507311e8e38a87a2a84b127424c83c1089a5092ac5c34d2b1609d4ac6558b80720674ac549ed869a27b41525645867e1b32456c61d115934d61ac8d352775590e16e812d05dd58fe6e3963f1ef559069fd88b09f5f104c20e8faf1ec158fe2098f60ac7b175c316556baad62ddab1dc6a905d9556657786d92ab158e636c86d70c6558de36c80530492088c12287330e5e4e3c152563585fa0e6234ec6510d3958ce08082d4ac1b1964b064faf9ea20184b0e48499092085c1578faeac63085c12a562fa71a389ab16c78700ed58ae4218838ac53121c1f7561b888e1124b0d9627891a3c92b12c42d08663d42b11c6512c4316749de561f81f6553a5fbc64b17ed34b656b81371a59587636c8d94ab072b340998a9e923304ac39887330dae560c48c89daac3704140818448ab47012cad1561989ea13c47ae56178de60c6a5e3c64d08a62f1ab0ac2d904c60cda9c3d2e5270e52aa7a7c5a30cca185c7a75613867e4ad45705611877614ec979560f984a00e24c1c6631305583611c869c985f30bc531560b8d9a0c143074c2f94aa14046178a76ac1309d41a356078e221dfab02c65f0b9d580e33192c2a94307c4a50512f83c2079489742db85b60bbab00c06501f20ab43a04c47871a0ac46234029806e00bc0148021069e5632affc2211e2955b608681db2ad957f62a685550341546639a8739054934e602795188b430164941428fa7e60ebc042423d89aa167c1e6848908a60a3a00bc4d727a50026146801700121f9c9c687e111ca08f432885a1078a4ef22eac65d0ba929e653c85031a7157ee15d82569ab31af46ac4f47895e3d1aa4cc043074611cca4c95f981de01ea46ec1dd01fe1e9a3c2c2c505011d2638786490e92226431f89ef0d2a1e123a4c8dd0f521a4c3a4513b8ece0ddc3ae503f8c362fda817d02f035e06ac81f502fa05e06c489d5087a10e402a84bd27b212b008c0445085a10a06b484a5087a12e06b484355f5abea2e143098b8aabef2e14ab48b12abeb186c30b8b809973014c65c4fcf808e0a347e788e4abe7010403c55f18422201e3ed88069f5b05b40b18facabdf097c180822aabdb00f405455eb82220632af4c15902ad579e1a981d0abcb14fca3255e3845217cc12f55e185624c3a865c1dd2195577e0d287c0abbb0e9425383f8abb700f403c55d98caa19445db55d781ba132aaeac30b05fe0cbaae9c095012640aa2f0c219050a178299ac1db266a4eaaae8d2d30b31573e420879aab9b014c12482432b97197c2e655c98ed216626ffc0ff1bfd571e2d486230b9d4bde08f92f6ab8b01440a455c3876a1012ae0c43501113cd679a83f90022)))) (q (q (ReplayFast.packedGroup 6 0x3e1c42692411fe2076480385251ff6100ca85949283ff5a1c072d27b020e4252070c1ff1f22039420380e1201e03745e2841b201107fe07280e1084e403a072c0e1201e0394251901103ee401c0fa8ff91ffa07c499f81f30b0e058c1c6933481cb5b3c070900f03e603942b48ffd0cea400403481d705761d043ed8f351ff207d48088585071a084c0fa81ff20213cd633a900100d2038480781f30ad2075c15d93712762094c0098163162d15a60498ffb03da07c4b6541f381fe3ff2072c5d701ca402c070900f0ad23e447fe8f35086240242c381f301ca402cae180e1201e19d4800806903ae42dc25e885d055e213279ac0e51aff100c80545698ad219d480082bb200e5b1c9808d7e8ad3175c072900b2d9a15a48048e83202646dc00196c48ad35b34070900f0cea400403481d72a9e1e1c3da884d012600347fd93ab03da3fe20f9c0972d75039627a8ff903ea5a9a070c569202607cc7c88ffd0cea40040eb82af01fa038420384352016177479a84ad2da903860f98f9101ba0224011801f0f6215a480992d32ca2402407280e12bae48f420f8b468ad33ff433a9001055e03f40f98f91087e03742b48159011915a60f98f91087e15a4808937b24c6024c7fd81ed2db515a62b481f51ff115a60f88ffb03ee401c33a90010ad24c1482d537b895a5534805505ba00e19d480081f31f22264482d8ffea4c707cc7c8843f0cea400403481d70e824a149318ff909e240440fb81f1200e15a47fd526381ba5a02211c173011907ce33a900100d2075c211901326f6401c0f981ef03ee5b1c7fe8ff91ff6404407b80932d7e498c805954d27c6402415780432685553625884a9202a55348065263a6f6498ab5fc43309f2402aaa6c3b51fc14deeb66937b1ff23ff407b81f52022075c1c6954d0b06084aaa6d6cd26f63fe47fe80f703da3fec04981f5202219d480082bb00d2075c3ea87db109a553425685d72d7e402aa52c63d0caa4f029bdd6cd0cea40040eb80f92949108e21180f71ff9108e21186752002075c9bd900b0bba106479a82bb24c7498c8035301a60201fa9bdd6cd26f55b1e0f99360a6f75b1c8068097084646de33a9001236e4044215807f0cee4dec80381f32db713c47fc56c78cea400421189a7085a402402182af2d8b5b3433a900100d2075c9a180931ff607b4b424e8f845e0a02211c0dd019a46dc80884a9201a5b1420384231d1d5b1606691b7202212b480596c50f0e5b3403f51b78cea40040eb81f503ee3fe48db9006ad8b4c9c06a867520025b142eb8256ad8b033433a900103ae5b1480396bf202207d47fc91b7a36e3ff2b62c1f720225afe25496bbab864032b51c0fd1ff9498e0f981f72d7e3fe26bfc1f303de3ff4b638ff88ceb5a5c6bf8ff91ffa498c0b18674a4c7404c93196ba8ceb498c80a8ff92d4619d480556a381d25a8ca34c5f704bd35fe6bf8ff8a4c751a493156ad9ff25aa60b18ffca8d3037401094692d5a4c92a34cffd1f223fe40b096a89aff3e4407496cd09e213d4808900b03e25b147fd8ffd202603dca348d7f00823ffab56cdd51ba205ec17b83012d925a8c1dc92632d5a5a3c80a56c9adb23fe233acffd2db6403c33a900701fa5b22b6dc0ff2d92401c0fb96beadb313d480556d7857e5b0ab62c1f503ee3fe4b628ffca4c7556c80592632dab40440fa96d389ea3fe2931d55b24c55aa6b5496cfa00e07cc0fb96cb9ff213c480856a99ffa08a480182b706ae3e4411080951ffe010403281d701ee4d0cb5496cb2022404c0fa96c51ff15aa6256966f201507fe7fe81631ff24014b5496cd1f223ff40b18ff903da3fec04981cb02b2037499280531ffe01540eb82bb042e5b3c80996512da62b740ff8a8f2aaa2a42b69d6cd1f22056406e93251ffa5b3c80980230bae1774b68c40520155b3e0b68f9102b2023421b9262ad9b05b47fe56cb81d217cc33e56c983ae0afc25784f9202207c47fd933f01262c5ab63cc671ff55b1634490151f22401c0eb80e905620ff439e867e87fb03dc1c683fd06c95b0eb4a9006a66f088499b56c186121b341d9812309c94cae1d1845a8ceb0b1c7fe932b0cea5afe27c9010ad7b0e941fc56bb8d124052928c435212a4942b5cc435201d3a3e74784caad6f076cb5b5273824249cab5bcff903ba0c2c80352ffa5fe01eab5ad00d2b86402ab59c2fd20095ab621b85f708014cae00e809f01b223bc8069013011210fc80784372656402ab44c3272bf706a40cf524183ba0ac44264b3396662cae6ea8dd12482403c5959007060e0c34afd900b095e5a241659014abf70ee4551524182e601bc250849f094a402c8069015013e0ed4ae189a72d5a1bcc301808124812cce0c082ff20023e440ac80cd1baa37440c0830305f20bf48038b2b201e1284213900b00fe2ff43c385d72bf52cae7fe815500de5acc06c80df020e06041c6831d06422cec283850b166648a459556b382aa01bc0ac80cd1baa3744b3f8f9103020bfc18182f920025acc8058bfd0772175c93d842d08664024809942d0f0e57ee99395faad67033406a8417094e12bc8069015013e03ac162900304365ac612892ff00fd5abe1da8aa2ad5b027c25084a3094a402c8089015076a49ec0418e4aad574014b54c2ff20014cce1d99332a83b01c46ea8dd1283a01dc7ff803b0442) (q (ReplayFast.packedGroup 6 0x2512497c4cb2896133c330928888b712cc20e90b707465a6c3328787106e116a3d8c665172115a6b18804125fd08ae115825e83ff10643c040e5965624bc2eb87b1201607fc80a80e5202623bc7fe806d03e60384b5180eb05560b2416282cb2002400c80380950436077456e84f50ad23fe2497c0e5202624bc3d8900b01ca404c6e790010bba07fc80a88ef1ffa01b40f980e101d60b2c803838d166e13d41978ff902e6055a6e7c1ff202a039480988ef00da038416480eb1657039449790128f63039480987b1125f041cb4347b183fe4054072901311de3ff403680e101d60aac16482c5059640048019007043624bc2eb8253276220148ad8fff0d1e5ae43d8492f81ca404cb43810724a12496159937086c30d840cf45699656055a072c0e5125e4054492900b086e15a47f04925924a5b4a497c0e52d3919d621b85f70805039633a843f01c919d621f8674924b07cc070967f02ad0a8e25084090545209620280371d425a7a1b0c32706c11e7649796b72d4607cc0709695200e0e344928825200a0bfc18082f71ff250743ce939a924b401c801809b1ff6555c1968924904b24bcb5b96a303e60c9c1718361104a0e6c33b9355283a0c3c7fc492f82c25a623f5c2ff0301108e157867727621faa1fecff903ce5a1214dc2b32d46105c14d8f4720010a6e17f96d285130ff480985d70512041c7c89005053640041578ffd2d4605b4a808e6300fd0ff614481071f22404c8028ffd2d46198c2598dcf1ba654040b6807f0f1e20241fe8433201652948038e192d4d0ff63188321143d0a6e06f85f30d020bfc1fe8ff88513404c070954d202640142118f91055e01a47fe96a30cc612cc0708dcf1ba605b4a80807f0f1a1e3c3ed8809125e10e4804804305125294803829b01d6553c04d81d91ff5553e07080eb2d224dec9a142898cc6373c6e982cb058a401c801863d05124f02497d6a301c2133c4978f6d0afe03ac165900728370774a0d44239c1210fc01184231fc25b22aa6d001059217cca2455018842105c804900b289f0eb4b3e544b8996154c267542da59a3fea9bec1df26f9506e1c68212a6f700c404f88ef201a404c253900b0be210cc20040cd9ffa3e449bd8161019a034c45990012836401c1c683fd285a15fc99a82130d0200143ec86030cee402c20b905aa85b03842bd541b9ffa3e4445990011c32180cb6c537b859222cc80052ef83b63ff2942ce1920210e4e80781071f2222cc7fe42b78eae11aa0f9c1f320160adcb6941f3806a49ec15b840707264a143c681f31f224d84b51807ea12b10cc2169361202650b480441f387261efc4158407086a10c47fe900f2012161c0f990948fd756542fcc00704a10e4e15b8ff9006a37546e8839303c23fec0928127080a1fac2fc900f202a3dc6219968e8fd700d46ea8dd1080a17e4b4f4393856e3fe408596a927550ade01a83932da21fac7b890150592400415b82c51886400a15bc7eb1ee24054164900100d2047c7fd82cb200e0b14801832d2d464bbc04982b7021600d43f393b126464dec9b843938fd63dc480a82c920020b14801821b2d460b2c803811f1ff6048c09082b71baa37442eb85f92016506c1c982529ee35aac01a8f71094a12bc807900b267f41dcb474f71ad463dc47c881ff8d121a2c809900f087e07fa7b8d2ef023e3fec04982b7006a3dc480585e307fd3dc6202927b0bae101c7b852ef823e3fec0ec8ffca4c7105c7a347f7a01a175cae147eb8fd65acc80347eb8fd61f1c3fb933f023e3fec1ab96972002048c09080331baa374497785d70bf2402c931941b83c60adc0858035065a02bc9bdc191094e1494979900ca5df1fdc08f8ffb02421faca0d8357006636fc34190030e7a4d2a3f5c1210fee047cb4b90010fd60d5c019867d0bae4bba99fc027005a038499f47f7804e00b407087f7267f03b407552639b7e400a3fbd0150fee498a977cdbf0916400a931d263006a101480596972002178c034811f1ff6024c15b81e30f4a4bbc1ab8033091651dc8015263895e12acb5a47f78bae405408f8ffb03c60d5cb4b900100d2048415b80331b7e400c10d832d0fee09c431d900d015e00d4013802d01c212942578465201e402ca74927a8fef024c15b810b0fee4e0c3e39407032212bc255852520164a548064dbf850251cc13d42b7a4c60adcb6b9014856f498c15580331b7e0a0480182b72d8536fe01682ab004e498c01a801f006637546e895851b7e097c980c5fb2a0136fe01a802d004e007cac29263055600cc070812309c6049c7fc93010c06402c98284f91b7e4042982d47315b60d22980c68306fe51dcaab5263855e400283bc43324f50ff639e8ffd03b6058480282fb200e0ac41fe479d82c2076c0858005267e57ec3ce41f390964024203858703e603846ea8dd124c6402c03584a1074213d471e868b07f23fe4277846d202a175c808944f1e1e38648019007012a07741c692410faa084c0ac8157200a0b9c0919076a4c71a3c3459013202a46de2f895c2a12b07cc259900d216e127c25e41ff83fe5a7282dc0f71e6b05b403c49b3a0c2582a15cc2b9289507fe0ff8675a016041c80284232da507fe93d802303fe404c7048569abc63ff407e83b5201a025c1d69009076e00d46e8900f092a42dc24f8587083612f44d9885f10ba) (ReplayFast.packedGroup 6 0x1e2c82d4e7f82d237fc97e8dcc9c9f043c3d64dd589524d426e9c1d100ae073a6e8c09727f10ff613183fc8d431dfc35085ba9aff04640d04d0780ae544267bc057018532266a38d6a801f33dc0074c6780a622ba623c4b90d210ef61de84629887195c3258d06987f192c6444bdb96e2167c5b64bb9aa364c341b4811f273a0c6a599c6ed0e0d12261e6848896571a8491b4add8b5218945dc4adb86aa073a53bc49d29e212624a2c4b30b21249656d96168c1b18341a04143806a008c0a148e38906119a412c7290e6e0e523fbc4bf24d51e7639c83968acf159c53b84fd14d51e060f885768bf30b8c99d45678a0e140453144978d7a1b2c18a445b8dda4bdc18a44238cc2132a1ffc45325ce14ca00bc64d08a62f6c00b43fd8c9256421fbc65f0ba50e4e1e0844d17d90d860fb857a860719840a6429b8e221b4c61f42578cc2393a129c6c90d760c4a0ffc0fd124907ce0d88c4681cb0d4c1cc40e18e56528a067c4831f064a0a066c0ff1cfd02be1d1934e801f41ec8334007800e0ac480382af2d2a4002003c007019a400405781ff1ff20e4c00740cd819a402c0728f91019e403c7fe879d0452159c80986892ab64052067c0cd2016129480a8603104903360ff8ff901ca12bc25680cd2029001e00390012d2a0382003c25703fe3fe406792ef001e03b40728f9100ca21349b893430f0e4ec4003807f04a6101c1fb85d71afd033e0ff8ff9001e03b40728f91019e4c0a070d0070536024c7fd800d03fe3fe40f380e51f2207cc0708ffd02c20e349d5935f0f7a06a41cd8360853707fc7fc81e7001e03b40728f9100ca21349b887d5268207fc7fc81e7001e03b40728f9100ca07cc0708ffd18ce0e3424b8ffb2d124e9a138c2212665095eb5681ffad5607fc805800f01ca095c471810884af0abc0728f9103fe402c0f980e102ae2ccc00780ed2d061e02128c3211af907fe0f980e102ae2ccc0ac800f01da03947c88dd51ba23ff40c082ff05fa0c0c17c9001200e2ff415781dd0bae58b2057c0e509660424007c00f04e2403c0ff900b00e602bc7fc81e703c207a48038ffb2022026c725969e815f09c480783fd03fe402c039829b20020abc0728f9103e603840ab8159015e1e1c9938c4304a2095c80180070bae0274ae18dc501d6403480482c508b64052057c271201e07fc80580e51f225a8c144807f2012101c9f1400f84e2403c1fe81ff20160a6c80082af01ca3e44b5180af2012010c20e8f4d001e025c3fb40af815e400c04e83fd03fe402c039829b20020abc0728f912d46019407083ad07fe4dc404b900d01d60b1480a84230bae003c22ec407134d108e0ff900b0536400474189410bb6404a1ffc1ff20160ffc93d40af84e2403c1fe81ff20160a6c80082af01ca3e44b518065012a02bc9b885d70cee0a2480483ad08020ffe0728f910536400420384228513010c20e969a84e30ff40ff900b00e60a6c80082af01ca3e44b51806501c209c414488ef01d60b14801809507fe4dc405786770bae3bd492b900887ff09c40ff900b00e6038414488ef01d60b2c56e4271928a07fc8058b2b0bf2403480a81ff20160384039894507fe2b749a290030c760a6c800821b07fa0abc0f9848b0fce4e0c7c38271064e132c236845d0a4a061ca1643ff8bf2403404b83ff03fe402c4a28b2b8bae100a1ffc3fd0536400415796a307fd2b7656e9006928b40540ff8f71201517e680a81ff20160ed499f43fd83fe402c039829b20020abc0728f912d4603842fc83fd26c2401c9a29003128a403c5958dd3202a495c2559009201a010c950807708661e1c80993270bb6122a4a2c94520220a6c80082af2d4603947c885f907fa401c0ff900b00e6129424f9015201a027c7254dd381c207fc805807316564054255900d0536400415796a301ca3e442fc83fd200e4d1480185d70916269c993878721292cae4a290110536400415796a301ca3e442fc83fd200e07fc805807326f6392a4a2c29b20020abcb5180e51f2217e41fe900703fe402c03980e1096212a480a900d05964b622fcc1f301c225120ffc1f301c217e406981ff128b2ccc0ab45f9853640042fc900f11c603947c882af2d46105c3c048e38bc61774144901483ff17e4807829b20020abc0728f912d463fe447185d7128a405414481ff095a03360669010928b03947c8829b20020abcb51926291c70a6c80082af2d46238c80a85e3095e25041ff48e38bf2403c14d900101ca3e44b5182890bba1064787900309164c9c3c3936100fd17e614d9001055e03947c896a301c25a3420984a1202a1e042eb89452006027416280eb00de3fe459588e300ca4dc47a693b10bf12cae0f38dd3200d251614d900101ca3e4415784a12d46104c3c085d72d1a40544a2900705962cac6e98ff91cfa026c7fd81e52509374e0f492849b9f14e40d04b2b8536400410d8095094203947c882af2d464b6a4a2c29b2002086c04a84a101ca3e4415796a300ca4bc40728f9108260a6c80082af2d4607cc07081e71ff2094499387872bd201fa14dc9450592405414d969c95bb07747fe429b928a0b2480a968f0536159c805429b81ca3e444a282c9202a0a6c802494580e2038496c900d15ba403c03880e12b5e03ac80188ef0512251256ed36315ba17ccb4f4add81c251224a2d0150c76))) (q (ReplayFast.packedGroup 6 0x1bcc2188053221e56cc30283630cc216bc1f7516388623df415582c9058e03fc0ed80670b0e13d48e191ed242a02541c684a52622255a7bed2d3086254d26e4c22129120b9cb38824902f617141ef83010d9a138ca3242c1a5a645e41608dc902c6458c7be817523c13df67be811d05ce0884029932501be3d149c551639b92046408591790582076c218822100a64eac9a087d909ea458c2c38dff268606a4834810319ee4c3e1ef82489b934c3c6e4553589ea483a6e4cdc9058210c427a91d8a61f014c110806d01b2574a880c11d1e8b342c12442c185823d1488582fb22013d16029967100da0c2c068811706120c3c7a280d904e10b06029967100da0d5c16080d1022e0c2418780d9051e09c2160d179071a0ac40ee80fd08624b4c0299671044201b472e912b223e1284035910105823c546e4938b06020bdc2d480d9184a09c2645c16f022e322a160c05301be0b0499280d121ea0564a9a8095261d45e6aed817522f1576e218918b00a60884036932501b2574c08b84f521c5574ea0c8248ab6756cc29355cf80a60922859c4f52165149e0298526ab67443c2189402a6170d3498555af823a451aad5c5a30cca306aac8c7650b25560e8a396630ba53d3e36f8f4eaab7016412455078e1a1c4c63c51398cae353a865d3832a0e1f823a9c7530af5201e1c68806a18f431c0f081db03ce44e2863d0c703b2078c86d50c7a196431aaa7c6d5026e0ca2306c60d06915536038803904be138c685537d8c4a443a3fec09d0ff9360e0498d829b4b127c07f937d1b4954fe209917e88eb11d4237863eaa6f0c6c18e9412aa6b161c895552f80da0144b074b1584724f6257ecafd1629514614380068fc300fc07b816700ed0b763f082dca0a302540489050a49b4934a284d879b0e51eaa88c1f1259e00d476355038d7e1b243035501817e1984abb4a778e5a54ec5f28a7701d553c62598962a9a3194c46354b18de215b48a6513da002183a7ded13d082e3ef2a57c6d117ed29de05b87390e6e29daa56c6cf2959529631294a8a94716a41fb4f9f82c63e7aa4ec099053d525e3248a3e836b061409b81b4946f4d1c51b4c13830a304c6374497892e0b1c7f54da980c236a2403c1dd01fa0b544038212a8934a74b3153c981de4f22a19c1072d4129065209583026204bc6114a4194d6285409b8a40a85f0d6438688c711ae205c34f9494a777081c9dd509da13a0574871518f8d1e1a248c7422b8d9208aa9d4c137275150b636986d5160d450e3248cfea1931b241738a369f7f44dc8a190c911663efaa0ec0f308ad4abe39c873722fa174a0dad2af03694fe60d593baa7ef1afc35b86c50d963a3a6adc6c90d7e181c182875a9a8f351c6ad534383b24d0a338c6e30ce12ee61738bb8a00f07648034e8380863a0a9f3c6e52a6d34463248d10a7af0254b0053a781f201fa989c6c7262508962da8224a74b129ca4e52378eda48da98fc4c50b212cce1908b328ce74c7c339539b81de576a9ccc03d2bf14e0e0d595aa803b00c400e50eb8dea43aa9bdc76929614d8e04895d2a5d307b49745361820a589a9afd42f0c654d561c0952e9cf71c4473d4d91821a364295cc34f25714a9e17392a69a93192c6a44bdd8c962f724f7c64913dd1a8e36986a2a62713849894df986a237e2012c0f91e25007600e8024a6a3153c9d24a5b9736296a9a7c55327ed295627e8a54a5630d2c95845738ae654d22a0c5412a0502c605894ae99bb33742b08cd48f0314fc3c052bf80ba4afa9a1c0f12c994cfe254846f0b0a3fc469388d0a60705d4a9f52ff8aa616643948492a5fb0a1caf647a580ce079c3d24dcf83de4d120e0c1f1023207046e7515d8a7e4bca7f7c2c51ead3fae35e915c9fd33fa420b841108163faa7f4cfe90842106c7f74fe9a3f2109c7f452f18aa6197425f83df09254bbe21f843d1ced491e3bb833698630534610c661248d28fe6108a3f09fa30c2973c7d9268215aa96dc5b50c594b4633593c09ee30d4c7b84c478ca6311a3cac5a928fa1e5430252a184b608ca942c6112b7535ee08295c8987b347c0ab4a3f9af630f46108d1f0a0628fa935c35307391e8e2a987a2a4c71bc423d82e306fe5342928c18513a948de2aa8592a22319847fb50178db2525a6bdc501184135e63138ab49aeb188ca0841b5826e06d23f0c6670cd635d216ecd790cca35ea11dc54f0cba11841ee849a8013085c034828d008e02443f38009271a1f843ba80d711ca08ec16e8653025a49f2338c5a30ce2179a6b1c6d10da6332a664c6510cce358ca1d496392c61a425cdc50b0a1e14045284a6397362954664850d14c51dde04a8776a007400c80b9018a1cf15542cc4e69a7ce39a2115c315062e0b1c11550cda2e243bc0b08fd497af114c5eb863ea12b1b3c9eb507b86ae1d82833c4fd15dd405602483d32b9e02aa2dec6d50f521c7444788152c7616f251dc6d51475404e3339432a0230d64594500f8eae4b12806c1db041d402e0b48dfea01305a46e6500782ce56ca40cc64b25a114b640c88730a5a0cca057c4ab015d3ff680d91109ff73fec7fe8b52a00b017ca7583eca007028480b828d21cd40061dc927a9fff00cc01b959b247a0fb27fed3991ff60f1c5a34ffba19a4e627fcc76d28893e463338d449ee30c741cb4f478dde1d72741c4212b52) (q (ReplayFast.packedGroup 6 0x3df412f80e901c63a849e5939d031610fc029967100da092431485c30f7e0c3c18495d502a62fa430682c10b221d84b2d967a85830b042bb47bf83163df402982210f7e09242da825f05563a849e58675087e056401684071ffa090c141901b100e44243ee80fd107e1f6c109868b03ba443280dc38d14293ff67be82211d4210fc86f868b21c92f3e5e790fc98c713a402583d68fbb41e4883910500960e8463147bf84423df412f82ab1d424f2c9ce818b0cea10fc0ac816f02ea43ec86c806b0fba1efc89690f3221212bc07e809503ba57823eec38d21f11efe250806b0f7e03fc0ee82130fba1f541cd884d06ca02544a0866b21ed3df602985269e0f15642c196789d8f50e41524be98e2e2fa26e4c7652a752fa636685fd89c617f25e7c68b2205285688487bf8d1644322fec4e1007116be01682210ad7014c12485a92b99149e110932884e3406c7fe8527203d062e029932501be4e2c0168221031617cc2fd95cc831709c433a818a84e3014c99280df27160884138452788ee448a147c7970f364dac41583f9097a161c86e4271a6fa09220c5c053264a037c9c5802d044217f4ae6402d887a00b40c58053264a037c036822111de149c9c586f3086215ac138868f051d15ae99280df0d822fa4302427180a64c9406f938b0de623bcb38822100da09c461285a90491149e17395d2839b08849e5939d00a64c2c121418b844210f4016818b16664b4c75095f527964e747be8bcf0862101c34781cc858315f43b2875a839b463c0e682c1074a13d42d742c18d12485a0e6c6892421062e21e802d0d1e0884036843d005a23bc293941907be2854770813f179e062c17d817a83170884036843d005a23bc293941900a60f6c1ef8a151dc204fc5e782c1039a06a4969843104860a4c085825d0b963b1c2eb8159080e431c9d587b70f7e4c8c425818b2bba46242b590b08317459c8f8818b238d28566e48a1500a6088403692d3087a00b447780830de610c47a2852707b63fcc12185cb0bf659c415294051e0e54bc0e6825d11de08846df82fb1c96475427c91de9b9310f4347802c95832b042808ac4942b10f4016868f00a60884b388527087a10c401688ef1e8a17ec3928bcf25a61bcc1ed952f02f60bec0e68a151b9107365e792d3039a41f27a2c221221e092272ec4a1094a127c9054bcf887a00b4477822100a601b45e74e358b22593c2be4bcf8492054ca0c41cd844210f409582c1179e05649698053261e433c88490c721be073408781ab071a03f469c8293041a43cc3eb932303152f3e969830b1cb928562b5843125a63d122b5c43105820a3c0ac92d3218e15ac81a8a1525ce03f48114a15a5a60b0402981cc8ad7014c96982c104424c3c69c8ee1052606a42b590cf221243cc1c68bce8ad74b4c21882c1051e056407e90c725ce408a147c2c1005a23bc21892d300a64c945d780ed1c6a0a3c0e68a15218e3d142b5815b206a4d043ec9023841a1dee1c6877a942b10c401682c11c6a014c9698baf11de0a3c0e681cb264a03b417d8ab5142a3d1627a9188942b076c2b5815b26821f6481a8a150a0e083a0e6c221219e408486f81d902d207341c691091cbb0bec87e428f80a61bccb38822100da0c2c184828f04e2048c7a24e35a5a6372483e82ff2149372627a90b08c032bec1688b3a85830b0401688ef0862014cb38822100da18041ab8dc9264a037c9c5828f1c6a17ec78382489c6b443c2934dc9ace20884124817b0b8a172c1ef90c928320c0409386cd0e2e51940424601858200b4477843125a637243bd82211d4217ec30082c900a659c4036830517d21b3409382709b934b4c21882210a4e443c9e5877ba21213d48f545afa23643cc884912d00d64c7404a81dd095e4dac0ff42c1805a23bc110805300da16ba016d2d31b9200b4160912a8b5f047cae942c1a5a60bfc8f041cd835601143bd8e34805b014c11082490b5e0b241108ea10bf6175c3009083080e10c41608dc920d21284029967100da0f6c2e583df005a0274a0290c92a9a3c1cb60907f224a4344b5e8101108a4e340e69023052634e20e6c045035e4d4a016c3db044216bc75085d72106101c21882c11b9241a42508e5d01360264555802d20fe449487a90d120465af40808045050e06bc0e68844805b014c01682211d42175cb38830b05fe0c2498084e50a4a46f408082ad23ba0264047809b094201acb5e884526d63e1c9b893a508e2417c0f190389cbb172c1ed85af04423a842fd90830862372483480532ce201b486494191cba0c2c091808525d939761ed8ea10bf6175c16484a100d6101c72e912521ea553478380972d7a040415690d126d64dc40eb912f03c615f43ab910a8b5f3724029822100da16bc12f80e301be4c94124941902a61a2c8994f7d875e3df2841c3af0442014c1248f7d87be1192763cec71ef941a688f82ff23b141660f390829b9313d46e4843123153df604f846321925532783c3db0136506409392ec9b930b0421881db1efa3724859856b26821f6427a900b035206c483482931d65372670284311efa458c9c586f301fe076c0a782c100a601b429383db0b960f7c783932502b205ec17d90b3021a41646e4871708c5416627a91c323da482424f90829e0f0a0c0818083054a1cb41a88701064a416478390a88b5f) (ReplayFast.packedGroup 6 0x381427a82b300a600b404480df27163d140f4940505060354158827106160bfc8e5427180a600b404480df2716319c06c82211e8a17b437985d7020e03b49c79671225a4094886841105f60c14b05817b2a5e149c1cf83b1224e09c41478ef3222d07a627a82b303c60ab487b41e380a600b404480df271617b411086f3020e037406c967100da0c2c184824917d2188c16085911f3900b602982210b5e00b415593292715073615682b32389062e98487612c1500b62d7822100a600b4994939c805b16bc02982212652062c2d7867503c600b421f81cd02ea0564110805300da097c75080e30fba201c27c8101094607a43a4868b22c9201e27c91d48fbb1f740df81bd048609243f8c65f05491f7608c8c4900711ef6048809720651d2604993568a4f027c36683bb2a5d125e29d93ec832347fc23b906a805b16bc21f81cd031605d41108053032200b42938ea123c500b60c885af0cea10fc0e6818b02ea078c0a7802d00a659c41108527273a097c9e58ea101c603a424b810102ea056459187490f7a04643df853f09ea484a3dfc5f90c1a4b323dec101029e431c3db87bd0942476a3decb17022213d48b247b7812a024c8aa474982ea053ca87815900da0efc72e952f00721bc40858119218e38d458b857b0e9106462d7805304424ca40c84761813648c45f48d7e8e93025404991528323014c11081e3029e062c2d793cb039a05d4a87867504be125c07480e3273a198c21f8159005a59c43a487150de21d84a9782c1077e149429f868b029e431c0c891568e9307340c5817503c6053c2d786750442097c24b80e901c64f2c9ce843f02b200b402987490f7a16442be85250a7e431c345819109ea457a0c8c11117621edc991819109ea470419691ea8f7b15ec34591de8e9305d40a7950f0cc601b41df8039023238d42bd87dc8b5f07340c5817503c6053c01682210b5e4f2c403439b8b0a36921b2cd5f09fa34ca180c6670e9107360e687150fe2078c1108053005a28549e58ea104be037c0e6946306022f3c9ce8729264a090c39682a50e7a09242da81590556101c1b284f521690d960f3810d27561edc3de883b25f60e6c1b287bf071a461a3dfc4e9009637343df83d8979f2f3c27a91ee979f31cc21a91f70d1e47d2180cbcf060200b450a82212796078c0a78c63100e10fc33a8ffc98c72f3c1808221142a4f2c75081cd00a6097c37887610e2a092407480e32ce201b417b82c10fe22fa434485c323d92f3e1808221142a4e749e58ea1039a014c12f80df264a078c0a786f10ec21c54124815901d2038cb38806d18c60bdc5e787f105822fa434485c320c6470c904918b0216325a631c221142a014c12f80df264a078c0a7817a979f584436685ab20c6457409447f1942a014c110825f01be4f2c0f1814f005a59c463995b1100d0c0627a81e2839b078c27a8f07142a014c110825f01be4c940ac93cb273a078c01681cd0fe20c0421a868923f91fc621f867523f2479c85591bf094a04040869058839b3c1c5e78a1500a6088412f80df264a05640f1814f039a2ec411093cb046a090c0bd939d05ee1ec43f88823869a0d020e6cf07179e088450a805304be092407193cb03c6053c016823500da318c4c881cd100e0bdcae686c720c604a40c1882298c73c1c11080530492318c1804ffd8d1647aa180ca1500a608849e581e3029e00b4b38880708820bdc1808bfd0d825732631c7b7107616d420386750d1642c4274804b18c60f641cf83a308da11949034f0784422854750939d00a6097c06f9325049216d40ac93cb03c600b42038f07087e19d427a9211216a47bc8e291ff02020434274804b03ce41649d58e5d0f6e20ec63183d9073e3df623684649e0f2f3c1108a151d42014c12f80df264a09240ac80e32796078c0a7802d2ce201b459988072b9a1b0483195b1021613d485a91ef23fe4634274838d01fa326c2839334992f03f42559058979f088450a805304be037c99293cb17912ce624f8471097a4f940564b378a022da2473c3a1061d159e4738566964713d47b34a158442014c99485ae8fbb13d4278920d0d16484a0f1c02d0442062c0f187dd0ad60884029806d04be054c12480e320c657323eec1e3031600b411087dd279628540ba8806942b078c0c587dd04423a849e5802d100e0c7450a8b23166e438c1c6910a966f00b40f187dd0442062c9e58807063a3a843448a1496471a2488a907f164613a464b4b238cca2ce250ad11721ca4434840838d09d22cba411c7f10f6319ac3d847f1966e2c8c58787f11719201ea8795cc8fbb078c2d747bf88da06a4770430f80d612bc9b641e384423df40f18301061e3a8421f8bce83c70c3c3df82211efa097c07480e31d424f2c9ce8675087e00b4029967100da090c124865f0b861f740f182f717d20b020f1c57f01d2038c0368497062a15dc2bd8ff30a4a4d4439e875b077e28543968781054a3b840d4880703c6433c34590d283c7078c9a5832d10464c8c0c74807a1e61a2c87b47dd8442014c0c58f7d27960c3ca4887bf087e1f74783917b071a43823eec2211d424f2c3b08bc90a0e0b7465d856122610c3e3df82211efa097c07480e31d424f2c9ce818b087e00b4029967100da05bc18783092baa054c124906317d20b0430687610afe426cb3d47bf8442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc633080bf054d0a3e3289578830f0b64606400f967e2d0c0c3800f1ac62d2c229827729a240f49598663078a548a0c4cbd1051d061e8a0800f1632358c6658ceb19ae114c26a89bd13761d8c13b94d10f522744922881710c6215c0c28187031215647388abf2a4633a43318331127a18fc134826719be169444d855d243e0f3c0799318851f0f34229823d172e0d8a007ca432282358c13b800f198e312c4dc8ccf136a332c6688453051e3334377833318fa231c81e92b30cc653841e2c5592add0cce22994d1207e515481e92b3102e0f141e8826904ce198c33482d308f2274429986ab0ab241ec1994479830e062498c428faace39c2007cd63001e1a8c4e383cd22820a3c66d903f19b10a3e6b1800f0d46271c1e6914104ee53443d48863111e215c56a828f08a63cfc343847895ab0f34a1d8b4a938f45046758ced19ae135413b94d113a2491440b8863030a156455f893d138d2ac605081ca927b1d94198943704c6575c265810528522eda351c93d18a1003e8a0800f079a1a8c677903f19e1003e0078cd719d633a426a84530cca168cad594c528ba1564259859119bd294e1a8839c8d4709dc3514a43998a140465e4a158dbe42524e3c51319bd26ce3288d4e92af041426549358a0233b213bc70d126a255c386893519a626cc67c8d1f04ed26ce3868935129d255e67384fd19a5253e2808cd2926b1c3c6678957129e24d4a7c856d09fa338a4b3c34f2909255e387935b19e9254e6688caf19d9253e388870f19b12526663850314a524d61bf8934928715b49e3493f86ea3e4a49ac713126a312c627893f0a2a290a49fc71318a624fc1288c50927f1c4c49ec501189524d63888713189a1534629892d8ada5642495c01b12ce494c13a85fc86631bbc7a3875906ae198c19886a90c81249e388924292070cf40d149018de6101247fc25b1b3d23ee9398156803723ec960801a80c70e8403148f78d6e0c6a460c76d072d1a463b6926a8c1319349ea40e78e22425206dc95302ca400a039d32700e31e1caca406d8a4a118a015c5250319006e036802b01b624fc00d89490c4e24b2036c0e70d2201c4377947f120601cc03686e10a1e23dc48088ff088e186c91a40e78d2201c44b4894880e3039c03980710cfe1822348c93f01b7036c49e869111f625a446080e70bae1a044a7866b0c264642460c69111f625a4493807300da3db44a784490dc619ac3098651071a53c2348cf6d01b624f430889430ca21b44039806d0e1e199446088ab0d2212cc22183c12c45036e00d802b01b624b4314894881b7006c4a48f6d00e601b422383df0892036c26689218dda56ea00dc01b0dea0c94481c01b064223ee4a485011269225e1aa80bf108b1984154480786aa197c61b47dd8eca2ac2013c6570b3a3f3200dc01b004e561c47d406f83be083a013c5010fba006c037806d02fe240a00dc06f00da009c00d815902923e923eec07100de3facabd955d1afa2b523bdc59d112d1d8632486650d2116ee2ce86130b751d5602f87548d471b44a65467585864fda2f6d39d270116be1ef96488ad71a8c17786a50d5649da293c6292b4a18a438086bb0ba111ae2d682210b9d0d8ea1d92931e7d0c260288088852355ac585427184e224aa0d7c291035e06b484c4291800e06ac821428f938e53f46b74271924206c40d5902683d3153427241e383223caa0e6ce0d27e506460c8861b21e106466b68b4c81ab0eb4218927a805b014c110802d0112037c9c580d50cea4f8c2b540d5805a014c044810701aa037c9c585fb0be6088406c967100da09240c8806d00a60884b38802d0112036463380df27161bcc06a85fb020e2aac2f9856b031609242e5824301ba4e3c0e683b30d9a54bc930817b06423c747ce41cd85ee0b8c1738ab502f6451c5268f9c83231bcc5f482f7156a3e742ca879483170c245f496c081ab0884029802d0112037c9c585d718ce041c9c7967100da3d142f680d5266e078c0c5819109ea1a2c81281cd222d06460c884f521bd064606c86f301da03740c882711a3e497c0f484f50bae44b481091130122102c47381dd03b244244d990ce832313bc27a9128831701b402982212ce200b404480d901be4e2c7a286f30bda041c06e81912312062c2bf8583241a09c62bb857b17d23e7417b8d7c8317014c0168089020e064490891891eb6037c9c58c671e8a078c88d85ed0de6056407680dd031612c4255920d240e09c48f582c1071a14fc99a811122bd062e0368053005a022406f938b18ce08847a281e3020e064488d918903b64e3c832809100ce03542f686f302b203b4b38884d162e1d243ea810b021a457c1078957216206a43bd8175060a062a0c8c02d271e0644345906a8323014c016808901be4e2c7a281e303221a2c890419183221a2c8c6419180a600b49c78c670112037c9c58f45266e03540ac80ed03221a2c85a817523b506460ed8091021a3c0458b84a50321073615181cd108a16d49c6836305063aa20e6c477009210241d082a32c560f5206ac053005a022406f938b04423d149e8802d01aa0734029808901be4e2c03682211e8a17b4702829505221bcc083938f2ce207a476342718442014c016808901be4e2c3798c672ce20c2c17d83050a4e05ea0f4c0dd01b20b8c5f48f9d0b2211ac1bf82c081ab) (ReplayFast.packedGroup 6 0x187c675817d0cbe4b5439b82350b5223bc30880811372502412188ff199e198c962831d0682327c7d286f71fe5020630f8ceb02fa197c96a8bbb1ae23ca439082350b96020402e8a37063a3eb468584e50dee008430887370e6a1ca42d486f30b263d1429e86072aca327c7d286631fe714045b4909316353eb617c8178946f187c02e8ceb02fa172c6b88081030105f60be87958a02143c511417d91de35c4675940307b6187c03089b90c2216a45dd817d268e28dc379846900c2460c880879524bd05f630f8d711f5a05f27e6c75115dd05f64778ceb28060f6c03089b90b5218447e6934702fa28da7e6c8ef28060f6c03089b90b52184466782429f370474658461f9f3633ac30886f317763e8430f4fc38e6a1ca42cc461f8c3e146c2908b408c3f187c50f4f9b99d618442d496051f363eb618e8fa50a020b445774fa58a022cba7d0d4a90e6a1ca4aaa85990f2b10b43ca4f9b99d63e6c6b8c61f1ae13e6e30894a90e4216a4aaa86f30db223bc56e83db1372333c3348153184a05ea667c6f304b623fc66782cb06253e4e01b803500464b5432f8d2e9edb037c2664b498c3e2d22040c6110b52174437988ef010200b4a3e860707f64b144dc8e5c9eb71bd47ce4f478dea159a1ced40107393d169ff87eb8fd605e22cbc597099d392e33980849a5f23bc308866914aa17325ddc5011c9511a6218802d28f90c5e2838d2e82fb054c3798317005a05f423491008cb72eec289865a959314045644f3f8de20e1c2b8875c94cf14042878a6694eb29d42898a649e0f153439d4f0182f605fc02894ee9d8f558c5844ea581ba15ea492d51b261a533c4924e61acc605da72ec31302e60c6a725c50716bd38d61c280ea9c0b0dec1be80ea9b9f0c4c18b837b1cf936962bd81f10a91367e150955b054935c62808b40947b14042878a3c9adf14042878a6c9ac74bdc8dc4d5b83ee03aa675c61b19d535163b68b4b278e15c467c4be596962f9249fc31d127d29de53b87a286931d94171837f2a1a0c6c2b892f702ae0d24019947697cb1d945f28cf984ee1662678c54d0b32164c2b7827685cf0b9c7304cef8ca6581a676c31d0d2133ae2808b6099d315c413b4ce38eca15545918be504ed337e171834f08f60dfc66dd2f7063519e633c80ea97a30dd45e84cd98e1a4b2a66bc70d0e1e35c2667c6f30cfe181a666c37301d5332e6ad86cc995f04640a24c9782b655b2641d4c911ad32062a9859898c7159466e4c5386aa314605f855703a1313e3b680e4989b1db41ce4c27854a089caad4c0985c607d40f893050635301ea67831a97ef1b449de4be986de0d2c37893c72586584c9864be58ae2164a5f0d4470a692f4618e89aa979f19f43ad48899112218c6a24bb78dde14c43664bb189724f025d4cfad1752059486a4ba99f5a3f0a581d493259a15c48a64aeb95d62c0a5cbd2cd2bcd2bae11c8aea96970e146e4433186aa0cc259fc6c70d9644f20c3c1ef039d003e59f8187001e0c7ca964b478ebe1bc4a8d93c7177215c40d04b3f801e061c59f8a5a96874ad40d082eb15c12cfe18e952c8ebf15b43af4b238aaa11e20c5c6e12129006e00d818a8ffb006c3fe4b1980362fa22fec01b0bf92c5600d92be94ef006c53b4a37803628da56ac01b21912afe00d8dce957b006c7ff4531803614c255dc01b25b12a1600d933294b3006cac54a5780364bb252ac01b20c5293e00d913a949b006cac6437780360dda521c01b2571271e00d8f9a937b006ca44436b80360daa4ddc01b17c926e600d8ff292e7006c5264943803653a249ec01b2b0924d600d923c8cd3006ca0c448580364d1219ac01b1c9503ae00d80ea84ef006c9144039803600e2128c1832499061e5a0818704ee061c3348d1f0909061e0c3866904a2287c28a8b4483130d3423d41878cd21d8c36b800f030e154c8888334830f061c3b1800f1ac6062449e8942831324d44b98189168615b4abe49738a0629620c3cd1f030d250e59f83cd17ee2d2a49ec611184d24d62818a4e925b114c81e46698a022d3223cc7650b310f468888224836b15b4a2f8fa0801f2d0423c81b5001d09de27e8c80801f2c646b1827707a219a4328871d102a003c27e8c072a722af2334c3d11259003e23c87630dae1c54007894d07a22c64aec892d0cd21b5c4a68ba904ee2c545fa466988f21c5400787630dae253419a400f801e19a423c8d7d0646298a496c4fd19bd003e3348943001d20be75285468d47575ca1b4669968211e400786690ada094452a466996822d1c3288d63001e11e41e782772a46198c442882f29f20d5c4b48611278219a425c8587071e31ea334cbe117ee338a2aec261283d11e67ce83d1801e0f3e2a6892c8737006c377913a86c71984a7d433385021e14161875a830f140c52b400f801e4b040c341b5863e35f2007cb41030e2f440c3800f163206d419995d9066a09dc5d48bf5047216f219ac2d115d50cce64182d1176d06d638a86d70ec609dc4a681b519ae301455d8651275106d638a86d70ec625340da846d1ac60ccc0c2865109aa09dc46392512566205c2ac8f3b2a4653e43318357278249fc19a82ad17ea25cc1cd8d8886671b5c4a68a84836b320c6048abf036a094452b41b5840206d20c3cb410322358c35189350a02194467a827717ee061c60684e924f9)) (q (ReplayFast.packedGroup 6 0x410ea5c8d3e9aef1c346bb4425884a410c901841123f9410e20d840b241d344e3338d40878f410c69983c70796344a821c3c907963402662d21d19893fb632986511a253f663b487049e0f1c5c78349db8da254123afc70d0ebd24e649c89da9a8f0b74a184c899912156c6a34fbb8c663eea3e0c1d903b61f0474987e49f7706443dc4161a13a059c0b0907e9f2b10847ca4a39a16e42bc8564a31946228e2672d1851fda058488a4cc5998a12e4672415d82ba3eea209c4131fa93f5e1318f4487d701841f54ce79fb2102c7eb45dd99ce176c2ee91da99cf46a42ec91b2882746a420991ac99bb03e415782d5100a19dc9d8954a98c7318c66e855b19cd19ce07b8212872b19cc1ca4a398a1a28e24b1c66712c50236083808ca07f1b241df5033a72215ea40cc6d1103120be27e8d308adb1c5c2a89016836b140467e419f8f7a1534813856d105e11940da8035033d409e1bf94b0a04b4cc4298c53114ad126636f86dd0931222ea5e93f918dd1a8637c88bb117a222c3505023813a026415242a7813a0264153501da71e3f5264fc2d7193d2f362808bcc9897142c6254cfb8a0e33ea3fbc65d1bae0f7c97884bf0fee570c7598442a0374e3c1544fff88a611f27fed5c308853fce32488849f5f192484a4fad80ba091a7d2c65117053d3ea35943f03a926f673b89bd04ad36463688d909ad303bc6b44c0986fa3022495d3fd1255259e38c896687a3155c1e84abd81de4bf238dc6990e3500be0178abc8853101c2144f458c923d3a620c0ff188124d609189349e7f1db4873490383de240a2ddc6510b753a862aa95c89cdb0ec493a4e61806a4e523dec7651e7d048e2d581228ceb024c3de433b867619d2727c33d2c2538f638992509ba31c3c9da445b863e116a350c6d10d4137260358dd09b23192c81f4d738c9253126b8c0e926a935a60248e6c87eb011c1fa4d65807e36425ebc64d17ad30fe0208eac96571c3c61f471b8e362caa55ec021157935160b58e4e9a7703f492040cd83be033253cc0fd278910a62148fae915b195c4564a6794ce29e2620c4a11c791df604b877c8f5b05ac3d64b3f8e264f6252cd64b14b12936ac48a4c95930cc46208bec948b141c564450f8a02143c5224a6d8d7a2cfa290c023017a017cabb45178a2e1484536494f8a16253a694c5990acd34562808d7299d72364adf4ce38aaa53fc08c95e6999f3db433f4ccb8e6a1c843668c252455327e130834699270d3c0ea4b9b8a1e297a2cac7290e5a0a821bbc377245a16542724b4989ae1594928423384ea08ca5a1c76d0b312b563b6934e8737141c5854377898a0ddc1cd85711b9209da53dc3ab2bb929de0c0811702fd0c5e280831694eb0af410d863b0eed26de2809532928b13549e947ebaa125a2c22347959a76146c53d475f8e1e35cc2898d68893334ec2898d6488d334a453a430b879a324a182c34b0eda1bbc1b792b10ebe55843ad81f116850ade082951684f71b6432e87a2848715644a2417da5ee17e418d417786aa405a091c3dd2c9102069ce82a0803705f45dd827b0102006c1c3838502ee1bc438a8ceb0db223bc30885a901d6090c32f93470b9a0adc56a8d2f08d2342c612812302f21e5215bc6110b52197c2e6934711de03ac36c830b060a0ecc58c8e8d25e6154c4dd80b70931090e37887150c224b5412187eb044215b498f901c84f705dc308802300c2014c13d9441169109ee675861102ee0184040801b0db216a42e687290e6a2eec1c2838711de03ac011801f0de21c5430883cf2b220adc2728cca803705dc04086f10e2a33ac36c86f511de184400d8b4904f62eec3b2914d0ada1d6c3f5865f268e2b546978ea106260c6c0a9897306491fae79492d50486139411347bf8de20c4ca9b93c684f72d24308802300c2014ca20401b82ee0204378871519d61b6437a88ef0c2216a400d8bbb0eca3cfc8a6856d11f61efc13d87eb268e25cc192831515aa296a4b9c35107311fae79492d509ca295a3dfc0810de22eec3b2875b1e7e006c0bb86f50c22007c03080530f7e26dcb37844714b51efe0bb8ceb0c2216a403085cd0e6a02045dd86f1229a15b400f86d90e2a008c27286cd11de209417b8d45203909ee37887290cbe1d7479492d5048626e412d83132a6e0c9200dcceb0b5205dc04086f10e2a1b644778611003609ec03083db08d2295c5dd8be51696338c0f495af2305172e329914284f733ac00d85a9010223bc30885cd0e6a09ea12ec05900ba075200dcceb0b5205dc04086f10e2a1b6447786110f7e172c030830b04b60974016801b04862eec3b28f3f229a15b453b929d1d1a0b8c17b89731cc11efe67585a902ee020437886110b9a197c96a901d005a3d120bbc17d19d605dc30894a901021cd4477827b97ca2eea0bbcceb0c225554a54865d01021bc438a86d904f62e6c185830502ee0154746430b8b5251f41d6901c82ef0bec18583052a8e05da13dcceb0c2252a4aaa87350e522eecae8808111de33ac30894a90e6e16a4b02865d2aaa566c394953b04f62e6c378875d177615b494e8735193e03ac3df85992b5a0414a3e81d128921faa64fc0810ae22eea5ead38b063528de3788bcf0eb60b2418d48ff8aaa1db495246f797aa3b6230fc65f2511185e32486531a290206040817d8c2e14045b140818f2a) (q (ReplayFast.packedGroup 6 0x143e09483e3033e039c9e392c30de20d2c986951b17a209847278a3d0a1e08e4148851f142d143e0a3866311124f6c70540e787c60dd40cf812929622ef428780e72c1a2e940c540e782522ef437080e68a1f0dd4a58850e88d3167c60d40e781ce2c220cfc3e302521b3c0cf92c30cc611a45de8b7716422d4c28bc713176111a61a58bd108d1067e09483e30d9e2ef49e3819f0ab2143c5908a8f16da135c71e450f86ea0b8c4928b468a17140462c43e38036142c1f18b5b16d22e441e68d908a170f8c0948b8687c704a436e870d228242521d8d4a10af50dde38d8ffd2129096e30d8af4849b1314041810884670b2c1cc4129825216a412d83f70cbe529400d86d907c608cc1d883551eb6067cb3a8377031508ce1f1812904b6197ca52824d0036253c7e3850b04664d6a1d8c2a900b60ec4150450b8a02312a24cc3550ad90f8e09485a904b60fdc32f94a50de61b6438c82e3069a3a3402d82a886270d3c1b6425b84b60c4c5dd8129294a1cd45df801b17ca27dc4cb818a86272efc126801b28c22f34168906a825304a45dd4253a51e1ff2094c2530aaa04a438a876502ee1ef400d86d90dea0c4c2858fd686270f3c5df87bd0eca1264b3a818a84b709347e382d126ed04fe1718cdb068504a6126801b0dea04a409f8b110a1e18e46b782338cce232a09fc25304b60d542aa812927de006c36782e30a3643ac5cd858d0df222f4677412984a6096c1aa93a10bda0c4c00d812918ee062a094c34f0aaa04a409f83f714aa050428b413f8cbe0b8c1f1866914aa02041194129869e0b8c0ca813f02a648b409445fd81ea2ce22f6c01b06ee42ca28dc3550aaa06648be834707ee09d486a87550bf9145e1a78adb03aa065405c8a548a171bc438a82e306fe518c51b8d6311f5126637882e306fe518c51b8bcf02a60b1430643778ca619242858cc2865f15ec1b08c3a862f1bc41a6837f0bda0db2129c01b04a614042e5818b0e1e56640cf85071a550b9e389870f18b5094e00d90eb0df222ec28085cb04a5096e00d8bbf21d61be445d82538d9e3454442424d865e094c1a982e70b5242c43128add294a1bccb028735062e053412d824d21a60ddc04d80992bcd0dde1ed86d91372332c334425b8e6a1ca439083db0de616a41a986d91ee24fbc52b89b91f36332c0e790630cd242bc12d831a862f529439a872121620f6c3798add0c4a16a41a986d927be3e841bb8a5685cf0c5c1738bbb06e60dc4129832f0dea1db42aa93df04ee34a218bc2e704a6313c7a342e784a624fc5e4836918ee43ac18b42538a2e0cbc24c825306ea16a4312960500360b9a24cc51b04a508ae36386c10455094e28b832f0dea094c2b394a5063a2092129c517065e1bd424c82530acd126628b84990ebe0c5e00d9095062714042e542e7862e196ca304253a5861bc418e867d01c60b24412825306260b9c2e982e50cd1145e197851706ea185c37990bc8c2f145c28dc36906ea0d5c00d90eb18ee1be445c9225212a185c324865328f6346a28bc517065e529439b876d0731145e37a8bc90a2e4b0c9e3819f168e198c2ac8b110b1a299c5cd850f0b46306c5e381852151145e3b6897317922efc00d851718ee2efc00d90c9142a1e5228bd30d04c2518428d432f865e0dd437a8bc914b50cbe00d86f5065e3e741a98c4f246e31341ab8559101e145a197c6f51f3a1bd486d8a5b0eda0c7462687370e7216647808ed902a60cbc8be9583255e4b4c0c050db86963e746268a5aa1b33094ac150d5aaa6593a1d8c6f32b360fa41d883ad2a1650e43c2860ea1a70b9495050d1a9060212607cc0f28260c425cbc55519c62e5a626c31d18992e6e2808b9aa1932efca3049ab86ea26aa85ec6251f4142de1f183db148542d62858b40a16751844a750b18c4a5552197c76d0b264b2419749618ece25827a2d641279134fe9c7829e99c31ce41544cd383e203aa603c2a119ee037c1404a7d980e51ca28dca7d0a36334a53ec7951e8a29f2669c7951e8a34fa52ed39d19c1145e28b8cd30a362972783c76d1e0d42be97b941308ca151a7d2c6491f4942b62f995bca157250c2245047813a527271ac3871c690b361c282cc98d711dc2379046988f2a4c5ac80a715f52ede38a8bb695e72bb46238af291132224a5543a798d613f462e430f874e0c3a4c1c263272e260c6e84d098ca63422117c715045e0cca854c4d309ae2b1a84fcbcb09fa2f7a84ec5a3030a2f5a6afc4fd1a19009e1e68026996713f469e4ad99abe2b641038cb29faf28cc533850f1fae2c425becbbb16fa13f45b3509b85a22b9a5d2c7110e262e9284ccad709fa2b32849c5572a012f663288bd8a10b192485e50838c9219946e85081a8b6126a3ffc7ff0efd254e1658388878f0f1c4a9507f88a639ea817d02f210a001a683cd070b3118d631a824d0eb541ee0d181ef03e21d7283cd451213d0e26a7983890a8941ae2808c9c9ffb1a6c4ed4fc98b3a179a7d8cffd09252f6632a8bd89f531b44b104891879a224424443c9879205b40b18fb087933f240b290da82c30f24672415d82c205747d4506989fe2b327f3c4390b313f967f391e7082e3f927f3c42108163f9a832d06523d210448f350658816106c8f5506383aa031406e92cca087410c33394bea07f1b2c81f505f8e2e521282cc0df0d01) (ReplayFast.packedGroup 6 0x1724a8f823f0d82527c05a872505062fa411d820903f20dcc1cc420983ae037407486c10d864bd44c883bf010a213c40187e907e651a40fb8e7d1bbe082407e8f67043a29d43f941f98b920e7c06e80e90e46547c0d2871909261134640825703f239f419f95df10061eec43e88530fd20e34622433f81ba4e4c99241f9834a172412b80dd0c221c5c385871508da16d40fc833f271e4c94016840713b6375cb338771286243ac7d7826a867f26bc43e84f90fc9095e38b87150ae908ee39287f0816b1b641aa80bf18a202d4610894d132e50340748281283d02d6a0f80b50e3e4c1c1aa8c510232026c05f86d9112e2fa41ee823b17da516c19f94f5267502d638f930706aa314408c809b0db21af435d949f016a24d41fb86fb07be0f7452b8630816b507c983835518a2046404d80bf17d20f7411d8bed016a53d496640b5a60e0d54628811901362fa409186fb017e08ec11f941f0d76527c35f86bd016a1b641398193189602ec3b78bb70c6102d644b8355260e314408c93e1112e0d5426785c91cee264405f85570cbe02d419194fb0ed60e5205ac0bf112e095c983835518a204645f4823b0482133c2e486d90cbe24bc05a835518a2507c55f8bc8925f2fb41aa8c510a824c1c08c8e770c62507c533892f0df25352533c71929ea4b3a267c4cf04af027c06c93df04ad133e091835514ce4c1c08c8c5084af095c5f683df099d33ee1ab818328e933be229830099bf1b5438e8815260e4da444b4cdb86ae1d742ac838d257926f639483552a4d1576983812b18de202c40b855d1c25250e11a82a08a5b157c0c2852c8ad71b4c2b540bb8cc2250c05d89bc92c7250c12b45e19a9219449c385e112c5335e36a870f1ba21aa493e4c1f86d2307a4d5cb7709fa2d82390c0f71bc11a6636c85d30e421b3212ed1fb04ba1a644d582488d331a64122477b8be60b249c541e38c66078a36fc53f08c5185636f877b0c29332e45c90789993025472c4cc38fae4c8c088818d194714942ba4c899a2e523468e4c7791962e82638c2452bee3b2262dcf751f151e861a986d90e2a1d9c3d04c598dd6534a625c27304ea52dc4dd89bc845b08b463747038dd61c0a61dd48b2021307e18e834b18370b8c52e813e982319246e84c078daa4eca5fac6f30db21c641718e8c966b2a3c59a4b4b8f7a2d2c075488b906a2054410888a97e32fc45fa4be9848208fc01c4be58dda0c92522ca4521312f366af8d00978f03dc03f4bbb859257bc17b9300914f0abc453440988121e5c41e936b07420a8c1ea85d725b5002610b800904a92ece0ea81d1023257125d8c43d2a412e9631196048df31c64b2986f88fff19443ff4ac98c961b44a578bb30f520f0411a889915912e7636a87130c92199c18093b3118e236440b874d0a5652f25cdc235167d2bce36c8af286531b5419445a196b6349c7f8429d80b239942d0829d24b92e462f88402970f085c15d8da296b7127c23788d0968f30541134b39a0ea2ce40af81691f552ce683a8f9f1f452c86281850916bd2c46a2d8462929f1b444a74b05975e0aa257fc1070b312bce32e923291e31bb47ec400791e2001a573d1a9095a46ba15ac06905692b7636a92aa8e07188c3814a8f85a22bd23bbca1705a228722b6c2750ad90ad610d82b50eed06be0d7913f035e40d484447b7a05e102c82047718aea19ec16e8c890f6e4814861916f239246ec025810f00d2086c3b84a67a68e00e4120893494b718a4a084a558cbe16b411f85d286c71c5c2a78362947b1b5c38a8763129928862d18dd0942b1564a1a49db8c522cca4eac70d0e2235424d5d40d1739265e2ab865d27e11e862ab87a092c319543248af892a70f741f289b8929f1b4c36a8c1e924b04dc5b348cb979604dc54d439399920e4c6b948bd86a226aa45dca3f04722be245cc28d000d222651083cd14451d7e3af8a168b6723ec2d9815688b70b8c1b4845b2a350c46a95952906223fac4a99502804f1b4401348258dca15946bb480f8da2194437347bf85c60d34638837f179d1e7638692d08dcf1b9c33585611aed1e5668e83cd1a810f8637883e08f071cac3ce475f847228623a4c50119f51b3e36886ce8e37140485a46f985c64092014c275005105560aa817e87c30dfc9c040bb8aae02ec1f046e1832a4a4236ed3fb273102d626080b48d9f1dfca1e89da8d4b1d9c1b796468d4700dc58a46a184463c5201bc03729751a66247932e8cd307c4351465b848a0392285c6d11b590b9e01a81a0836b142c09482e70369142e09482e7136e142c00d86530315142e17381290e26335c65182e70252409c2854657980e0aa231cc3cd09d50b9e173801b0dea18e45608657096a04dc5a746578c96140467f46398a023042173c01b0cae0b9c31c860d079a2eec00d90272b32062a173c01b0cae18341e682e7031518e632b801b0c1a0f34a308b688c2f0f34306c6cf0d421a6c34c93bc8bdb1c343bf458d8ab235da25ad4ad0d321a9425a456d8b62434a28fc71113a9146e2aa81ce86eb0dd43df451797d2546a1f1c6f119bd07860f0874881cf1284a9f40e587c61d9c1ba801b01ca039a287c35112c1067e980813e81cf0f8c07383750ece25ca073c3e30252067c961866301ce2ef428785172c1a2bcc57387831ea9145e5de86cf06ee0a4457f85171609)))) (q (q (ReplayFast.packedGroup 6 0x5b42c3800101da1e343ed900f283646922e6d27b042310bc2674111893e46aa085c0ad235a042c8d4868b0d1e46cc8d884371721042e0819049012245c400080ad235a03b42e691a70bfe11b423891ab075e519436f8525228a06b40ec821127060634850810b022243bc0b794128423128403585870f8e032c3a087d5059e08422ffc0ad235a45c4081904901ba310442f938d1c4e428427a90ef02de31a22fec1ad0a4a35fc8a245cda2e2040c82480ad235a03b423b80491882218442f883d271a13d4ad180ab21de42840d4904a89ef4514af291aa800302b48d691af0b020002267c68f2361130634591ac80030004249c3dd23510f7e34591b287bb13bc8d74001a35e00041ee83df235511ae0d6914487bb02b48d684a307ba218442f86771f0e4e341ca80ad235a0ac415691a5234611ac8248493234e4e6406a8fd489273fc470885250a5606a4481914488d70e540818fd522e24e9c3f08159219a388485043dd872a02b48d680ed097a11bc8d382b307b9000605691ad235e000482481031faa11ac345868f07be46cc8d891ab289e2d6c8d3446b9faa01948b880ad235a128c1ca80ed10ba11ac6c18159219a4bdc8a2446b80ca218442e8677019a000c03c43df815a46b4345868f236646dc8d84001800245c21eec68f2366513c8d84001812202b48d691af09460e5406f83dd019a00041ef91ab0bfa0a0c146828723263d5c8d143df80ca3f5405689a72b8610dc2c891b1156a006c4f943dd872a02b48d680ed0f0e217425e847708e2469c8d589a708623f5401e8f34872b02b41c9d1ad02cf101c20d8411234e03669f191a8815b03b4082810720923f5401e80ad236603640b3820d00f1059e05691b3020e3f540b3820d884210ac20b91a72362513c8d44167815a46cc8b8816703be07748d7900f2349059e3c687db0f124e343c380cb01b2041c7ea9171020a412407680df02ce42840d888bf1dfa083455e919305060e348d19373044646941938ad30e9645120b3c789271a02b48d981071faa0414824803d22e203b406e8167072646a427791af077e02a406b8abd05060e521dfc1a9035a451408c8fa687534e8c4728283050e0e568c98fef23450e4e4d38107086613043f541678f124e340838fd5020a41248d583932352059c21691a708e63bcca4c88e505060a1c2da91931f5a468a0b3d1ab0726059c8d443938f0e210c05691b3020e3f540328105209202448b884a72bba34ec27785d7234a38648d74167a3561e343ed8789271a03640838fd522e2041482481670afe19cc1688ef303f756b48d34167815a46cc2018b910bfe1c1c5a28507169903660838fd522e203740ac90cd02ce0e4a056c395234e0acc0838fd500ca0414824803d012245c4076842120b61e1c05691af0962077c42640ad81da041c082904922e20e548d38fd5007a108482d81fb0f124e3406f80ad228a06b455e80a923460a0c7ab40ad8f124e343c38395234e0acc0838fd500ca0414824803d012245c407680d91a7621348d281db21de047c0568473235614fcad392e903522af419e91a2815b02b4055828703524de48d140d981ba037c06c84af095646a48d594590a7e26ec94741fb8f1e20243c4938d0cee0acc7ea8065232622fc47280d7051a428423981a9035a0b548d5914503f60464a118e85096246ba1cac2b3020e3f540328105209200f4048917101da3b4c76a95ad235212bc20b905b0f0e1e243c78d3b109a4e3440491a503be07640ed91af228a43bc1ca919301ae0a340fd82d4872b047c06c8307061a2a14113853d18290e4e63490a0867f1b4496e42c19c5638a439d42b58b3e02fca1284b3072509f636b87631861099637894f906360994a09423b8c4608ea135c1d304c253b2132c6ed17a5095e52a93470c52566a11dc65d0dda1b5c38b88d51bae16a41f289530d9a2c642359312843b1bac380420995122c1c0978a2283f34d3460841cd86b22e720d3c4850ffa0b02091c5a3210502de360949f0cbe02dc09185cd07be069c246938f10a61a3c3dc41a78e4a069c04480df04fa0a920d3c71725e6392a05bc7230e2e1c6405a846d0cbe0a0c0d39439016e08fc2e4829328a61e14768849d0752113494a8991135e4d9c41495df0f9223b425780491c8e507205bc1a7016a069432387250d8a1b0435c86c30cbe1a641ef83dd2036577c154871928721fcc034809d0e2e11b4a3380b7091a02144278853093e0404157868b11da3f8419a884710fa0e946ea81e51ebd069e39286b10e4a197c15280b7016a0734360949f0d8a1ae432f828303f208740d3823b264a00b472e41a7816a197c360949f039a02dc14181f9043a1c5c39185c909264a54226820904ae4d9c0d386c50d72397499241a7abbe200c3dd8853034e26bc3f9832d094230d212bcaab005a23b2104c209005a099210ec7230b92124c10e8e0d04124ada11dc7c10fd1087638b82cb09ed082638b87230b92124c94a86c10d721c54331860f04d609949c78629269e410c16e851305d107e697a8991010a577c40187e9109e377c0ec80fd11da383431d84ab056a1fca0e6c65f0e461724a8f80b5034a191c38b846d01d203740eb81f9006a4fcc97981f71cfa124c4c88ddf1052200c3f487e510fa213c47681cd26ca02bc07e806728423d7a0fcc65f0e46) (q (ReplayFast.packedGroup 6 0x4514002857f02b610849cd878d0fb64d0c8b84049805e43bc0d4800122e202b48d4840b009211b423991ab01a23f547418143a35e14fc23340498092056c00085f5028303447ea40ada2e2026c01790ef022e01240d480050afe056c0008ed31daa02b423680ab0f321f6c10781df03ba46bc8d28e21060e0c34702814117fa0ee48308530815b45c404d8049035200142bf815b000202b405587930f3220dc3ed820f01a6077c0ee91af234a516455f83352356505c99540ad88ee11cc8d680ad235500be02481a9000a15fc0ad84f509e246a48d7802f22e240343eb938d015611b42399459235500be02481a9000a15fc0ad814308da02ac01787988287451400280490352056c0a18ded0155050e0a786910aaa11dc23991ad23560ed494b95c3079e41dc18840ad83520004a2c91af22e23a0c35c84ca805f1f6c8069170800b056c000802f080e001405691a70286091c0d485a108da120c82480490bea13047ea45ff81e245c22fad39b01de39aa2d0c6b100090e6e1cd8c32848f050c0028001048e120c67b4247848e3f54000802f000a130621a846ba3520efe0688144848f00bc8248005048e00bc203815b000a0004266846d27460a0c6cd4247880e41240ad939b0f124e340009193099a072623688e4828702b48d38001028603447ea8043005e101c03e8247209200040a180d11faa02b48d391ab07461e1c3c688370fb607240fa81ed235e45c48a295a91baa06a42368cf683931e1c12390490286112c1df91b111de0004002814301a202b407582ab048e412498a81c91faa01948d591a71da63b540d481c7037a45c439d914501ee3a0c0ec8f31235e1d4c8d9444b822e599a123c3bf236200040a180d1015a00bc7ea91a723560e8c203815b01de11cc9d1949b050616d42dc919300ba091c14391a2877f00040a180d11faa02b48d391ab07460014017840702b610cc8d484a7077e41249cd84730f0e13bc41b91af098211621dfd1ab005e001421991a9094e02b48d38001028603447ea804300ca025c2038099077e06a40de9171228a03dc82d8e8303b21e1c8d7884d03ea0f8615580ea877f015c9ba8143800a00bc8778143086613d48d44143a1de001401784f109ea46bc8d48435077e05fc0a18567156a10121dfcfd5235602b48d3800502b606a46b49049039206f40bf856711861d3c383407d9faa056c03e40ad800a00bc21691a9015a051627a90ee815b001400080ad09021332056c001005e001421691a908763f54203815b235602b40f68145037a13bc82491af27361e1c2bb88370a4a4b7c9d2414583da3b6427791af07c215ea056c02f000a10e48b8811700be45140569361028a41240d68b33148902b6000802f000a10e48d888ef085a46a427791af03ea03ac2bb857b070a15446ac8548800b46b435e844b234e46b40178005087a133a002d1ad22e203fc05691af0896469c02f802f080e056c7ea80050b424124235939b09ee05fc3c881f510560efc8d5849f0bfd168607f815b000233dc29dc46d090e46ac24f853b097900167ea91ad22e202b48d7844b234e00bc203815b035213dc82481bd228a07646ff800521de05fc27a8cc3235230bc6e244f781fe056c01e939b0f121e349c687db01564d649a1846d09ed00160d48fd5015a46bc8d6802f080e056c0de914503b237fc3ec87d70cee4c8c82d8005031a1306292928c815b46b400080ad035213c487780d11faa45c40ef8e1e815b45c405684c088d7056c657846b141902b60ef91ad01fe128c2c0844b234e00bc203815b000203447ea80650b4212f42368f252092024401e939b015a1e1c16780cc8b4303fc0ad853b90c219dc03f444ba35a056c000844b235e1604251917109e243bc0688fd52c3e3a0c3c881a910560c24468444ba2e20f048d6802f02b600047698ed50b0e1b7c87781f501a23f54221844b2c3e4a343c3878d0a4a15ec41b87db0b4235f42fa91ab127245141da95c30a764d0c940904900ae26e236fd1ad005e1b7c7ea84f5235210dc26746df829e46b42c3815b00ea05fc51345f58f0207c4b5291aa86130004236847719ee4122017cf9d000235f40178a63061247cc2bd402f805e46ba2e7c3091fa900be6be9171005e469c0ad800109de46a44d391ab074612a42e78fd50086108407b807918c61e1c2928837267e11648d6846d0991173e531816f098313c4877402f805e46a41ee8f9d1afa00bc8d484f521de07d42bd440199e619ec8d9402f80be3b4c76a8d95005e598c92a85a9184a1bac7ce402f80be0eb41f48d950aae4eb402f8d95075a0fa405a802f1e52017c6ca84010b524952200c05f1b2a0eb41f4865d1da63b5461285cf0bea1002017c05f1b2a0eb41f480390dbe00bca2791b3042a16d48c9846d1f9e412424684c08dbf00046d491b1178a3f5421586c1968213f45a245df89ea1b040b790ee892b12542ef8eb28d8313bc27a91af282a43ba35ec58722e11ae621a8fd48d630004266415b82b645c2351d5ad23511a1e34391b28ce74edc351415b82b200040b68fd50ce643bc0ad8d5521411a6623b90148ce719cc0b490a08ce705b47ea800101a117fe23884bc872b13c48d7410b80a2052a076d007228902b62c3816d164a416a000c0ad235a0f7c0858fd522e205b41ca8bc7015a46b40858fd522e2) (ReplayFast.packedGroup 6 0x63c2038bc4831f00148508045235a46ac23880f501561e6c415849f02ff13f425e416f884e17d20a2d1ad234e106c8d691a702b600148508e110f2e1ebc07a84e91b9a005434c41419faa464c0ad91188217533c7ef92e8818b001485081ab021e056c0628dcd1faa042c8d3411d800a428408781d90f8a0634292815b01fa083c2bf85830aee46ba088c15b0596015c8d2410b875e015421d88ea818b001485081d9201646b407b8d45234e56b492791a90a4a105c803408783b20014850810f21de021c7ea80f71aca35143e291a7031a14949274087a1de13d403ed6af2351015e07e8826801f003c1d6927b042246b2024c01b236100beb0f821f16b5003e00290a1234e012c8d6800109d2106c00790ef021a45c42c881db1cfe06c40d59049228a07c477285990eca00ba007d1a7235a106c00290a109d2012c2c881f5001e15542cc872d0eca073c017c57d0a4a14fc42891aa801f16448b891a7235a106c00290a109d2003c0c0802f157210dc8d8870900362b32017c1f5000a428400081b1035641248a2804f01863b94ad38494801f0014850815b25ee282c0d59144800b00bc06291a7009243bc08b8005235a0c248258fd5010e0502002c005009243bc08b80c5234e00bc8258fd508420512002c00f2352001493d802f189100163c4883b001e46a406291a7005e00140008407086a12fc2198fd519ee46c438480432092015c1cf83b507f646ac239928707a9015e00791a9086646c447780050e1212fc02490ef022e03148d3802f1da63b5402b86cb0d7e1b2458a91930ba206d42dc8b8480af003c8d48001005e001425f8cf7209210cc8d888ef0f1a1f6c02490ef0afe056c8b89343228a3b6420286f31b9d012600791a9018a469c01780050afe056c000810b006a04648a2805702223f540218049235a01f43c687db24f612fc67b917126864122024c1111faa042c00791a9018a469c7698ed50092129474a91b28223042c00791a91da63b5408891ad023a10dc8d88e950d0d04760078e39235104460858035001e2a8c8d44057823a046c01a800f235203148d38ed31daa101c20f8056821703148d380010216101c21085ce8217053c0178111228a05bc0858fd482df45c406291a7005e00142bf815b00ea02b40bf878d0fb64d0c22a9048828b00bc0ad939b0283599c82441118222053c00791a9005e00140008591028205fc0a3414180a25702088c09b029e019c00791a9018a469c017800103e23a146bf80eb235614941558097028e45c40bf81db00a2022421a91ad093e03fc65440ad8086416a007c02f001e412427a844b21dd003e0a28141000a04448d684bf018a02842a991a7081600bc0ad904b015a3f548d5849b01de129c32e8ee9001e175c2004141818a469c205802f02b6000467b9049028246ac23984f521de412c7ea8d6927361e1c2778837235e4e948b881f50bf90506000802f19ee41240a280ad818a469c017904b1faa13bc8d795a70159044606291a7000212840248110818b00bc06291a900be052c08b814482230efc7ea40c5818a56b48d640c5875a1732043c15b084e4e6c3c8882b0f124e3407780050afe12f425283a9236501be0ad840708623f5407d853a80af234c8d84049805e00142bf815b0612587c10f88d0805f00140179049010e056c03791a700ae46b48b881bd228a07642bf81a901fe083c3ec86772c3e3f543ef882b0836012408880c5252e12f423791aa8093056c03791a700ae46b4017904922e206f48a281d9000a15fc0d480ff041e1f6433b961f1faa1f5c99180010a4a57ac02440c5893e54248d5408782b601bc8d38057235a00bc8249171037a45140ec80050afe06a407f820f0fb219dcb0f8fd50fbe20ac3eb93230aaa11b42cc859125fe106c6208765097a46a425291b31c5e50ac8d291a3065a063c292929480af01bc8d3802f209245c40de914503b200140d4857f02b6015c7ea804301ee083c3ec8677084201e202bc02f2092071c02b80050002031421a808702de43bc2658ed31daa124492e8394818b00bc82481c7000a3b4c76a91a9018a124492e83dc818b01bc8d3802f209245c40de914503b2071c02b81a9000a000406282830afe056c0008ed31daa03f410787d90fc613bc8d7829d24ba464c2658299009a10fc8d191b10432376a037c02f209245c40de914503b206a4002806f2b5a0504123d2d31fa905068d4857f02b603dc10787d90fb619dc0a09193082e57ca0a0cd97091a3b4c76a8293053a468c57393d680df00bc8249171037a45140ec81a9000a15fc0ad91ad01fe083c3ec867700de05047ea8413178d050603781118bbe46a2037c00100de5a4c7ea406f805e41248b881bd228a0764002857f02b606a48d680ff041e1f6433b806f178d03462368487022212f2037c427235900be00281a90afe00bc8d380d11faa45c40a091ad00de101c9f1841280df03bc0ad939b09ee1e348d787db00dd05060a0914522e203447ea802f234e001407781a90afe056c00095ad2352105c9cd87890f1a4e343ed820f03ba469455f8abd234505068b880d11faa00f407780a1000a15540d4857f02b600040c1934303a21f643eb872d0cee4e349cd80ab080e11b426590e681a300bc8d3800101aa11aa024c0d121dd00be2ff8001005e43bc0248141015b))) (q (ReplayFast.packedGroup 6 0x1e48d3807d20920114078801500aa091c056c065015d015603c91a7080e01547ea841701b1015603e9049002a001485080f100f2469c02491a5057e077400791ab012e56b48d4806b082a501c8d8938d1322015477e407d80f2469c8d780011da63b5403e840702ce46b46cb9361091a02b203ec049234a0afc0ee800f2356025c00290a100fa3f54032803f01ee02be970905a80fb01e48d38049234a0afc8d780011da63b5406a91a900d601f48d68d9726c2123421d80ad86aa108c92e84c880fb077400791ab012e056c00080ff0b0e23746f0882b0352034479240798092469415f81dd001e46ac04b80052142056c27480591faa01e4033800b00d643bc8d48087209201f4055846f235a10d44da40ab801e46ac1d180052142012c0ad83d3107220fc41b868508b204ec29281a90356533c8a2408788e6257a03cc00f2356025c02491a503ba0afc02c8fd5000a428403c807d209203c4239962f280d01f6203938e80f301248d280fd001e46ac04b81dd057e01647ea83a3000a4284274804b02b64dc4798883d0faa0f4c236847320923b840d4805680b3019421080f725c202b2024d1af001e46ac00290a1000207dc24291a300b2469c02584e9074601247ea8065084203dc05687870f1219dc41b883b07a611cc8248099066a46cc66488cf03b2076c292914521de38149744049800a428402c91a709d246bc00791ab02b6000402491b31c5e0cd4824809b08e6257c0879144809301648d781f700020124242800f2356468c31d91a7000201e421f899123264c843fd815118da02ba03cc6892361016602482470092016420b86a280b30014850803f235e07dc0008049090a468c82d8789271a016482481b1157901663c492fb0f0e1dcc33b80f7000a428401f806503ee000424291a306ae003c8d5815b0132365c9b083351ab60a0c0d491b3282e0aac15c8cc904de4c8400981d90271012600a9049235a46bc0008099066a0f7a00ac005214206c400a402b9b4a15d2007c02b20920124027807d001e469c243843124f1003e00781a900fa0ed403c914500b246bc0f280052142043c015904902b637343d580cb031a14942318483235a39fc8b8400f80fa00ac8248049009e01648d78079228a0014850815b0002030c2418487235a469c20d858109d2021c29186f5001e02ac5224087800a4284087815b10da4bec0558dcc80fb0164249404980b246bc2268fd501f2012202cc005214201e48a2810f005641240438483090e46b48d380591faa03ec05587ac80b3021c0159049090e469c24191ad08da001485080592352568c41e8861188245c202cc0870056412402c80bf000a428424391a709d2012c24191ad083611b403c9145021e056c03e91930182373455c87b3086e21048d885b907b1030600290a1015706ac8b8407d810e00ac8248483235a000463984ce80b300140159049010e121c8d38001214201e48a2810f08da120c8d6805900fa030202cc005214213a4025841b02b6013c02c8fd52326587c3c4883b25f60f646b39222810f3e0caa991a70056412400080c300fb06a48b88005214201e48a2810f02b637343d781d91cfe46b403e81f5010d01e60159049015646bc8b8853f28ce469c03c91ad018a11b48ae841b000a4284274804b073e0ed41e991a9107a218462040c5828602ae03c91ad005641240559171018a13c487781ed019a469c2438464819b03fc2c0815b03be083c3ec87af0faa027c00290a100024024005800d07c20332055c02b2092113403c91ad0156013c2c084a3013e0014850800103523b842368487234e012c274841b01da12f4430883d09de13c41e991a921de0e7c76c89011372373a076c079020246b2055cfd501f6012203cc02b209201e48d78483015503161da80a880f314fc471402b800a428400080a1008a45c407881b100f200548d7802b228a14fc0f8924f1576469c27480c521de325c2bf8780818b14fcad3810b25d20d3c7768f6c805745c403c91af000a42840d88015021e076404381f500fa1ebc80480c5234e1f5c9279323005501f63ec811c80f3113403c8005214206c400a84ef00f901e67ea80ef009346ac00290a11faa00fc0ad8049235a109c2c084a300f21e4441584bd08da02ae2779509235101de00290a103da03b48b840499faa000402484cd000a428401f815b08da120c2409049234e10842fa81b122e101262bf800521423f5401f815b00ee1e3443780ab234e108427484ef0a4646a41da9077009102ae000891d085a02a627791a880ab0a348c9401582b6051400a806100aa3f547db828302fd01560a28015235a000455384ce802b464c14691ad01ea0014850804501521e5c9b5816f236205140a080550156043c8a2809b002a056c0008089080e10c48b891a90b0e3ae425083f903ba077c2ee91a5066a46ba0b7c141028a000475840ab828a46b400290a1008a056c0b783af031e02ac7ea85f5119a11b414182110282018412583e90b921122108c005214201140ad91ad02de063c0558fd50bea11b4a84417f850e50248d140ab828a0004b49816f028a0ebc7be91ad235212840b7818f01ea0014850804502b602ac3cb879b0f5e20ac0bf813a831f104422e91a882df05148d680f5000a4284022815b000246ac23880ab0f2e1ebc09d816f1faa) (q (ReplayFast.packedGroup 6 0x47450e8a19045628a436886d703f2289c2a98769041628bc386824b2222286c1ac855d140e222c14b424b841628bc38681f9144e1da436b8a19045628a43688a17015e196459f877f14364ab41e8965f05e5082e0fc8a270ed21b5c50c822b1452082c1258a06841707e451383cf144a154c37487690dae28641059111143605bc511420b823a1dda0fcc20b023a28740fc82d1142d07e608e8267140e28bc3868a1d045628a436886512a260d5c1ac8a1b05c6208c51582610b3e07e2133c22b14521944517870d023a286466f877684171b5c50c822b14521d8c105824b87a228f450d8a17015e09aa105ca19045628a4503820b14361c4c16c865114324f74511420b823a15fc105824b04ce1c3c5154267823a287450c822b14521b444b487a91b1218441ab85bd24d202bc3318661069a0a3c515424b84561944514411d84d228b41338a2f0496047450b424b84d228b41338a2f04de286c36b82830496145a137ca19045628a411c826b8cb22cfa133c269145a08ac514826b142e02bc32c8a1908b6099a135c269145a092c503822b14521b441b18a251456192c22d81e5143509a61158a29049628ac325801b1432597c25a424b943208ac5148a2b0c96092c057822504cf2cfc50d424b845628a4515859f0e1e2b24308801b282228b20bbc55502ed08ae1158247945a1404511422b843a1da451184ff25c6051210fc7112781087651384fd1445063e35a818e80af077402b42198e2e299a0c6c6bb031908463b68972841f3e4c01b420d879e2c0a0fdc11b228d07b62d48ba483cb1c445a441db8de20d220c7c6c314d90636359822a831710f469f41818c9a30620bfc2f714b905ee2038a3082df04dc26a818518264c6caf84167825e55c20a2c6c1028a059c68f8a1e82cf140c5a0415ba582051638d8b4c816f1c7c05b4073808201cc4534143840e30ea0a0c1372a9e15ac11a83c10ba904ee2d18608827318a449d411d863e22f2088c64d279d043e3b186e90f7d04361ed9402821740f49e0846f17ed03f61bf82e315c23b0423d40fb8ca23422051c4530c9a061496395f118de0774408880b1026226495988170fa248bc2998f6303721a9c26e84df04ce09a405280a30c7e12c498c40f58db24a2a078d2b52c8903be6e380ed9ec2103c7a840e38ece521a06cc623043903562a9911081831d941bf8d1f05c627dc51b94630cfa4bdc06f82c50181034e09b856a81a30b8c53e40cd8da635da065c5ab0ba50316071868281833814aab40af8ebe28a2055c273017502a633385570cc20ad2044c6670bc1021e36c861e80fb155c1aa80bf04d60cc203cc0f9264201046c6407798ce2c12037c37f027d013e00d818a809305947e2402f808a2cd401786010ca20dda022c601008a0a4457482d1166a1944017804915de2b94328804b07962bac25f84b528c204dc57e8b231f65012e328860c80932bb430b8aee808b141c300402f8036180200ac76725d5003e33586671711002e0288175029100060009170800b0cf4a294001800a469c00093e300fa46a2002c001008a0054824800b235a161400791ab02b600bc80e4001801601148d6858501fe003c8d584a9000a42842038001234e012c1d1846f097a218441e95a0800301f48d48407008a0054824800b235a16140ef8005214200042188fd5009e01bc0d48f24808b01dc00791ab008a469c00584a903be025c00290a100b23f54043914500f202240244079801e46ac04b8045234e002c25481df00ee016403c8fd4811307b42ac800f1da63b5427791a924f6100c1db93312a161bdc2fc4087821e06ac29590091b664e0a03bc00b000201dc7ea807900fa425c8d4407d89de002a03cc435015101de155800b00f202a42038001086646c427888ef21de01dc0754079808a01d403c4077801e46ac0f695b900ed01e67ea91a7000a42840ad818109d2108452840458016011487784f90d45011602292d31faa01e48a2809b03da019400791ab001612a40ef809702b600042c183e10e4101e67ea80052142003c8d5800b0a56432a027c03f20b61e2c3cf4045800a42840d481b126c24122005c00f2356002c253849f235246b40fd91af001e46ac00584a7235212ac8d98045000a42840278fd5007e416c3c687db0f1220ec3c3877301a6000427483a307a611b42398451089e41248038099228a07c43fe80eb234604440d493212a2e464a027c00f2356002c25391a9093e46b425591b3008a0014850843527c6469c274840317222ad48d8801b19a1012600290a109d2003c8d5815b21de05ec086946b010e4122022c40727c6469c20f80488017002c1c980452366002c1068fd5009e4b4c8d3404f808a46cc00584070816107c8d48049972246c2005c049234a077400791ab012e0014850800b1faa00fc07b82b10159002e02491a501fa002c158804e80ab21043d9400b801e46ac00290a100ce002c03590ef235201548d680d5234e13a423780aa80ab01ac8d48005214256b421a91a709d226d2027c049234a077400791ab012e0014850815b00024dc4426883d0faa0154824804f00f206a4061846d071a084c2bf8587011246b4550843b2352568c8d3407983ba003c8d58097109a1f540ad805680ab077400290a102b606c402b4045809246940ee800f2356025c00290a1057e) (ReplayFast.packedGroup 6 0x71c0df81c303e2047c19b843f086a25a42be853f20a650e4183411f823e30f20e3c5550ed2164c1a78c2d06be071c69c9283003e0cdc0fa8c3c866f05e459c833686bf25040498091012a40ac5398f0f205240ec2f185db206210cc81c43498ed24d3c1a1c34312e20b444aa43438656347c1a78337126e04cc186851913110cde47a82d111e50cb6960894a843353dc10c41a5834a191a195c643186d04c604980911f1606e40988a1886473cec4388f8a86233e2c4c0430f9e762762186c81b12b90c2604b9220860f025c0488e0320990bde96b881c85e321649d742e9812e024404a921f24964962173c64320bd0b86712868b1c5900262f1800885bf0dc4666413982722c2a15fcac51922081c68642b9984e0a8215aca4d05ce0d12155d40f055100e601c893d2c1108be117837f0eb503f607e875a853b40fc4dc428fa4fa0b64593402980520532143d0851a3202d4a8a426f83f202ba136ce151c2e1cea135c2212ab509a621b873e840b081493d425386d60d0a102c4050c4e2312101c147175e2eca0fec4890d4e18e20f2c3e707da016c42241e19f2a40ba03bcf4f0e6a01da0c2cbaf1b620aa20aed1fb27c1056e6738421082e46d20a8c6510d9d013e2808b650c921c3c02741438de20d3423d837f06da54340f882530eb504e66378b1e822b186c5c541138aa612fc23c40cda8662ce2056c15d0095012602490d680cf04cc2b54059974e2c7a009c5610dca1cf4386857f019a11b432984b90272050c335866d0cde056c0f288d72766231c46492bd09fa1424282835f10d6205c3e88859040a49b4033801303060cac0d681e103fa487c26884d9089a02b422f40138ac2033432984b90afe1b942368139028619b4337870d02b6235c95e850906be231c40b88c910b20814936873d0cd614143e8806702264ecc43584fd03ca06a41938013243e11fc0dc844d00b2239c1d1966d09f6080c22f84d11db202b60a8854b139a1e9a009c561019a194c25c857f0dca11b409c81430cda19bc386815b11ae4af4284835f118e205c4648859040a49b439e866b0a0a1f440338113276621ac1ac877f03520c9c05280a71f3202b40098115030a07f427682031db23f045509160840744745508fb883fb13ec18786ac830b1c342b085050cde19ac37286ab05be13ec4738dc91135045626d82e10229044e0d48327030a029c0d691691db244a4009c7a5162e1fe4009811304da0cda0c2c46d08fe41cc02c8ee11fe9019e23693851d4a15ec23681f103ea061486780672cda2c5c0dc80130226029c9234185835206ac0d681e120fa33dc810415b819a11b432984b9028619bc336857f0e7a056c9c28185040608142bd81f103ea39e40f08e52830b1cf42bf815b019a11b49c284b91d45056e066846d0ca612e40a1866d0ac23ddc753857f040607f42638407099a041c0828dc11bee01949cd86772845050e28385610dca1cf42bf93e71aee4a7c46f86d10a121414441858902863e247bb8f6d0d0213342eb81071b824e9c178878e828706a49c28ea50af607c473c81ab035a388c67b8df282731cf43338d7702724e148198f7e82733e246678f76819b03340a18139019a056c328882e82b7253c0f282688273056c36885610dca19446bb86670a0e32cc386815b0da2194438e88150ac21b946bb866711ae0d6409c8a3f09fa32641b188bb174d056e066882f0287158437286490cce253c6bb40cd82721cf40a18dd702b618a433d85af0d8e03340c2850909fa09ac4ed8a6884d719ac2a785610e7a15fc324954504de1b9a0c2c54f0c5216bc2cd86c70e7a375c33d85610dca1c342bf818527ce23641358649286a2214137c44d00563e22135c4fd1a6d061639e8dd709fa410a066c14302b604e46eb85610dca09ac0668185116e340c1ac866714b632da066cd531a46192433380cc84d71cf42bf85750272050c6eb867b0ac21c34335958f1f12236491288c710e61924abf826989fa34920adc1390286375c39e84fd0cf6375c2838b8b2b1e142447088352776375c5c5866b1a7a326c5358649063a3cb437341438a0a04e40a183590a0e1584372873d02b623643a39541190a33d46ba8cf282b704e40a183590a0e2034439957f02b6301ca9c865518fa331c66883631769056e439957f113a04e40a1850702b6099e284804a82b70c9c5f88c0d180a1dac19183630e062e5451f83fd1815050e59488e1106a2364296850709fa14149dd8c7d1806331c6688c0706c619545da413982b6050c09c415b84d64b040ad826904d6099c8088c8f0c4e2ccc2848a4884cf1c3446c88e10a1620d49dd8c8c82b7056c0a1826e82b714140ad413984d606a409c826704df141463d42679aea099a09cc26b09fa16d41378b2911c220d428481392776321a137c35914b6321a135c50709fa3402134c50709fa340440784fd0a1233f44ed8a5e827333f409c8a5e84cf099c2828cc12b1e23644068c012a7232f2133c505156d092e1748d6084571bac36d421d8ed218a43808be524cd082e3878ff284131b5459f871d046a2084a5a82a083f308240988133150104761c28a368097288c02585011459012e025822b1452222408e94af1455047637692850439012e08e8a2d045628a400d81f9144613a402541f9845628a408e8a2d1432006c32884b4823b))))) (q (q (q (ReplayFast.packedGroup 6 0x69433094e70e1a025c04a94c7011d02c605885590246153c00281a5069a1984a7380050337025c04a81c720264962058c1230a9e00140d2834d0cc2539c2a185450336070c0e280b1038f24544f882071e821f2c3e99225110e1d1c3458588838b153c00281a5069a048c33094e70e1a0254349869b0dc6250404786671821023e0918005011e24544f88f4104761f4c14b89fa8387153c00281a5069a048c33094e7012e070c3a18301122a27c410388331e81070e2a785450336150c0918005034a0d3433094e7016215844f840b188c2153c1a68661011e025c04a864924b2529c333886306ae296405e81c3016203ac13982a48387048c00281a5069a1984a7380bd0e7a1c3404881c3093a0f944a788c68387165c1c69044824727fc091832d135a001448b8097012a1c3c32481c31192231c3e888631e8249644fa83cf1409070e36a8980837f192473d412393d227640028917012602441888093012e1f2c959830e823f03ac139955e819f1b4ca68400592960cb408f8004810b1bb41908c1a800b0214002814c810b0214002895b130e024c04a80ce810b0214002812305a2024c04a895b12b225b437289328327191434a871c8247021400289510ac2268c1688964810b0014374876302460214a7c929b0c6a0e1c04780eb012602549b1914902060bf417d8fbe810b048c0028093012a064c0429137012a024c8a5838d1251033e4b886551a9d0216049809502460014042819326c6033c8a887570d1645520c9c7630dd218d2091c7630dd2001431a808502461e04048809529f2415482782fd09e24062042c0050ec61ba40498097012a021431a914e810b001404281238ec61c5436b81c3038a071a042c7630dd2025c04880950c6a414a002c0850122025c0df80050cea048c974901f032613c483641bf832600140918085037e507c04a809126c64ba480c9055252e13e482841bf8326001409194db2a46095c91381bf0326548c09180850126024481b903b03da40b212bc005024653d20f6c74513f2156c4f54193800a048c0428093012202540c981f103ee19d481594db24d215d20c9c1230aed00160f68c53010a048c0f6827d000a538c2a0955c800b02d4181808f012e024404a8bed27d6414c33a83c104ea09cc0c980050cfe258c82e907124b641b43a28a01137e27f432492710b3e187494c41ed824607b41de8463077655720f6c0850122048c04b809520a619d419e819310b6021404880970cea0254829833d20ba064c0918091012e0254829942b0af241c483687450691048e04281230aa20d54a8e4123824628f405a894f03da048c05a8257012602544fd8995136628fa12bc097012a3de20f6c097012a27f4a2a8a0082470d5436b81230ec60b9a091c551010a0d540498091012a0e1409181ed2056530c816832b075107b61c283370247024c04a89c513f22c7c5af86530e1a49bc3698de6810b0d5436b83070ec60b9c09180bf010a024c04a825703da270c4c7913912f107b604980970e2207b479d4257812602544e0898d227225da0f6c6d110f207b4ab9897483db21ec41088790da22574ab9898a810b048c0498097010a264c4f0897f12ba207c43c8f3b13a502160918307010a02fc12b87630dd2024c04b809508ce0ccc8a74123860e1d8c04280bf0dae023c0498097012a0d14233914f1ce639d4149836303da250409189c913e20bc49364363811e1b5c04283070ec60d1405f8093012e02548a0836313c239ec4fd434581660d542a8857312ce0a641a2838101d50d8e05f86d10126025c04a914108ce39d446394552566275c79d89e286bf25744c24343930e25744b84307817e0c1c1a1834993f20d244e54343860e02fc1a189df0aca0d8a1a1c0970686270c9c489c8860f021405f8551060e0e4c2a880b9017e024c04b809506be0e141ca83b522ce45448ac82c328860e221dac093012a12e44e5898b24de20844709010872b02fc1ca84b90753272c1ac898a872b0d5436b8093012a454414c942b20be45b434491570dfe45aa1c9d2a326fe292a1c2c093012a26744c3865306ef353c4b8435f8aa2023c730917d00721384aae43078aa2021405c80bf138a27e4329830706be24ac8be84972ab90d7e4fc89a30126025c04a8b1f24de207444c925913e10c1e4d1808f0126025c73985490a8e138c2708559007250bc58f40858126025c04a80850ec60d7c0cc8307134627c44fc8b1f24b24efc9374307833202fc195830686c7024c4e289f113f20ffc4ef435f810a1d8c049835f13e227e468789de86bf02fc18383430693024c04b809113d6487c7b58ba28687025c048921f05d22154959935c866f0c1c0cc832b8126025c0488095243e215440b832b132a26a49378a008657025c048921f10aa218c40b865301260254174864528f2266a183c093012e02544ce89cb139249649c488a5138620840cc926f131502160e283550dae02140e3c6430e75047e0e3811e84330f3c23341c7810a0d5419541bfa9ea53dc9664085812e024404a87170c8e02146f182191be10216323940d0e2e02fc0df800508ce02120dfc6471d26025c04a8e411e0a3a24a888f0a823f1da404b8091012a047c32393b91bc63c1497a9511286d047e196864306920d0c61689410aaa1da404b8091012a30dc1a78ea10b26) (q (ReplayFast.packedGroup 6 0x495420e8f50861f0d646c442bb9fca382483241ed85e2424a0f5c66b0dc617b466c93c11aee22540f58fc9057607b2186cbab11162382085c59f0215022637180888617199c44f88db2a4a3e4207ec76506fe54343de86f101f90c26079828d05a90c1e5858e13163d0c0e3a48bcc833f0b8c0cf42f78ca6565a0f2d54903c90bc61d9908085d30dbc108405980b22c2a173c6292b75071e0278b8a836708e40d9405783ba0ac402b87db038d0ad62d18bd6852f08fc2b64281aa361db44f640b78aa602dc04342798db243620edc1db1f69028e17f82788007000c051427d80063782132c00311cd095e0018d3a83ff000c0ff423b80064c620f8c0031e9907b6001880083b7000c3ba41c780061d0200cc00300310716001877883871d5c1b041bfa39e17248cb41b9996a0c2c64e41b78cbe02dc86841b38cb216f2033c73d00cd06960f781f129f106767478c150501066e68f80cf033613fc530419b8a1a033a033cb5d019e1874288819b0796194440c806714e2347c5b5419b8336140c50c419b819e144468f8b0a832734942818a708287193c16c8982826305c40ea40cf809e033a091cb51079a2d72067cb7516e602c658480cf016103c66a58c2d1a85033e07886e916ba04cc28a8b6b185a56ec5cf8b6f0c222db473486511d8e043c58e871305b2033a078cd7d0642012a067c02727ba2d4451e8a8a8163331c4a48d1f09fa335204bc97b15e10256205814481270aacae74091924a2c4a047c1a30342007c15a407d95be199c57140558aaa1db4af38669172d004605f94fe801b04ac03e40058da61c72001c04f00060cb44cf832d0006001428188f4800b0cb400181231a3e268c27e899e80070b4448f8011001a00141968093012e0244001897912e2241c585897709aa081c5f04003811e00440918003001a0cb402a80b1026e0254186898e8163273c5af899f061221c47a040958126025c0488322811f000c0088123001a001404980971222243c79d887b1042257448480558ec6050a008c093012e01543e592b3102e004409180030ec61ba400686d7000a06944bc895d131e0d346b892631a3e11ec1b6950d03b64ad45dd822e80ab023c002832d01260244485805512e1023e00280930122023c04a81b70262080447e4095921e140c474408f9a3e048a008c4d70a69000e00680050126025c048800313d6246c4ee8f3b10f61f4c0d940038022000c047800d16be277c049809701223cec43d87d31f162c2a001c00d27ea024c04b80950162228c43c80cf000606fc0068097012a51544f04003801a023c091876927ea02c44518879019e216445288210fa6226400281a5065a024c04a80f1134249bc001898f13860d3457940f1801a4fd405888a310f2033c4318093012e14d434b8649118d02c60068097012a02c492c80cf8126025c29b89e28163025c04a92b30162496419f89fa816321ec41092b302461da400281a5065a024c04a80b1135249bc4ca834d15e6272406789d68163025c04a9258811f001404b8095011e21dc44c92591229023e00680051222024c04b853680230014047891b122a001400680111221023e196800d0126025c048808f13d626c410384d717c1023e00693f50126025c0478f410f961f4c959923b12f21b5438e864913c5023e006832d0126025c0488971134248ec43d87d300a9004604b9388801b0034058801113f213f44ee4011811e00344cd834d024600140d280108163023c09186d7000a06941e786e90ec602c458f834d08f60db41bf82e32a1a067429e80f104e608bc13285fb179d02c604780b10c86048c3b186d7069a3fdc23d85392a19023e0068005011e246c1e7891309fa243a047c08f012602440cd83cf1616064c5af419b801a024c04889dd0336207c3e881b39f1626120cdc00d06bd023e0478f410f96205c4ae84fd12ed023e002832d01260244047890a8327316c4ae413d8da20a5a058c4fd1319023e4b8895d103e1f4402acf8b133d00360068005012e025402a808f122a0bdc058408f8126025c04a808f1e821f3c3e58899102e49649378994811f0cb40498095130e26a4324837680ab00340478054816300141968093012a2424937890a811f025c04a9259114a20840028093016249bc047890881630cb41a1408f812e025492c88a510421f4c0918093012249bc58f8d1f12de012c100819a80ab0cb400680050126024404a8915132a26a4937881f0fa24d2451f400d824600140d2834d011e02c40c9800d13e200462a6864329cd00363868005012e025492c88a5114622643e9885903662414001c649002200340018093012e024404a847d255241bc1f89455037206dc25b820107ae015409e41b3824600140498091121a271468f88f90402248c0cdc12f0365064e386819b0c920ba40c9890c833724544e48f411e7249b20c9c097012a3d043e787d31132064a058c08f069a0cb44d4899d065a00143268123034a025c048809524b2199c17488a3134621643b4854d20de405c25989a50dca163c2cf8a14811f1c341968097012a023c4d4864924b222641f88970811f048c2a78005034a0d3433094e7011e1b1c27080b113e21584372819a8163025c04a925910c61924386830128aa231c1ab86d314b2527c4e9408f869a02c437189410d361a4c091854f000a) (ReplayFast.packedGroup 6 0x1d602382fb1b4d01ae07786d90dae18cc6e38ec9067205ea031d6311dbd011e03a85d701de031c023840700c636747648ebd087207cc75d83a12b2a1e1c42183f9095e3b2c2f983651d5d018e07980471b8e10e46d78075018e36d420385d701de12cc36c86b30d5e1ccc393806b0c1e368403196310fde212c27795dd1b8636e427a84f32cb2027c6c984bf098a07d48a083991b3219e494f9677037101ae6da84391b5e0e840358dab080e175c2f98dcb095e0fe49b581dd03fe3662079c047080e031c36c87330e4e1b5c02080f31e6e03e403d878f10120e6474d8319008903ce02380f3087204647a140f38082019403a80c7008e101c2eb844701e63ccc07c807b0f0e4c9cb188edb0be63d4c25782571d2d03ce1d08041080e175c25986d90d5e1c9c36b80f900f61e1c421932709de57741fc84af09ea13ccb2c84bf098a450494f80f3042e17cc3ad826b966e2e4a10bc6b30d5e1ccc393860f1dae3b8c7758e3b013e07d433c83991d160e3459e40f3842e51b2023c0c701de0514135814501de1b640bd8dab1b6a0ac4035840b1b5e0f9c240848d08da36e46c584a7008e03cc146845703bb07746cc417b828a1b6439986d70e5e108420b8f4907ce123423682a91bd60a347a2815902f509ae6ce84171d79031e07780c70db21b5c219863282d7344c69e40c79b8e0ce421696252cb23b2402080f9080e01ec3c788090f1a21bc3ed8f430e621ccc393872f0afe12fc06382c109d205ac29181b503523ab475540c7825601047a187330e4e0e640638eaa82e31b7447240639b5e36d46ce80631b4101d61098dc701de3b2407c8f4302e207cc36c87330e4e1b5c755839900ea09ac3c788090c7a0a0c017426b80f6101c201407583ba0ac407c8f6100ea01ec0f8878f095e20247c6915b1e1e3c32109c6d90dae18b2063c16d01f21b6436b82b103ba0e347568213165e0c240d4857f0a26031c56c82bf09ce16dc44840c79e6637a4756863d03520a0c06341f386be36bc0268d9c82e31b6436b925702e210e4315417181de3b247a18f610233371c02082b10e621b6439987270e5e3aac0ee8119094e3dbcb1483af090237eca2b81f3058104666e380f9082e07c2077c34501dd045eb2a966a81df09ac19a835702e2046408b80ef080e09b436b86d92bea175c35786b700360c6c5b3838509d236ba135c1710256045c39886d90e661b5c13592f900362d9c09b81d506650cd60b88119022e03bc13686d90dae0cd419e95f5080e175c1c2433d85fa36aa19ac171025605e408c4171822e1b6436b95f5023209b40778407022e0cf41b7837302e21acc35786110c0e23bc19a8d9306ee0dd42788dc286ef1abc47b43758e621c9c16581f719f2070a19ac11904da03bc2038117067a0dbc1b981710d661abc30886070bae056447782350db203e49d387870f1e4c9c4048e6f06ea1a8407c87330e5e0a947678e3f020a0e4477b833509e23c221bac28311de1cc439987270dae1cbc13082ad09160a9416a8d811d1604141c6868d1dae0cd42c9832907350dce2eb8d8f1c36383c021836486df1b6430195ff0d1238b219ec611088d0cae36c832a829f175cafa4119822e04640a7833d1b1e05a46cc433d8db205720a7c6d902ba04640b6816b1c0d046636b833c822f03bc203826d0e621ccc393872f029e10ccb128dc700860dbc16095950f0e1ed41b993e1022e046472d8c5f1d010dce0b88e5b0db257fc77788b31d550dbe1b780ef029e10cc13686d906e600dca20437388665894274812b1b8e010c20385d706ee05e21b7c0ef029e10cc6e3816b2c4a13a411a86d90dae2994516869d1431053e077836f029e111a1b1cd9f0489053e077826d0db21acc35786b70e661c9c36b93b723f618b41b1814f064a58641ce83990c1e0dd41b88373038633c42be414f829e05e436c91fb048a4edc39886b30d5e1adc39987270e5e57fc78a91470c1e0aac111941f020a13342c98387866a0c6a1b1c6d70db209b431685d7048a0a0c8fd93b70e621acc35787330e4e1cbc1c3815d2bfe3c548a3836302b2183c71d82ab0446507c7198cdd020a13342c9838d066a39121c3c6d70db209b431685d701de101c1c38e1b1c02010c17f83651c1d0e1e36b826d0e661c9c1c383252c6a1b5c72484e902d6013c53543878dae1b64136862d0bae03bc2038179070b00fc17f838506ca3b6a1c2c03f09d20dde18e82ff05fa0d945978ed7071a3a2a1b7c26d0db236d46d791fb09ea364c1b18d8f09d213bc6e19413063a0bf46cc9677165d0d8e36c817102b903be0a2963901de1b6401b927a84db09b478b834580c21b64399872f048a00dc77c83ef091a0aaa136c2350db21b5c12280371b4e0d8c79586330c5a10cc20385d71e3209b4000917f094e3c6c5be84bf08c909b607c87310e661c9c397877b068a3cbc13684af02d63ba21b2c2af1cc656521b1cd8505061b6436b8ef525f21e24346938d00362e145b383cd2a9e2d644588a93017e379219cc1452b5a0d8a076c6331ef501d603a833901d90d8e21584211ea10d7e02180411d7503be077833986be0ce46da435f881a10646d743498db21b5c0c8434580ba59c21a1c9b706c90cf600d8a2c866f182cafa43338dae2a4a196c6d90dae31c2195c6d72be90c8eafb8e0a86233dec6e381452c7e))) (q (ReplayFast.packedGroup 6 0x3e3418884071e1e1b5c36c95f50c5a0abc07c87310e661c9c3978f0d0436010c6dd96b1007e05640ae82c0808701cc764402580361b6439986d70e5e093c012862d2bea4e747bd804300ae3b2415095f715ee2bd4345861480af1b64399872f04420d8a021c6d90506091476482851e190096012801b00ae009403580c30086006c03c80748187006c36c86d7080e18ccb1f40798dae1b64017824500f217cc7bd8f61065a3b2425080e5008211b42838db680f31b5c36c802f071609142eb80790d163b2cafb85012ab22c1a03ccf811eb23b0c15980412b2a1e1c3c78843101257741848f692c5237d203ac6d70db201ac0218245004a175c00d80c30be618cc03c840700ea3d62061d63f088a051203cc1f30bae1b6435986af0dae181431984070d163d9403c8f5280d7009400d85f70c0601967bd868b1f19010e012801b0086015e6e38dbd0be61a2c6e54043804a006c0218f591ec217cc3458f64808700942eb801b0e661cbc02185f31ef658fc0a2844500ae0aa47649629008256540328f6e8087175c00d86d90d661abc36b86050c66101c03580750d163d4c02180798546212c3c8959480eb03e47c08f4b0566099479082fb05fe3cf40f38e5480d71ccc3978057055258a40358ec31ed2010453d959480d71a2c7658f7300825654032c3ab1c85011602795f6804b18442eb801b004a1a243478f810c063d6420c8145088a011402bc0612ce1011607c86d90e661b5c3978ec300823c4c7b496291bea0aa4146825b2bed009600d868f1b79006e0778045004a006c035805680c716e402bc6d90dae595a00dc04500ea009407781f3080e1b6436b80f900f61e1c99380572bea175c5be84bf00362e145b38b59079a3aecb188eda80af01d420380ef004a07cc07c804500f61e3c43f80630bae42b43448ecb1ea616e400d8620808f184c08a403d89d25372012c73301de00f4022861100ea10b4b0d81a9020a1b6407b8529018601e402380c7080e23bc02b80412b2a00943c687db00ca035c7ae95a91d35035e669851b099901960d481051962056474d8c3f2b523cdc6ad8f5c80af03e40d4810500ca10b4063840711de3af42538025007e382c65881591d0e4e9c02b878d1d6e1f6c6ad95a91d8900f607b80c300f203bc0228075085a035c75e8ddd007a009206bc72f0e660aa436c8529080e1b5c02095950f124e340128deb051a035c0d49663036a31dc70e40258db21b5c0a7802481ef030c03c80ef008a01d42168047018e101c477861108da123485581d701ed0466309834281ef03e407b8ebd1bba129c01e81f1004a0acc15885d709de3b2c75b8e191d8903de02095950f124e344728deb004a175c2ec867d1bf9030e03c8075080e03bc061846d0902123475f81711bdd030e03c80ef008a01d42168047018e101c477861101860414b0d962903523afc02095950f1a1f6c26680eb0afe075c3cf8e9e818701e40778075080e030c07781b50e5e1ccc15486d90dae03dcafb8ddc81ef03bc0da86d7188d030e07c81a901863afc6f78e9d27f6035a061c7310db21ccc1d7945703a901e6077804500ea10b402380c70e621b6439980791b720ebcb14848128ae075406140c78c221acc35782c90c0a0caa03cc079008a01d421688ef0c221cc439380c7020a586c6cb84cd01d606a4141857f1b32164c53c81f71b55031e03c8075085a36d40778d9d080e011436c86d71b16030c0d480d70f2e4dac0a795dc818736746c5828d0e5e1ccc15486d90a521b5cb3181b518ee363a03cc075085a36d41d280ef1b3a011c203804508da12346c588e50f2e4dac98e95dd1b96175c164867c80eb0d24022406b9b3a16e46d7406386560112023c0450c221b6435986af0dae0cda022c07500d6011c07780c300f2031c21c81f3008a018a038c04f17bd018e20395950f0e210c9938119080e58c40318edb0742577427783f91dc63bac257809f06ea3bc2022c0ef00d6011c03a80c300f2031c21c81f3008a027417d8e9101ee05b478c8f171dd213bc2578f2706ea3cba022c40700e21ccc39782a1058e10e420388430232011477d8eff09de0e84aee8f0907f23c0c0fb84af013e09dc0e18f108233101c75e8ebb0742577427783f91d7e3b14257809f06ea3b2a022c4070db21b5c07c82ad050a01ec3c7880905aa0e2c02240c7880e3b242238f6101f2010403d878710865774b458f6e80f3030c03a806b080e011c0778433085a3b240f980f900f61e1c3c49327271a58c477781191e1a01e4b3780c71f1a18ec7b74119858e3b24399872f045204640828eab055237ec56980d7035a3a0208cc09d1ab639f408bcf8509e2396a063c4330fd6587423688e51bf5030e03a806b080e011c07787310e661c9c39785d7018e10cc216962503e603e403d87890f1a20ec3ed95c3080a3dbc011839f022e0b0427483d308da11cc6fd810501864a0c0c384850541045e7b787310d6a53ac6248159035235a46fd81bd1d563a042a48e8303b23e143cf81f71cbd03ce76486d90e661b5c39782a91bf600bcafb81c90cb5031e03580c7088e175c02387312cb212fc12c93cb022e376470c9590818f175c10940758dae1b646e3963d00d6371c2198db501de367402386d90d661abc36b80751b424d7c1658849080e577427796591b72370c26281f71575) (q (ReplayFast.packedGroup 6 0xd5c5f9834d0dda23c40bf80d0808700b400981590a1a051410e8769019e15fc02280f100863284186865318c200ec6824043805a004c0ac850d028a011410e812f0daa033c3868043040220c40208c6080871434067870d028a00b4650862900850116328801b002604bc3b48b5d0ad6537409180d5163901061008d8919f64922009cb6b005a004c01fc4fd165d004e5b58041008a2a745f98013007d01160208b6b151600fc10380450c9230ec63240458daa1c34103830f16390106545804116ea00b4027804516121b5402b8ca7175a01941ab8ca50daa192433386e519b10196171802d104601ac652826119421924333859f1ba1015e5b58b090daa013c020804516ea1c34171820700ae018c032835706ba0d6ca3988230306098403589e71aae1924333820b1ba244d446c869b0b4a169c09a812d05a6158c11d406b80360b8c411827528e6533c32f9087069a1c6437680d1062a05fcae38d0b11aa049c5424065840e0e3c41692251651018e016809680af2bc410386d516ea1c341718b6d0ca20cfc09e8d8910c61f4c1ab94731046060ca67826102ce3e446ab8a710dda0c8418a4045805a25ea021c02d19422cbc0a0954f01a608d41e0852718fd01065b5873d007f1414067403b80360352016d2c1004b013c5b940218152089200dc7310e4e00b4010803b004a006c36c86d7087e10d491f95f51ec213d472d40218076006c3988727004210fc016c5992cb1008601d802500361cc436c87330e4e1b5c3978021040600b408384351b62061491f802f2bea3cac1608ec905fa09bc6279658805b009436c86d7007e1cc4399801b0042080c5d780250e5e1b6435986af0c0e4bdc01681d305c20bfc75a82a904dd0086012803b00361b6435986af0dae05cc79596592bea4cb4010403fabea0192012c02500361cbc399803f0db209140298ef9055618dc020803b008610dc72b8e4c8087010c020801b004a1cbc399803f0db209140298ef9055618dc08b4043803600fc36c803b0d5e010439387310b2600b402786b30dae184402184350c1604645c54041803600943978733007e1b6412280531df20aac31b8103276e00b435786b7070d00fe020803b009e006c36b803f008a10dc2188f5109d22d9a022c0410256013c01286d7008a29042b3801b0dae2ebca7f8324808b01040278919025600ec012801b0e621b6439987270dae1cbc0b980831c6e57dcb2c82a90542166425f8593058a035c770403f80ae1844020803b009e009400d86b30d5e00fc21d832b0c160bfc71b80451e9213d4724403f80ae184401d844100361cc4393803e80af010401d804f003610d42188057008a1a3c76140578d1e3d2a022c6d90dae13a42dc8d32808300ec00d8041087e010e01096588083006c39887330082080c397873300860aa402786d90dae0c8a021c041175e006a020c04f004a006c39886d90e661c9c36b872f02ea382c1608b850b72386c01fd5d12cb100ee00d87330e5e00fc80d803a807f58dc00d403b80364e3c00d8025007605d40a2804f0e621ccc36b81d5007e01040228e871bba06c483440419172382a01fc1450dae13fc5e5403b809e009400d87310db21ccc36b872f18ce51ac7a782a914820c8c00d8175028d0096b2c802100361b6435986af0dae009421f84351e560cdc00d8025087e3cac21d8f17005a018c75a40258db21b5c0f140218e621c9c2cc401b8dae00ec02185d7004a006c36c87330e5e010412291fb0506367c010821500d603e401f8ee7055e09549d89327100a1e1c16a838b00e6101c6b680ec807f03e439787330db209146cf821500420a0c8fd85d70e621c9c347807500ae0e2c03c807b00fe00fc0ac81491c1e0b0417080e70be2387203cc7870f1e4c9c404825505aa0ab4767405780ea051436b868f0e5e1ccc36c82451b3e085401082a5006e47ec2eb80730f0e4c9c12a80012cca015a03ac6d90dae101c319842880e701ec03f803f02b20524b30406b80761cbc39986d9008209146cf8215054a1b5c02185d7004a006c6de8da10d1e1a2c12a8dc71b961fbc31985f11096101c0394057880e3bbc2eb80571db6587c3c3884305463b7c2f8868b1de1015e36c8da92c5259a476f8ee3017e390c0a5884b1c1e1e4495d403b8082502c00d82231df2018401d86d9048a0a0c02180250dae015c6de8d8b1b5e1a3c3458ea908ee371c6e584090be236d202bc72f0e6212742eb86d900ae3b9c7a58ffb080e0d9202bc5d70d1e1a2c02b8f511db63d4c07385f11e91015e2eb82890f0e1e24421938d05463aa46fd8dfd0be237aa020c6d7004a010c2eb801b0db21ccc397806b008236f46d0868f0d1658c46e38dcb0fde18cc02b85f11096101c15480739b6a577415196728083010c36b802500d6175c00d86d90e661cbc07c80411dce1a3c3458eef1de218cc02b85f1080e0aa476f8e9d0f0e210c72182a31dc658a476d404180861b5c03580410bae006c36c96310fce4c9c9c687872b2a101c6b680c30c663dec0798289151a3d42035c5d7004a006c6ce8eaf1d86039c347868b1d7a3b242f88eca80af010c2eb86d90dae18cc2038057004a175c34580451b3a3abc76580e70be23af2022c6d90dae011202bc025003636f47738ec301f215a2021c02500361b6436b862d2bea371c7bd8eef0d16) (ReplayFast.packedGroup 6 0x347c0518bfa80c32a6454a95ab152d01760ba943e806f25a401986e90e2a3ca496a82450b9200dc09a810f01ce07a4ae44037806625a46be82452582171c37487151322017403a8c37229a366c17e803680bb25a44c8803325824b5479493cd079e1ba438a87392b2215c461e803724ea03da01bc17916721dda019c7150ed200cc03080370132047403d4037806635f44b480c723f602f4a91926903ee0f3c03093b70e2a1ba408482fb0ab2162c01b8c3d25e6033406f805d19d20b0c166405da3f600dc3088013028a01dc02e817909ca03740d0806e80ef092403b818f0c5d037e21c83ea819b02f4a9180331afa25a40638037027e01842c5926905f6198465f849b0c5e4ce42d894d8818f02f403087150ed205dc4b492691afa0c8417e8147019a012a05ec061021200cc4b483cf0e2a1da405e858b01da03645cf865f02ee170c2e48d7d0dd21c5433e80df0996126c063827906420be40cd406fa3f6049c0bc806e81db00cc8fd8037079e1ba438a80ed24ea049a076c033017a15c48fd8c3d021205e40cd40bd80c21ba43b4914d0b261cd439c9023017a131471a40bd8ed2164c4b486e9229a00cc05e803723f6546438a862f067607a407640bd8ed2164c4b48d7d0dd24534a8c8555079e240c39a803302121c545cf85c30b92051413c81e106420bf405e406180c200cc09a8037027d05760fc965e827f1da410241358ed203645cf840280c30424087803300c225a42e48249079e1ba438a813482431da464083ee821f3fa42218144821300cc1e786e90e2a014c09a8249173e347c63340dd86aa4cba05ecb39289900ce3748033053e064c05e9591079e15c40d340bd8066064c3b48aff1a3e02f4262896900660a7c0c980df01ba35f4ac88109021e1ba41e7818682131ba43b4810902421d5c17d818f02b90486374871524d217a42f981032c2d04261e782e505ea17e4a3b40bd80660422051ca112b562822037c14703c22ce45098a0f141608f4504403381461cd439c82a1208e1ef40ce80a30f7a1cd42a987390542155477080bd079e037c0d6806f027e533c61e8033024236fa09fc0a30e6a1ce42a9855505423b8405e80df035a01bc9ce83cf0dd21c540bc813f02e101be1e786e9033e01ba0d6cd1f028d067e17e8d7c80df4e7438a817900de05c20cec0eb090a325208ec6e9020a162c71a914c817b1da461680d907ce255c616814512d21ba438a8fe90be217ac2fb9269031e0cec03940a3a08e56442b880bd01be2d2c3b490472b2215c405e80df01460f3c37481a706621c540ce8219017205dc4b4862f2b9210cc68f8715025a04720cec76901461c540bb90472b2215c405e80df12d22d2c317843921cd028e68f80a282b70d346b840bd9af603aa051d0472b2215c41e786e90ed22ebc2cc93612b3e04140d380eb033a101c21180b1099602f40a38b4b0dd21da41e7907b080e25a46be92c10806067c05182fd02b60aec0d6838d12f906b639e8fbd00960d9c0fc9090833f101c2018769023b0a7408e419dab2215c43b485990dd225a45d78715028a18a411584bf1a0e04b40cdcb390095064e39a8ce0830f1c540b8404987922ea406d8a7900920fd420b8f9682cb0f2406d8a7921ba05947e5418583ee0f3c0d183811db900365d38c6f046a00320bfc3cf0025006e00d82f082f7006c0cf40fd803603f20b8c01b0339059e00d82b882bb006c117414f80362c420a4c01b1775050600d825c827b006c37c413580362d1a096c01b0b65049e00d86728247006c80041198036423a08bc01b0609045600d88fe8207006c47d40f980361e8a07bc01b162903ce00d8c3081e3006c7fc40ef80364c02076c01b0bdd039e00d8cb881af006c4a640d5803638c2067c01b254d031e00d8c2a8187006c5f140b180363fda04bc01b2511020e00d944480ff006c1dc407b8036123a03cc01b076501de00d822680eb006c92e407380361b32035c01b05c605347fb80bf0ede1bc428e81ec80cf359c5b040658a9e004a031c1df04f9004600d85550eda0d443308011129a02fc6298f070a42503412482a8804b0d5403b4013802600949608b308027004c58440578c320512009c2d100262dac27e8b5c80272bc40328067028a015c031801316e22f6c30e8667015222b45a84067804a23c4616801306aa018c033835706b2021458e4067804a1da4009805700ce310c2aa80630daa1b946414067817e198425f8f1c80cb16d402b4063804a2dd40338057804a1bb416880631a3e0194173814500ae28d428c8bc280af018c03280250026201c38c8d1f0dda0b9c02b8b75028a01ac03984ff18ad01ce32f83550e1a0d64104406b8c92064a032c063004a347c53785031a41018e0318b6b00ca051427f8b5c80cb00944ed806509fa2982032c51516b9018e0128063016213fc5b040639a862dd44ea80630c923532031c6d5118e4894aa08d4c80af1cf40cd8024808b0d3ca72402d896e0512009c04f16e600b468f8012805b00b4025404387960512016c04f00c614340a2801316e630b40678159005a08740218acf155a2b4432886d10dc619ac0228aa506b23362022cb73008600b400981590a1a05140678c2d15a2087456786130ed21c3401d8ac3004e2b1a021c02d002614340a28c2d019e010c5fc8c2904021b8c3358d871a6a)))) (q (q (ReplayFast.packedGroup 6 0x3ae27e80ea833702d4b2b41979a224c5c9724179820603f4560825102f1064606d954100f505e60c49475025a0d5c0bc418f8c3a05120c3c441084a05120c2cb0b163e0a4459f4143828602aa07cc66101f105f617586e082f3040c07e95131581013e0278d2c806f013c01b4175809e427a03ec04f00f90246027809082e7013c1474171809e31d20b5c04f19110596027879482c3013c465415f809e55a20adc04f074d055e0278cc482a7013c1e3414f809e3fb20a4c04f2a0d04fe0278600826b013c16e412d809e51ba094c04f2109049e027896a8243013c501411d809e3402084c04f1781041e0278c168207013c64840fd809e343207bc04f152503c60278ad681df013c54d40ed809e2ffa075c04f1845039e027894681cb013c5e540df809e2fba06ec04f1975036e0278d1c81b3013c63c40d5809e35aa068c04f1a8103360278c548197013c62e40c9809e2662063c04f1565030e0278aa88183013c59340bd809e2b8a057c04f16b102b60278ba08157013c57d40a3809e2a7a04ec04f162502660278b3a8127013c5b3408f809e2b32046c04f011602dc842408b809e3462006c77f118e4ab440b800c810f04cca6e4081809e08946ae8b8480ab0dfc02a87bd0eca0f3c17186f10e2a51cc0ad80d113ca03bc5e7407faa6203aa03dc04f171d01e6027828680ef065c00940738e320b8c039406fa71e024a030c31d02a6063202fc543002501761b4834b118101563b294628093128c60e4035838a1fd2008c5550eda33b4008865f010e03d405a849901e200d402a8c4f28d61fa43e0869101160dc433f40358eda004424c80b50aaa03d4043865f258200d4a5281291a8e06da01ac0110aaa03d40438ced01ba2ebc01a40379a7a34040b584688023313c00893df006e3cfa022d3df05bd00de26282de806b1a446278ced0eda0d4c3f487c1011608cc33f40118d220c7c2aa8ced06a63d3c01a8691028a00443b68c4f05fa3eec03d81910c660394056804b170a2d648028160806b4b040088ced06a615543b6814101ca0f9c0e8866919c63d3c02581910c660f1c0ab8ce4806713fc0a240318daa231a014c18304c239ea011c34d0541007e32f834d05c608fc13a80812b01005e2ab80bf008a1c64005834d068200a4055400b8cc2154c04b4007800e25a400583ad085e49ea005cd7d12d2001c3de83210dd21c540058c3d02060be400f80350b82035408983ee8017002ca7c855924d235f44b4800706422ec43de83c1006e00cc1e780130dd21c543b4857f00962ce4736814902fa0c6c86382e505c6051c13f81a90aaa16647f384b31b2e051406d816515f2005c024400b9afa25a4003832117621ba438a82fd05ea01e400586290872012c59c805f0241002e6be8321028a14340254007800e25a46be80230016043c03782f524d2044c5c8400b804625a425f84c3001641dc20180311695002e0038023098612fc0a2803712d2002c31780611695002e0198007004612fc0a284b3006e25a430883cf00261c44374876901b203044b08635285a002c02e93c08047001c01b89690c2200cc1e780130dd21da401180d9173e05142018bbf018218d4087800b09662b9402e86d5043d008e68f8d7d0046198c93482fd00662ef400380372582012c1bf8b39175204ac57482d121365374572406f8dd21c5403f813e80471da401185550b320f3c009803312d218445de894f0966087a011c033177a25a430883cf00261c444a793c31a3e001c9608033079e043c94b806f0192008c09f406f828e057451c8aed05a22cb2030c09d001656d202ec0d915ee199457c400b801601740308285082e4672030c417237d0176210800b80ba002c142840b1fb901767e882851fb5002e2058fd2800f001c68f826912d1001e6be8969079e001c21f808d1c124c0c0838145271e05cc00f8023001601740e58033079e512c265806f04f63ecc030406f8e6e55da030c0332582051401b84cb04f629fc1688099165e0f2c557405d879e1ba40d295fd041a324c0d0400b83521edc0d281a0800f35f4019806f2b921da464085550b22156400583cf006a118c0308d3900262ef403b805d000e060c4a784d70a3d01de3b48c812b921ce42aa859100160f3c01a846300c200cc69c8077028e03f4541800680ef1da464095c90e7215542c8800b079e00d42318061006634e46be87bd0dd205d41268007034e0614047406f8016007c0374061803e00cc0308fb300df2e7c68f88ae80c300cc69c8d7d12d21ef401b86e90e2a1da403781450c5208ac03b81730259002e0198fc30b221564ae485550ed2320469c8d7d0f7a00dc1e780130dd21c54afe8c3d0016018400390a901963ecc03b844d029e14bc16b8875255a0bb45404007ab92155401b896900661edc0d7902f04e241040a28629000d01866be95c9001625a43de8c3d2bfa15540198769190234e401b83cf08c601843148077035e40bc1389041000f347c1378007015d01de7d9809900ee468427a90ec8133467427a90e880ef3ecc6358a8680c30f3cae4859109ca1da46408d7d0f7a30f4afe85590aaa1ce40198d391f8600dc0a2805d0f6e01847d9806f80de467c20591a080df104420d919c80c30f3c8548d7d00ba00cc69c803700261ba43b480d90ba61b242d680c304fe01848018ccb02be) (q (ReplayFast.packedGroup 6 0x7cb2b807b0b3e04a42ac8013002e1344365834704c20084451803710f225140574017802e01b400f965700f6167c0948013007205f404e82610042218c388803080db15541a78dd28073007c00e81290ab20d5c0099657069e01ec2cf82e3027a0d1c0e3813504c200845ee889f02ca22342dd401d98a6005c2aa834f03a22b6c095801d0142007c0a780132cae0b8c1a3807b04c2167c010889f1146219442c94cd1ffe0472010c6410222078200ec01706fa004400e801f02a60dec13b85908027005c2aa834f03a2005c008801d0aaa0d3c05c80b3002600840da807e8043005c008801d01663812009c077002606c401c4017802e0664a8d8017035e1dbc0588017035e06641a7802105320742010c1991ca1005e00b8c53013e005c00f965700f6199c010892d01f9008603d801f2cae167c36895430e1a135c372819111b2227445a8c9f1a21005eb2e801f2cae005c010809f0e1a1b44aba4021802e027c036807a802f0b8c0ca81830136027c00f9657069e01d4079876f00f60da400b818f004101d6171855f023a4dbc43b88791132237c03d81e11f224c5c3a6406d88a62f9a00fc01f011a01ec05a8079069e01b4333808d04d501b604e865f033a114c36a870f2c0e231c95688630c7e48e4354826112860bb200fc08d003e00741a78719033206bc03a90170ede06d40e880b3023d007e00f81992a35007e04680111946004405a808d00da025c05b801f01cd02de05a808d0022025c32f9403026a071c03d84d72a36060c15a8302812f1aec04b95cb0de618c204bc157018a01ea036c0b5002201b426380d1038e025c32f834f0e320da41718d0b24c202dc2e4812317923d3c08740b7869e02d432f94a317ea02e4154406d81a2071c00880b5011a01ec32f94a528060434312823f04820f04036830308a6035490c80cd016d039e1a783692ca642da06acd2f032a546a068c5d7261a546c5dc939d195903362b284b901a903161e08303016f135c229818110aa4acc0ec852e813f035427e80d0812f1cac6fc408d869e027403c808d012e027c05b82e32a1a0c4ca6f838304c203140e389bd0cf1031633186d5144201ea05bc34f0cbe046405b95b72abd02de120823f069e027c32f8119016e0dfc521810d1f3902de11f808d012e097c1a786f105c65434189837f062e0c6c1f1872b052604c204fc65f2045025e1a7865f02321bc46048e98811b06640c44075835e06641a7807500ee004c04f86c70776197c01c8be90eaa174a03ac199035e06da030c4fd2cb9015e00580f5013a1b5406680b700ae12cc32f809706a2011403d808d018a039c049820f09aa03a403a8061278e1aecae583c109d6219c43288570302078a074c71502764fca030c0cd00ae131406280e711de002c32f80f5047e0904697811b002202dc15b816b012e0d440228075278e19ec030816f02be03a476c81ef17a9018613c8061028d046e005865f012e02dc1a880450d8a1afc092811b00ea293c33d815e82d71db41758186818b002c32f8097016e06e400880cd01ea0adc1208057098a0d44022876d0b9210cc21f8e4b00ea05ac0c386bf03f6271c04d9561018a057a0c3c351296627b40d2416b819a002c32f835100ea015c21f80f5012e00440c39147028e0c7453b40f580ae0334262800b0cbe025c05b835100221db415380f50b1605ac52a83f70d76064c32b818683270dac60f839682d73c940c940f586a2405c07a81a1027704d4a1840978352025a066c00b0cbe03341a88211055202dc0088ee10eda294c18e82fd048e051c59c4097835a025a066c0cd0016027411a80b7008a2d0c2c881ad0ab20bcc09a807b038e20444058899244a04ec0b540cd801605fc05b81c7278e156426b80cd2b5601ea0cec0db033a047202bc1c70c62015c073418786a2002c05b93c7008a1db433d816f02be07bc1cc416f8016004405b93c70cf601140d1815f826a06e484690c30a5642ea073c00b016e197c00880450eda039c0bf86f1030e05bc3ae956106f2068c0af94d700d905be0738187001603d4022876d0b160d441cc875703bd0336378809d02fe00443b68ac1023a038c0b780cc830f002c32f83510de203d438a9347016e004413c8c490d924f1c2c581c1080a061c45085c50cad057e85c90c10a56422a073c00b016e197c1a88011038e01143b6808d026a19ec7c78097035a4314096807b028e3124036921b08a6036c08e95510dc60c74675400b81ce18b4afa815f06a2002c07c81350cf63e3a0afc1c72cae011404e815f1cd1039eb2b814f2bea07a40e3859d008a02bc073817f0126135444840e781ce0a0c36881c7071609ac38681ea83d30114b2b81c70b3a053cafa9657015608c404e41e7830606da0f1c5ed01b5011602292c1020b024407b404582560d4c3b6839929fe3cfc082804483c3199c06d41dfa17e1a2c86241dd8c222484afa41d98aca156c06a41d785a202b20a2c41702890756210814483a710540a241c98a3205120e2c4bb0289070e2868144837b14140a241b98a4a119a0d1c5250345004e2a28012836f151c00941b58ade004a0ccc199002506c62708012835f154400941ad8a9a004a0d4c7170025069e324959c834b0d2c129401f852e007a08bc2e9022d068638b81b682fb0d3c0be419f8da21ffa0cec6d31049) (ReplayFast.packedGroup 6 0x60c26982d1006900e627582ef0d5211d201ac00d0e1e026c09380ef02c2460419484eb2c860b6c66b80a505160f0c01a403786ae0034058809b05a2058403f95568063026c006801f0da617b49568031018e54e4076403180f6082c46c835900531b94972401f80f61c3c05e8005102a007c06c95390139007e06e80b1005100360068003003e09aa014c2d101bd007e03d93e9013200a4006809b015e199c386806d29a2489440b8863003e0d644f78cd919de1d34226869f0ab2079ca4a401f803e0302014c2d1013100369f4801b013604fc006809c8037006c060400d8e26003200dc0310035005e05887650075004e02781388017000c2a987650106045c32e800a8007000c2bf80370ace022c00994dd000615fc04580130e2600a418184b927d22214440803f0ab2162401c808f118e205c00b81ab24fe0d5c5e4403fa78e005a01cc4fd000500a6001857f0ace24fc00bc0030afe0c0c00b8003002600dc16c808b0afe1c4c9f488c7256649f4095803f00522e8cabf8183008e2912014c0130e264fa404580030efe4ab401b8ba7046a005c25c80290f52226442b8038807f004c38993e90116000c3bf92ad006e2e9c11a8017097200a43d4889910ae2cbc01cc07b0302114c1e083cd1ce2025cb2b4017800600fc009803705b2022c3898017020a49f200bc003097200dc009808b0e2615fc9f488c7102e1ea442b86f10072005c01e807508fe060c050927f01c2336a01cc01327d2000c389857f0072156417b808b006e231c40b8017008e060c1c6927e808f022c02c8adb05a2039201cc08b00b2000c25c8013006e0b6438993e90f52215c01c927d0256011c0c181b7089a2ac490f404780261c4c9f4808b00061dfc9568037174e08d446388170de249fc6a78cdb04c20b442ca80e48073022c02c80030972004c01b857f0e264fa446388170efe4ab43788ba7046a00e40c1927f1a9e336c13082d10b2a05d201cc713036e113401e889a806f03ac0014029ab26000e001965d00f600a4b2b8c39002602bc0bf84530e26534481e92b30cc6011a014c7650026022c38a81770052041c04094dc80531c543b2817702fe004c03d808b0052071c9f4809d0b52197c38987a91736215c2e994a5078200b40c0402982fe114c00987130116199473888991eaa1ea405186972139000e0018171002601ec0458055006e04247aa94dd10ae04ac0bf84530daa135c0b089d10306072c0508028806f01540bf876500f6004c131808b1eaa2b7444c8357006e48e401c405583ae03b2001c0032cb900de331866500e21d6a001c07b000601ec04e801304c601140bf8c6f045a20441ab889907fa071c3ee8663247202ba001c04502fe004c04580ad0212049c03b8c6f08a62044405800311324acc077863f06a61554353852f0a6a15640c180368053249c121906e8027004c06080e3027d004e0608015002601ec014817f00aa02445224055869a0db413081890306004c04e86d501161c3c0bf871d102a2324434817924fa02cc354920124ca11cc8c08a448053027436a801300f61c3c04580550052114c04081788053022c1a6818900520db202ac01300a9011e3b286f1078a1d6200bc12b0736005c0ad94dd0caa194c328817503360c0a00ecd9f0442165200ac34d0e324b0400e951b06d2015c379804700d6558400a8bd1256a05ea023d2c10a1e011a02bcbeb2582015c2b3406b81624c34149829500d60a042b3406b81620d346268b7c808f0d340588047189a091c2818092808f0b8c04e809f00f6004c3338649008e01acb2b8667016254f4595406b8e1a1b5432f94a92946529430893c10782071407880d316bd011e03d80b107160d3414180472cae197c03d86490daa0a84130806a808f071c2d186e3016e0c9c1858047111a2254044867129561d841579633170e2012059c08f165e49345af40b184d602c4b2b807b025204b417180b2816f22ac454889d244a065a059c59f0da20d343d488c71132489437281968163027400980f700f604b4049809b0daa221446c88c710c61dfc956889305c60d3409b93dd2a9e034cb2182db0d521a7c11a804d0782065ca51948101ba04840e381350c2239c42f382cf0746076a04dc64900f5025e85881c6811b195403d810504d6199c66b4081823a04dc560407f84c2335a03cc559036d01ae0e3806b00f501deb01813e80e31bbc0e3406d8aae022c02cc093035e1c4403693e9118e4acc02c807080eb537401e812b1562509a038c94500f501b62ab80ae80b301b42aa81af0aae01642ad80fc80b3194c39585590de21d741ab93e90aaa06bc388873500361ce402c855b163e082458540598e221c7440a88c7102e156c1838059050a01c2036c55503b206ba035c135144100e61688102806f374c2aa95e725065302018c72900260202010c013003a04fa00fc013015500760098e668037005c38c8115002604fa00bc14d0027004c1a7801b0626098423d8199030601ec00f9657002e198ca6f85590c96007200dc013062609d4139834f08f6065417183830de21a94b29801f0e32198405f855701f201ac05d801b03c9007614d907f0239005e00f9657165601ea009c07b013a004c0cc84d70306007cb2b86d113a2005c00f96570c96004c0cc871119bd005e06d81e11a05004ea3a8c53003a))) (q (ReplayFast.packedGroup 6 0x50b400a8041161e1b8c3359497006e18446bb93c10ab212cc0e285911615000600080078006005a000c0150c220004003801f0096298c01f8035026605444d54007800200540188fa5007a00fc00383550aaa007400d8159004a05043f680d7039200ba01ec035003e28ec025403596c2067c5b14031803e05747d2832880031cf400a80370062000400f807a80030054020803700da19ec00688ed1d9a014c00040318116005600f8015009500ae00b8a4700890056281802b002a2d7a017cb4f005a00ba015c57f164100060408000804301c4000401f8042000200ec0590001006e02a800080330724025400985a20022001c003000d003ea6e8b1e800f001c000400980020084025850300990006043804f001212cc000808900fa184401b8b99129e1e7402b4009809e021c0048001003e00c401a87290e5600dc0158437085e3ec45de801b0cf60004122801901121b940078581052200748cd402b803e00d401b8019001200ac000803d09fa0184833403d8002091400f80310e5a006c00c807705220b8c1d89198805700041228581052213bc8ca400f929e003c6bb401d8cd6092a000c02b00b6017c043801f006a10fc0048087003e00d421b808500621c7c00c801d000206347f580cf00e600f48eb84f521fd00f621e8437006e16045858b5f163e018c274803d011a03ec02892ef0295018e27791cc8003021c00f8035087a10dc00e800100d20064645808316162d7c04684e9026604dc8e691d322e6474425682bd01fe018a046d0a709de428a02fc019003a006c197402b8032007c00e801b00b600ac2bd836102aa303a02dc01f006a021c01b808500621cb438f8729003a006c6ec87c31ab2059a015c08d003e00d40438037010a1844018872b0032022400d95c30cf610144a783b7005626ac02d800f00be157c8f2408d8032007c01a8087006e26ac4a780850c220074000808900b6158427e948f16c5016e328805b16f1020e2c3858122ed0076041801f00621cb439480350032022c00e4083803e00d400c939d007e020a02dc59d0e1a22143ce8fa9112612cc1e085e507e6043a02bc70d161e2e040d98af6809f013c02d803f0062015c041408b806e020a044c01b002d021e00c8082810b00fc02d4083806606f45af4081804222ba03ec01f006901ee0258079839200a203bcbd9030901d65a9823915d9001e010804a80072c84003800280e30214001401180223f32037c011166901b6403800280d700445744065997e000a030c0110ea101769bd800280b72ad400140598dfe000a02bc7690005015637e8002809f1bac001404d80222cba023c011165901160088b008083188c001403f8c4e000a01bc629000500d6383800280631c1400140218642000a00ac9210005004e0098021002a1924565402180261944324865515de34c405a85ca8027000c0108b5f00261bb4017c003250a1b54386939f034e2d92014c0151511008600480030642099a009c0130a12000c00483211431004e001800916160c8450c801303922c1a009c0030ed208ac37682e703ba253c5868013161d002600180091afa35e4010867b23c5008600180091afa005c6bc800e803f1bb4001401b9afa000a004c00300121bac62c87050e521cb400d938f003e0aa4001800918b2006c37587050e521cb400f91971fb206f4148401f80de091200dc00300122ad47f1814523aa17dc00081d5239e513c8f18c590bae006c6d48d95232e016ca389057264e1e1c9e44009880647540a28fe3271e000c0e981451fc602546be91cf20ae2f1400891e1239e3c7c79190590c5e478c0df85c9001200049ce818b001e32aa00dc01b1fc605b48ba401ba2ea058c0b490fd1916429200cc8f10005005e5b4801709fa2dfa00bc003002e347c02540178a062da200ac0150006347c5af81bd0006347c5af832113b635e45b08b631afa203c5b44015802a2c8402540158096070c0018b07000e005465f8b4e802b00440978b2f04021b5432994dd0f9a06ec0538b6916362bbc3868040802719443ce4011a582000a006c00f0f622e32001c0030139002e3d4877f111e21940fe4003812601840068003002e00540604003800604b4008800d0006002c02e930d063a09840468a328017003402280128007003400b80110006002c56a80330195005e00880f701361c4c16c93dd0125004636a800d00221c5400186f10ece1e8406b965700f6167c0a180110036000a008c017001a00445be40178042005c03d81490daa026c09588c7102e00341a9809b012602ac06080872c2a2b74123818306ae0c743c181ce802f0524009c09b02e5003604e809300324fa404d807b0e1e003438e8815000613f401980170226004a00bc00d003200cc27e965d0006005c3fb802e8033026404d800d003e024c014809d0da601ec387871d1042205410588d9006200d43338018806b54e406c40198da61c3c38e8815026e0bcc3d488990fa600d41ac835b01924f74069964305b6335c354804d0c7e0e8c3be80190f8e1fe4145869f1f164cf46bb40358da6336434f93dc806301ec05e80c300fa2b041ac94bd039a0c043a6818300ca113403c4029816204fa00fc0930062030404d800d003e1b4c03d820b11b200a404c807b0136003400f86670da617b443292ad00620d6c04e80b1006e) (q (ReplayFast.packedGroup 4 0x2c3400a800915ca001401f8032800b1cf4587800506ae00ac1a68020800b19ac3718651285a3362001c73d0e1a0094000c0050022002c00a8001003e000c0028019002e012ca16803f006e2e6400682391ace2bdc28a86e30cd600c4148400d951e01aa005c0050006005c00f804b285a000400a800b007e00dc033800100ea2efc38680150c2204cc01e802700dd002e002801f0096072400840058006005c00a801b000a002c0198b4f0ca600b4009802f098d002e002801f0096002c05a80788017001400a8611006600745b040058006005c00f804b285a000400a8611007e00dc7d2800d000a002c00e800f0e1a1a7c37193dd171202a4548401d8006005c01480a916c9003e00a801d000200dc330803f000600347d2801f009608d40998515001e00ec011807f16f5003e00a80371f4a007c02585150266003c00180170063163402e400b96c214540328b76800b50b43088003002e1c34018801f009600d4141803d0dc600140238b5312622d5c11b870d29ba4f0466c8d7719ae04041ae8048800b002c95480050efe49f49e08b831132205443286ab007100f65c0800b16a900d60998031969e2d840858b6480030004008801f0a06012a000c0010e1a001a000c0150c2200045838003004a2c340cf85bf161e00fc0214025802e) (ReplayFast.packedGroup 0 0x1c0008b070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40191 : (runProg 6 (evenMask 217) (s40191,get4 s40191 0) p40191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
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
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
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
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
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
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h103 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s40191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z6888,(R u1 Z3 1)⟩,⟨Z770,(R Z4719 u117 117),Z7809,Z770⟩,⟨(R Z1815 u107 107),(R Z5352 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2657,Z6102,Z2657,Z2657⟩⟩,⟨⟨Z182,Z3759,Z7052,Z182⟩,⟨(R Z1075 u117 117),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1951,Z5591,Z1951,Z1951⟩,⟨(R (R Z2876 u103 103) u120 120),Z6286,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4034 u117 117),(R Z7255 u28 28),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u91 Z1376 91),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 (R u43 Z2245 43) 44),(R Z5715 u106 106),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨(R Z3118 u108 108),Z6468,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4307 u90 90),(R Z7463 u80 80),(R (R Z598 u80 80) u108 108)⟩,⟨Z1594,(R (R Z5178 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u44 Z2459 44),Z5903,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3326,Z6686,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3596,Z6912,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4757 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1833 44),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2690 u20 20),Z6148,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z247,Z3806,(R Z7097 u28 28),Z247⟩,⟨(R Z1124 u88 88),Z4966,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1984 7),Z5626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),(R Z6328 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4124 u20 20) u84 84),Z7277,(R u65 Z427 65)⟩,⟨(R u91 Z1430 91),(R (R Z5109 u20 20) u84 84),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2262 44),(R Z5762 u106 106),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3197 126),(R Z6550 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z647,Z4439,Z7547,Z647⟩,⟨(R u1 Z1663 1),(R Z5206 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z5978,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3385,Z6732,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z6939 u80 80),(R u1 Z38 1)⟩,⟨Z909,(R Z4797 u90 90),Z909,Z909⟩,⟨(R Z1865 u108 108),(R Z5417 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2741,Z6188,Z2741,Z2741⟩⟩,⟨⟨Z294,Z3862,Z7170,Z294⟩,⟨(R u71 Z1167 71),(R Z5002 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,Z5658,Z2069,Z2069⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z477,(R (R Z4171 u20 20) u84 84),Z7313,Z477⟩,⟨Z1495,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1495,Z1495⟩,⟨Z2339,(R Z5788 u106 106),Z2339,Z2339⟩,⟨Z3229,Z6592,Z3229,Z3229⟩⟩,⟨⟨Z685,(R Z4515 u106 106),Z7668,Z685⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨Z2589,Z6017,Z2589,Z2589⟩,⟨Z3441,Z6776,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7009,(R u65 Z71 65)⟩,⟨Z1023,(R Z4860 u106 106),Z1023,Z1023⟩,⟨Z1902,Z5560,Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z6236 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R Z7199 u80 80),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R Z5053 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6424,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z551,Z4223,Z7380,Z551⟩,⟨(R Z1574 u27 27),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u43 Z2407 43),(R Z5843 u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3263,Z6646,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z716 7),Z4627,(R Z7761 u28 28),(R u7 Z716 7)⟩,⟨Z1751,Z5297,Z1751,Z1751⟩,⟨Z2631,Z6052,Z2631,Z2631⟩,⟨Z3489,(R Z6841 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z6893,(R u1 Z7 1)⟩,⟨Z775,Z4740,Z7821,Z775⟩,⟨Z1819,(R Z5357 u90 90),Z1819,Z1819⟩,⟨Z2662,(R Z6112 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R Z190 u84 84),Z3775,Z7063,(R Z190 u84 84)⟩,⟨(R u24 Z1080 24),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1961,Z5600,Z1961,Z1961⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z6296 u80 80),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4067,Z7260,(R (R Z386 u80 80) u88 88)⟩,⟨(R u91 Z1381 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z5732,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨(R Z3123 u108 108),Z6482,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z618,Z4375,(R Z7469 u80 80),Z618⟩,⟨Z1603,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1603,Z1603⟩,⟨(R (R Z2478 u46 46) u64 64),Z5942,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3352,Z6705,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z6919,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4762 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R Z5392 u90 90),Z1837,Z1837⟩,⟨Z2706,Z6162,Z2706,Z2706⟩⟩,⟨⟨Z268,Z3826,(R Z7135 u28 28),Z268⟩,⟨(R Z1128 u88 88),Z4977,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1992 7),Z5631,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6340 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R Z4139 u20 20) u84 84),Z7284,Z436⟩,⟨Z1458,(R (R Z5114 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2308,(R Z5768 u106 106),Z2308,Z2308⟩,⟨(R u126 Z3201 126),(R Z6560 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,(R Z4455 u117 117),(R Z7590 u28 28),Z652⟩,⟨(R u1 Z1677 1),Z5235,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),(R Z5992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3405,Z6746,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z6961 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4827,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u108 108),Z5520,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6202,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z298,Z3874,Z7176,Z298⟩,⟨(R u71 Z1174 71),(R Z5014 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u103 103),(R Z5665 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2962 121),Z6394,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4182 u20 20) u84 84),(R Z7333 u28 28),(R (R Z490 u90 90) u106 106)⟩,⟨Z1499,(R (R Z5133 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2346,Z5822,Z2346,Z2346⟩,⟨(R Z3233 u64 64),Z6602,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z696,(R Z4539 u117 117),Z7686,Z696⟩,⟨Z1724,(R (R Z5273 u106 106) u117 117),Z1724,Z1724⟩,⟨Z2602,Z6024,Z2602,Z2602⟩,⟨Z3447,(R Z6784 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,Z7020,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R (R Z4864 u106 106) u117 117),Z1041,Z1041⟩,⟨(R Z1922 u117 117),(R Z5568 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2828 56),Z6248,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z330 71),Z3975,Z7207,(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R Z5060 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2151 44),Z5693,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3045 121),Z6432,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4238 u117 117),Z7389,(R u44 Z559 44)⟩,⟨(R u91 Z1580 91),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2417,(R Z5849 u117 117),Z2417,Z2417⟩,⟨(R u126 Z3302 126),Z6654,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4643,Z7771,(R u7 Z723 7)⟩,⟨(R Z1760 u106 106),Z5306,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2640,Z6070,Z2640,Z2640⟩,⟨Z3501,Z6856,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,Z6898,(R u1 Z14 1)⟩,⟨Z782,Z4746,Z7826,Z782⟩,⟨(R u44 Z1823 44),(R (R Z5363 u90 90) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2666,Z6120,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R Z7070 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R Z4916 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1966,Z5606,Z1966,Z1966⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6310 u28 28) u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4091,Z7266,(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2253 44),(R Z5739 u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6490,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,Z4392,(R Z7488 u80 80),Z625⟩,⟨Z1633,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1633,Z1633⟩,⟨(R (R Z2502 u80 80) u108 108),Z5960,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3359,Z6713,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z6925,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4772,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,(R (R Z5399 u90 90) u117 117),Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u120 120),Z6172,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z286,Z3830,Z7153,Z286⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z4987 u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u7 Z1997 7),Z5637,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6352,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z453,(R (R Z4145 u20 20) u84 84),Z7291,Z453⟩,⟨(R Z1469 u30 30),(R (R Z5119 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5775 u106 106) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3205 126),(R Z6568 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,Z4467,(R Z7595 u28 28),Z663⟩,⟨(R u65 Z1694 65),Z5246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6000,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3417,Z6755,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z6975,(R u65 Z63 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4839 u106 106),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1874,Z5530,Z1874,Z1874⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6212,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3878,Z7186,(R u7 Z314 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5031,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2083,(R Z5670 u106 106),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6404,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4187 u20 20) u84 84),Z7338,(R Z514 u27 27)⟩,⟨(R u126 Z1541 126),(R (R Z5140 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),Z5827,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3244,Z6622,Z3244,Z3244⟩⟩,⟨⟨(R Z702 u80 80),(R Z4564 u106 106),(R Z7745 u28 28),(R Z702 u80 80)⟩,⟨Z1731,Z5287,Z1731,Z1731⟩,⟨Z2610,Z6030,Z2610,Z2610⟩,⟨Z3456,Z6798,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7026,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z4879 u117 117),Z1049,Z1049⟩,⟨Z1928,(R Z5577 u117 117),Z1928,Z1928⟩,⟨Z2836,Z6268,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),Z3982,Z7220,(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R (R Z5065 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z5700,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6446,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z575,(R Z4263 u90 90),(R (R Z7413 u28 28) u80 80),Z575⟩,⟨(R u91 Z1584 91),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,(R Z5859 u117 117),Z2437,Z2437⟩,⟨Z3317,Z6668,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),(R Z4659 u117 117),Z7782,(R u71 Z746 71)⟩,⟨(R Z1764 u106 106),(R Z5328 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2645,Z6080,Z2645,Z2645⟩,⟨Z3517,Z6866,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z6905,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4752 u20 20) u84 84) u90 90),Z7840,(R u1 Z817 1)⟩,⟨Z1828,(R Z5372 u90 90),Z1828,Z1828⟩,⟨(R u56 Z2672 56),Z6136,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3799,(R Z7077 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z4933 u117 117),Z1112,Z1112⟩,⟨Z1974,(R (R Z5613 u106 106) u117 117),Z1974,Z1974⟩,⟨(R u57 Z2938 57),(R Z6320 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4116,Z7272,(R u65 Z418 65)⟩,⟨(R u91 Z1392 91),(R (R Z5103 u20 20) u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2257 44),(R Z5748 u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z635,Z4413,(R Z7528 u28 28),Z635⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5198 u90 90) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5970 u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3376,Z6717,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6930,(R u65 Z34 65)⟩,⟨Z882,Z4782,Z882,Z882⟩,⟨Z1856,(R Z5406 u90 90),Z1856,Z1856⟩,⟨Z2731,Z6180,Z2731,Z2731⟩⟩,⟨⟨Z290,Z3858,Z7161,Z290⟩,⟨(R u7 Z1145 7),(R Z4992 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),(R Z5649 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2954 121),Z6368,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z461,(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7298 u80 80),Z461⟩,⟨Z1476,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1476,Z1476⟩,⟨Z2325,(R Z5781 u106 106),Z2325,Z2325⟩,⟨(R u126 Z3209 126),Z6576,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4475 u106 106),Z7615,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5258 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6006,Z2576,Z2576⟩,⟨Z3425,Z6761,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z6999 u28 28),(R u65 Z67 65)⟩,⟨(R Z943 u27 27),(R Z4845 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1893,(R Z5545 u106 106),Z1893,Z1893⟩,⟨(R u62 Z2790 62),Z6224,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3882,(R (R Z7192 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5045,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5683 u117 117),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6416,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4199,Z7365,Z546⟩,⟨Z1557,(R (R Z5146 u20 20) u84 84),Z1557,Z1557⟩,⟨Z2401,(R Z5834 u117 117),Z2401,Z2401⟩,⟨Z3258,Z6634,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z707 7),(R Z4583 u106 106),(R Z7752 u28 28),(R u7 Z707 7)⟩,⟨Z1738,Z5292,Z1738,Z1738⟩,⟨Z2619,Z6040,Z2619,Z2619⟩,⟨Z3471,Z6811,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z163,Z3739,Z7044,Z163⟩,⟨Z1070,Z4896,Z1070,Z1070⟩,⟨(R Z1945 u46 46),Z5586,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2869,Z6273,Z2869,Z2869⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4007,(R Z7248 u28 28),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u91 Z1370 91),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u43 Z2207 43),Z5707,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6460,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4283 u90 90),(R (R Z7451 u28 28) u80 80),(R (R Z594 u80 80) u108 108)⟩,⟨Z1589,(R (R Z5173 u20 20) u84 84),Z1589,Z1589⟩,⟨(R Z2451 u103 103),Z5868,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩,⟨⟨(R Z754 u80 80),Z4671,Z7798,(R Z754 u80 80)⟩,⟨Z1788,(R Z5344 u90 90),Z1788,Z1788⟩,⟨Z2651,Z6092,Z2651,Z2651⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z6889,(R u1 Z4 1)⟩,⟨Z771,Z4729,Z7810,Z771⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5353 u90 90) u106 106),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2658,Z6104,Z2658,Z2658⟩⟩,⟨⟨Z185,Z3762,Z7054,Z185⟩,⟨Z1076,(R (R Z4908 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R (R Z2877 u103 103) u117 117),Z6288,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4042,(R Z7256 u28 28),(R u71 Z361 71)⟩,⟨(R u91 Z1377 91),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 (R u43 Z2246 43) 44),(R Z5716 u106 106),(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3119,Z6470,Z3119,Z3119⟩⟩,⟨⟨Z599,(R Z4308 u90 90),(R Z7465 u80 80),Z599⟩,⟨Z1595,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1595,Z1595⟩,⟨(R u44 Z2461 44),Z5906,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3608,Z6915,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R (R Z5380 u90 90) u106 106),Z1834,Z1834⟩,⟨Z2694,Z6149,Z2694,Z2694⟩⟩,⟨⟨Z262,Z3808,(R Z7130 u28 28),Z262⟩,⟨(R Z1125 u88 88),Z4968,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1986 7),Z5627,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),(R Z6329 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7278,(R u65 Z428 65)⟩,⟨Z1439,(R (R Z5110 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u44 Z2268 44),(R Z5763 u106 106),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 Z3198 126),(R Z6551 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z649,Z4443,(R Z7568 u28 28),Z649⟩,⟨(R u1 Z1666 1),Z5222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z5980,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,(R Z6733 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z6941 u80 80),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4814,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),Z5513,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2743,(R Z6196 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z295,Z3866,Z7171,Z295⟩,⟨(R u71 Z1169 71),Z5004,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z5659 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6382,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7320,(R Z487 u90 90)⟩,⟨Z1496,(R (R Z5130 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2342,Z5817,Z2342,Z2342⟩,⟨Z3230,Z6594,Z3230,Z3230⟩⟩,⟨⟨Z686,Z4523,Z7671,Z686⟩,⟨Z1717,(R Z5269 u106 106),Z1717,Z1717⟩,⟨Z2590,Z6018,Z2590,Z2590⟩,⟨Z3443,(R Z6779 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z7016,Z88⟩,⟨Z1032,(R Z4861 u106 106),Z1032,Z1032⟩,⟨(R Z1919 u103 103),Z5561,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2825,Z6240,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3903 u20 20) u84 84),(R Z7200 u80 80),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5056,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5689 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6426,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4226,Z7381,(R u44 Z553 44)⟩,⟨Z1577,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1577,Z1577⟩,⟨Z2409,Z5845,Z2409,Z2409⟩,⟨(R u126 Z3291 126),Z6648,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4635 u117 117),(R Z7762 u28 28),(R u7 Z719 7)⟩,⟨Z1754,(R Z5299 u117 117),Z1754,Z1754⟩,⟨Z2632,Z6056,Z2632,Z2632⟩,⟨Z3491,(R Z6843 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z6894,(R u1 Z9 1)⟩,⟨Z777,(R Z4741 u106 106),Z7822,Z777⟩,⟨(R u44 Z1820 44),(R Z5358 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2663,Z6114,Z2663,Z2663⟩⟩,⟨⟨(R Z191 u84 84),Z3776,Z7066,(R Z191 u84 84)⟩,⟨Z1082,(R (R Z4913 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1962,Z5601,Z1962,Z1962⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6298 u80 80),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨Z387,Z4071,Z7263,Z387⟩,⟨(R u91 Z1384 91),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z5734 u117 117),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3124,Z6484,Z3124,Z3124⟩⟩,⟨⟨Z620,Z4379,(R Z7472 u80 80),Z620⟩,⟨Z1606,(R (R Z5185 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2482,Z5954,Z2482,Z2482⟩,⟨Z3353,Z6708,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z6920,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1838 44),(R (R Z5393 u90 90) u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2713 u120 120),Z6164,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z269,Z3827,Z7145,Z269⟩,⟨Z1129,Z4979,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5633,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6342 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4140 u20 20) u84 84),Z7285,Z440⟩,⟨Z1459,(R (R Z5115 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2310,(R (R Z5770 u106 106) u117 117),Z2310,Z2310⟩,⟨(R u126 Z3202 126),(R Z6562 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,Z4462,(R Z7591 u28 28),Z653⟩,⟨(R u1 Z1678 1),(R Z5237 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),Z5994,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3412,(R Z6749 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z6964,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z4828 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1870 u108 108),(R Z5522 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2777 62),Z6204,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7179,(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5017 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5666 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4183 u20 20) u84 84),Z7334,(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,Z5823,Z2347,Z2347⟩,⟨(R Z3234 u64 64),Z6610,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z699 u80 80),Z4551,(R Z7740 u28 28),(R Z699 u80 80)⟩,⟨Z1726,(R Z5275 u106 106),Z1726,Z1726⟩,⟨Z2605,Z6026,Z2605,Z2605⟩,⟨Z3451,(R Z6786 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,Z7021,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4866 u106 106),Z1044,Z1044⟩,⟨(R (R Z1923 u103 103) u117 117),Z5570,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u56 Z2830 56),(R Z6256 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z3978 u20 20) u84 84),Z7208,(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1280 121),(R (R Z5061 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R Z5694 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),Z6438,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4245,Z7390,(R u44 Z561 44)⟩,⟨Z1581,(R (R Z5165 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2425,Z5852,Z2425,Z2425⟩,⟨(R u126 Z3303 126),Z6656,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4647,Z7777,(R u7 Z725 7)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2642,Z6074,Z2642,Z2642⟩,⟨Z3503,Z6858,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,Z6899,(R u1 Z15 1)⟩,⟨Z783,(R Z4747 u117 117),Z7831,Z783⟩,⟨Z1825,(R Z5366 u90 90),Z1825,Z1825⟩,⟨(R u56 Z2667 56),Z6124,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,(R (R Z7072 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4919 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1971,Z5607,Z1971,Z1971⟩,⟨(R u57 Z2933 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4095,Z7267,(R u1 Z401 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2254 44),Z5741,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6492,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z628,Z4399,(R Z7491 u28 28),Z628⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5192 u20 20) u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5962,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3372,Z6714,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z6926,(R u65 Z31 65)⟩,⟨Z859,(R Z4774 u106 106),Z859,Z859⟩,⟨Z1850,(R Z5401 u90 90),Z1850,Z1850⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6174 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z3833,Z7156,Z287⟩,⟨(R u24 (R u7 Z1139 7) 24),Z4989,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z6356,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,(R (R Z4147 u20 20) u84 84),Z7292,Z456⟩,⟨(R Z1470 u30 30),(R (R Z5120 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5777 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3206 126),Z6570,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4469,(R Z7596 u28 28),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),Z5247,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z6001,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3420,Z6756,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,Z6976,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4841,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5531,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6213,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3879,Z7187,(R u7 Z315 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5035,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5671 u106 106),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4190 u90 90),Z7340,(R u91 Z522 91)⟩,⟨(R u126 Z1542 126),(R (R Z5142 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),(R Z5828 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3245,Z6626,Z3245,Z3245⟩⟩,⟨⟨Z703,(R Z4567 u106 106),(R Z7747 u28 28),Z703⟩,⟨Z1734,(R Z5288 u117 117),Z1734,Z1734⟩,⟨Z2611,Z6031,Z2611,Z2611⟩,⟨Z3458,Z6799,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,Z7028,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z4882,Z1051,Z1051⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨Z2837,Z6269,Z2837,Z2837⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z3983,Z7233,(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5066 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 (R u43 Z2197 43) 44),Z5701,(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6448,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z580,(R Z4265 u90 90),(R (R Z7445 u28 28) u80 80),Z580⟩,⟨(R u91 Z1585 91),(R (R Z5170 u20 20) u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z5862,Z2443,Z2443⟩,⟨Z3318,Z6670,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4665,Z7788,(R u71 Z748 71)⟩,⟨Z1765,(R Z5332 u90 90),Z1765,Z1765⟩,⟨Z2646,Z6081,Z2646,Z2646⟩,⟨Z3519,Z6867,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z6909,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4754 u20 20) u84 84),Z7842,(R u1 Z823 1)⟩,⟨(R u44 Z1829 44),(R (R Z5374 u90 90) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2677 56),Z6138,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R Z7079 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z4935,Z1119,Z1119⟩,⟨Z1975,(R Z5615 u106 106),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6322 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4119,Z7273,(R u65 Z421 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2258 44),(R Z5749 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u62 Z3181 62),(R Z6546 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z641,Z4419,(R Z7530 u28 28),Z641⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5200 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2507,(R Z5972 u80 80),Z2507,Z2507⟩,⟨Z3380,Z6719,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6931,Z35⟩,⟨(R Z885 u20 20),Z4783,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1857,(R Z5407 u90 90),Z1857,Z1857⟩,⟨Z2735,Z6182,Z2735,Z2735⟩⟩,⟨⟨Z291,Z3859,Z7162,Z291⟩,⟨(R u7 Z1146 7),Z4994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z5652,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),Z6370,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z462,(R (R Z4162 u20 20) u84 84),(R Z7299 u80 80),Z462⟩,⟨Z1484,(R (R Z5125 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2332,(R Z5782 u106 106),Z2332,Z2332⟩,⟨(R u126 Z3210 126),Z6580,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4489,Z7631,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6008,Z2581,Z2581⟩,⟨Z3427,Z6762,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7002,(R u65 Z68 65)⟩,⟨(R u91 Z958 91),Z4847,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1894,(R (R Z5547 u106 106) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6226,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3883,(R Z7193 u80 80),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z5047 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5685,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3018,Z6418,Z3018,Z3018⟩⟩,⟨⟨Z547,Z4203,Z7370,Z547⟩,⟨Z1562,(R (R Z5147 u20 20) u84 84),Z1562,Z1562⟩,⟨(R u43 Z2402 43),Z5837,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3259,Z6636,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z710 7),(R Z4584 u106 106),(R Z7753 u28 28),(R u7 Z710 7)⟩,⟨Z1741,Z5293,Z1741,Z1741⟩,⟨Z2620,(R Z6044 u80 80),Z2620,Z2620⟩,⟨Z3472,Z6821,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,Z7046,(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),Z4897,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1948 u46 46),Z5587,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6275,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4010 u106 106),(R Z7250 u28 28),(R u7 Z341 7)⟩,⟨(R u91 Z1372 91),(R (R Z5071 u20 20) u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2215 43),(R Z5710 u106 106),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3102,Z6462,Z3102,Z3102⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4286 u90 90),(R Z7456 u80 80),(R (R Z595 u80 80) u108 108)⟩,⟨(R u91 Z1590 91),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5871 u117 117),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3322,Z6682,Z3322,Z3322⟩⟩,⟨⟨Z761,(R Z4679 u117 117),Z7800,Z761⟩,⟨Z1794,(R Z5345 u90 90),Z1794,Z1794⟩,⟨Z2652,Z6094,Z2652,Z2652⟩,⟨Z3525,Z6885,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z6891 u28 28),(R u1 Z5 1)⟩,⟨Z773,Z4731,Z7816,Z773⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5355 u90 90),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2660,Z6108,Z2660,Z2660⟩⟩,⟨⟨(R Z188 u84 84),Z3763,Z7060,(R Z188 u84 84)⟩,⟨(R u24 Z1077 24),(R (R Z4909 u20 20) u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1955,(R Z5594 u117 117),Z1955,Z1955⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6292,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4051 u20 20) u84 84),Z7257,(R u71 Z364 71)⟩,⟨(R u91 Z1378 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R u43 Z2247 43) 44),Z5726,(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨(R Z3120 u108 108),Z6472,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z609,(R Z4311 u90 90),(R Z7466 u80 80),Z609⟩,⟨(R u91 Z1597 91),(R (R Z5181 u20 20) u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2463,(R Z5915 u28 28),Z2463,Z2463⟩,⟨Z3341,Z6702,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,Z6916,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4760 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1835 44),(R (R Z5381 u90 90) u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2695,Z6150,Z2695,Z2695⟩⟩,⟨⟨Z265,Z3809,(R Z7132 u28 28),Z265⟩,⟨(R Z1126 u88 88),Z4971,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1987 7),(R Z5628 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z6332 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4136 u20 20) u84 84),Z7281,(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2295,(R (R Z5764 u106 106) u117 117),Z2295,Z2295⟩,⟨(R u126 Z3199 126),(R Z6552 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z650,Z4447,(R Z7588 u28 28),Z650⟩,⟨(R u1 Z1672 1),Z5227,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z5984,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3388,(R Z6738 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z6945 u80 80),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4816 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1867,Z5514,Z1867,Z1867⟩,⟨Z2744,Z6198,Z2744,Z2744⟩⟩,⟨⟨Z296,Z3868,Z7172,Z296⟩,⟨(R u71 Z1171 71),Z5010,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z5661,Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6390,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7322 u28 28),(R Z488 u106 106)⟩,⟨Z1497,(R (R Z5131 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2344,(R Z5819 u117 117),Z2344,Z2344⟩,⟨Z3231,Z6596,Z3231,Z3231⟩⟩,⟨⟨Z687,Z4527,Z7672,Z687⟩,⟨Z1718,(R Z5270 u106 106),Z1718,Z1718⟩,⟨Z2596,Z6020,Z2596,Z2596⟩,⟨Z3445,(R Z6780 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,Z7017,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z4862 u106 106),Z1034,Z1034⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5562 u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u56 Z2826 56),Z6244,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3923,(R Z7201 u80 80),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5691,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6428,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4227,Z7382,(R u44 Z555 44)⟩,⟨(R Z1578 u27 27),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u43 Z2413 43),Z5846,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨(R u126 Z3293 126),Z6650,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4636 u117 117),(R Z7767 u28 28),(R u7 Z720 7)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨Z2634,(R Z6062 u28 28),Z2634,Z2634⟩,⟨Z3498,Z6848,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z6895,(R u1 Z12 1)⟩,⟨Z779,Z4744,Z7824,Z779⟩,⟨Z1821,(R Z5361 u90 90),Z1821,Z1821⟩,⟨Z2664,Z6116,Z2664,Z2664⟩⟩,⟨⟨(R Z192 u84 84),Z3778,Z7067,(R Z192 u84 84)⟩,⟨(R u24 Z1088 24),(R (R Z4914 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1963,Z5602,Z1963,Z1963⟩,⟨(R u56 (R u24 Z2891 24) 56),(R Z6300 u80 80),(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4079,Z7264,(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 (R u43 Z2251 43) 44),Z5736,(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6486,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z621,(R Z4383 u106 106),(R Z7473 u80 80),Z621⟩,⟨(R u24 Z1614 24),(R (R Z5186 u20 20) u84 84),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2488,Z5956,Z2488,Z2488⟩,⟨Z3355,Z6710,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z6923,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z4766 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R Z5395 u90 90),Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),Z6166,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z270,Z3828,Z7146,Z270⟩,⟨(R u24 (R u7 Z1132 7) 24),Z4983,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u7 Z1995 7),(R Z5634 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R Z6348 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z446,(R (R Z4142 u20 20) u84 84),Z7286,Z446⟩,⟨Z1461,(R (R Z5116 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2313,(R Z5772 u106 106),Z2313,Z2313⟩,⟨(R u126 Z3203 126),(R Z6565 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,Z4463,(R Z7592 u28 28),Z654⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z5996,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3413,Z6750,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z6965,(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4836,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6206,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3876,Z7181,(R u7 Z306 7)⟩,⟨(R Z1177 u88 88),(R Z5019 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5667 u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4184 u20 20) u84 84),Z7336,(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R Z5136 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R Z5824 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3235 u64 64),Z6612,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4557 u106 106),(R Z7741 u28 28),(R Z700 u80 80)⟩,⟨Z1729,(R Z5276 u106 106),Z1729,Z1729⟩,⟨Z2607,Z6028,Z2607,Z2607⟩,⟨Z3454,(R Z6791 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3726,Z7024,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z4867 u106 106),Z1046,Z1046⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u56 Z2833 56),Z6260,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z334,(R (R Z3979 u20 20) u84 84),Z7210,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5062 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R u43 Z2191 43) 44),Z5696,(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6440,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4251,Z7391,(R u44 Z564 44)⟩,⟨Z1582,(R (R Z5166 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2430,Z5855,Z2430,Z2430⟩,⟨(R u126 Z3306 126),Z6664,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4651,Z7780,(R u71 Z742 71)⟩,⟨(R Z1762 u106 106),(R Z5309 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2643,Z6076,Z2643,Z2643⟩,⟨Z3505,Z6861,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z6900,(R u1 Z16 1)⟩,⟨Z811,Z4749,Z7832,Z811⟩,⟨(R u44 Z1826 44),(R (R Z5369 u90 90) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,(R Z6130 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3787,(R Z7074 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,Z4926,Z1109,Z1109⟩,⟨Z1972,(R Z5610 u106 106),Z1972,Z1972⟩,⟨(R u57 Z2935 57),(R Z6316 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z410,(R Z4107 u117 117),Z7270,Z410⟩,⟨(R u91 Z1390 91),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2255 44),(R Z5743 u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z631,(R Z4407 u117 117),(R Z7524 u28 28),Z631⟩,⟨(R Z1654 u88 88),(R Z5196 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2504 u80 80),Z5964,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3373,Z6715,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z6927,(R u65 Z32 65)⟩,⟨Z864,Z4776,Z864,Z864⟩,⟨Z1851,(R Z5402 u90 90),Z1851,Z1851⟩,⟨Z2722,(R Z6176 u80 80),Z2722,Z2722⟩⟩,⟨⟨Z288,Z3835,Z7157,Z288⟩,⟨(R u7 Z1141 7),Z4990,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2036 56),Z5642,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2952 121),(R Z6362 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z457,(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7293 u80 80),Z457⟩,⟨(R Z1471 u30 30),(R (R Z5121 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5778 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3207 126),Z6572,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4473 u106 106),Z7605,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5248 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6002,Z2560,Z2560⟩,⟨Z3422,Z6757,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z6979,(R u65 Z65 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z4842,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6214,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3880,(R Z7188 u80 80),(R u7 Z316 7)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5038 u117 117),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4191 u90 90),Z7342,(R u91 Z525 91)⟩,⟨(R u126 Z1546 126),(R (R Z5143 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z5831,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3247,Z6628,Z3247,Z3247⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4574 u106 106) u117 117),(R Z7749 u28 28),(R Z704 u80 80)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2612,Z6032,Z2612,Z2612⟩,⟨Z3469,(R Z6808 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7038 u80 80),Z141⟩,⟨Z1054,Z4883,Z1054,Z1054⟩,⟨Z1936,(R Z5582 u117 117),Z1936,Z1936⟩,⟨Z2839,Z6271,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),Z3999,Z7236,(R u7 Z338 7)⟩,⟨(R u91 Z1368 91),(R (R Z5067 u20 20) u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z5703 u117 117),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3071,(R Z6456 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z586,(R Z4271 u90 90),(R (R Z7448 u28 28) u80 80),Z586⟩,⟨(R u91 Z1586 91),(R (R Z5171 u20 20) u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z5864 u117 117),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3319,Z6672,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4667,Z7790,(R u71 Z749 71)⟩,⟨Z1771,(R Z5340 u90 90),Z1771,Z1771⟩,⟨Z2647,Z6082,Z2647,Z2647⟩,⟨Z3521,Z6875,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z6910,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R (R Z4755 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R (R Z5375 u90 90) u106 106),Z1831,Z1831⟩,⟨(R u56 Z2678 56),Z6142,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R Z7080 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z4944 u90 90),Z1121,Z1121⟩,⟨Z1976,(R Z5616 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2940 57),(R Z6324 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4122 u20 20) u84 84),Z7275,(R u65 Z422 65)⟩,⟨(R u91 Z1426 91),(R (R Z5107 u20 20) u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2259 44),Z5752,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6548 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z644,Z4427,Z7539,Z644⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5201 u90 90),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u57 Z2509 57),Z5974,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3382,Z6724,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z6932 u80 80),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R Z4789 u90 90) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1860,(R (R Z5413 u90 90) u117 117),Z1860,Z1860⟩,⟨Z2738,Z6184,Z2738,Z2738⟩⟩,⟨⟨Z292,Z3860,Z7164,Z292⟩,⟨(R u7 Z1148 7),Z4995,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5653 u106 106),Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6374,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z464,(R (R Z4166 u20 20) u84 84),(R Z7300 u80 80),Z464⟩,⟨Z1487,(R (R Z5126 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2334,(R (R Z5784 u106 106) u117 117),Z2334,Z2334⟩,⟨Z3211,Z6582,Z3211,Z3211⟩⟩,⟨⟨Z683,Z4491,(R Z7650 u28 28),Z683⟩,⟨(R u65 Z1704 65),Z5262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6010,Z2582,Z2582⟩,⟨Z3428,(R Z6764 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7003,(R u65 Z69 65)⟩,⟨(R u91 Z961 91),Z4848,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1895,(R Z5549 u106 106),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6228,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3884,(R Z7195 u80 80),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),Z5050,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),Z5686,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z6420,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,Z4211,Z7377,Z548⟩,⟨Z1563,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1563,Z1563⟩,⟨Z2403,(R Z5839 u117 117),Z2403,Z2403⟩,⟨Z3260,Z6642,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z713 7),(R Z4587 u106 106),(R Z7757 u28 28),(R u7 Z713 7)⟩,⟨Z1744,(R Z5294 u117 117),Z1744,Z1744⟩,⟨Z2623,Z6046,Z2623,Z2623⟩,⟨Z3473,Z6822,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3754,Z7048,(R Z165 u20 20)⟩,⟨(R Z1073 u117 117),(R Z4900 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1949 u46 46),(R Z5588 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6276,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4011 u106 106),(R Z7252 u28 28),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u91 Z1373 91),(R (R Z5072 u20 20) u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 (R u43 Z2243 43) 44),(R Z5711 u106 106),(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨Z3106,Z6464,Z3106,Z3106⟩⟩,⟨⟨(R Z596 u108 108),(R Z4288 u90 90),(R Z7458 u80 80),(R Z596 u108 108)⟩,⟨(R u91 Z1591 91),(R (R Z5176 u20 20) u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2453 u103 103) u107 107),Z5874,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3323,Z6684,Z3323,Z3323⟩⟩,⟨⟨Z762,Z4691,Z7801,Z762⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5348 u90 90) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2655,Z6098,Z2655,Z2655⟩,⟨Z3530,(R Z6886 u80 80),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z6892,(R u1 Z6 1)⟩,⟨Z774,(R (R Z4733 u20 20) u84 84),Z7818,Z774⟩,⟨Z1818,(R Z5356 u90 90),Z1818,Z1818⟩,⟨Z2661,(R Z6110 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z189,Z3764,Z7061,Z189⟩,⟨(R u24 Z1079 24),(R (R Z4910 u20 20) u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1957,(R Z5598 u106 106),Z1957,Z1957⟩,⟨(R u56 Z2884 56),(R Z6294 u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4059 u90 90),Z7258,(R u71 Z367 71)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R u43 Z2248 43) 44),(R Z5728 u117 117),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨(R Z3121 u108 108),Z6476,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z615,Z4371,(R Z7467 u80 80),Z615⟩,⟨(R u91 Z1598 91),(R (R Z5182 u20 20) u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2472 44),Z5918,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3351,Z6704,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z6918,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4761 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1836 44),(R Z5391 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2700,Z6160,Z2700,Z2700⟩⟩,⟨⟨Z267,Z3823,(R Z7134 u28 28),Z267⟩,⟨Z1127,(R Z4975 u117 117),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z5630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6337 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4138 u20 20) u84 84),Z7282,(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5113 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2306,(R Z5766 u106 106),Z2306,Z2306⟩,⟨(R u126 Z3200 126),(R Z6558 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,(R Z4453 u117 117),(R Z7589 u28 28),Z651⟩,⟨(R u1 Z1675 1),(R Z5231 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2525 57),(R Z5990 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z6953,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z4826,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5517 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2772,Z6200,Z2772,Z2772⟩⟩,⟨⟨Z297,Z3873,(R Z7173 u80 80),Z297⟩,⟨(R u71 Z1172 71),(R Z5013 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5664 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4181 u20 20) u84 84),Z7325,(R (R Z489 u90 90) u106 106)⟩,⟨Z1498,(R (R Z5132 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨(R Z3232 u64 64),Z6600,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z695,Z4531,Z7673,Z695⟩,⟨Z1723,(R Z5271 u106 106),Z1723,Z1723⟩,⟨Z2599,Z6022,Z2599,Z2599⟩,⟨Z3446,(R (R Z6783 u28 28) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,Z7019,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z4863 u106 106),Z1038,Z1038⟩,⟨(R (R Z1921 u103 103) u117 117),Z5565,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u56 Z2827 56),Z6247,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3974,Z7203,(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5059 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2138 44),Z5692,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6430,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z557,Z4231,Z7383,Z557⟩,⟨(R Z1579 u27 27),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2415,(R Z5848 u117 117),Z2415,Z2415⟩,⟨(R u126 Z3294 126),Z6652,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4641,Z7769,(R u7 Z722 7)⟩,⟨(R Z1759 u106 106),(R Z5303 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2635,Z6068,Z2635,Z2635⟩,⟨Z3500,Z6849,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,Z6896,(R u1 Z13 1)⟩,⟨Z780,Z4745,Z7825,Z780⟩,⟨Z1822,(R Z5362 u90 90),Z1822,Z1822⟩,⟨Z2665,Z6118,Z2665,Z2665⟩⟩,⟨⟨Z194,Z3780,(R Z7068 u80 80),Z194⟩,⟨(R Z1101 u30 30),(R (R Z4915 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1965,Z5603,Z1965,Z1965⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z6304 u80 80),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4083 u106 106),Z7265,(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R u43 Z2252 43) 44),Z5737,(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6488,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z623,Z4391,(R Z7482 u80 80),Z623⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z5958,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3357,Z6712,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z6924,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4767 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,(R Z5396 u90 90),Z1847,Z1847⟩,⟨(R (R Z2715 u84 84) u120 120),Z6168,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z271,Z3829,Z7147,Z271⟩,⟨(R u24 (R u7 Z1135 7) 24),Z4985,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6350,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z452,(R (R Z4144 u20 20) u84 84),Z7290,Z452⟩,⟨Z1464,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R Z5773 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3204 126),(R Z6566 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,Z4465,(R Z7594 u28 28),Z657⟩,⟨(R u65 Z1692 65),(R Z5243 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z5998,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3415,(R Z6754 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z6972 u28 28),(R u65 Z62 65)⟩,⟨Z917,Z4838,Z917,Z917⟩,⟨Z1873,Z5525,Z1873,Z1873⟩,⟨(R u62 Z2781 62),Z6208,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3877,Z7183,(R u7 Z308 7)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5030,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5668 u106 106) u117 117),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6402,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4186 u20 20) u84 84),Z7337,Z493⟩,⟨(R u126 Z1536 126),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z5826,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3243,Z6620,Z3243,Z3243⟩⟩,⟨⟨(R Z701 u80 80),(R Z4559 u106 106),(R Z7743 u28 28),(R Z701 u80 80)⟩,⟨Z1730,Z5285,Z1730,Z1730⟩,⟨Z2608,Z6029,Z2608,Z2608⟩,⟨Z3455,Z6794,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3729,Z7025,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z4877,Z1047,Z1047⟩,⟨Z1925,(R Z5573 u117 117),Z1925,Z1925⟩,⟨(R u56 Z2834 56),Z6264,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3980 u20 20) u84 84),(R Z7217 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 (R u43 Z2194 43) 44),(R Z5698 u117 117),(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨(R u121 Z3055 121),Z6442,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z574,(R Z4259 u90 90),Z7396,Z574⟩,⟨Z1583,(R (R Z5167 u20 20) u84 84),Z1583,Z1583⟩,⟨Z2431,(R Z5858 u117 117),Z2431,Z2431⟩,⟨(R Z3315 u120 120),Z6666,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4658 u117 117),Z7781,(R u71 Z745 71)⟩,⟨(R Z1763 u106 106),Z5312,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2644,Z6078,Z2644,Z2644⟩,⟨Z3506,Z6864,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z6903,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4751 u20 20) u84 84),Z7836,(R u1 Z814 1)⟩,⟨(R u44 Z1827 44),(R Z5371 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2671 56),(R Z6132 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R Z7075 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z4932,Z1110,Z1110⟩,⟨Z1973,(R Z5612 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2936 57),(R Z6318 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4115,Z7271,(R u65 Z415 65)⟩,⟨(R u91 Z1391 91),(R (R Z5102 u20 20) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2256 44),Z5745,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R Z4408 u117 117),(R Z7526 u28 28),Z632⟩,⟨(R Z1655 u80 80),(R Z5197 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z5968,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3375,(R Z6716 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z6929,(R u65 Z33 65)⟩,⟨Z873,Z4777,Z873,Z873⟩,⟨Z1854,(R (R Z5404 u90 90) u117 117),Z1854,Z1854⟩,⟨Z2729,Z6178,Z2729,Z2729⟩⟩,⟨⟨Z289,Z3854,Z7158,Z289⟩,⟨(R u7 Z1143 7),Z4991,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),(R Z5643 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2953 121),Z6366,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7295 u80 80),Z459⟩,⟨(R Z1472 u30 30),(R (R Z5122 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R (R Z5779 u106 106) u117 117),Z2321,Z2321⟩,⟨(R u126 Z3208 126),Z6574,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4474 u106 106),Z7613,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5252,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6004,Z2570,Z2570⟩,⟨Z3424,Z6759,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z6996 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4843,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1888,(R Z5543 u106 106),Z1888,Z1888⟩,⟨(R u62 Z2789 62),Z6222,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3881,(R Z7189 u80 80),(R u7 Z317 7)⟩,⟨Z1235,Z5040,Z1235,Z1235⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5681,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6414,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4198,(R Z7357 u28 28),(R Z541 u107 107)⟩,⟨Z1553,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z5833 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3257,Z6632,Z3257,Z3257⟩⟩,⟨⟨Z705,(R (R Z4575 u106 106) u117 117),(R Z7751 u28 28),Z705⟩,⟨Z1736,Z5291,Z1736,Z1736⟩,⟨Z2613,Z6039,Z2613,Z2613⟩,⟨Z3470,Z6810,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3738,(R Z7043 u28 28),(R Z162 u20 20)⟩,⟨Z1060,Z4887,Z1060,Z1060⟩,⟨Z1937,(R Z5583 u117 117),Z1937,Z1937⟩,⟨Z2842,Z6272,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),Z4002,Z7237,(R u7 Z339 7)⟩,⟨(R u91 Z1369 91),(R (R Z5068 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u43 Z2206 43),(R Z5704 u117 117),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u44 Z3079 44),Z6458,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4275 u90 90) u106 106),(R (R Z7450 u28 28) u80 80),(R Z593 u80 80)⟩,⟨Z1588,(R (R Z5172 u20 20) u84 84),Z1588,Z1588⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z5865 u117 117),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3320,Z6677,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z751 71),Z4668,Z7796,(R u71 Z751 71)⟩,⟨(R u43 Z1773 43),(R (R Z5342 u90 90) u106 106),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2649,Z6089,Z2649,Z2649⟩,⟨Z3522,Z6876,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z6911,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4756 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u44 Z1832 44),(R (R Z5376 u90 90) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2683 56),Z6144,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7083,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u88 88),(R Z4950 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6326 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4123 u20 20) u84 84),Z7276,(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),(R (R Z5108 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2261 44),(R Z5761 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3195 126),(R Z6549 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z646,(R Z4431 u106 106),Z7541,Z646⟩,⟨Z1659,(R (R Z5204 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z5976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3384,Z6731,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z6938 u80 80),(R u1 Z37 1)⟩,⟨Z897,(R (R Z4795 u90 90) u117 117),Z897,Z897⟩,⟨Z1863,(R (R Z5414 u90 90) u117 117),Z1863,Z1863⟩,⟨Z2740,Z6186,Z2740,Z2740⟩⟩,⟨⟨Z293,Z3861,Z7165,Z293⟩,⟨(R u7 Z1149 7),Z4996,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,Z5656,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z467,(R (R Z4170 u20 20) u84 84),(R Z7302 u80 80),Z467⟩,⟨Z1490,(R (R Z5127 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2336,(R (R Z5785 u106 106) u117 117),Z2336,Z2336⟩,⟨Z3228,Z6584,Z3228,Z3228⟩⟩,⟨⟨Z684,Z4511,Z7660,Z684⟩,⟨Z1706,(R Z5264 u117 117),Z1706,Z1706⟩,⟨Z2586,Z6012,Z2586,Z2586⟩,⟨Z3430,Z6767,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7007,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4849 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z5559,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6232,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3885,(R Z7197 u80 80),(R u71 Z321 71)⟩,⟨(R u57 Z1253 57),(R Z5052 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2102 57),Z5687,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6422,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4214 u106 106),Z7378,(R u44 Z550 44)⟩,⟨Z1569,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1569,Z1569⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3261,Z6644,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z714 7),Z4623,(R Z7760 u28 28),(R u7 Z714 7)⟩,⟨Z1750,Z5296,Z1750,Z1750⟩,⟨Z2626,Z6048,Z2626,Z2626⟩,⟨Z3475,(R Z6840 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3756,Z7051,(R Z166 u20 20)⟩,⟨(R Z1074 u117 117),(R (R Z4904 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1950 u46 46),Z5590,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),Z6284,(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4026,(R Z7254 u28 28),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 (R u43 Z2244 43) 44),(R (R Z5713 u106 106) u117 117),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3115,Z6466,Z3115,Z3115⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4291 u90 90),(R Z7461 u80 80),(R (R Z597 u80 80) u108 108)⟩,⟨(R u91 Z1592 91),(R (R Z5177 u20 20) u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2454,Z5886,Z2454,Z2454⟩,⟨Z3325,Z6685,Z3325,Z3325⟩⟩,⟨⟨Z769,(R Z4715 u117 117),Z7802,Z769⟩,⟨(R Z1814 u103 103),(R Z5350 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2656,Z6100,Z2656,Z2656⟩,⟨Z3534,Z6887,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40191 ok40191)
