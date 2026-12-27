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
private def s24084 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83569997676568) (lf 90117) (lf 90117)) (node (lf 1062952877763674252) (lf 981886980462428218) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12765696389844703002650) (lf 1130531063107223622) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303)) (node (node (lf 112711552835717) (lf 981870486714220572) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107373) (lf 9150611991234194735176) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 999900282278887444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227975)) (node (node (lf 18143619751945) (lf 126457528238156) (lf 18143619751945) (lf 18143619751945)) (node (lf 126457260597442) (lf 9372063007504822370404) (lf 126457260597442) (lf 126457260597442)) (node (lf 909417) (lf 936856486981271620) (lf 909417) (lf 909417)) (lf 3359103)) (node (node (lf 53330676293657) (lf 9371954890327439704108) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712327) (lf 1130494776270176282) (lf 1712327) (lf 1712327)) (lf 2089211) (lf 1008911876090232843))) (node (node (node (lf 106663500726404) (lf 981868287690965016) (lf 106663500726404) (lf 106663500726404)) (node (lf 1369129474180087824) (lf 918839882737614912) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 15101304989) (lf 7453115184498247565320) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 139273) (lf 112161729380396) (lf 139273) (lf 139273)) (node (lf 139650863194298) (lf 9150593979034708475980) (lf 139650863194298) (lf 139650863194298)) (node (lf 9076870067985174806694) (lf 8560054944608236683286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 139652607492186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5436416009) (lf 1130493675550572552) (lf 5436416009) (lf 5436416009)) (node (lf 679987) (lf 7674737355146901635140) (lf 679987) (lf 679987)) (lf 864776894657298443)) (node (node (lf 12013854883) (lf 109956800512052) (lf 12013854883) (lf 12013854883)) (node (lf 15101206733) (lf 138001997414432) (lf 15101206733) (lf 15101206733)) (lf 1810621) (lf 112157300195339))) (node (node (node (lf 13221601413) (lf 1143997876692402200) (lf 13221601413) (lf 13221601413)) (node (lf 12416606375) (lf 9371927879724791709760) (lf 12416606375) (lf 12416606375)) (node (lf 6510338081) (lf 7674521151578461880332) (lf 6510338081) (lf 6510338081)) (lf 3244331)) (node (node (lf 14161191059) (lf 15301640244) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 1144037459110920276) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 7453250302382673575962) (lf 61030211084363) (lf 61030211084363)) (lf 3506533)) (node (node (lf 15944730714125) (lf 918828887084269612) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044949476249731208) (lf 1130494775330652172) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 958565) (lf 17046683659)) (node (node (lf 125355869642884) (lf 136347495596084) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308434414017740820) (lf 138001058676774) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9408965512754617893054) (lf 123152416636939))) (node (node (node (lf 109961364447364) (lf 7084387479601361141788) (lf 109961364447364) (lf 109961364447364)) (node (lf 1531963) (lf 1035937872303784008) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 936849886958714892) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (node (lf 97926090784102505085681668) (lf 9150612001129799385178) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892973) (lf 936857579513495584) (lf 892973) (lf 892973)) (lf 3359091)) (node (node (lf 990895282651824268) (lf 918828889097732140) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12249124497688531386436) (lf 1130514567077117972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2089207) (lf 125351036878859)) (node (node (lf 11544125602) (lf 1144050653250650164) (lf 11544125602) (lf 11544125602)) (node (lf 794649) (lf 138002266783818) (lf 794649) (lf 794649)) (lf 3350935) (lf 109961363914776)))) (node (node (node (node (lf 155659) (lf 7527136356769936703512) (lf 155659) (lf 155659)) (node (lf 385063) (lf 1026922976736215098) (lf 385063) (lf 385063)) (node (lf 122610379350171) (lf 999910175803162698) (lf 122610379350171) (lf 122610379350171)) (lf 3424531)) (node (node (lf 112161729912964) (lf 8412697168098940895260) (lf 112161729912964) (lf 112161729912964)) (node (lf 12684992669) (lf 1117002666804592712) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 8560226080294565445652) (lf 61029942616103) (lf 61029942616103)) (lf 3195211)) (node (node (lf 101715094462601) (lf 14630469716) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 1144050653250650218) (lf 40136939708425) (lf 40136939708425)) (node (lf 974965) (lf 999907981276201030) (lf 974965) (lf 974965)) (lf 3473791)) (node (node (lf 87046201075363972919787536) (lf 1116987273641803820) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1827019) (lf 1130512368456482842) (lf 1827019) (lf 1827019)) (lf 208915397509228) (lf 1116998268757737483))) (node (node (node (lf 4630585349) (lf 83569997938712) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 8486421113790339317824) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701915) (lf 828753600028393480) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 663569) (lf 125355869110316) (lf 663569) (lf 663569)) (node (lf 106115624304824) (lf 1035940071595622476) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121032807) (lf 7674701301061115166742) (lf 8121032807) (lf 8121032807)) (lf 3473755)) (node (node (lf 102814874558611) (lf 139653010145376) (lf 102814874558611) (lf 102814874558611)) (node (lf 110514274869385) (lf 1130507969201946632) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 7674755370644922777670) (lf 2056439) (lf 2056439)) (lf 1008892084880637963)) (node (node (lf 8338730055520019054755) (lf 1035937872303685684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 122053643190304) (lf 1728595) (lf 1728595)) (lf 69826975096895) (lf 125351037141003))) (node (node (node (lf 73735) (lf 109961632350236) (lf 73735) (lf 73735)) (node (lf 16577405095) (lf 9371954901322555981888) (lf 16577405095) (lf 16577405095)) (node (lf 123710025212113) (lf 7453178237092054122508) (lf 123710025212113) (lf 123710025212113)) (lf 3178801)) (node (node (lf 12013756563) (lf 17046683700) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 126450951569492) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 7674737332057157451802) (lf 58830516477995) (lf 58830516477995)) (lf 3359083)) (node (node (lf 1279039888305635340) (lf 94565113954348) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12175256454401242972170) (lf 1130514566540247052) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2007269) (lf 918828887084204043)) (node (node (lf 10847144907794593103878) (lf 1035947767908483124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 974919) (lf 1130517866820010022) (lf 974919) (lf 974919)) (lf 17249018081) (lf 1144039658134208523))) (node (node (node (lf 352267) (lf 9150422815860589019164) (lf 352267) (lf 352267)) (node (lf 11585104751532957909034) (lf 8265123239698251857992) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 8560181039900245147660) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 83572884127876) (lf 139650862661696) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840344261) (lf 1117012562409242714) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 1071957877390688292) (lf 15906676941) (lf 15906676941)) (lf 3408249)) (node (node (lf 6375612447) (lf 1026915279752036396) (lf 6375612447) (lf 6375612447)) (node (lf 114912724082885) (lf 137998775877654) (lf 114912724082885) (lf 114912724082885)) (lf 136905775456441) (lf 900822184887795723)) (node (node (lf 1417261) (lf 900822185693216826) (lf 1417261) (lf 1417261)) (node (lf 6510256201) (lf 1130512370872401982) (lf 6510256201) (lf 6510256201)) (lf 3211529) (lf 123155503644696)))) (node (node (node (node (lf 548899) (lf 900803493995544600) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 1144016568390074426) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956933029675162) (lf 1130525566220091472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211543)) (node (node (lf 253959) (lf 9371981903129110954012) (lf 253959) (lf 253959)) (node (lf 69823350956063) (lf 1026932871938080844) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118798886) (lf 7010456384819777716246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 828746454143238280) (lf 868436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047028807) (lf 138001460928574) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 1071967774337515594) (lf 974947) (lf 974947)) (lf 10200743947)) (node (node (lf 2886000675) (lf 981886979388424244) (lf 2886000675) (lf 2886000675)) (node (lf 1958111) (lf 1130517866014703642) (lf 1958111) (lf 1958111)) (lf 2056381) (lf 1008916274136809483))) (node (node (node (lf 4630683653) (lf 8412697165899917639704) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 105560230494272) (lf 1466531) (lf 1466531)) (node (lf 12913288357932669026334) (lf 7305793433487435923464) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3277089)) (node (node (lf 1812127763) (lf 139649520484396) (lf 1812127763) (lf 1812127763)) (node (lf 140750441922744) (lf 1008926169741606996) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121032777) (lf 8560181045397803286550) (lf 8121032777) (lf 8121032777)) (lf 3318163)) (node (node (lf 102265051635858) (lf 139653278580836) (lf 102265051635858) (lf 102265051635858)) (node (lf 128107132035269) (lf 1130525561388253192) (lf 128107132035269) (lf 128107132035269)) (lf 2056419) (lf 11543085067)) (node (node (lf 10773348923200854310916) (lf 112157300195380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1130496975964553252) (lf 680003) (lf 680003)) (lf 14093884496544902398014) (lf 1008926169741606923))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (node (lf 1107989974287270038) (lf 918844280784126024) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1153045214564942032) (lf 909804095509102604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391797)) (node (node (lf 29139004465171) (lf 123157785346106) (lf 29139004465171) (lf 29139004465171)) (node (lf 46734412128323) (lf 139646433312852) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288167125515646877738) (lf 8560226083593100328986) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506539)) (node (node (lf 103914386186381) (lf 7379562415175108132908) (lf 103914386186381) (lf 103914386186381)) (node (lf 120410282221763) (lf 1130485979774369812) (lf 120410282221763) (lf 120410282221763)) (lf 991351) (lf 1116987273641295879)) (node (node (lf 58827831877675) (lf 123152416636980) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375923735) (lf 1130507971483648042) (lf 6375923735) (lf 6375923735)) (lf 3162371) (lf 1144050653250650119))) (node (node (node (lf 42333143932933) (lf 9371810766343270563868) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015911211163) (lf 9371927884122838220872) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 8191291194421656813580) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 10256524826167014998022) (lf 123158724870216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1026932878649893058) (lf 1035951066711900256) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449960551) (lf 909828290939273254) (lf 7449960551) (lf 7449960551)) (lf 3219847)) (node (node (lf 4228112407) (lf 8265123224305089069100) (lf 4228112407) (lf 4228112407)) (node (lf 130305886822541) (lf 1130512368188047382) (lf 130305886822541) (lf 130305886822541)) (lf 1153058410315284664) (lf 1008908577555300359)) (node (node (lf 3020201997) (lf 9371846811632964010042) (lf 3020201997) (lf 3020201997)) (node (lf 8120868889) (lf 1130531062570352702) (lf 8120868889) (lf 8120868889)) (lf 3326217) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 900803495471939608) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 8043681241621995257920) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 1130531064717836382) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 2214731789) (lf 11543150636) (lf 2214731789) (lf 2214731789)) (node (lf 12953575611) (lf 8412697194487219961932) (lf 12953575611) (lf 12953575611)) (node (lf 135805726941351) (lf 936831191234117654) (lf 135805726941351) (lf 135805726941351)) (lf 3244369)) (node (node (lf 50031738724379) (lf 125358956118106) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120437257) (lf 1130484879457419272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 1071978769453793374) (lf 1007699) (lf 1007699)) (lf 83568521052171)) (node (node (lf 11476967587) (lf 1008911876090232884) (lf 11476967587) (lf 11476967587)) (node (lf 6510223437) (lf 137999715434528) (lf 6510223437) (lf 6510223437)) (lf 2105533) (lf 112155823800331))) (node (node (node (lf 11074084997) (lf 9150593950447406153752) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461703204) (lf 8412697187890150195264) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114587355) (lf 7674755336560062316552) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 82814444134824463330082835) (lf 13690830900) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 5033730115) (lf 1117012562409111636) (lf 5033730115) (lf 5033730115)) (node (lf 136904835899593) (lf 8560226081394077073430) (lf 136904835899593) (lf 136904835899593)) (lf 3375461)) (node (node (lf 119859250946194) (lf 16643981418) (lf 119859250946194) (lf 119859250946194)) (node (lf 1044949476249747652) (lf 693631316683603980) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1859763) (lf 688139)) (node (node (lf 125355869642914) (lf 123151745450036) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 1130525563267301412) (lf 14698569923) (lf 14698569923)) (lf 9445881521099734106334) (lf 1117012562409111559))) (node (node (node (lf 9740205143287027277830) (lf 774704904928591900) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16711688377) (lf 9150503904843137646664) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 7305676342096147333132) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 29139004465157) (lf 139650460008506) (lf 29139004465157) (lf 29139004465157)) (node (lf 55531042054213) (lf 9150593986731289870426) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742797) (lf 108863999754272) (lf 7315742797) (lf 7315742797)) (lf 3408241)) (node (node (lf 990878240020267148) (lf 8412616112101741101100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921869) (lf 1130494775867523092) (lf 44535388921869) (lf 44535388921869)) (lf 17114800375) (lf 109955995041799)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 991317) (lf 1130525563669954602) (lf 991317) (lf 991317)) (lf 3252619) (lf 94568200896536))) (node (node (node (lf 81000834017446539126980612) (lf 8412616103305648078876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224227824150619963546) (lf 9150593976835685220424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307497435301) (lf 1044916484389994516) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)) (node (node (lf 18143619768341) (lf 13690896460) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026932878649892996) (lf 1144037459111002208) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 69826438324327) (lf 1071957877524906022) (lf 69826438324327) (lf 69826438324327)) (lf 3441021)) (node (node (lf 35736342732825) (lf 9371927868729675431980) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040507) (lf 1144016568389681163)) (node (node (lf 130303739125901) (lf 1116994970223018042) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232909905947) (lf 936857581996605510) (lf 52232909905947) (lf 52232909905947)) (lf 3260685) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 155653) (lf 7379535382582227583000) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 9371927876426256826426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696389844702937114) (lf 1130534361642156102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260687)) (node (node (lf 112711552966797) (lf 1008892084881096732) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 1035937872572366920) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041038983332) (lf 7674737328758622568468) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293511)) (node (node (lf 2214797333) (lf 13691076684) (lf 2214797333) (lf 2214797333)) (node (lf 1646665) (lf 1117019159479009382) (lf 1646665) (lf 1646665)) (node (lf 909393) (lf 999906881764573252) (lf 909393) (lf 909393)) (lf 3383707)) (node (node (lf 87045020344130017658339344) (lf 1026915280154820652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1827025) (lf 765696607303057434) (lf 1827025) (lf 1827025)) (lf 2056411) (lf 1026926274868150283))) (node (node (node (lf 872488965) (lf 1008889885857841176) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8043699256020504772672) (lf 1466419) (lf 1466419)) (node (lf 14832738461) (lf 8559955857719852957704) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 5435957257) (lf 11543412780) (lf 5435957257) (lf 5435957257)) (node (lf 1581121) (lf 9371954907919625748556) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 936849887629803542) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 85232590831888008332066826) (lf 125359358771296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047028745) (lf 1130494775062216712) (lf 7047028745) (lf 7047028745)) (node (lf 111830139851395718072385586) (lf 8560181070686570725444) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918820090991050763)) (node (node (lf 15235080355) (lf 981894675969933364) (lf 15235080355) (lf 15235080355)) (node (lf 15101206729) (lf 138002265882656) (lf 15101206729) (lf 15101206729)) (lf 9445858999802391134396) (lf 1144026463994478603))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 12819308711) (lf 8486511185782886891584) (lf 12819308711) (lf 12819308711)) (node (lf 53332689952801) (lf 8559964867118130970636) (lf 53332689952801) (lf 53332689952801)) (lf 3309867)) (node (node (lf 10403111059) (lf 15435874356) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 125351439925332) (lf 14161584323) (lf 14161584323)) (node (lf 59930564976683) (lf 7674611231267590848538) (lf 59930564976683) (lf 59930564976683)) (lf 3539301)) (node (node (lf 18143888187405) (lf 94563637559340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (lf 958549) (lf 94561490010123)) (node (node (lf 1324083581831888902) (lf 139646433132596) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 680007) (lf 1130507971215212582) (lf 680007) (lf 680007)) (lf 17249067257) (lf 1117015860944044043))) (node (node (node (lf 13423018121) (lf 7527109337371195686940) (lf 13423018121) (lf 13423018121)) (node (lf 34638576115739) (lf 109958277005384) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635)) (lf 3506491)) (node (node (lf 86321931657349) (lf 125357211287616) (lf 86321931657349) (lf 86321931657349)) (node (lf 97926681115941660810297348) (lf 9371972930014716657754) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693645) (lf 1044943972181000224) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 2214846491) (lf 9150503889449974857772) (lf 2214846491) (lf 2214846491)) (node (lf 12249124497688531386380) (lf 1130517865612050452) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023655) (lf 136347495333899)) (node (node (lf 12483657899) (lf 8043645209526441345082) (lf 12483657899) (lf 12483657899)) (node (lf 991305) (lf 138003608961118) (lf 991305) (lf 991305)) (lf 3482023) (lf 112160387203096)))) (node (node (node (node (lf 548875) (lf 864774696976515096) (lf 548875) (lf 548875)) (node (lf 516143) (lf 1035930175990972474) (lf 516143) (lf 516143)) (node (lf 122610245066907) (lf 1130525565817438282) (lf 122610245066907) (lf 122610245066907)) (lf 3227925)) (node (node (lf 112161730035853) (lf 8486484144393913319452) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564735) (lf 1144024264971468872) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 8560289130689348747284) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 101715094446217) (lf 15033172052) (lf 101715094446217) (lf 101715094446217)) (node (lf 5436416071) (lf 137998105485324) (lf 5436416071) (lf 5436416071)) (node (lf 958563) (lf 1044943977549987910) (lf 958563) (lf 958563)) (lf 3506559)) (node (node (lf 1335331) (lf 1144008871808679980) (lf 1335331) (lf 1335331)) (node (lf 1958091) (lf 909811794976522266) (lf 1958091) (lf 1958091)) (lf 2105595) (lf 1144019866924613643))) (node (node (node (lf 1409392645) (lf 1116976278525345816) (lf 1409392645) (lf 1409392645)) (node (lf 3959840803) (lf 9150503900445091135552) (lf 3959840803) (lf 3959840803)) (node (lf 8523620447) (lf 891813890416492552) (lf 8523620447) (lf 8523620447)) (lf 3178785)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151800) (lf 1117004865827848268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274569) (lf 8560172038198548529174) (lf 7047274569) (lf 7047274569)) (lf 3490139)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107132035271) (lf 1130512367248523272) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023651) (lf 8560226107782356140102) (lf 2023651) (lf 2023651)) (lf 85769020735499)) (node (node (lf 1351717) (lf 1117002666804314164) (lf 1351717) (lf 1351717)) (node (lf 696403) (lf 138003608223776) (lf 696403) (lf 696403)) (lf 69826438225983) (lf 7114227723))) (node (node (node (lf 188423) (lf 10469670940) (lf 188423) (lf 188423)) (node (lf 12013854871) (lf 1035933474525855808) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214564942032) (lf 7674539165976971395084) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211569)) (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1117019159478976596) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609034) (lf 8191246166121964421146) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851)) (node (node (lf 1279038238836817932) (lf 1116987273641361452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12175328511995280900106) (lf 1130517865075179532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2023543) (lf 981879282806915083)) (node (node (lf 15503515811) (lf 119853881704500) (lf 15503515811) (lf 15503515811)) (node (lf 581655) (lf 1130525563401519142) (lf 581655) (lf 581655)) (lf 17249018049) (lf 1144040757645852683))) (node (node (node (lf 614411) (lf 8043645193033766928412) (lf 614411) (lf 614411)) (node (lf 11585104751532957909018) (lf 8412697192288196706376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1035953273856082082) (lf 7674755338759085572108) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3350935)) (node (node (lf 85771907383428) (lf 112163608428616) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342661) (lf 1144034160576118874) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676909) (lf 828755801064947750) (lf 15906676909) (lf 15906676909)) (lf 3424633)) (node (node (lf 2080595991) (lf 94565114216492) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082829) (lf 1130494776001740822) (lf 114912724082829) (lf 114912724082829)) (lf 141303956185273) (lf 918836583665713163)) (node (node (lf 3020251173) (lf 8043681238323460374586) (lf 3020251173) (lf 3020251173)) (node (lf 8120967253) (lf 1130514569895690302) (lf 8120967253) (lf 8120967253)) (lf 3227913) (lf 125354526933016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043681219631762702360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 9372062984415078187066) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029609626) (lf 1130531063778312272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227927)) (node (node (lf 385055) (lf 1116978477548781596) (lf 385055) (lf 385055)) (node (lf 69823216705567) (lf 112157300260940) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 7674539171474529533974) (lf 131407277777063) (lf 131407277777063)) (lf 3539277)) (node (node (lf 101165338640520) (lf 16643981396) (lf 101165338640520) (lf 101165338640520)) (node (lf 4899528713) (lf 138001997799494) (lf 4899528713) (lf 4899528713)) (node (lf 974931) (lf 999913478834339920) (lf 974931) (lf 974931)) (lf 774702701744422923)) (node (node (lf 3422904355) (lf 900825483422728244) (lf 3422904355) (lf 3422904355)) (node (lf 1071978771065159878) (lf 1130525562596212762) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2105589) (lf 1026930672914726919))) (node (node (node (lf 4630814725) (lf 981868288764755992) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 1116998268757901376) (lf 1466515) (lf 1466515)) (node (lf 15101321435) (lf 7674728314962298044424) (lf 15101321435) (lf 15101321435)) (lf 3326241)) (node (node (lf 3422740499) (lf 12482723892) (lf 3422740499) (lf 3422740499)) (node (lf 140750441906360) (lf 1026940568519524436) (lf 140750441906360) (lf 140750441906360)) (node (lf 136904835916005) (lf 7674755344256643710998) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 119857237680274) (lf 15435907174) (lf 119857237680274) (lf 119857237680274)) (node (lf 114912455598217) (lf 1130531058946473992) (lf 114912455598217) (lf 114912455598217)) (lf 2056403) (lf 425995)) (node (node (lf 125905692565667) (lf 1117004865827602484) (lf 125905692565667) (lf 125905692565667)) (node (lf 679955) (lf 1130507971080994852) (lf 679955) (lf 679955)) (lf 14093884496544365527102) (lf 1026940568519524363))) (node (node (node (lf 9739988966106397196292) (lf 126454307012636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1107986675349635222) (lf 8265060189303468556360) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 140752589668560) (lf 1071933684510359564) (lf 140752589668560) (lf 140752589668560)) (lf 3424565)) (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (node (lf 55530505150531) (lf 1144050653250650196) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941613) (lf 8781587012478017601562) (lf 1941613) (lf 1941613)) (lf 3539307)) (node (node (lf 121506572230797) (lf 8043645201829859950636) (lf 121506572230797) (lf 121506572230797)) (node (lf 119860459299010) (lf 1130488178797658132) (lf 119860459299010) (lf 119860459299010)) (lf 8523800679) (lf 1144008871808172043)) (node (node (lf 58827831894059) (lf 1117015860944044084) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422855913029654) (lf 1130512369530224682) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3187075) (lf 1144050653250650123))) (node (node (node (lf 42334217805837) (lf 7527172387765978988572) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816351084699) (lf 8412724213885960978504) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304034852) (lf 7674521155976508391444) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506497)) (node (node (lf 10268893331) (lf 125357748158536) (lf 10268893331) (lf 10268893331)) (node (lf 918844288368394372) (lf 9150621011627589025888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735147) (lf 936849888703545382) (lf 8523735147) (lf 8523735147)) (lf 3375485)) (node (node (lf 6375596055) (lf 8486484153190006341676) (lf 6375596055) (lf 6375596055)) (node (lf 8707854109071898132676) (lf 1130514567211335702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1121531563521933496) (lf 1026922976333217803)) (node (node (lf 11068532857727317475340) (lf 8043699252721969889338) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120967193) (lf 1130534361105285182) (lf 8120967193) (lf 8120967193)) (lf 3178765) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 532527) (lf 8265042170506912530496) (lf 532527) (lf 532527)) (node (lf 14832853197) (lf 1071978764957499486) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 139277) (lf 102266124582956) (lf 139277) (lf 139277)) (node (lf 140200686117051) (lf 981896876067078220) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076870068535266394310) (lf 1044917583901622294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673)) (node (node (lf 50029859659795) (lf 126458467762266) (lf 50029859659795) (lf 50029859659795)) (node (lf 7047028805) (lf 1130485978969063432) (lf 7047028805) (lf 7047028805)) (node (lf 1007667) (lf 7674737351848366751806) (lf 1007667) (lf 1007667)) (lf 10469212171)) (node (node (lf 12013838499) (lf 105560230330420) (lf 12013838499) (lf 12013838499)) (node (lf 6510223433) (lf 137999849668640) (lf 6510223433) (lf 6510223433)) (lf 2007261) (lf 981896874993221643))) (node (node (node (lf 13221568645) (lf 9371954879332323426328) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703188) (lf 8486484164185122619456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139653010940122) (lf 8191291192222633558024) (lf 139653010940122) (lf 139653010940122)) (lf 3227943)) (node (node (lf 10134659219) (lf 688180) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 1026943867054456916) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 8560289131788860375062) (lf 136355080093924) (lf 136355080093924)) (lf 3391845)) (node (node (lf 1286173) (lf 17046683754) (lf 1286173) (lf 1286173)) (node (lf 936859236700815496) (lf 1130488178260787212) (lf 936859236700815496) (lf 936859236700815496)) (lf 1728691) (lf 15435874315)) (node (node (lf 1026915284114751620) (lf 125351037141044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1130534359360454692) (lf 14698569875) (lf 14698569875)) (lf 9445881521099734106302) (lf 1117012562409111563))) (node (node (node (lf 10201669764) (lf 9150359765465805717532) (lf 10201669764) (lf 10201669764)) (node (lf 16711622809) (lf 981894675970031688) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 46732801187861) (lf 112163071557696) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 9371954915616207143002) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742765) (lf 114361557975072) (lf 7315742765) (lf 7315742765)) (lf 3441009)) (node (node (lf 990895282651873428) (lf 918828887621337132) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 42336231399437) (lf 1130496974890811412) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 112155286732811)) (node (node (lf 90068884532267570048622602) (lf 1144039658134208564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 696345) (lf 1130534359763107882) (lf 696345) (lf 696345)) (lf 3260675) (lf 10200973336))) (node (node (node (lf 81000834017453136398098442) (lf 918820091528314908) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9224218816401005428890) (lf 9371954905720602493000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 828753600833699860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342661)) (node (node (lf 13745439023113) (lf 119860458373196) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 8560181056392919564330) (lf 17114718439) (lf 17114718439)) (lf 3473789)) (node (node (lf 53328528777241) (lf 8486511174787770613804) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854107422429315212) (lf 1130534358420930582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007723) (lf 918839882200645643)) (node (node (lf 103915460010125) (lf 8265123232001670463546) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909840411) (lf 1130517868967493702) (lf 52232909840411) (lf 52232909840411)) (lf 3326221) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 286725) (lf 837753099212242968) (lf 286725) (lf 286725)) (node (lf 1062952877763625100) (lf 1008908578226700346) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12765696388194831515674) (lf 936859781019861066) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455)) (node (node (lf 94568470126724) (lf 85769021194268) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953559213) (lf 9150620998433449492552) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 2214797321) (lf 136353133035596) (lf 2214797321) (lf 2214797321)) (node (lf 44535120453701) (lf 1144040757645885542) (lf 44535120453701) (lf 44535120453701)) (node (lf 860241) (lf 1071964475802632260) (lf 860241) (lf 860241)) (lf 3408255)) (node (node (lf 87046200935750735069642768) (lf 9150611975841031946284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1958097) (lf 1130496975293464602) (lf 1958097) (lf 1958097)) (lf 2056379) (lf 105560230330375))) (node (node (node (lf 1409359877) (lf 1026904284635758616) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 8559964864919107715080) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 270353) (lf 119858310889516) (lf 270353) (lf 270353)) (node (lf 4362592289) (lf 1026932872340865100) (lf 4362592289) (lf 4362592289)) (node (lf 7047274597) (lf 999900282413105174) (lf 7047274597) (lf 7047274597)) (lf 3359067)) (node (node (lf 85232590957989897477251082) (lf 15033253984) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 114912455614661) (lf 1130496974085505032) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056437) (lf 7674755369545411149892) (lf 2056437) (lf 2056437)) (lf 85767544340491)) (node (node (lf 12013887651) (lf 1008916274136809524) (lf 12013887651) (lf 12013887651)) (node (lf 123709085556937) (lf 114357061681184) (lf 123709085556937) (lf 123709085556937)) (lf 2089087) (lf 119852807913479))) (node (node (node (lf 13221666949) (lf 10469408796) (lf 13221666949) (lf 13221666949)) (node (lf 12819308695) (lf 1008911876761583680) (lf 12819308695) (lf 12819308695)) (node (lf 6510223393) (lf 6272586616372495335436) (lf 6510223393) (lf 6510223393)) (lf 3440941)) (node (node (lf 12013723795) (lf 868404) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 1117018059967332436) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 936849887898239002) (lf 61030076801099) (lf 61030076801099)) (lf 3408231)) (node (node (lf 10477894764999764770828) (lf 981879282806980652) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 58829979623499) (lf 1130507969470382092) (lf 58829979623499) (lf 58829979623499)) (lf 958517) (lf 837764092583575563)) (node (node (lf 10847144907794593103878) (lf 1008926169741606964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778311) (lf 1130512369261789222) (lf 778311) (lf 778311)) (lf 17249067233) (lf 1144037459110920203))) (node (node (node (lf 106507) (lf 8043618171436002656284) (lf 106507) (lf 106507)) (node (lf 34638576050203) (lf 1117002666804412488) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7453376395475658784780) (lf 15369789603) (lf 15369789603)) (lf 3522875)) (node (node (lf 702645114753925252) (lf 12885770304) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125907571876035) (lf 1035947768177016922) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693613) (lf 828753601907441700) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 2214846487) (lf 981879282807242796) (lf 2214846487) (lf 2214846487)) (node (lf 12249124496039062568972) (lf 1130534358286712852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2039929) (lf 139646432870411)) (node (node (lf 102266125508770) (lf 864793390150582330) (lf 102266125508770) (lf 102266125508770)) (node (lf 598041) (lf 130854232694894) (lf 598041) (lf 598041)) (lf 3383707) (lf 10201235480)))) (node (node (node (node (lf 286739) (lf 9150449835259330035736) (lf 286739) (lf 286739)) (node (lf 909359) (lf 9371981919621785370682) (lf 909359) (lf 909359)) (node (lf 122610245001371) (lf 1130534361910591562) (lf 122610245001371) (lf 122610245001371)) (lf 3326229)) (node (node (lf 918828892453707908) (lf 9150593952646429409308) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 69823350956091) (lf 9372062992111659581512) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 8781695095570539806740) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 84122707067016) (lf 15301640276) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729796874311) (lf 137999716098084) (lf 57729796874311) (lf 57729796874311)) (node (lf 958547) (lf 1071965575314260038) (lf 958547) (lf 958547)) (lf 3539327)) (node (node (lf 2617548835) (lf 9372062976718496792620) (lf 2617548835) (lf 2617548835)) (node (lf 1827015) (lf 909811795379175450) (lf 1827015) (lf 1827015)) (lf 2056429) (lf 109956800512007))) (node (node (node (lf 2483134469) (lf 1143997876692221976) (lf 2483134469) (lf 2483134469)) (node (lf 3959840787) (lf 1008911876090396736) (lf 3959840787) (lf 3959840787)) (node (lf 8523604059) (lf 936849886690279432) (lf 8523604059) (lf 8523604059)) (lf 3211553)) (node (node (lf 1543675923) (lf 11543593004) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231151800) (lf 1144026463994724428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032805) (lf 7674737329858134196246) (lf 8121032805) (lf 8121032805)) (lf 3539291)) (node (node (lf 120409073885339) (lf 15301689444) (lf 120409073885339) (lf 120409073885339)) (node (lf 114912455614601) (lf 1130514566271811592) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023635) (lf 8560289160376162697290) (lf 2023635) (lf 2023635)) (lf 1116978477548142603)) (node (node (lf 55528894275619) (lf 112155823800372) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107603027) (lf 138004682096672) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529118) (lf 136347495596043))) (node (node (node (lf 319495) (lf 119857237147676) (lf 319495) (lf 319495)) (node (lf 12819161239) (lf 1144019866924957760) (lf 12819161239) (lf 12819161239)) (node (lf 123709958095056) (lf 8191048000041778364428) (lf 123709958095056) (lf 123709958095056)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 12482936890) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 1144040757645852756) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609002) (lf 7674755346455666966554) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003)) (node (node (lf 1279039888305586188) (lf 7084387488397454164012) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12175328519691862294538) (lf 1130525561656688652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8523817079) (lf 1008900880973791243)) (node (node (lf 15436406946) (lf 1117012562409111604) (lf 15436406946) (lf 15436406946)) (node (lf 6376022087) (lf 1130534359494672422) (lf 6376022087) (lf 6376022087)) (lf 17248821441) (lf 136347495776267))) (node (node (node (lf 1155085) (lf 864776897476165660) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 981894677043822664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 8191264172823892541452) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 85772108734596) (lf 13422461000) (lf 85772108734596) (lf 85772108734596)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 882806693175001126) (lf 15906480301) (lf 15906480301)) (lf 3449251)) (node (node (lf 4228112411) (lf 1116987273641623596) (lf 4228112411) (lf 4228112411)) (node (lf 112713566560397) (lf 1130496975025029142) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315284712) (lf 102260219002891)) (node (node (lf 3020251149) (lf 8265042167208377647162) (lf 3020251149) (lf 3020251149)) (node (lf 6510256153) (lf 1130517868430622782) (lf 6510256153) (lf 6510256153)) (lf 3260681) (lf 10201415704)))) (node (node (node (node (lf 1204357) (lf 8265042148516679974936) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 7527172407557188288576) (lf 4228243495) (lf 4228243495)) (node (lf 9224362949183415074970) (lf 1071971068376105040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277079)) (node (node (lf 9961448981879765155846) (lf 1144000075715657756) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 11732417495893935505438) (lf 1117004865827668044) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108608413863) (lf 8559982887014198624278) (lf 128108608413863) (lf 128108608413863)) (lf 3178833)) (node (node (lf 101165338624136) (lf 17046683732) (lf 101165338624136) (lf 101165338624136)) (node (lf 57729259986953) (lf 138003608412254) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 1044949475108126800) (lf 974899) (lf 974899)) (lf 864774695634010123)) (node (node (lf 6644129827) (lf 105558753935412) (lf 6644129827) (lf 6644129827)) (node (lf 1712209) (lf 1130531060154433562) (lf 1712209) (lf 1712209)) (lf 2105581) (lf 1026930672914726923))) (node (node (node (lf 9463472261) (lf 9371927857734559154200) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 1144019866924777536) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862875) (lf 8560172030501967134728) (lf 140202833862875) (lf 140202833862875)) (lf 3227941)) (node (node (lf 3422773267) (lf 12885426228) (lf 3422773267) (lf 3422773267)) (node (lf 1597507) (lf 1035947767908483156) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 8560199059796312801302) (lf 128108608659657) (lf 128108608659657)) (lf 3514795)) (node (node (lf 119859250954395) (lf 136354877866086) (lf 119859250954395) (lf 119859250954395)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (lf 2056371) (lf 13690830855)) (node (node (lf 125905692565637) (lf 1144026463994478644) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107586627) (lf 1130514568150859812) (lf 6107586627) (lf 6107586627)) (lf 141304358953151) (lf 1035947767908483083))) (node (node (node (lf 79791760533807327459983364) (lf 136349911810076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989973884518550) (lf 8486421118188385828936) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140752589652176) (lf 828753600296828940) (lf 140752589652176) (lf 140752589652176)) (lf 3473717)) (node (node (lf 46731190542357) (lf 12483117114) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 8412724223781565628506) (lf 46734412161093) (lf 46734412161093)) (node (lf 893035) (lf 101166210138144) (lf 893035) (lf 893035)) (lf 3285391)) (node (node (lf 103914386137229) (lf 7527172396562072010796) (lf 103914386137229) (lf 103914386137229)) (node (lf 1679437) (lf 137998641659924) (lf 1679437) (lf 1679437)) (lf 1040503) (lf 102258474123275)) (node (node (lf 58827831861283) (lf 1144037459110920244) (lf 58827831861283) (lf 58827831861283)) (node (lf 794709) (lf 1130514568553513002) (lf 794709) (lf 794709)) (lf 3195139) (lf 85772107743256))) (node (node (node (lf 80999653353768227677749252) (lf 8043681221830785957916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150620029098) (lf 8486511190180933402696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 125909316706469) (lf 8559964871516177481748) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 10201784466) (lf 13422641224) (lf 10201784466) (lf 10201784466)) (node (lf 1026930679425286276) (lf 9371981940512506298464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735143) (lf 999900283486847014) (lf 8523735143) (lf 8523735143)) (lf 3391869)) (node (node (lf 6375858207) (lf 981879283881033772) (lf 6375858207) (lf 6375858207)) (node (lf 8117504253868195217548) (lf 1130517865746268182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153058410180968632) (lf 102261695397899)) (node (node (lf 95119232770189) (lf 9371864826031473524794) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120770585) (lf 1130534361507938372) (lf 8120770585) (lf 8120770585)) (lf 3195149) (lf 774702704428941336)))) (node (node (node (node (lf 1597587) (lf 9371846792941266337816) (lf 1597587) (lf 1597587)) (node (lf 532525) (lf 8412616123096857378880) (lf 532525) (lf 532525)) (node (lf 14832853149) (lf 1130534363252768862) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 5435957261) (lf 105564659515436) (lf 5435957261) (lf 5435957261)) (node (lf 17114341567) (lf 8412724216084984234060) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 828753600967917590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445)) (node (node (lf 50031738740763) (lf 14630600794) (lf 50031738740763) (lf 50031738740763)) (node (lf 4899512329) (lf 1130488177992351752) (lf 4899512329) (lf 4899512329)) (node (lf 811091) (lf 8560181067388035842110) (lf 811091) (lf 811091)) (lf 85765396856843)) (node (node (lf 15235063971) (lf 1116998268757737524) (lf 15235063971) (lf 15235063971)) (node (lf 12396644407632368042000) (lf 138000118136864) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1941725) (lf 1008918473160097803))) (node (node (node (lf 10000375941) (lf 9150620972045170425880) (lf 10000375941) (lf 10000375941)) (node (lf 11363716796102272647188) (lf 981890278997311552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 10403094675) (lf 14630469684) (lf 10403094675) (lf 10403094675)) (node (lf 6644359235) (lf 123152416637012) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093896) (lf 855768595756744730) (lf 136355080093896) (lf 136355080093896)) (lf 3424613)) (node (node (lf 18143888236565) (lf 139654620758136) (lf 18143888236565) (lf 18143888236565)) (node (lf 1044945627757707400) (lf 137998104789004) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224480056518695862450) (lf 16643981319)) (node (node (lf 125355399856260) (lf 126450682986548) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860928987282) (lf 1130496976098770982) (lf 119860928987282) (lf 119860928987282)) (lf 9445881521099733975230) (lf 1144034160575987723))) (node (node (node (lf 109961364447364) (lf 981870486713958428) (lf 109961364447364) (lf 109961364447364)) (node (lf 136902151184537) (lf 1008916274136907848) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181459523) (lf 8191120057635816423436) (lf 7181459523) (lf 7181459523)) (lf 3391803)) (node (node (lf 83418980732527781374738436) (lf 12885590080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412128261) (lf 8486529214475047567450) (lf 46734412128261) (lf 46734412128261)) (node (lf 893029) (lf 122058139484192) (lf 893029) (lf 893029)) (lf 3457393)) (node (node (lf 990895282651873420) (lf 8265060173910305767468) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162629) (lf 1130507970007253012) (lf 59928820162629) (lf 59928820162629)) (lf 2040055) (lf 5637570571)) (node (node (lf 90068884532267569981440010) (lf 136347495776308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 794697) (lf 138001461477438) (lf 794697) (lf 794697)) (lf 3293443) (lf 102264782405656))) (node (node (node (lf 95118293049477) (lf 8043699236229295472668) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227823600260169882) (lf 8486529204579442917448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 891813891221798932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)) (node (node (lf 18143619768329) (lf 123158993305676) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736542807803314182) (lf 9150621013826612281444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17047609574) (lf 7674755355251759988778) (lf 17047609574) (lf 17047609574)) (lf 3506557)) (node (node (lf 53328528777233) (lf 1008900881645305900) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854109071898083468) (lf 137999044313114) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007707) (lf 105558753935371)) (node (node (lf 130303739076749) (lf 8412697184591615311930) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033349713947) (lf 999907976779907142) (lf 50033349713947) (lf 50033349713947)) (lf 3162383) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 548869) (lf 7379562404179991855128) (lf 548869) (lf 548869)) (node (lf 385067) (lf 9150593969139103825978) (lf 385067) (lf 385067)) (node (lf 104576584825607806998102042) (lf 1130517869235929162) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326223)) (node (node (lf 112160656171140) (lf 1116978477548601372) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953559197) (lf 9371981927318366765128) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616135) (lf 8560199058696801173524) (lf 61029942616135) (lf 61029942616135)) (lf 3162443)) (node (node (lf 84122774184073) (lf 139651667968076) (lf 84122774184073) (lf 84122774184073)) (node (lf 4899528773) (lf 9372063008604333998182) (lf 4899528773) (lf 4899528773)) (node (lf 1657385143260479568) (lf 936857586492899398) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3441023)) (node (node (lf 87046201075363972919820304) (lf 1035922479409578028) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663175) (lf 1130507970409906202) (lf 1663175) (lf 1663175)) (lf 1007725) (lf 105560230330379))) (node (node (node (lf 2483101701) (lf 1035911484024717336) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 8412634137495366893632) (lf 3557187619) (lf 3557187619)) (node (lf 6510338139) (lf 1044909887320227848) (lf 6510338139) (lf 6510338139)) (lf 3490077)) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (node (lf 175926223028256) (lf 9150611993433217990732) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 1044936278686892054) (lf 66527500755045) (lf 66527500755045)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 136354475212896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128106595147973) (lf 138001058430984) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 8560226106682844512324) (lf 2007267) (lf 2007267)) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 1026930672914726964) (lf 15235113123) (lf 15235113123)) (node (lf 123159329734856) (lf 138002668584992) (lf 123159329734856) (lf 123159329734856)) (lf 69826975227967) (lf 119852807913483))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 12416508055) (lf 9150593972437638709312) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401457250336) (lf 7010456379322219577356) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522861)) (node (node (lf 14161207443) (lf 16643981364) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1144039658134208596) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7674701303260138422298) (lf 61030076604459) (lf 61030076604459)) (lf 3424615)) (node (node (lf 1279039888305635348) (lf 1008900880973856812) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (lf 2040053) (lf 864785690750451723)) (node (node (lf 1324114368627269638) (lf 1026940568519524404) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 778263) (lf 1130514568285077542) (lf 778263) (lf 778263)) (lf 17249067201) (lf 125351439925259))) (node (node (node (lf 221195) (lf 837755299711893532) (lf 221195) (lf 221195)) (node (lf 32439015923739) (lf 1144024264971288648) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 85772108734610) (lf 136352327729216) (lf 85772108734610) (lf 85772108734610)) (node (lf 125907840311491) (lf 9371981937213971415130) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 936849888569327652) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 4228128799) (lf 1008900880974118956) (lf 4228128799) (lf 4228128799)) (node (lf 12249124497688531337228) (lf 1130488178931875862) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1693419988264583272) (lf 864793387331960843)) (node (node (lf 12483649698) (lf 9371810782835944980538) (lf 12483649698) (lf 12483649698)) (node (lf 991257) (lf 138004682702958) (lf 991257) (lf 991257)) (lf 3178761) (lf 119856968712216)))) (node (node (node (node (lf 548883) (lf 7527172385566955733016) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 1116994970223198266) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675210) (lf 999913474338046032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162391)) (node (node (lf 253969) (lf 1035913683316555804) (lf 253969) (lf 253969)) (node (lf 69823350956079) (lf 1008918473160163404) (lf 69823350956079) (lf 69823350956079)) (node (lf 65427854647335) (lf 693636808134836246) (lf 65427854647335) (lf 65427854647335)) (lf 3457357)) (node (node (lf 101165338640532) (lf 15435874388) (lf 101165338640532) (lf 101165338640532)) (node (lf 44535120453641) (lf 138000118751274) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007735) (lf 999910180299456586) (lf 1007735) (lf 1007735)) (lf 702645106632753163)) (node (node (lf 2885984291) (lf 900822184887795764) (lf 2885984291) (lf 2885984291)) (node (lf 1958087) (lf 1130514567479771162) (lf 1958087) (lf 1958087)) (lf 2056413) (lf 109956800512011))) (node (node (node (lf 4630618117) (lf 8265123213309972791320) (lf 4630618117) (lf 4630618117)) (node (lf 1532083) (lf 1035933474257272896) (lf 1532083) (lf 1532083)) (node (lf 69825364451359) (lf 1071957875511640072) (lf 69825364451359) (lf 69825364451359)) (lf 3244321)) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (node (lf 140750441922748) (lf 9372062994310682837068) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258185) (lf 8191246163922941165590) (lf 7047258185) (lf 7047258185)) (lf 3277151)) (node (node (lf 120409073868947) (lf 136354743648356) (lf 120409073868947) (lf 120409073868947)) (node (lf 128106595147913) (lf 1130517864806744072) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023603) (lf 8781695125257353756746) (lf 2023603) (lf 2023603)) (lf 1144000075715018763)) (node (node (lf 55528894341157) (lf 1008918473160097844) (lf 55528894341157) (lf 55528894341157)) (node (lf 745555) (lf 1130494776941264932) (lf 745555) (lf 745555)) (lf 14093884496544902529086) (lf 139646433132555))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 1107989974287270054) (lf 9372062987713613070400) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140752589668572) (lf 8781343810401557757964) (lf 140752589668572) (lf 140752589668572)) (lf 3375413)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 136347495776340) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261412394) (lf 8191291202118238208026) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457387)) (node (node (lf 86322065875085) (lf 8043618180232095678508) (lf 86322065875085) (lf 86322065875085)) (node (lf 14698520779) (lf 1130534357749841932) (lf 14698520779) (lf 14698520779)) (lf 8121147495) (lf 1026915279751708683)) (node (node (lf 1400875) (lf 1144034160575987764) (lf 1400875) (lf 1400875)) (node (lf 7986733127) (lf 138001058709546) (lf 7986733127) (lf 7986733127)) (lf 1157564758855778496) (lf 139646433312779))) (node (node (node (lf 42333143965709) (lf 9150449837458353291292) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104749883086422042) (lf 9150566955237920948296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 8781559983183671934988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (node (lf 125907840311429) (lf 9371972933313251541088) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 891813892429758502) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 6375596059) (lf 1144008871808499756) (lf 6375596059) (lf 6375596059)) (node (lf 114912724033677) (lf 1130507970141470742) (lf 114912724033677) (lf 114912724033677)) (lf 9445854497302812360888) (lf 981886979388424203)) (node (node (lf 24741897609229) (lf 9150485882748046737466) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704851481) (lf 1130525565012131902) (lf 5704851481) (lf 5704851481)) (lf 3293449) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 8412616101106624823320) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 900825484228100160) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956382669815962) (lf 1130534362313244752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293463)) (node (node (lf 1140957193) (lf 9372062967922403770396) (lf 1140957193) (lf 1140957193)) (node (lf 11732696719070832476190) (lf 1144026463994544204) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407143526567) (lf 855766396733489174) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 1130480481410842632) (lf 5436416069) (lf 5436416069)) (node (lf 1007715) (lf 1071971072872398928) (lf 1007715) (lf 1007715)) (lf 918817891967762443)) (node (node (lf 11208532131) (lf 981890277923356724) (lf 11208532131) (lf 11208532131)) (node (lf 5436448841) (lf 1130534358689366042) (lf 5436448841) (lf 5436448841)) (lf 2105565) (lf 1144024264971190283))) (node (node (node (lf 10000343173) (lf 8412724187497681911832) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 8265123235300205346880) (lf 12550824083) (lf 12550824083)) (node (lf 17114603743) (lf 7674737322161552801800) (lf 17114603743) (lf 17114603743)) (lf 3162407)) (node (node (lf 5570256915) (lf 13422362676) (lf 5570256915) (lf 5570256915)) (node (lf 4765294659) (lf 119853881704532) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 8191291199919214952470) (lf 136904835915977) (lf 136904835915977)) (lf 3539297)) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 128107132035209) (lf 1130484879725854732) (lf 128107132035209) (lf 128107132035209)) (lf 1859795) (lf 13690830859)) (node (node (lf 94569074278532) (lf 119852807913524) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107586579) (lf 1130517866685792292) (lf 6107586579) (lf 6107586579)) (lf 140203773386943) (lf 119853881704459))) (node (node (node (lf 9740205138888510980100) (lf 7084324429206577840156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953526425) (lf 918844282260521032) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (node (lf 55530505183301) (lf 1008926170412744794) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742821) (lf 107764488110112) (lf 7315742821) (lf 7315742821)) (lf 3375473)) (node (node (lf 846763051944411276) (lf 900814489111822380) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921925) (lf 1103472078591655956) (lf 44535388921925) (lf 44535388921925)) (lf 974951) (lf 105557411659787)) (node (node (lf 90067113590792198824411146) (lf 125351439925300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 696393) (lf 1130517867088445482) (lf 696393) (lf 696393)) (lf 3227907) (lf 702645111867277336))) (node (node (node (lf 81000833945388945089052676) (lf 8265042150715703230492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227824150620029082) (lf 1008916274808094792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 8559982885914686996500) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 1117015860944126048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735087) (lf 1044936279760633894) (lf 8523735087) (lf 8523735087)) (lf 3416479)) (node (node (lf 53328528793629) (lf 9150566939844758159404) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707800064226900869260) (lf 1130525562327777302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056315) (lf 1116994970222804999)) (node (node (lf 130303739125925) (lf 981886979388637242) (lf 130303739125925) (lf 130303739125925)) (node (lf 1794139) (lf 1130514570432561222) (lf 1794139) (lf 1794139)) (lf 3244301) (lf 8043555118842196099096)))) (node (node (node (node (lf 1597603) (lf 918817892505059352) (lf 1597603) (lf 1597603)) (node (lf 532497) (lf 900825485704495168) (lf 532497) (lf 532497)) (node (lf 15101305037) (lf 1130534363923857512) (lf 15101305037) (lf 15101305037)) (lf 3293467)) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (node (lf 17114325179) (lf 1008918473831350348) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 7674611229068567592982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047094345) (lf 137997836353544) (lf 7047094345) (lf 7047094345)) (node (lf 811059) (lf 7674755366246876266558) (lf 811059) (lf 811059)) (lf 837755296490422283)) (node (node (lf 11476983971) (lf 918844280247222324) (lf 11476983971) (lf 11476983971)) (node (lf 14027432137) (lf 138001460477984) (lf 14027432137) (lf 14027432137)) (lf 1941693) (lf 1026932871938015243))) (node (node (node (lf 11074117765) (lf 9371981900930087698456) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461588500) (lf 9150566950839874437184) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338129) (lf 7453160222693544607756) (lf 6510338129) (lf 6510338129)) (lf 3195179)) (node (node (lf 12013707411) (lf 15033172020) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 1117015860944044116) (lf 13356277955) (lf 13356277955)) (node (lf 136355080077512) (lf 828753601236353050) (lf 136355080077512) (lf 136355080077512)) (lf 3457381)) (node (node (lf 18143888236557) (lf 900814488306352172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044949476249747592) (lf 1130493675819008012) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 991349) (lf 16643981323)) (node (node (lf 1026915284114751620) (lf 7114227764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704818709) (lf 134702523793446) (lf 5704818709) (lf 5704818709)) (lf 9445881521099197104318) (lf 1026943867054456843))) (node (node (node (lf 13422895236) (lf 1116978477548339228) (lf 13422895236) (lf 13422895236)) (node (lf 136352328261784) (lf 1026930672914825288) (lf 136352328261784) (lf 136352328261784)) (node (lf 7181459491) (lf 909828289194442764) (lf 7181459491) (lf 7181459491)) (lf 3440955)) (node (node (lf 83418980840614172431630340) (lf 119859653066816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55530505150469) (lf 1026940568922259546) (lf 55530505150469) (lf 55530505150469)) (node (lf 893005) (lf 1044942872669356064) (lf 893005) (lf 893005)) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 8412634126500250615852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388872717) (lf 1130512368053829652) (lf 44535388872717) (lf 44535388872717)) (lf 17114783975) (lf 119852807651339)) (node (node (lf 102815948431523) (lf 139646433312820) (lf 102815948431523) (lf 102815948431523)) (node (lf 991329) (lf 138001998348358) (lf 991329) (lf 991329)) (lf 3318163) (lf 105563317338136))) (node (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953559227) (lf 1026930673317609544) (lf 12953559227) (lf 12953559227)) (node (lf 9003056068993060733092) (lf 936849887495585812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211591)) (node (node (lf 2214797335) (lf 125358016593996) (lf 2214797335) (lf 2214797335)) (node (lf 15503794375) (lf 1117018059967381604) (lf 15503794375) (lf 15503794375)) (node (lf 7449944145) (lf 891820490707484740) (lf 7449944145) (lf 7449944145)) (lf 3539325)) (node (node (lf 53330676293661) (lf 9150593961442522431532) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712331) (lf 1130493676758532122) (lf 1712331) (lf 1712331)) (lf 1007675) (lf 981890277923356683)) (node (node (lf 1062952877763674276) (lf 8486484160886587736122) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12765696389844703002698) (lf 1130525565549002822) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211535) (lf 83568521281560))))))
set_option maxRecDepth 524288 in
private def p24084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28045078a051412282c21484a7183137a629a852904a9377e2aa842b0b6136be112823896ab03f407d8b54918b09ac11288c49aff2e142638b8e96772cec6d74d599ab22c72217c11d085e2e4a5d8c20704122ef25cccbd907a22f4a5a9c2bb00252cee5cc8b6b0b0622942c088b10b1e162c1c2839108a2090c453842917952cde5d88b53166e04f459d4b53828604fc5a94bb196aa2df40a08b3c97332e642c085851bbd2e666bf8bb11b8616442c7805b002a00d401b8b991b4a057405287d91bde370c71b8843114603545ad4ddf84ae0a826bfce291762082402685810b0a0a8415187310c912ec61048dc30b021614047871105420a8c6bf809096cf2e8c0b28b728e232e740b18165170a07045b645d383b202546e7863e80c72f9c6ee85310a52174c03184a10e2200d401c8dd11b8637a459fcbb1167e2d0a388c05b0ba5018e5f38063065e0cb471645d98a06301a2e9cbe716d609146f585d3014a176459280691c6d17662c281e70036062c6d28ddf00ce2c722e9c0a50b0a174c0f3801b1b4a38f4033871101fa2d9a2e9c5d90ba539065ea838717a51766034871101fa2db22e9c0a5009a08342c080950bfa18042e985d90bce18ec71b8b6d01fa014c3f887ed000a13e40e24e378322377a6f5cb6b17ce37742c085310a5238dc7148deb17460e1c2508ba11c7f123449984f3126d37ae026820d00d6025430085d90c7637ac5ce8e3d8b0a079c0c58dde9bd701341068581098e37ac7044e3b8dca18ea71ccb6d16b62c9407d80f0976307c40f68bb09c6f2e6402d4e358a062e9a5ccc5910b1e005401a8039006e36946e88b3d02ba2e645aa8b7d028207c44214e2b8c5e17ae37285ea9c4f2cb41c38b2a9c0f01347134b6b848a37747038e3516d638ac0b28b9a9c0f161403380691702381c5de4e35814a2e6a715cddd16d6012c5f3820d012a18042ec86131c562e6a719c503179138ae07f8e2b1c63012c0784e2b815602c47154e2f8152025232dc7030cb538b62818501182538ae6d28b809c5302940508b1e967f07ac59f4e27804a014a712cbc7091a2fda2fac6f10be9388e5c08b8f091a0e1c5c44d4b8a4616246a586e09c4317942d84d9d8a7e17946ce4e1f9a721ae270ec6f10c7d37de6fb863a9c3700d404246378b0a160450684f3141517862c8858f006a00dc0af45df8d0a02542f08606800f18dc31e85d30bbe179c34180069c33180404a4e178a062f5a70ac0950bfa18042e985d90bce1a04003c00700ad384e04a82fd0c02384637286809c1f07d40f14e0d809a013c5e24e0b848a2f8a704c1910389381e6d28e058036079a701c0b11bfd3806029800301e1359601c8d648c971bc43254dff8c2a02526fec6e50c2537ee27987f09bf3184c6fbc6e50c011856301861501e136be2c8858b0b0a16046d74df58a062cba6f9c503172137c60b5816f16ed001e00382fc9bdf019c0348b849bdb02546dacdb50bcd187636a861c9bbb16442c585850b0237726f5c4f5127537a62c088ad116213e44554de7854637626bfcd7f0441379604a8de38c0237862ec863b1b71377e104804d1b83370404a4ddd8542090c1594ddb896a06f26ecc2211afe070a6ebc6ef0c6d3756378861a9ba316442c6858504020dae102819903cd0c161aa838706da0dac6018bf5182e0c146e883891839374e377867c9ba3013c0b780950bfa174c34a84270739373e37885fe9b9b174c6e5c62b030937066e086049b93060c6e3c0951b6a18aa6e2c5850b0604d2307c0f100a6183c37785e69b8716140f14dc18386177c31e4dbf8e0a36f637b86ca9b7718f404a85df0c0907062c285831b6d06e60dc80170381024604980911b7306440e14db7818604e26dac6ef0bf936ce0548649844219246d8c5d30bfa025236ecc03070e30322f1c5e30db936be15982a09b5b0afc1804dab80760cca6d4c5531b4f16bc2f2c7010bca3686379858897cf2f9c6d04da58b0a368e2c181389b432dec1e383cb183a36461c68c029a77153469d4be7848a2f9a0d1cd910cb506860d081a30a79367e08c81469b3b15346c94d9b8dd2194637b86509b2b16242238d950de936662ae85470b9609642b846738ce60a9a6cbc199007e06ea6cac6f70d65364e2bc85b09b231c0c3274d718476194e2c48d710ca51a7e376869e8d4b1a9438186209b1f16042ac85ba9b1b1c0c3524d8b8b0a09dc13c823503c136263118d878dda194a235c01b003a11aa6c2c1a703c1360e14385a28337066c0cc8d7c9b0335f40cc81e09aff18dc377864884f71614140827a9afb161413d4d7b8b02171c6bcc2850b45185636a86149aef158421d4d7589ba15042398d738b121af46b8c6ed0df106760cd819d0a7935be2ac843a9adb107c1bc45758b9615d26b5c55b0ae535a600e80ea9acf107c1be4d65866e017a6b1c5470ae935862a385590ae1357e2c085851421357619a805e9ab7162c2c784549ab32cb41fd8b3086670ccc02f4d57866601726aac4230512168a6a9c4230b4535462be834509b2353e1ff8d4d8b121a946a5c7030de535262be84d9068a133a6a3c53f0ace11c46a2c6e90d771bdc35d4d43883e168a6a0c57d068a101269fc0c11a7b032c0ad4d3b8ace16bc3738d398e061c0269bc0cb026534d62be8427075e0ffa699c4df06c134c61cb839b1541) (q (ReplayFast.packedGroup 6 0x2f340c882110b060e1c02480950bfa17fc37786f10bce18fc0eb8bb903da0b045a7836d06a501ee03d85f31ca637745e845f3968e004403d8b99052e028410685830b0a079c00f835306aa0dfc0f181e90a520e1c29884a102de019c02480950bfa1bbc2f98b050cce0db40418891111f13cc27a86370232223a5cccbe717e52d1e03d8297070e2f445cc8b6d048a2f3a448c58f0b0216342c2837d01062d1c2c08890977301246018bf500520c2402b407b852e0044050807b06fe394c1fccbd7060b140c5ed407b80220a2c73785290b060a5c1c38531094205bc03380490b02161404a85fd0dde17cc18285ab07f2078c0f3801f06a60dfc03d8b478232283650884f114192c16011807880f70d540f48049012a17f437785f30a5214c4250858100f6199c0418891912a13c4448466796962d045a3830f091a38521fcc5ab0022019c0b7828b1cde012404a86010dca1a042948297070e14c425083f90aee16042c28e8d161e2ef42468b05141a098c26a8e7702360af4742430580ce160c2c28bdb03c6079c0f4801f03320d4c5dd8355060a009c03c8b4e8ba337dc04a429780220fec60685d117aa084c0b7806700920a5c0508094852f00441fd8c0d0ba22f5410986010dca18ec14b8beb177237745e342978c061b5433382968ba302842e84297852e30325f0cbc7177301246dc429782de0a5a2e8c01107f630340b780670092161472981e7178e062c10b8dc080230e2c1c28010862b028418a408b80920aec045411b8092022e18782fc802300446058c11071e2ffc15d830f01162fbc08d8bd90ba2382c6f84b539b72183c00345d18b020c3c0088c0b057601245a980a300ce012434086e50c02081c04a411b8b0a304405180670092394c0f38bcb031606645dc802700ae179c37785d10026046c6f2408b80220e3c5ff830f0576028c03380490b0205b40458bd90422025430086e50d022d4e17e860f890a13f2045c0490b0a394c0f38bcb0332085474e8bb8802300441fd838f07162fdc5f083d11d1d00461c2838b1d3e084430783fb02de2d4c03380491d1e301c05880a3012a17f42ff86010dde1bc437286950c3618fc3408121180e028c1c78bf7061e004404581d68c1f0e1430749f583da2532307cb531d3e08441c5806707f6301c051816f0092025430086e50d0217fc378863f0c3617f437786950bce0e3c5fb830f0022075c04581210156000c02a80f701e90046024818b0022064417e860f178d022e09d858f0b1a07a44fa8085011601041b949f5980e163c2c0858d0b0a0de45a4807313ea10a41ce4e9f87f605bc033838b176a3a825a9c11d0232047c7518e9f16ee16042c28b5317de0a841518e4d17553a7e1c58e9f07f63a8c08f81190b0216147478beb05420a8c7268ba29d47047c08e8ea316a6382c5f74de580ce3a9c5ec820f1bc93a9e0338e3c96a7019c2c2826517b2394c1c581e71796302c0c58199042a2ee40138b531d4b0e146084b538092028c04a85ff0de20e3c2ea8b5317fd3a8e1fd8e9f07162f865f5824517c13a7e1fd8e9f07163a861c78bf69d3f099408e838507f6019c1c58bb5809216145d18bd5180e027c72981e7061e2f1c0cc8215176a3a7604a80270c0217ac02b4e9b983a0f445bd4e9996da3a5e1e88bd89d2b0dfc6084e9386fe305a748cbef17da0fec73a4e7797b22f5c1fd837f17a9181e3038094962b09942bb85810b0a131c1fd83fd068e28440ed81dd06962c542d38e769d1f2ddc1fd8b729d17185c7454e8d9c820fec5ec4e8b97a2084c5f94e89861e03ec02a4e8786aa0e72742c3cf1a953a0e00b81cc9d030f445b94d7f8b6235fc5cb4e7f96922d3c1fd8e7d898e0d3230bc2110c2d39ee1218be29cf317ac34c4e77832a064c2738d4a868f0844132800f0022049c1a381dc852f084414b4315862a38560248e149c9b03f47264e7586fe2faa4a6c2a504ca2532739c20704162f42738cdef170a06446dd4e6f9cde085c10c8bc29cdf2f3410a8bf29cdb0a945204e6b8092019c6e04e69879e0f346a54e678b0616045e88bd50b560fec5734e65891a382214bc5ab04ca0a5a731c4c7140136ee6dd81c48dc71bdc37185229c0301a403583d11c81185e10c8bda8c1f12140e645ef809217bc358863d03860034002860e8bdf01242f786171c0137de6fb81c69b9f004c04a8dcf0ba9190e35886429cc302ec07a4685972e09945ed429582da019c14a46798dca19e2334c1990401187e3358684852b0a5409086690d62187a72fc199036d39762ff80949cb7012404b807500aa39662f585f69caf0ebc21384009cab01a40eb4d5f8a7e357a729c5851c8939463828e4f8dee1972726c049013e05940c180f11bfa18ba5a8cda5017a07045aa8b5102022da2725c58f0b0616042c5843b1c930e8c22a4e47808603a2722c19f03cd1f5e3eb80d301ae22123ebc82901b61f5a721c43d087538b62b385890dd21bdc37a4deb861e36d604a8db500a904de00a803502c204da6afc54d0acd306638286a78dee1a9a5b7c4ef09391bae37686ea941f181404a48e5970e07045b745b18b0a23542c0893b0b22162c2d8828b051a2394156825904ae24e4462c7ed07e224422d8c58511aa160c48e8581127615dc2aa842d0b621c1437b865d118928262a28225047528162c185851abe) (ReplayFast.packedGroup 6 0x300a05ac005016a084c12188d48427019c0248391071e2f145ff820902de38f404a8de317a502d6002801100ce01242c185770b0216141098e531ce60e441c5838f016e2c4c5fb8bff17d202d45e94213800a019c024858107220e3c05b8bc517d2085404a86010dca18ec3078bc500923824109407b8a062f9a002c07b11220014729807b1bba3a2c1878067009202542fe85ff0dde1bc42f3861b060a015c132848e80af00440338049024e000c02b407b800a0e4403d80b7049a37c203dc38b07220014729807b0486093474c820717c61764740407b8716019c024858117be0e2c0028e5300ce01242c0807b17a1001633e8005112305b424740058cfa2d4c44881cf061e00145b5c503179900160338049012a17fc378861b0bfa1bbc2f38011022e001402b848d00062e64342812696a739bc1068be691230e5433e83f900ce012404a85fd0dde179c28188908cfb0c3c02485810b0a0e4433e809302de02dc5e582a105462d645a98bd896b316140f381e3031607a46ec467d8cfa073c5d8867d0716019c02480950c021b9431d8be10bb3019c02480950c021b9434085810bb119f62c2858116d60e2c187806700922d640f3819917ea08245e38baf004e015c2f386ef0cfa17625fac585061e160415082a316b2078c0f480490c912d662c08bbd04122d625f9c265119d2dae1c5830f00ce01242c28bf316d6079c0cc8bf517862ecc1048e9c97eb019c024858100f7082c03d4bf38716019c024858117bf081c03dc07b01292dae033858117a22ef41058b598c1e0012217c42f161a2d645b58bcf176a23625e7cbed07022fa25dac5830b02161413285ab14052dae5868c170702300a5accbd707022f4a586c385071e2fea585c0950d9617fa573c3911d49130626284c11a9502d613280b491b3160c2c28bff17b230741c382651cc6302a333c01100ce30745ec86670236302a46ac38f17bd046e15d8e7c816b28045018095098613242d485ff0de2186c05a8126816f05b40b78bee80f7183c30086e50d0217fc378861b0116046c03d8bea816b02dc05a8d4a8d971bc43444005809202542fe86ef0bce015c0028dba886316ac21f84308c6f123457384f315c91766307808a80f705b40088067001e0aec093826500f5064e2c085850c6d00460c9801107222e642ec8503085d17660c9801107222e641c683830a6214a42c085d917da37745e484a11c7d18de31b84f51421176600883910326123e2818b98885f0e0c1c68bfa832702840c9434b980e305c263834a811b186c31f868901190d2e17d85310a5216142178bc8832700441c4819283b70c641ce41c7854a27920cace2b0311064e0e3821102da00440338049012a17fc378861b0c7e1a240c98195011a2d620cac19300220e341c88c028327071c108806702da012404a85ff0de2186c31f8689091e023400883830bb10236132821102da019c2bb85810b0a0ff41a384c7069607740ed8a1106aa139c006818f032a064c0f485a7024204ec0398d4b16162c3401f808c891f004424788d507223032247c1c70422019c0b68049012a1804372863b0bfe1bc431f8265002210942bb85810b0a2dac5e3819103ba075c70484db08b6132c24786cb0dee1c142d688d891ab071c108806702da012404a86010dca1a042ff86f10c7e17f4377869504ca00445a3808b11aa12141aa834506b23a0c0ed81e9072202245a74b6b838e0844033816d009202542ff86f10c7e17f4377869504ca00445a388d5068a07740c8839117992d1e1c18391182d23562c18581061e390c1ce41c780220e2446a8011038e394c1c18e16838f23540088a0b038e2d1a5acc38d17ed2d1e008816d00ce2d1c1c68bc4968f086402480950b0a079c0c586010dca18ec10c80490385071e10c806702da012404a86010dca18ec17d8b47178e38940e34b4780ce012404a82bb160a2c562ff86f10baa17f437785e700ce01242c281e7002e006c0c58199175e009c0098053015e03dc0748b58960b01242c2848d03ce28360c58dba94170864033816d0092025430086e50d022f545de8a0b071a2f4a505c48d01160e0c5eb48d580220e445ed8e53051639bc0b68067009202542fe86ef0bce3644448c3130092161402b8023004e2d3c7078bba842701242c28bc517a6079c0c581c480f70e145da4011802201ec1098667983a140c74a42138142084a217c4a1091a282a109c01100f63074605821317de199c5ec84c7085e39ec5e5442f802201ec60e866717b2019c08b85810b0a24ec71b842f11a9199e02485810b0a394c6e18bcb03ce0a840f482170be7062c6f34213802201ec60e8067009205b410c80950bfe1bc430d863f0d12084c7298b1517b1084e008807b183a019c0b68049043202542ff86f10c7e2f2c1098bd9098e09940c881dc842701ec5e58011183a019c0b682190a06084c6084297898a352a109c0490b0a079c0c583811b7612345ff407b80f600441098297173237742818e90856b0c3c2c182b4852f099414b42b582360ad42138e8706a50a5e2c08585085a2362109c0a100f600442f98297070e05bc033866700ce05bc5cc82130092025430086e50c7639945e18b6b1781199e71b8bc48be700442948297070e14c4250807b02de019c2c0858504ca17cc2d58a0c8be717cc0518e928be7))) (q (ReplayFast.packedGroup 6 0x12421740b5800a015c47280b502ca2e7a05ac057000a23945c385830b0a04e405e8b5d01f6028470385e70dde17f4104806b0092025202bc00500ae02d47298e73071602dc1c3834304261b741bf850317f5084e2c185850432084c09c80a1017a0dfc1c482fb062b140c5ba83d118210bee0248bdb16f62d9460b8069004a03ec6f542198382084e0028b9706fe37ca05ac057000a02d405bc389016d02d6105858300ae0e1c002858504262e245e280a1038204e405e80b48427015c29a85290862082c1c58343000a01245cb8b811c4602847388005172e0d0c7118b810b060e1c294853109420dfc1c48315172208643da4057800a16c402b82131ca6177c0e082fb00ae084c72985df0b06161409c80bd015602840e0861700920f345b98b6117aa03ec034842f812a012430a43cd80ae084c72985df0b06161409c80bd015602840e08617009201ac04a80050b62394c15a804900a218043728613079a131c71c43cd8bfa1bbc2f3804916ca009407d80528427015c7378213079e00145cb8b8f17122e0403583cd071a02da1e6c0a1000a16c402484f10ba1084e02b80050b620f3472985df0382028417d85df0b06161409c80bd0382185c024842f04262f545b98b6100d2009407d80950bfa1bbc2f3831300a9084e30b804900d602542fe86ef0c56179c00285b103820ad42c18585027202f46e2813b0706084c2638b55175a0a940c1442f8bbe070400285b1085e0ad474b84c71d350ad615a8b7a885f2dcc1e88c0a879b015c73783cf000a2e5c2ef8b8f17020f340b38b7c879b01ac0508b04862b0014024858503ce062c6dd81c5016e001c187848e816b2dc45af80fb0bdd015e00280490b0616141c28391071e0f3405b8605038204e400d80ab017a079c739805717ee2dc45af806b085d015e2c285830c0a04e400d81e71ce602f40e08005072202dc1c280b5039a1214249805718262f5c034831484270f340248b5b16da2f5c0128e88816b16142c186050272006c0f380bd015607040028391016e0e141e680490416084c03480950bfa1bbc2f38667016a2f1c5b9863716c1199e1e68bc916ea2d8c31bc0fb1c0d02d61058005072202dc1c283cd016918160028391016e0e141e6838f171e2e445c4820b0169177e0028d7e8bb32db47268b9c891f00142d885830b0a0e0c5a383891722301c09c84c70036079c5eb443183820952217c0fb1bfd084e0248051042601ac04a8df91c71015e18780a30092015c1098b7316c201a401280fb1b690f3e0e08de885f705c45bd8b73056b131c5b64219800a2e5c5c0848d05f614a429884a10432028c1ca80490b0202dc1c98b930b561f2c04a85fd0c021bbc37286950d020ad21e6c09f01462e9a182cdd30bcd084e00285830b0a2e3c5ea811b9c0a04e205bc17102ea2ddc0e08b92816b16043078057809201ac2ef808a800b02840024011854a278a002c01100ae00145f385830b022484279891c80f701245ac400580ae001403d8385179209345ba8b0d07a22b9a03dc07b040e001403380491b7218f43588605012a05bc573407b800a015c1c285810b0a0a84151804917ae394c6e181e7179207a40c582091bb1015e002801100ae394c21780b700f6001405a80670092015c7298e73012a17fc37886890022084c5f68b99023639d2109c0b700f6001405a80670092015c7298e73012a17fc37886890c7e186c0088265024e0494007800d015e04ec0eb81e903da07ac10985850b06004413285811406019c1c1837f0cce39fc2d5808516ca010c5dd42138b0216142c18a03140213cc60b40b7800a015c7298011085e015c7298b0f000a2f5c5e8807b17b602d403380491ce602542ff86f10d1200442c185770b0216141c1837f0cce2f542d582bb06920f3c1e68a0315d61364131829680f7001405a80670092015c7298e73012a17fc378863f0c3601ec05b838517d902de002801100ce09940938125001a02bc09d81d703d207b40f5838516c62d2c5db8043010901ee729838517ad015e05b8057002200140e7842e80af02dc0028bcf016e001402b8bc507022f2202bc0b500f639bc02b80b700f600442c885830b02162c5ed8e410686282c46c85ab055e39b45ce40578b0a015a05bc0b500ce012403d8e6f012a1804372863b0bfe1bc431f861b0bfa1bbc2f382fb016e084c1328bc31cca2e62109c5290a62128400880670b0616042c28a011406049c09289ff001a02bc09d84f903ae2d945dc81e903da01140428b4e816f0044002807b016e02d403380491cde02541098bbd06fe2c5415d8bc684270044002807b016e14a429882fb094202d403380491cde02542ff86f10d1216141c1837f0426015e02b81e684272f6c333848d1ccd02de294853105f612842c18581179218dc60b40b582da058c5cf407b80f60e1400280110b0616145f98bec80f70e14002858517922f5c5f6821503ce05b402bc18b1cd5001605a807b016a02dc7298e8b091e05b40338049012a180c36a86af0bfe1bc4344863f0c3617f437785e71ca602d40028011022e084c1c688d90862015a05bc0b5000a084c1c680b7016a39bc24780b50b0a0c140f3818b1cd62daa182c067009202542ff86f10d1218fc30d85fd0dde179c05a80050022045c28180578dba2f6c342834700ae0e5c1a442138a06) (q (ReplayFast.packedGroup 6 0xd1c27e8e53071e082c242849301620c0c02f40b185fa2fec2828c008023394c00883910161082e2c5858f08a216140278bd317fe2fec5d0826508861dc2003c007170201345c7806b170e082c2d8858516fa059c15280a5062a0e446bf8b970c9207a42788a0d03c90c560038b870b1616441578b8104162df40528b8f00d6059c02680950bfa1bbc31582a5000a2c741b583851afe2e5c18a850117290dae5c98b7d014a001458e8b8f0b62163c2c1858b0b1a2e442288443146e06241a280f7144a015c1bc41dd8076355a003c00717d6019c5cf816303ba0dac5ee8b9f014a2f0c0268209012a17fc378863f17320014594829707f20c545e843f98412001459485910b1e064426381d903d207ac0f68bb3168a00e470d805b0216056a1b5cb99069714045f843158b2216342c283371aca017c00b8035040a079214bcb990a062fb20eec39103b9084e01c805e83bb0e145cf8bef07f613bc2c58b110b1e160c2bb85810b0a2fb42288091088627ec56d85550b5e1c0438287030dee1bcc32e81dd04d208944e241dd898616220ebc3fd1a9505ce0028df4811b160c2c289e313ca0fec2638c1c800f001c105816d00ce02345e38ba3054a02940eb8ba3054a30342c58591055e16042c28bd504ca279427989e6811b001c046817303ba2eb41c18e3483bb082c0ee8bcd070638ca0eec0a5054a05b403381d7809a16140f181e90c91061e21e8035030e062409d80f7010e0e9402e41738b161644157800702e60c5400285830b022cd458f8d5916620a940e3c5ab1481024e09f886b10c221c4049886c82e716442c6858506d6078a046c58b0b220abc003820b02da019c21780b102e60e0c1c68e0d07f2099414b8e2f0bfe1bc430d863f038e00340c88127011a2f320e3c0350b1e16340eb81dd03d2131c04483731aba141460f4173800e162c2c882af0b1e16342c2820102ba071c2e8842f0706001c2c58591055e163c0ae81c704ca16341008173085e06440268265041605b4033838d04261bc42ff8e2f052f0d2c5fd421384ca019c31f808d03ae07b45a741c78b22163410085830aee16042c28bdb161e2e745a182a5027e21ac42b886110e221b41fe84db04c6169c14b40b1800a161459a8b25163e131c13281c6800f02c42c281e303d2082c0b68067000e2f1c5d1804d054a02943244007816216140f3818b0722162c2c882af0b1e160c1c2838f08a238340038bc91736084c5e5400780ce05b410583cd0c021b9431d8581000d1766196805e8ba32e6c4fa8b40816302c45ea82650b22162c1578ba3054a0e44260c5830b0a278c2c089e7085a302a058c3850161123e0b6806716862e7409f809b054a371c0c344318c060252217c58b0b220abc0088125062b00d405bc5350a5202dc12a810900b504962c8858f0b1a1614100815d024a09940b983fb175627d45a641738b0616144f1894f054a07b459e41258b062d0c5ce8bd9027e0a941fd886a802300142c18585164a2c7c6ac8265002102c60588bbd04ca16442c1858b0b0a0abc5cd82a513c60fec1c88bca816f14d4294824e816302dc10585910b160abc0b98391009a05b4033821904ca06441e685ff0de2186c31f81d703d2386c18a813b024a04840588e8e879b38bc5d380a501290c562c8858f1c36056c17dc0bb020e03d210cc58b0b1e11442c18b9d17b22f5c109c2a507f6110c51b41738b161644157858f0b1a0de40ae83910b221634100858f0b06162c2c28451042609940b983fb10ca27cc4fd89e3129e01cc0bf8b3c8427162c2c7845116862e745ec8bd706b20a942218a24816f00145928265072202da045c3fb176a022a0e4c455087505ce2c28b4d1756304409f835910c502de2c5858f08a200142c185851ab22cc45978b1f088627ea05ac03500bd024e13183fd0b4e1302048cbef173e163c2c1858b08a22fb42218ad6811730742c7858b08a2022c60b408f898e064a045c5830b0a09945da89fb08862eb203dc005163e029c5974057806a016a003c60f0391001602b8ddd00ae16042c2808b000a0e2415082a30121001605a808f0126015c00285810b0a2e040038b8505420a8c03d4007800a2e04045838717120d0c05a808f0126015c024838b17ce388c704800706fe0c3c5c8408b8b06161404581390036079c04581c100ae02dc5f380b5000a16c438884c716cd02de02b85810b0a0a8415183910123160c2c281390156371409d81c1016a02447268173175502465b4816916ed022e05a808f0126015c00280490b0216145c0808b1b86079c0f485f30541022e0028b8f016a16042ef8b85012218f427e86b1070a0e3c24286831722022c5c440b580ae02846ee80b504260e2c5a980b6842702d41c38057000a0124298852917022e24104838b17ce12842468e710e7638f205ac0571bba02842c18585016a084c09c801b03ce2ec2109c00504122e0205ac0b5016f160c2c281390156006c6e2813b0382015c02485810542079c1518b510bb201a404a85fd0c021bbc372862b0c26060c0788b68816b00145c08005171e01ac02480951c7a18046f08b8480af001402b8b87038202d45f5838717d20e2c1bf8389062a2e6205ac00500ae23945c385830b0a04e405e8b5d01f602ac05085b100d602d45e18e5317a239cc2638b99016e05cc1c88bee816f) (ReplayFast.packedGroup 6 0x42e01b810a8d0b0a0c342412184ca05b40904685845e35f2341c5f50c591a06190844500b238ac0c2467d844a09a233dc35f00ed1966222818483fb11dc32c41fb83fa07ec2d146778cb6368233acdb11b9519ae1df80dc8ccf066c0db410b8216016a332c03900b5197626e85a68cb30afc19382f48c971a541ce46499c76070a323cd8d07fd18fe1b780888c7b0afc17a463b8b1218de2ff82a6858b0b14161853c86e300fc0fe8371011118d62e18d608c6317942d6462b806e016a314c5db0b61189e00c8d688c3715e471041db8146076a30bc5791b3918560328e5a8c2715e469d409182ca0242029c04900a50156024805480b3012402c44cf8af6133a268c57b09a113362bd84cc899715ec26544078afa101a201c57d08050ffe2be83fe8243019c09041c3809a070a03cc06500f1076603481d88247019c091412780ce049a17ec04f05f901d60328074838b01340e2434980d60d2203bc06500ed183e1cc8d32847b151411e423b8a8a08ea11fc545047d0f062a183c08473151411c434d80d60d322b3c53f0acd16b62bc85ac84d315fc13444058afa1012200c57d080109be2bf826e84db15fc136426b8afe09aa2d7c5790b5d16ce2bc85b288e71504239446f8a8211ba238c54108e102e637680b88c171bb436346098dda1af22d3c6f70b4d15c637285708c0b1b9431a46038dca182a300c6ef0d0d17fe33b86748bfb19dc33245f38cee19622f7c6770c8d178633b86288bbf1ad435545dd8d6a1a822edc6b50d21175e35a86268bab1b7c36745d18dbe1a3a2e0c6df0d7d148e38185228b7f1c0c36445bd8cd61a6a2ddc66b0cf516e636a86308adf1bc42b745898dfe16222d8c6fd0b11169e37a85888aef1bec2c445758df21622291c6e10a4502e630480b88027177400945738bb6004a2b8c5d7002515be2ea80128adb15146d745258afa395a264c5791bbd130e2a38d6a8983151c2ba4493808e357223ec54908f9123e2c085c0890716042df44818b0216ea13bc58504ed11fe2c085b888f716042de442f8a8e15b2208c5830821104e2c18412882b160c20a440f8b06103a20bc54908f50ff62a4848287f3152423f43cf8a9212021e6c5470add0dae2a385728697151c2b8427d8b0a09f213cc58504f109d62c28274868f160c20b4005800a389a199c00516690cb60028b30862b001459742b5800a2cb2158c00516550aa60028b24852f00145914267800a2c8210cc005163d082e0028b1a8393001458b41c7800a2c720c9c005165106260028b3282b317142d1415789d2168a09bc105030904960f481b681e305642d08156816313b40ff40958c9618fa049c2b10b320aa2046c5b10b06160404681930b0204644478894811b2bac27a8ae4802319ac3454007800e023404a8093000e045c4728b9f16ba03e45f58005165200440b2804b1ca639cc6e2813b024a2fb402f832d07962fa204ac007012a07045b98005165a004402f83c71c96302a04ac08d000e394c7398095016203dc078801100be04dc1e38e4b175504de0038dc50276394c7398095016203dc0788171009601ac05282a51b9103c60358e531ce6162c2c882af000e07045b482a501e2394c027878516e20e3c15a4095838200147148b1b163e05c41528093163203e400281c11636012c0358094824b02940358e2f088a37342fe40f183822da40b380a5054a025604a85fd0dde18ac0c1813b1b8902c6008805a812702f46d24091815a03e4078408f800a2c9a046c3cf000d004601b85910b1e160c2c28136800f001c7298011171e35fc1c78b890576394c6f78b8716fa059c1c78b89009e2e1410880a5012a180437286810bfa1bbc31582a50b1616441578005163a023401c819700b6073407b848503120f7417e408d9ca62e142c8858d16fe07fc0f5889c8117007c17b4011800e394c00285910b1a00445948beb17a2022c5cc84c7011a023c02f8037007200d42f081ff167e2cdc42c408f973200145948337069502360088beb000e0a5c045c385173e394c1c78be917a22c442c5858f0b0615dc2c28bed072211445f783fb088602444fd84c30992099c73440118b16164415780071ca616042c2801117462f54152826513ce2794260839109e63032008c58b0b220abc00380110162022c0498265024a1764003858b0b220abc00880b10116024c1328125011e004413281251ca6164429285830a6214a42c0858d0666017c19b849b08f602340dd81ff01120e9421d41bb832e06f2046c5290b1614942b682650b1e02342278a05098e0a945d6408f8b22394c2c6820104ca149429885290666017c19b849b08f6061c04785910b1a08042c28bad167e25320c3c1970375024e2c58591055e394c7398bdb173a0a940c3832d016a2e7458785910b1e160c2bb85810b0a05740498b42830f394c5ce82a5038e2f64052816d1bde160c2c08bd3009e02542fe86ef0c5607240c3843a83932e7402782a5038e2f642c185811c86123a0e3c5830b020fec0e3408b800e02c4729858b0b220abc045858f0b0616040e4408b8432022c1328bab054a0232058c385016104962c785830b1a161401b80350bc200ec59b837b10ca219c1a288628163001c1c7858b0b220abc008816d1ca639cc6f785810722049410c820b006a0f342ff86010de21b9430d863f0d02)))) (q (q (ReplayFast.packedGroup 6 0x1b5242bc4cf0a8a167c2ce859509a6215c0968411082614b429d827705160dfc1c5847f0f9e155430d842b08961f025bec5790afa1ef242bc4cf0a8a134c033806b0f6e15f42d885df0d921eaa3dfc06b1a6a1eda3a5c733099e191426986cf0f821b742e8874a8f3f15142bf85768e9f151426985770afe1dd23a5c4cf0a8a134c2bb85790afe167c2ca87cf0eea1cde14d82ae8d9f16742ca844e899f134c32287370a8a165403580690e9e1b3c267878516be1344277873b0a3a1e7c5be874b084a15ec2bb8d510ba21ecc36e84350f7d1d2e2ca8b7d084a15ec26984eb0aee35442e8874b0dba10d43a6479f8ea613ac3e4474f89a615ec3a4c5450de11cde2bd854500d601a442b806b00ca140c2bb85d106c519162a2859509a601ac034864509d613a43d087490af61bc4267878516be134427787a30e76147c2af8481051608743bd8b191825191632285450b2a134c3cf84ed0e9e1f1c2bd821d0f061bc42bd806700d601a4267878516be134427787c90e76147c6d0855f0cb61204137829b0ee51916322873109da1cda322c4d300d201940d781f30c8a361c2f785450472146c2c44c17845e093a609c76b05361e8a608c39508a9303614d848098170a745ce4c07803600540de4c038a76094a600c5c508f52ffe02180ea97f7135426f84dd15492fde270896a97e3155c2a88555160d2bf62578bf0951712bc25584b115f92a1e5fb8a8709e22a2a5fbc4f509e62a0a5fac56308c2126a5f9c8f317e312c44974bef894a12bc2568a8497db2a042548a7c80a7008c0294b9b81962e6a072c0370176041c0724a0b88d200821a4c2b906ae0d220cfc19f03c1014e04b8a0b00a5210e4218851035e21125f5c28717d3171c156463987b60f841f38abe8c0b138c23741b18bee18140d841c38c72070a206c40d02652f8e0db83ce962f39543218b1697c3050c341c0990d052f7e26e858880f307c403c4bdd88c2105a5edc5f3047d2f5e2b38d9b04752f4e2ac842e97a308bc13b4bcf8a2a08ea5e6c45909ae11c25e5c46108f92f262a685ac978f13b4041837c978b0aec1a44bc38ca208e2239c1af09ca11ca5dec4eb1af52d562ae825916a92ee627585a2860b0adc1824bb7968608e25dac4f50b592ece2ff870c938b0a244e24bb1853609fc1574baf883a168a5d6c4eb07f92eae230849e974f079c0f08ba3845e2e861408276838b063410b81c4973f00d402e4b9d8ac212025cdc40b02712e661418d52824f0fec0934b95859a14f25c9c5770baa132a5c8c5d50d51278e13f89e2970f1a940a44b7f8b0a09fc2d14b7d8abe11fa5bdc5cd1af12dde01b806096eb147c11e4b7388b211ba228c42108a12cd62b0829d16692d9e26a842916ce14742898b7189962dae6df85ac96d3160427e8be696cf10a426a89e70c512d962cf859d02ba056c01e808896a711845a94b638aee17441b34b6189ba13cc22c8871099518a621483fe8c1f18a43074b5f89e2116c2654b5d851213b4041820096b70b9417680208ca715143294b5999d633c42638cf88db7182436d4b558b960f325a9c4b5082d2d461458480969f0aec6e74b4d874a11525a5cd390b5d2d1e2118378968b11c45a1c5c10ca9223e44785888ca7194c2b64b41868a132a59fc34507fd2cf61a284d0966f008c0294b358b8e11ea599c5770bc6141a598c5d50cc12cbe2bb85c108dd2cb62ea84cc96571bc42664b298afe169a58cc57f16312c9e26f85b0964b08946b84b2388521002590c143027a312a58fc5e30aed2c760cf81cc963715e426d84f91b512c6626d81d11b42196c13441a5834a069c29e4b1780d2081c5074b15832e0732589c5530b5d253626e894c96230eb42004b0f895a11cc6a285668dbf1b7c2664b0d98321002582c02315cf0d6403b4a2587f60d22506c3ad1aa1282e72c80748cd700c433540c9819204e2502c047004107be0c781ef1ca9280e2e2847e93ff119c4fdc5630a7902561038221012a39524fac4cd13e70a2c0e7827493cf177c38586a90baa13cc26589e58a2216b2338cd870ce1278e14c822f04e92716211808302c1253622b847081db172c2d140e781da005407348e589e616ba46cc4b90aba10ba46ac4dd1b4122562ea87849123150c2bb488f8bc2052a438c46f10db182436642f98a8a15da178c2f100320be2433c5dd0b61218e26b86ce880f10b4203478589aa1e12430c28d04d9216626f86dc90af136c6d085bf099d1f2e2bb85d509a11ed629b847d082e011c16182f28cbf197c6c38a088f0b13cc2674703883a1c0a3b8c5d70b611c462df868c8e0704b4208470188ca008237fc42908051bf61cc86fb89be0d8a37cc46508c6008237bc2810b451bd606d814a8de70e5422546f18baa15da377c65b0c411bb66d082250cb609ba372c5d10d511b86112826e8dbb01ac03286dc8d9f01ac03486ce8dbf1bac36646dd87320d8a36ac06700ca05fc0a446cf88b21342364c3ad08091b1e2e886248d7f01ac6d846bd88361052341c1830d0601d235ac041010d1ac62108160860b00a418482fd060a0152357cc6f091a3192355c035010d1a8606181308d3713b41bd4453881634da226c4530b2e113234ac0750d060612348c03b1ab91a3e09881350196103a164c03d01d10b1e16482c70a791a2e16282f28d130154343ce5900ed) (q (ReplayFast.packedGroup 6 0x16d46a982749d4b108c2748dc11d4a01fc7418e969d530f745324ea78c52173c2748d5313c53a9614185370a760ef41e781291b012f8e00f801908c62f8a751c55905363a241c886dc9d430e241c58de49d3f116c27884cc9d3b15f42bd89ca9d370a0c0ad49b189ce26c274cce9304ed3a5e1418e9300423a560948e289d2708d411b80209d2311940d44d718a8a35c2747c29b05593a362be857b15d137066e0837a9d170a6c6c54d8584ea361429e4e898b8e0a6c23d4e859b4236346a04e838a92161411a84650a793a061a28b669c07012c7014e7f885639f62aa8e7b89e616b273bc4f3179139d622d84f913ea2c4a726c4d51c9939ce73984d909b6258a739c98909ce2aaa702c1cf1c0939c6259836a92c313544b04e6f822e09da711c299045e388a736c4f3068a352473584cb039e0a2c28e8279022e35026f5c4171bd60ff2605c0cf1815381e69c8e06893b127c1c7849c9b2313a46c846298a9213a45cc4513851638d218dc57b1b4236342bb85d508521bfc31481170a3a144c268861b039e0c6a6e4c3af1b9138d62ae822f050638d2735c4f3099614442d74a4d843a2932734c5790afa2baa733c12d1cc5399608b8e63845e0a7c13b4e5b845e0a7c13a4e5987aa25ac10e8a3097a30a2c5e84a4592fa08745224e57883a134c36784e91bdd393627089889c6b09dc13a8129033e38d25dac42b1769390655b8e411591392e2e18dd89c870b041a9496189be13844b04e4188522ed26f2c5c31bc938fe25684b114fd260e27084dd13052f0e6a386e90a3e2f0a587c1af095a13845878473176f14545db4e3d8bbe38ee27185b09c7305ec0a346238a8a188c2f08d870b12146c11d4e37875e0ffa71ac255182e096c07a4e33835e229a5bacd8716e938be0d788ae894f1b3437584a6863f14dc296831e9c5307846be4e27835e229218fc1cb09410c6e145827886230c7c18d83111a412d165a2823e8ce7175c3394e258a8e1614117855d0a79354e6a981e09c47305c12a825701e93886117827c9c2f16c42ef8d34913b06bc44e4e158a86169a707cd7316e5354e2328d52973316145cc4e0b808e0bd2704c4db0b61381e27c85530b59381608b82789bf306bc6e64df7839e278a6fac22f13c60a642ae8259033e093a6f9c42b0b591c061fe847d05de1c025a1cb43047d37c6215861a9bdf0a0c20d812d082214dc29d8d81079e0db40ae4deb8a7236026f4c3d515ed379e4f985ae9bcb156423f44a78a9e129a269c41d0506134a5cac2cb17292f6e5ed858892bf135c4af494189b613644a046cf8d9e0a0c6f1c12d02b9378613f822f053209da552caa509ca138c4b04aa59306139c552495f89b613644af4ddf82fe18ea11ec23d0a420f02253c4a70acd146632b85f30bba162428c83c09bb30a7c2b0847a97132e241e04dd38b0a08bc4ff46378c6e1c326e6c57b08b2135c6e5cd7308e12e4e2bd845909ae2e4a37bc5850ded372621683fe9b8f1554216861a9b830dfc1be4dbb895a12bc54440ed850a03b24ecc53f0a8227626dcc5c3171d36d608b86e09b5f007400c80e89b53151c2e485a29b3b0a7c6ce4da58b8e11fa6cec561091d068e0d1867c9b3715fc592c54516491b061e085dd0d811a4e349850b0a1a13445c884048d2736843e58d8d0d2506660d3819908f935764db8d5d137d307660e87069b230ba45a94d8f84a235fe061813289070a6c2414bd38af22f4a6aecd5d13852f3e2d385750dd2361c5e785669af70b3c1e04d7988ae129426e8b2e97bb12cc5ee486790ce0f026b5c4d50f9535a66de8d618db2141a6afc39b0a0d2ed62a98bb49abb2d9c4dc4a4b89ea292a6acc4f51591120e2e3848281db151c0764d5789e22b326a9c199079d352e1d2844a9a8b011c1be4d3b85d60df2699c78509e631962ea87090b5d312e17781b5079d30763758d5e8de315e43784c198a7e150c4e04c1389ea2c4a608c51f04dd302e0d5823e97a7169c3748d5e8f9715ec3e54bc787d20fac54046f18f0a13543784b858a822e125cbc17f028d120e1c58482971f156423d4b858af6135c5c24b898a4208ea376c57f0dd92e1622c87ca911f150c06d888e9707137457f4b818af215ec4ef469581321a52340c0a30d0104de04f813680f300b403c4b6789e62d9a093c16f024d279e26a89e68cf7027433d4407875e101a30ac0230c29184e29f86128c8b10743224b5f88462f1a59cc4d516bd2536252894c8123012c048448d80ce01ac5c78387171201a45c28e5317020e2c5cb85310a5212323a5c5c718151bce2e18bd28dbb170c6c746cf8112005c0f046938a3a1012322c12d0825134e09684110a7635f2267c06700d21b82246c48d09421cea1b1c7330d9e0d8c2e886930bc2133c033806b084a1b7420187b716721cac267864506aa151426985770f3e15e43a586f316c92ce6267806700ca215e0a580db0f550d8e267806b0c8a16742ca84d300ca0d8a36ec4cf0c8a16742ca84d300d6019435485d106c71b741b1474f84e20aba379c4cf0c8a134c09686f30e9e1b743e0436386c630443e0474b80ce0194034857d0afe1edc3ba812d170607e459c46f3886a04b43bc46cf8e661d2c3678857099e19142ce859509a601ac032874f0dba0d8c37987c08e9f17443a746cf899e1914269872b0f0e1b3c3e086dd0d8e) (ReplayFast.packedGroup 6 0x96c1b549f592ca27d455a4a4d885216c42ef8e9708020ea4712495591d208d40cc8955144706642ad8461050615242c2822f1c4a288c4bd8129149a2ac42ca83cd1c6a0ef412182c7093d29362308e250ab61ed42ca842e9487090c13a4a2388c213a4755841705ce3a924aaca9f0a8a0a0c511896112f6169c2d8811712a9288e2748eab14460ba4517ce97082d288e141822f09d22c8c08b855d14462fdc1f483ed06d6096c40c4a23953e169c2d889558e0a177c720895512fa288a4aaca3d043a25d2474c199145e293425c84a3046a2554474821d116125562bd854512c2169c36c84f30a0e0e641cd8a15043a25524d8c9b112dd28be5268199046a28bc6f784d5050604b421284b3097208bc6be8277039e0a2c52183d507ba299a521c3d509e616cc3828dbd099a116c4874a2f833229342598235050608bc52184d50af6151451785b10bbe29d4458897d114929d62a28a75043a23a253ac57b1b4216fc2d885df13ea25f448d4a2f8a8a228c4d8cd4d0af636842df89f5043a28ba074c283025a3a6c20e8199045e38944d88e290776096c07449b1850604b40cc84b9045e15744d885950695293672c82349487045c74d8283045e38a47128a2d8036007c1de4a23949a262a11ac19904f208d24e6c2ed07f1185e29d83bb1c5203a600b80e884f30a7c71a4235833237d44e6823512ba185c2a28199050615e452285a71b421c142df89d3135a109427985ad0b661444145827893a70a0c4bdc22f0aba38a400f8e82846b08d44e6466789e22bd211ac28309d2185c11a822f164508d675581990c2e1514522857b050613a426a85a70e0a3a6c259866709e60f3c173823505162c4c521821d12f5066e27482831bd60bbc0cd47f9845e35f413b8b23039e0a2c25c84b309e616cc3828dbd099a116c1eb8a748c2f06646fa812d1b02045c2a287f912ba16c42ef8a23145a2a8c4e9861695632f7417283bc95472a8c7598ada945b2ac454783af1a81288e2a28d8112ba16c42ef8abd15ae2be44e9c3ad14451fe60cc8a2d139a13a40968eab148a36042a284d50b62177c2ba869f0b4e1b64314811709e6274c1d686c906862e043fc821d11c11fe61d6855d1d2e105c16783c101ae0dac12d87f89703108c27484a3097215ac283839506e60de4167814f016a0f0408a80d70fd128b64b3821d1459274e096861792e2087451b41998c2e06644d7c9c107aa274a0ccc2830a5e04b473189af0a5e066430b8c19135a10944b083eb170226fc5e489c2935f26bc30bc52f025a378430b4ad989e618c230bc6171aa62b626f4c5790af62c226a9c3d512da2f4610e8a3295b3185c0cc8e730a8a14bc096828315ee15ec2d387051cc614bc57b812d050626b457d842509e62f442d949b19aa635f230bc52f025a0a0c731852f033226b421289b115b20a2c1f589610c2e362e4b78d4d843a28d256cc283025a362a4d8c9b1139b29244dbc21d130126c64ae812d083a0a0c2bc8617051609dc1118d71019e056a4d6c12d083a395c209427984f2073c266452f8a5e26b44e683d9136d26b629789ad138206644d989d318320eb44ee84271aa126b60cc852f183226bc74e8ad907d626c470b89ac979313cc6d08d39179126d608b8d4d13692b661f589be935f0f644dc495b93a226bc4d88e9d0b6236842ef8d390b7e39b2297c19912b614bc56c83d5157114be7468e730a8a0a0c2d885df1bd23adc6f48e8d0a8a39cc2d885df050639942974de99d7237a41d6854507aa2a8457d842d1aa13ae674685451ce616c42ef8abf159e2a541a28d3492b7256c75c4ebb8b2a0ff251dc95313ea28ea75cc3df07b22ac24adc19907b2256a73dc46107f12c6e212847a93eb2c6c27c845b13e9288e216840092b7288c75c895a952f16c42ef85249447288c4ad84e70afa15141418a971c2f0d1470b4a97845e15f42a28ad10a9a10a42d8861b0bbe0a2c73d82769447256c2a28a23152e3ae6273857d0a8a16c42ef82831d6f398c73dc1170a49288e2be84e71b4234e4549854d085239ea4adc4e70afa15141418a8f0b6236842ef8d390b7e256c5608e631cb6045c0e78a2292b72af41418e6c89cf256c27384d912d5256e54984db12b53ad66a68b10936325044d88948936b25f436489b5068a277a6aec9ad136e26fc1a28d5c8a5f2a842978ad91a822bda759c3ad1a813ac627985069aa7354c0f08e69802e007c1794d818afa15ec56b4a239d5e2a3c5588abd1d620d143494a1994320b545114b239d36360423e49fb8a9211844fd4a9f8af639a24bec3ad164525764be84d909b625724beca9f09ce25f2758ca8f09b22af274bc46508c63a5a0cdc2831d3613a420b847d05ce066c74b4d5f97ee26e46af89a08dbf1b7c2b34bf789aa2fda757c57d0af62ada756c41707fa11940db4eab884613a403f82ef1b8139067208ad09d3714e42328e28846b0a0c13b82351d2d03a60748e9a8a5f2b641d68abe83330a0c297812d1bde108c274834f071a0e4475486bd05ce0ba4177852d0a6e14ec1dd80211afa067c0cc84a109793aa61c1834f06e537be2748def0c8914be29782e90b6b16d4753c3d507be3aa2752ce971d07006c1de8e8297c73a4c13a45b597c60f642da4be3957e0f8c52e452f89d23a9c5f1852e8b6b0f5c53c452f8c5213a41418ea50a5e))) (q (q (ReplayFast.packedGroup 6 0x177c1458e6f080103a60d380e907b2242a262c4ad183a39da18dc521080107ce27989c683af073c6de86bc834f0f7c074c22f034e07cc07489671bd22c045768ac50a862bfc4c284db0506169c382896915c20c6c3fe84c503ad25a6141812d12d5069e11789b112e207cc0d38af712ce2bec4b485411bd20a0c2d38da10e0a16fc73a8af313c6158c0cf8e22936307cc0d3898992fe087452349738532024e12b809292d709dc14584c8834f0f540d3496989ca135c4c441a783e62b3c22c896b157e259c56985411bd20a0c0d38ab903ae0c6a0d3c1f312ce37a456989c1050604b44b68acf12d615042d38da11bf21c142df84a3045e35f47148e75039e067c0d38acb0d7a158c5b7496792ce03a44b489cf07b22aea4b4c9cf01d2259c1f58969158614fc14189730bbe26c475b8ab2939f259c0f980e9158a03a40f9898515fe136c2bd8aed0a860a0c2d885df13623adc57049c7895a26e627285411b4237342df81eb0d7926de0c88983840e2c5a4b3c98303e6259c1ec81f3124d259e55e8abf12ce26e44b589b693070f544c1496b89ca135c4b5498383e60f7c4c149b7835e116425689958aa2351a4c1c541050625b456784e50af6398c08b812d152e2ae24c0c9550c9d191e16d82d914a509e632386b883e707cc074827912451b3e5a586d684f337d40f98a451bea09e218fc555075e10b45868d9284f307cc13c831f1c6a0a2c36749718506006c74a46cf89ae150436789711b8e26da4b8c21d12e11b3e5248dc7146d0c7e4ca812d09ae07cc141827913061b3c29d82771afa38a414581cf069e19142128391071a0c7c33389790d7a260457a86cd035e26f6304894c8ccf13cc3334995825a135c0f9828304f2260c29d82771afa0a2c0e789d50aaa2652458c1af116107ce6fa81f292f31af46df85b283af36846c685a70e0a1554264852512f2075a4bec25b079925e61458117044609da0f9c0e90bde07ca3fec4290a86169c3fe870513c91ff621485a71b421c146c685bf0b6625f4266828b1c09144e06b8bda83e7144c07481f304f22a7c4de81170ffa25e4074842b04f22a7c2aa85250bbe1c2c2d885ad0a8a13cc4eb497981d210ac13c8a9f15be271c27985550a8a18c23fecae30a4a177c2d8854513b5144e4de811704f207cc54f87fd12f209e454f821d0a2610ac2a089d312e925e62a0842b152e17944fa47fd8ffa15044de811704f207cc54f89cf152e25e24e7c541153e36846c68a230a4a273a511c5250a822bac6fc855d04b6128c1b547fd937a045c0f987fd1446144c1f087f694471ff44de811704f207cc54f821d085615042d387050a2627d673e8a3c8a2714942ef870b0a2613223fec9bd0a82045c13c81f3153e1ff410e89f48ffb0f843fe49f5952e29024e9c55515b126f60f982830a8e08bc2ae823c932b13cc4c3cc650d7b1164266461789e613320f9c6cf03e6107409680e905061af429d83b91c52005c17a8617132a261c7544995825a10741a7841283e707cc367c12d0506260c29d8d7d083a1b3a4c1c41d025a1c0c4a1c389082907ce07481f30bdf13544c141f3928609e435e81f3050604b429d82770516151407483d50bdd261e29685950d87096c1a545ef958e15546f841f381d207cc26b898283e70a0c09682790d7a14ec13b8d7d0c2e14b420e828b039e250c1cf825b069e0dac1a58645094612dc2ca84251d520de4167806d03e61514239898b130e154c30d44738af6383a0f9c1af08e607cc2f786c2928726541ea8942932b08741ea89948c2f185c35ec12d069e1af24d6c57708b22cb2338c671047526662e186dd07222e3a4afcb91099514be1a283608593257c552423d8b0a38a46be801b003e0ef40d242358a8237320cdc15b059205720ccc5851b0903a611e852f025a08d40cc89bf136226b407489c3084a066c27984a3096612e46af89bd1c0e1b5a3fcc3dd07c2204211ec52f025a08d4141823d0332274426a8999135a03a44ea842509d21fe24ccc99b07ae269240ac3d707b6205211ec52f025a08d40cc823d0c52172c0cd84b9133108f629780e981d208f24d8c2831ccd25ce2bd8e08928f033c6bd452f8a5e08d40cc89731d46251a4b9cea3136225ca4dac4a30de526c61f489b1043a266c49f49b19326266e25c86f2929313bc2128de4928b157c2404941843a2372297c9410a5e37d411a8949043a266a4a0c9410a5e08d46fa894492b7087446f4941936226d44a08235050626e44ea854312b525064d88941136b0ba475584e90a5e12e451749418a5e08d46ae854312822a7c4da89d2936314bc6fa8235128e25cc4ccc3e9127e08744c94947933208744a34973928608744ca4945928a08744cb49559b1a1002260c25d098108d60cc8df50469185e096841d0506185a11ac19904f208d2474c04102bd08d64748235047b04b4141819b045e2d94591423591d2288c4aa82350a8a066411e897292f72d6c20b4973953e25846d085bf0b62177c2d38705050608bc4bd81170a4a25cc4bc821d148125ce51d8e75043a25ca11eceab09d2255447482350332135411e82e91d5908f61418545047a08bc4d8855d07d20fb41b5825b103908f614184e9045e2c8c08b8eab153e15145268da10b7e27d474b85450aea1a7c2c485f30aba11f420b81ab059e08f406b83e91026) (ReplayFast.packedGroup 6 0x213c0c0817b108d213e4708179109d35ee3f487df02fe1f5244ec8b5113a238a4f8c5790afe27c24bec55d12f935ce01d805e92cf13644b34d6d81b635c26b4c1791ac316c42eb81469abf10840ac4095815202524afc34509b2257c1ff421184220dda5c9c541172535562768d548ce308943384d5d883210526a9c13f03091c0627487009a9b13a420b41598b0205625b0c37d06f20b3c1a18b6097c70a046a681df17c53536010812f1d311d3e140874f040109ce139853c8db712bc36d46cb851a1b2c50542298452034411d4d4b9c66248a55fc51f047108860548220837f13940df483b86de1ad218cc0a3063111ce26b8472906b223406d8abe905f20bc41a883a9977158c12a496989b20d144b44c91844a07441374c6591ca387c5e646df88b613c425486de989709cc2298198988b02fc0104b5189de2d420dfc1af037d309e0ef827a959715f42ba497189d611f2218c4ef0e95089e0b5816f19750286113823a803f012405082070861005e00f801705062f8a01ac035011109e61d6845905b618141a2827887fb13a41fe483d907a0f6c56547098a5a25c22f2c4fd072211ea2d7c57b09aa16bc2ea84cb1cd6142c2f245af8e1215dc28485ae836312b4239407980f224bc252893480f312b4254892a805b00b40f881b100f1009e0138054983b073412481a098330a1c0ae4bf782ce32425e9cdc5038d2f4615d82fc9793008c02a4bc389c213744ac418f80d2019c6224095831e07ac04a4bb78b7617ea5d9c039037a06dc5c8c4eb082d2e3e2e484548cb3029c32c494388c212cc23e47fd818603d20dfc1bf0a221ff20dfcbc30acd022e023808b037d1fee29b894308211fd63fa87fa8db70e5c16b85070db618125c0c8e505160aaa5b9c53f17a52c3e22c85c10baa2c3c2384b6f9ad2132a5b2c5c9085d26b62a089ac8ae70ae401985728d130c741ad8688888311040b481369697030c2064b45877e0b8259dc3991b292c6e1458b1a8c1f137c3074b2d9766282a591c1190a49120e241840e962f08941354b139ae6181207dc0fb01f2309a587c6bd0356073c0ff4b0d883e352a56cc5c715b11a6e041869a9363107c4d849f589ae27d235ec4d70d792c062e6845095ef13b46254af389ae2dca03cc09b00f104ae20e812a956313ac5584a118af228424ecc54513b128de2c28a368d8715742e486c286ef012c6ff437586ee16741ba4319863200a402a4aed81b62822575c04505e52b866cf8adb9b12282256cc27f1d1d19c63388a0a9557135426f8aaa931f0a344c74ad7893214f2358c2870d612b1e1d683c095731094227449f8ac6127a558c465036611f2552c16102ba02f47234a53804204a474c4a3b87b228ea0e4ca5303912a8e1128a74942315fc2bd8a10953f073c33e4a978b32058253ac28d04d5202e1c18412825704ac4054a539b862cec0f682a88cf700bc33d4a4d85820082524c35308c60b041e74a378036368a517c54518310a5610882650529282e14682a6939710741dd812b12861074208812b00411276296849c9387158c4bb853c9373089458c499584a6262e063853c92ef08c44bb463f808218fa086c0f3021925de11980208d03041434047f3851a364c728826c8c8b19143f9497581062d1a4b8c53b049d1bb62a286ec905f10ac216882e8ff30f543fc4835884e20d24a3c4211b5102fe05f80c10a791a6e211869a903b096c127480d851a304a405c3bb0821201e14688b28c270a3430947f3901a28ca322c3d9101513161ec8a2e87430f6c40341f387b620720d3c9e5034d075e0d78b44834f17bc3228a0b045e150407484210506075c0d383a103e629041d28b4d089a16541c48373059e2c3c4e541a7953e262c0d3897483e72a7c4bb41d78bde282c07481d703e629141d2844d084a0f64262896e83e70f6422c84ad03e6270c0d7899483af17bc5058645153e08bc2a08283128e075c4b881a71319075e5058645045e03a421085c90aba0d2c12d81d713621fca0ebc1d712c9251e2f783a1141615ec11785410506251c3228971137228dc6fc84af151907ce2bd81f290170f9c4054a2f87ce20824a3c0e9074a19145058de90a8210841418971075e2f442ba869f169a11342ca84251d6a0e2408b8373128e056a1d0c0e90b920e8240dca2f07b6206a523c3891ad920361ed880c9417282c07447f587b20f9c3fa4a4587b20f8c4ab4a4187b20f8c5314a3b87c6285a51bc541034d277e16c847293972a7c4ef81a713951fce1ed83d70fe528be41583e514c9206e1eb881a8ff725b41ed87fa93c3073c4f04a2383e2014a4f0c34309a126e64a589ab13722782505c5c5074310841d0845493eb116426549e581d2173414189db85320aba4ebc5790af62b424c2c2db130927560d788a293a71aec6b049b9895e13cc4dc49779612069c574495592aa36824b8ca3f043a25da365cbb30b5d1a5e36586968a97156c2e4823d896e10ba0ebc57d050608f42a5855b12e213cc21689c70b5a045c38281d71af925c64b78971159908f61fb8547050608f408b8d8b139f13cc4e3c555085a0ebc58685ac936317245a6464581d20d3c2198644930b0b6452c4971894a13c44dc41a7885a069a4b5cb911a810a56057829492d3132c5c8840292cf15ec74247fd976e11c2200c4671415069e1d785b11b8e)) (q (ReplayFast.packedGroup 6 0x29409242479b56031c01c810a846700e46d580c7032e3a2c01a86ab03ea04ec1198c931952327c1528294846736ac19480c70cca03dc052816d1cde04960c182a50249089e1e58ce08217065c6498c411932058c081810b054a32a4108c2431945061e1e58c82828322bc10e88e6818f031c01c81410516016c6c48197037a043c23a847905d208cc5ad8249019614f42c18e43000d050606383291b56049401c8243021e016a092cca90796346a063c19700720502048cdab0122031c0928cb88283030c74241259b56091c68a410b827a00ac0928682818f00e40cb81bd030e065c0e68497090a126417b83030652042c048821100723624172847905d2031c72982330d7e02b41258c75196a32545e880a90cfe17d40a08c4303ea00d20a0c02b02822b9a063c2e5030e065c0e6849705ee0ca40488211007236245ad8227049a031c00389c2844f073424b8485009e0c0c5bc8cb5194202b40358bd10152081c64a8e111c320e4411342f78716061e0cb81870399084665882471a1502461e580910652338a056c2e516b6032c4e1409182160ca40b28ca7015a32140488dfd0c5e0f2c723813b028631a40fa8e1a815b0ca465380a702ca03bc085803900b603dc0878243190a02b41e58cfb042234720c3c563065200e45fa8cbd0936061c276846705ed329e6d58329194d3a2e17481bc994f0f2c695410b8216329c19483cb1a15030606089fb0379329e17d810b194d3a165ad81bc997b32f40dd4e83807206f2642c3cb190906ee01c81ba997b2fd41948b52992f116c278895e991f17142274bff97fe35ec1e746df8a9e1b7a62cc03f03792fde2bc857f142505c627186ec82db05b40b5816502e232f20b6cbf702c605b464b4bf797ee323a622c54501b62f6a35fc021039a0eec4fd464b814e1afc3254aef885a2bba1aec35d06ae132a583c037188923260d78652916322c44644b0396062c1a5cbc06900ca31623b8c771172d18de31b8c129cfb020c2768dc09cef137c6d04c018ac210d46004e758a8211ca5e7c53f179d39ae25a8bca9c8311846f74c9b89aa20020a3c11901b6051a4bdcab112f5260608c8981141107f602381fc966f025c59b4c79851a15e46d0861b0cb6145453a4a0b82fe282a29ccc7901f6326a0d0c53903412c9606d8b2495b7150c2a288ba9527135454942338a7208cc4bd414795b6051a70bc13d141530ce0b18c3289f3154c27c4e078466381a702c0291c2d37ce2aa8df28c2f135430b401f80d2007a00ac01b0029127629b849c834f11b40d34dd184b638126cbc1f51b2d07266e881c89793025c5e44bf18aca2fc2586c5c91619294e2e28e40831f01940c746938afa1a4a4edc28314a526561198994930f135c4c3497989ae25e24e5c4d51cd514662a18518802b00544e5481b850a276a408c81110352d3620f8b4c902b0f5440a4e7384fe3a2a6a9c41b1d5129c6538842b14d10de61c3838106f130ce04c8d52941f0d5c22183490d2e076a025c04b02e2283a601c52d180530c6618831306160c1c6194c3198620c7418b8c36986334841908c309733107c27483a505d20dca4e8c337066a2d7a4dfc0e909da2e62400c9bf10020f544e84e6f8c5e37f40484e6d89ea2cca707c4df1c1d399e23083910935395e0e581a893bb128c5b248019cae27744df86c307b62002732c2870565056620f81589b1f1584731822f053e363a4aac11912a9396627686f6977315245dc4e5787b226fa716c4b709852c262598b54828f036c0a34b0389e613d45814b07960e13c458444f988b613e42484bb78a82150c52f49d388d2079a411c4dd09e6274c57946cf8d9e141a408c3e307ce0f6440847f98ff2205452e83e51045174e03485d29687108422a494d968625320d0c1a104a525ae1a2896b09952afe29f8e2c891f0a2c24742e1805e0b845db807688e315142bb85890b8217cc55f84708a2715142894b6b89e62daa728c28d0991393e0b281849c8f040c32c49df89ae277a720c55f086e13ec23f431b9c9e1a9c18d826a9c6b01146d782f49c6717345bf4e2989e61af270fc55f08f5385e18e84411c56015201ec15d007a056a5a7c06b169d37c60e88df08a2f15d428b846e97db02f40994087807a021a545ca8b17d9018601c80609c1f0e6428342cd859a0d4a54dc4e309ae2a6a4d6c4d71359382648e84591231381e6f089e30532030c58e82549c0b15741b5460585b618126a3c5171a8d273623084b5139937fe144815a99770e54226419f833e32ea155c5950b3e0aaa6b3c3a51acd37e62d082ac907337e441c83d5105537e61ef83d9104537d62ae87fd04a1279e1a289e7080537c626a8e9e9bdf13ac1e74deb859e0d0c34d4dcd89da03a26e3c57d0a863ad24bac4ed12e936fe1b68e429b630a1c1574a978b2e2a5a5f7c0a71b612fb65f78bec95af096c31a498b89e224ea0d0c1a103991afe0b486be83c3079c5d081e0877b125c56b4055813e041402a41a5834a079a125c24b0a7a0b1406383bc818b03144c54a05858a28126d1c3291ae5367e32f8b169b1715ec6c54abb87e20fcc55d4d8b8afa15fc5004d898a9206ea6c2c0ad06ed084603482109b0300f40754d7b808a03aa470c7db0fca036c3ea48478a8e211c427c90b07b2249a423c54707aa0f7c4894181921a0f64497417b9af6) (ReplayFast.packedGroup 6 0x158459a8c4b13c511ce5c384048807095c5f443a18bca12021b0c6b90b7e1af216fc3991665080e10188b685bb04e460c4203835e227a08ec2890405026e16e811d1d46026a099c2950ac23784703813285bb026c08e82dd102106662298133046e066216ec25715b10a5621a848284d3108412442078aa22afa0f9c1170ee10476476811d03e6047413486c30741047608e826915ae1f841f688f0823f0a04731411d84d2170c2a3809b023a107c72c8206823b047c2e1809b176e047416e82de823b0a541b0811d11de10d4725436187b6206208fc6c3023d0b7e47582db08e623d216ec4a312f90a561ed880e84db0d145c9426987b223da124c5c508a9051e72c81a6813723b41348147013507ce1ea8a1a8137232c5db81f3049209b426e85890be6026c1ea89a515da21da136c2490529026e13485c30a8e160404d8d550492232c5e1829504da151c6aa895103e623244c9426d84d2160404d85c30a8e3554103409b813609b4134863504ba1fe214ac3d514e5026e1368803013509e6347841284db23b4134809b04da10d456b881484db23b447984dd176e026c13481bb03e6379427785a70cde36e414586f309462ccc1368399088a0a9c50a426d8c8e11cc53b426b839e2d72134c5b50493026c0ddc4190cc903b627680ec823f0f6c40b409b8136366408f414784b218d204dc8ed023e26d408f809b1196051c0dd8bc3040e07cc4a88993035e11c2103c21d113d06ee50e821d12b1051e2c085470b8607cc6aa814714d6268c43a84dd1649051e2c085470b8635540a38355176e092408c84dd075a07cc6d089551b1a196c21286c91bca36e4277828b16662c5c136820713261d640dd863a8493151c6aa8848828f28744d38879028e2b5c40b414782f2051a08fc8ed00722edc341852d07b2137454481f308e6047c4d583bf1ae1080e2768083040508ce26e8b0e823f08944d5409b91d623bc04d8233176e23d41a281f31cee2e4c6c684ef05a6379208ec9b50491026e5fd823311962edc52f8a7f14d60d141d687950f26170c0f98e770aee259c6a8865b0b7e174408e811f084a2ce46f28a7d09de09a452984cb03aa074c539845d0c1e1bf416e809b1b9d092616d834504f22524124423391d22fec5db81f30466296c4f4878f14c61e3452f8a65068a0a54530855f04d6285c6d08b931b1a13bc6d282d3884a38da135c3451cee06c45c28b931b1a196c16982df03aa074c277821f06c2259c2018521084a123c1354361823a047c6e74295894e2ce2119cbb7052a21ec16d8bfb046629bc0d88a6c84672edc14a887b05b62fec0f98e770aee16fc2e085d1130a08cc1a289f509fe0d824c2c2db15e623d243dca8114a621ea4a2c06d01e11a0e34189ee852b2fec4a282db052a2a0c0d88a84928b2a2c5358a7f14fa0eb41a284f108b6325c5b78bc7084a0e542268a72852b07cc14a48e994b20f64528487f8a9e2afa43dc3eb14e521b626e86ec8a5b0f6454041f38af214b443685790a5a299c43d8a8d0d8607ca43dc5790a5a204a436ca7b07aa299a409c3d914cd14b62bd8a6310da204c2968db9086a0f5453b486d8af62904544486794ca26145404839886a280a409c57d0af629b233fca5b07b6204a296c29f0cfd120e744852d0832120a401c43516691afe14e8bea8cff15fc33f89e913da1afc1f688028d7f15fc4f886bf15ae27ba381c01106991afe2bf868387b227a233fc57d0afe27ac20c89f10ccb10d464744d389a61c0c0ef80ac84d3157c70f847f051613bc134851f0999192e2be8d4e818b031407a42ad8b9a0ab231cc5cd1cc9187e26c8b408c3315f455f46118aba2d922d7c2890106146627682048a0f0a242758946893317144a2447d89c6115c589446f82d20612233c4d509e2141a17bc457094a11ba15bc04511d10a562a08d7884eb146411d851b0a42219a126c4b91d7612e4217852b07f1092e232819708f90926579886d13e9091e01b805e8487352c45f42339c7e36ec57f4039807212b45f9403995fa23da01ac039006a017a113cc671a520d6c690421180ca01ac62441e180ce380a0ddc4430c95060e27985ae82db0a0413a412587b22452090c2b7018d042e31c8838806b00d458a409189ea262a01ac0910069031e0278e128123065c0e68039012102be2c1853d015b0eec1dc8020806b00d40cb8039037a11845d94091832e376a01ac665032e073419a80910a0a065c0dd8b5b05d202b435580e1015e00d4121810e806b065c19a81bb16b600e417480ad0d56038405780c7006a04ec6d58329021606dc0fa80ab0716121407b830302da38c430886191baa187c0908bd119c204946414121999a347c0908cfc815b08440c18039032e36ac19a85630652042c0dd82e512ee06dc23c84971b12080472980ad160e00d40cb81e104860e4468383d11a25084619a85050121061e43d83d910fd060e19a80910a0a00e40cb8d8903760cd4194810b092e16440578dab0ac60b94583810f048600d41138186806b02bc6d5803518e5042e0cb8bf5037902be0cb8039037a03cc5ad4035832e0cd406780c7042203dc6d580391d16324c654816d1932042c057813d054a029401a81f50306327c3168dd5024108466d5824d0421089e09283291b56089a092c329018e199407b8dab02da08cc59082471cde))))) (q (q (q (ReplayFast.packedGroup 6 0xaac14e8461096a25c404781108183030415541a18a6e14c40d042ab87e211542b28375021639ac12b82aa86eb167c1f88375095217960478abf09cf0f6402141118222139c5b9459f8e9615842e385e4822b03ac08a43f188aa0fc4258c56310050fc61f880c185320a74145808f17e228442b386e71a722afc06084d509be304c55643f187e21154735859f0b9a0aba1f8c56501260fc43a58b3504f204cc2778425118a131440b887707ce116c4af89690232286a1f8c5cd05fe024c4b0808f07e228444b0808f14be21fc25843f193c6073c5b983f088ab15942da85651022173415985a1089f113c22a4a63817e2ffa530cd5d07121042161ce6905e60b0c6e981e6846308c472b4a499492001a16ec42111060b72159c257056521de1ec887694bf25845b94a59853a2fa2401c4b51005276e17682e513b5294e1f188ec90832dcc4094737896a39ea36fc5c70e6d129e2538ba087e31b7c1f88a528dbf12c436f884094a712c436f8ad094872c74521495989aa2562453c8a11c1e229a1b0c3611799281e50383d513f10af615e80c6949b074458c8b5111e928d626f8a9c943b16040d24a1b87560ebc4404a0392da0f544bf49ff88b6046447449f587aa2a8223ec2db08f927c61ea8ace924f205449383d51225253e2be857f129d27be44683d5110d27b62118e7c93d713545c149e989aa13c447a49bd972a0dea433c9bd0ae90b5616a886693c30d1434949df87b228d24ebc5110a7125ae22b84908d8325ac1b942d785b61b04302410185ae122a07dc10101f6308a4dac9b509e635624e1c583175d26d66ab8ad08c6315e43184311862226d4693830b1a4526d618b83071a5526b62798ad285ab26b456282d505b22a9a4d6c2d705b22a52244cd310911269e26f84dd154d1c0e2e4834a8a7315046e544a98af212a2105cb0316d1071e25f853882cb058c0b281c70382082a29cc0390311040629c810101fa31d2245ccdf186a03f4655448994b20e6453c40fb81f63092243c7030c0d0c3e1878c2886030c04244848b1a190c06677848719f1006600c8300861f33bc1878cf2858f0b1c01046838d0629c42138a7a889f0e0c22746cf89e61b3a41cc54113bd153e1ea8ac2886b160c20e8bb884f3158420c854f086a20e41c582788a9f0a7c600440193fe10044e143758a9e15341ba46bb9546385c50445178ace1ba437586bb0a2d21e605a8c288447088c43c496f87b225ba4d2c3e313d1262e1ef8a8e930b13a41748b99074a359c1c38e1b067525f605a820492f70d141b2496b870e0cea4aec4d50b4d256626e892c92ab2e7c5bb816092a32d7c5268974836315040d84689812e1a220a3c423028d161e28785868dbf135436f470187ea1c02231c5cd16850bde26e82f6803b10845c74015803a00521fac46307e908460338210929309c462549418afe255247ac57b165523ce12c8df48a2f150428b48ef809e2d3a0d8c4d7036123ae26a8b6e8d1300bc34448e989b225aa41ec57b1359161e2c38d468db705a45f744e389c61b6a40bc817107915ce03585728ca715fc3294819823a278434d480587be20621f3c3d907ce2012465c081008a3702409c3e31025232622a810a916f0f644eb489f8e0a2e02441c4210d6202f460c487b8b3a163429e80bf1a7921e60e7827a90ef0f9c40f48758b2a16640ff4849875e10b44aa41a983be06a241fc5cd169920de1ef88be904b045405d811282230f640884759875a2cfa258cacd07e220fa254c57b13ae0fac57c4375959a0fac57a429595760dd20ccc27f0abe0a6c739829503323a2224fc425197511e61448bb887f30e3c1c6847e87eb0b9c6a64341963a07fa17fc285055d010e26f8a92807f00fc0218160839715841d0410f884217346c1410d89d62dea060c4d509be2aa2047c08f09520f64487408f821e1d64047847907f2205425182ff07460d02047c08f07b20f9c3f2408f87f21d645a982e5021e011c4bb84a308c220540478ab112f6158c4128047021a03042c5858f093e356a047c10f07f220dc04741b79282228a047c75916a60b94023897708c2128c0db8ab1011e25ea0dbcb53008e118425181cb036d043e08787590946158c40a880309620fc41fa88ec896312c43f0410f8eb2128c2308971021e20de12b883707b20874451483787b22372401cbcb0b3a165473d8455093f113c1928e66821f1d6408783f98962200a087c4a3179616342308e7b0ac615240e58b5b01e602fc08741cb8396127a17fc4a308c20fe42b1803505fe2eaa416c5650b6907260e48006904f128c5ad86f9082d20561ec8814904b0ca401a8baa82230f7c560408f81e6158c12980350222023c06044e792ba0fac273481987b2220a40bc3d907ce209a1bac83707d62092127ce271179067e6f089e31afe067a084c24f02120952175c2eb01020dd240ac3df1215203e0ff8c590401200e1ec88ec8fff0f641f387fe8ffb0f641f3882c8eb312b43ac46bf84ae1afa13ec22f053e09543fe80f504fa006c5d347958b8a39223c9c4df15951e3e15d80c68f1b095c31c475987b2243235ec7fd04a9100e14e84028d7315e46d3449f85fe127a347cab90c351a0e2168a708cdf0a24332c08308460572323c5cd1b610ace2e682b28a5b08040ce8c58894f35fc12a448f8a822cba241c29b04fe) (q (ReplayFast.packedGroup 6 0x1602f85310a5216040c481c906860e1c1b48005062a0e2c186849b150e0cca003c585000e00d40d981e6806b001c1fa8dc5091a164429a85310a5214cc275819b05d225f45e982050b0a391414b804d0b060d546df836f056a0c5405482090a060ccc1c7839105620cb415d8a2502de2c2a003c59101621644275820107ea14c457b85350a5213ac0f48007032201ec052805b006a042203dc3f509d614c457b81e9000e06442c7847706e60e1c04681731c1a02dc5e982a9032601ec14b8265136d05ce1c5803506650236046803502e506462c7847706e60e2c6ee808d17cd02960b28218811b163c23b8373070e14c4294858109de12840468173016a12e45a689b516060fac333400786fe35940038bd30552086415a838502c602941998ddd098e064414b43f58b5e0fd423b89ec87eb0fd41448587138a02f4332482d8516045c5d14823868a060a40cc5450b1217cc4e28c0b0b5d205e145847b084a0a946ca426b938a033c504864f0cb609ac33e4815835607fa18dc42902320c6a13ac54304e90d86276839f06c22542367c39f12e902564c384dd18ca0254367458d8a8a15ec47a851f1ae10b0e49183d51219066e2a483cf0b1a14f201fcc07007e0b0c0cd81bc85870b0c0dc481387ee10ea408c40908751bbe37786f482af0a1c2a485810b8e055a402c55b1ce1068e0d18a08879b156c1e64803965a3942066c22f148603323ffc4d511e91ff62a28b288d17158c2a48585045e1a2a3f1c5d311c51aee2ff85f30bfa1aea3ebc98f13251e560da81b30041097e2ae825e8f2720144f7474b93ea2a52380c09f00b11be660e824107791bae259897086eb16141ba46e989ba219a11ac4d70a8239d411a8577059e06ac2ea88188dcf15142bf84d509e6060c5948da10e0a196c2d983fb15451b7e0d586528c33152430c46978a8a2f6a324c6bd0d2e0d220c6c18d042a192235ec35703b50676516819c8cbb0f6c1f0890a8a73150429c464580ae081230cc4e91a85184e2ae87028bcb0e146f24191809a06422f1c54513710f3625983cc8ba70874454420f8fb208743ef41a983be06a20c8c191041e174a2cfce6908c9161e5588021036a1c022b3c4b916a91196275846503660f3a076c583083603b22b2c5470b02170c6aa455788b623d22a8c42516e1153625c8dd08a7f15e42be8ae2833728dc0cd41578846055a173c2e705de25da29cc5430a8a26ea28dc0db1225145e4b680db10b5143e4118deb11d5139e1428a58898b20040d788ac88d71f8c16d87e487e30fc43ec40c5818a11ac07a44b1845e0a644798de088fb150423e44a98aaa10b431844838a82137421a4469853e0e8222ac5791cd910d62ab84f5085618c2200caaf05b62b4a1f9c5971bf10fc60d787da87cf0f644c542df8a820b7a1f1c3d914a50dd61178400802f077c00b407f884601fc6a24361884601fc69d42ed825235f216fc57516ea14e2161c1fb15490aae2a0865c853b021c102429585b60f0213cc2db04ef14fc28b85110a1e2cba118c5790ae907862128630837f2f3c287851b17ad06a6234823082d7120c6f040f382d60782071c0e30b8e0a740478db101e5067e14286de82670ef406640f381c603cc14e85c705fd03ce07180ad02661d2c27780f30592067c0d481bf114e226c2f1879e83530b2429f80c1048622cc0d488b8833f02b4071813301e62cd43a5856104fe278c6f08403039e25243ff819f035e090c1f987d8833f039c27783610fae2d5a079c0e3053a04cc0568c01059203cc0cf81bf129e081a0cfc0ad059215440cf40f3853a300407941b188b2257a0cfc619117904ce07180ad0a7e04cc3a584ef033e0b2449188d311fe06a62bf82de833f09fc2018294826702b4071853f05922cd413c842501e6234c4288919075e2502079c29d045e067c09940e3811e03cc0718907122a24ec16d81b081e7038c056893081c702b42a6857917f62afa060c58713ae2afa056c0ad08c203cc6f784eb1cd6023c2a481a901820aac144882d04f2362c1ba8206818306a405680f309d639ac060808f102628ec13b80e314810aae1028041058607fa13bc3d91349072e1448434835302b423080f31bde13ac73585630a92161411782810d16010410241118506396a079c0f3022220540568e6b0b3a1e52088c9610182023c5b9896f043a277a056c8150222108405685810b8a11e404781bb12c217140e58d8b040d03ce0608a3b043a2912066c22f0d7a09da056c0c1011e159406680ad118a0f9c32287fd01c713cc30940ad82220aac066808f0a7e08bc0568bf110ee13142b386eb0f25033608882ab07e2139c04780cd1422081a066c283084203340798def0df2038c1f140f389d608bc1768b5b0df20d040d440cd850608bc09480e101e634fc06643f1811e0dd442040ad8512108409687fb04f637bc0ef8a61056e02b21f1c2831bfe0584094807d0df1072e14f81ca86eb137c26a83e314ad0446047811107b2010c103857b1d5e09e41ef8abc8223023c5f885670dd20f6402181108557023c4b08bf10ace1ba4088c53f116e169a060c45501820a1c08884610e6e12d44e68e6b0ac625c425880e903c608c4172854912ee21ec5ad41118222205406084550aca173421083a31191044606086bf01260a645088bf10bc903061f884550182) (ReplayFast.packedGroup 6 0x3740228c2900b20c0c6b94059800631ec0158cf319e20d6404e80770bf616f4028c3d507390116190819c805f33cc676831719e633b407c800318f619ec2fb8603013a0efc335800f04c9008e6148ce501f2288a00fc3191cf21af2001c01f005e33b40018c9d0176008c679817301ca30a402880448047008c12a40459b023152001c04501de008c677801f0006113402c811301cd016601b85d8808b008c0aa402980520152011c01f004631541e582011939008e0cd80590006008c67983a5005e01b420f8ced060e007c07c80e5008a30a41bd809709d20c1404d8485017d01660178ced060e007c07c808718aa0164678835b079632740728c290d122f242f38601178a072466a4059803e021c62a819b008b00bc676801f01ca30a41e28cf51696091a011c02f19da008c02c402f803e00bc677804501d602ec0cd4059855230a2017c045005e30a4194805d020e0ad464e402f832200bc62a805106b20792028c0f906422f242f885bd012e000c21e839c805f007c07c883b19e6014461480a3064201640174051808a0ca402f402f803e20ec6798087000610f405183211d0d00b607c8303065230a405181948047007c001843d01f205cc18c8e7903b5007e001802318aa03e400f8ced004e33cc66a814f197e058c21e813b014e061431785eb063230a431985bd062e00b41c3839d06ae33c2013c38100a1007e0118c5519aa053c65f81630276000c0178381003e36ac614401f99de10f407c809f030a18bc2dc85eb003e33941898026803f18fc0fa801f19d500be0118c5519aa053c65f81630276000c21e80f919e6029c0c2862f0bd600bc0918c29061e1c02091c02d005f00bc6d18c28805f008c62a8cd5029e32fc0b18003087a03e409d8cf3014e061431785eb0e020c8467940238006108409d843d00da00bc67681dd185233540118cf302460c0c5a1830f0b2a0afc1bc8aea8247025c07c8bc9024617b467a85b908dd008e66a81dd185204ec07c838119de0c4c5e485ed0b72110401141dd83ba000c226838d005907760178ced03ba327412582b519dd092e0178ced03ba066a04cc20d19f100be04c802e848f32fc001843d01f20c745e485ed0b7230cc66a402f852e327409d824719de0c1c017835f06b633cc1bf8cf0805f00bc07c819d0495091e66a802f0276000c21e80f9048e01dc2fc85b9030a05a41584297805e04ec001843d01f20f2c6778cd51c9e18b42fa8077048f0d6c0f2c38719e1026604c8cd4833b2f2404b8686817b20dc4d7402d855233ba001c1e50006067417d80bd005a0e0419e4201817636020f2c003005a0cac028419d993a000c1e3802283370f2c64e40bd805a000c192805199de0f14011c38319e9000e679829700a233b4679802d00060cd40c9400399e63354053802319ea00b418180f91852000c0cd8c551792048c2f885bd017a0804678419b814e03e4043819586aa01641ce4003985233cc66a80a7004633d4016830301f204ec0918c55029e32fc0b186590b7217b4013800319c905561c68cee8247029c07c8bc90bd217d4582819a800704ec614802319ea01446768cf3005a0c0c07c8bbf1782053c0aa8371197e058c32c862f0c5a17ac6ea80550006048c1fb8d77071a0cfc23b8d9703720674407402399e6008c09d83c7193a0bec6148cd502d21a02011ccd501c205a467980a7087e0144676802d060603e417d8c29009207941ce83550d6a31540328023179206542f3821b0db5079605380f900b31a642f5805880a333cc07c805119ea10fc66a83c7193a0bec61483191c0a17c409d85bd02e6076a028ccd5059e00b40288c9d05f60e3419d405199e600b40288c29079633bc197819280a303bc679844501f2014408987e882e70d541af808718a900b62da802d19da18d40b9838319e6091c21d83f701f230a418c85e70c020d240cd417399ea18d466a802d19da0f14677838719e205cc614831d0d060fdc5078191870233ca0b9c7f9020e03861e38c9c805b00b467781730b6a18d40168cef059e033c212838319e60c2c15483c9078630a40518cd5088a0e241c88a5d0f2229ec6788cf907820aec34e8d3909ea13dc6c98167018d02fe54384fd19f100b60228bbf178218f40168d7b1b5a118405f855b0b6900b601680e10036011431e82bf05e60fd407c80e903ca0e1c1c78b590fd900b6022863d057e0bcc01082e7071e33e40c5846d19ca0d540168c5506de0642173c1fd19ee35cc614832305c323b41ea88f0856b0f1c158c38d19e90aa61e582a9020e3272154c3cb1cc2327214bc44519a9077608381dc81f303e466a4255870233ba07cc0f7020a30a412a8c9d01f218ac63d426586be0b8212ac255020631ea12ac10504970bec614420186b20e720cac445020a065402a41c9827e0fdc5f68cbe83370e2467841938a0a33da0c8c50319e506262818cf882e70f1467a416f871633e205ec13b027e32fc05e840c82bf150446a410988b2020c5b083950a1d02de2a385c3137d02be2b08255015e03d2046c4b3011902c60af81cf1b6902be2ae881c814b119455884b91cd10236274855d0a8e160c5ee846105de0b9c29e80af0496127203dc84b1176034c3f2405b9bf61ffa01ac28d0dcd001e22d89e8800b14c457b84eb000e105c174800506de02d418a85050311))) (q (ReplayFast.packedGroup 6 0x28c6c885a507aa13f46c883df126a2ed41f0870d0bfe282c6c8893509ea2b3c519882b09aa095c5f2843481470f7404d80a3051a0f7c21585550b4a02ec38285ad1cfe287c5448b09150d02ee04d80a3051a0f7c32886a7164602ec3fe8aed09c2285c52d8a6501da255a05dc6a7164636f404d80a307be02ec086c3e1005902ee13087d71356268c2e5825d01da0f3449f88011be226a2051c4c90e1a17fc382831b07be0f541ee8a0b142e268452d8a650ffa03b42708956813702ec051809a817704dc6cc80bb022604dc0868e51145212dc6e883e1101104362bc87050e1a0aac2ff8a0b144d02ee05d80a3028502ee1ee80ba813704dc09d809b021a050e1ee8a14821b2c24086409b826e0f54236814309921c342ff83e10136282c5104143851a159c510413787be0f5454a411387be0f5454a848307aa0f84548854d103d026e548809b103d043608683dd14aa2ed43828651133e2bb4528410d87ba21ca060c66715e102662ad823c811f172425c842f04be358a03dc57b12b9016e2a286530b1206ac2fe8a9f03fd014603d80d501ae2112016c7e5005a0f643f7402d805a044c3f5846b00a239d43f640518aba2774086402d80a21fbc08987eb011e016c3f283bf0059016e08987eb00a21fbc3ed808f09ba06fa028c0990fbe1f6c08987eb0a82151c02d87e9083e172406087f10af2014472c87dd051a09ac3ea86bb17bd014606087f10af2016c3f485c90a8e1f6c08987eb0a821f6402884e50ca615d43ee8d87028e238411f40c180b61fa42e485470fb6044c3f580c102861f52060c05b0fd206ec3f3841f0ab217242a387db026e39643ee80c10fc904de04c820e80b704dc04c87df00b608743ec405b8132053c3ea87f10af21f7c08987eb0a8213746ef828b051a1f74117816d0fda073c22c805a829f044c3f584dd0fe215e404c87db1032083a09bc5470fb6044c3f585c3026e050e0a385650fba1f640288154826f1f6c08987eb0faa04dc3ee857f044a13743ed8d6d0fc904de04c843d02f604dc0a1857b0fd9050e04c87df0fb6044c3f585410de615dc31d84a3051611c436e805109de13b414082330fd904de08984dd0fd502660a787ef02861fc409b80990fb104de0a787ef02861fc40b187dd0a8e07a409b816a82c71f6c08987eb035e055627286528287053c3f781130fd605543ec805109ca1f6c258814282ab053c3f781370faa044c3f5854101da1f9c3f684d7096203bc3ee414f82261fac09b87ed09ae023c3ed88e1037d04de3ed81130fd61fb426b813700a2069c0a1c6530fb904de08987eb0fda11642bd82350946023c5aa87ee8247108423c4113822604763f783d90fc9044e08685c90fca0f5c46c80b0821b1fa41ea87e48213165410240e18a560382083c5cd05fd03e623086ea81df15f442440e58ac209f2070c5270341037626c852e8187090452140c181b60eb408c89811636367a05fc0d31c7102c617080b1017e1b0c3f040bf87b623b205dcd9901630f8c47b40058b160012051c17f1005027e06d8c4504ea06ac16783fc813b116c30f409b8972130204cc25909cd025e26c8b3c812b170c2ac846881170b945a9408797262ccc1ab848e810b137451a406f82322b846cf8a0902ce193c32b8d8d0cb6175c6a086e102960ed41db81d303aa01c40378dce80ef15245de407588a609ca030c5c71761017620f8e5880b3036c13a4055845e129a029c5430c6101461f887ea809313cc21184ed0211011e2798094808b1524086403b88460a2404180b1023900c603086448057023c1034027864e36b2012c0270fc600940a084dd0181009e0a080270486227410e87e309ba009401588a31132137401682d904060e940df8b7301b622c41348842805b137413b402b914209e4451402787be0502012c08f0281008e2e38c0c803f13d427989328007000c66a400f84e2079a001c027001e31540128003009221e2001c02b004e33cc22180a7004633c40b4806b000631ec07c80311cba19d470e813b027a32fc016801f19da00ac15f80e1004e003c62a801f19da010404281e9018635fc350802117c60984138818b1caa33aa018c02d071e0262016c03b19dd007e0128027001e31540158cf30886008c67880f9003e21e2012c02b004e33cc22180a7004633c40018c7b06060094676803105720d5c1ce86990cf22d12012c03b19de0c0c013800f18aa00ac679844302d2000c63d832918520094016813b0d6900ee1e2802a804b009402a8e2b026d00be2dd860c8053012418e809f1bda00a2015ccf5070633cc67a83910311003e0018c7b0286003a011c023071233d2011c387078a33ba007c0f9005e003c02380231852014c0f4805c804700bc0078cf30926064a007cce503e233cc04e800318f600ac03a85f71c22014467b802f004600ec022800f01f2017c181832919aa33bc222869505fa05a4180839119e901460118691005d01160178cf3000631ec01580f9008a0b0402c80511852067430a835503d201dc011804701160bcc23b833e80ef0e1c022405d83da397c675405199e6011401782c100a20d5401d82f3066a33dc27f816e80a333cc0228059013a000c63d802b01f201dc2fb85fb0c0616f402880dc80b30c2c1c38cee808b00bc679809d000631ec01580f919e20d6403b85f70c06) (q (ReplayFast.packedGroup 6 0x1ac03486f0814b01ac03487c9170a1f3a00ac2890a8e00542e18118802b001c03380650322005405282a1188e05cc0cd40a5832205dc00ac06700d21e743e288d11216137c2bc88610a8619da003c2890a8e00542e18119000e020c052806700d204c407c879b0ede05c43af40f980ce01ac2be80f90d9104c603380690f321db40b8875c81f315042ef80f91c761d6a07cc6ad0bfa177c2a084cf1c761daa052c00700ce01ac05287730f661d8426786630bbe1b243d440a5800e00540b58083014a019c03580691d42079c6604007802a05ac041806700d601a47508cc117162e340fa818b01f21cec00387a10f8204c442c418b82d600540c9808300ce01ac0348bfb03161ecc34987c6832701f421c84d28317020c2a0806700d601a45fd8ea1171a36845c28d8d0f561b243db418596fa019c03587bd0f461ebc2a186c91b1a368426c87ce82f7133c3b2416f8ece133c3ab4015810600540b787c5030a1e8a0b7c015010605bc3d8842d031505be035817b0f362d9c3d0401582d610740b7819300fa020c0338015032206540ce82a1198d0676033806907321e8c3b588610bfa1c347284195810606541cc819b8f460a343b541958512151c033806b00d2333466181f90716270c6698501198a15ac668419386fe202a0c8c06700d21dec3b384df03131bb43ab4015883a00543fd8021077238920b7c41d02d601f4041879d0f8a137c0b781890712134a0c4c7c50f02019c035806911a2218433085d50f0a1f020b7c78100ce01ac5c5841508260eec1dc8425004231e4468416b80ce01ac034816b0b860624096816f0f021f043e288d10f0a2cc4430416f825a020c0b9816e8317019c3ce87c10f8a279c3d8418982d6170c03381890f821f144e787b08313020c0b7817b030b019c03580650f7a1bf4372852482fb137c349417b80d6019437e81210d1a36343df417782de04b40b9c06700d6019403486fd0d1a196c0b987750f0e21843e7417380d6019437e868d0b7e196c26f806700d204842688c110ef105be033806b00d21dec3d187a10f0a2d9c369879b0bfa04b4430876a82d7054c144854702d605561b185a2803b00740b5828902a905ae2468a370b0a079c24681c100d601a45b68bd51c020e245ec401d8b9201ac034801d1b862f541bf838908a100760b3816b074600720b5c16b0eae08743a1416b82aa1b0c141816b0e72035c09f83ef0ed105ae38a821d0e25059e6cc873e82c73714246415586c6251a06ac06700ca1bd40a580d50fb5053e36486a50de9051e37a876282871b243d6413f8cbe133a09dc06b1a6904de44a86608263176c593412180d6019403486fd0e221e1208cc3631385028e05188be822714b40ff40fb8cd20812010c0211d26309a079ca1d053e1202077cd71044a235a076c01701d1031e4f58aab07ea393205dc6050a3a0a5205cc2f105ea010428c403192aa167401840b389ba0b7a015c3d9122213542bd802a8157158414f8dd907221202051ca0911a1026e256893480a7107c1d28248809f03ec016404b81ae09d2008c56d11a1003621585550af2014c26f83990146026c27a84f7009e03bc30d8b291b4216c46ca83d507c20f7414986a30bb605f442c80ab001a045c131813f01e602ec37e83a907620d0c008834c801b10ac02984df07321554051809b09ee15e4027861b1b2a0f841498da10cb616c42ed817d10b213d41ee85d70156012c59486a307aa03bc09d8261001a1bf41b3814b0686048415c8d8507a6031c1a683a90d42004600883470f4a181a006c42b00a6137c1cc85550146026c27b8579009e186c6ca83e10526368432d85b10bb605f442c84f507ba02ac0258b290d460a342ba813b04c201c40398be1001a02cc05c80bb0786031c35083811995031e1c08cae81770f4c15e8522817315e421583dd09ee13d42aa852104560f4c09088ef0c1d02ce1d9822d0171012e09d8261017601cc09f8ccf0d4232dc006c04b06ee190c00680b303b209ba05dc35506ce31c401486ab187502ae1aa813b04c20e0c1c4838d015604fc1b382cf0052048411386ab186d02ae05580bb0d4233343c78cc8817732cc3c78cac81570f2c1bb8cc9015604c2027c05309be0e6404d84f7087a155421580a30b4a02ec21d838307ee031c0be817707120e346028bf900d6013c15d8486818f02ec029838307322e9205dc05306aa137c1cc809b09ee13d42158c0f175210f41d3830302fa05dc1c0837f17fa302415d806b018d026e21585550135028e279809b8c62026c1c183911829026e60d8385181d014e02980a30136014c05d84dd0a9d02ee29c80ef0225026e05d85410856155426e863109e60f7c4f885790176150426e85890be610ac2aa863109e6186c146809b10020f5451880ed098a15b205dc0530a9e028e215855509aa13cc29c863080a7026c2d284e901460ba46c880bb09fa014c08c83e107aa04dc2a68828826f13d421584d5028610d208cc5a51b2213f417484e9085615e408c8df30e0a04dc26a85a70287354c60d413787aa2b2208cc5a51b220f544da4053814602ec04d8d910856155409b805302320c7c4e3828d09e6159c525405395ca2ad426a84f300a504de2d2843d0876026c0518d9109fa10ac2bc84f5176a306c3828d391b421a9c26a8b2302270f5455b40bb8136) (ReplayFast.packedGroup 6 0x178437a88be800300245be806700d601a400a86d10bbe01d4000801d001201ac0348b850f650006004802f002e17245be80150da2177c03a85db0da617f42f085d5000e058c0b3806700d201fc3bf886100021dbc3cd82810c3101fe0048b7d002a1b442ef80750b7e019c03584050a1a13546d04015801201ac03480150f0a01d6033806b080e1eda00ac06b00d2363400a878502be1f1a00ac6ad0bfa363400b85c9000e058c0b3806700d201d43c388610eea0a0430c87a1002a1eaa03ac06b00d21e12017c00700d601a401786a90baa1e14395402f8012001c393806700d6101a005c007005e1cbc39580070012002c393402f82ce0024033806b00ca00bc3de878b02fe0ebc239402f80122df4033806b005e1b5431085e11b1a1bfc3af85450b1213543db402f8012059c033806b00ca1d5c3bf86ff0d5a178400d400b80d62d9a004c00900ea002c3e283d50f5d002e01780090ef20a0400b800702c6002a03ac02f002e151c0038163037615642e1807f11a20a047318e5b053e08bc6ec812f081601d407980af092e0e8203fc02f00fe0d8c00b85c30a8e0a0437b8e6308123762017c009000e00bc39781bb0e520f54392402f805e019c03280a5037622fc046890a814b002403380650f5e029433185d7016f1bd43b240a5801205ea017c02f0daa188432d84cf07aa1d72017c00702ce019c032802f0e41023637784ce810315045ef407f87aa1db2017c757099e198c2eb801b8dea1df2004c009000e01ac034801b005e1cac09b807e805f019c0358069005e1b5431286210baa196c3c288610ee900be0b3806700d21d9c3c384d50311006e004802f003501fe003816700ce01a438f88610e4100be03580690f0a1b4c2fe800700ce01fc430802f0e3d01fe0b3816e805f01ac03487850da617f42f0801700ce019443088d10d861d5401681790119006e0b38009000e019c03280690e561dd43c388610cc6175c42b88008013005c0038163050201fc040801b00121f04005c41906c636a2004c579000e01ac03487850da61b442ea85e10bb6029438d800189aa002c004800100ce01ac032806906ca224437d82f9170a052c0a4839702f20b8c01780de814b005c003806700ca1c8c3ce86c30e2e05e4399808d81a6051200dc579011a1354090801b0e45023639587a10daa1b1c42c401b80d601a436a86250bc2175400d408180fe0a040b387870ef6059c00384d9002e058c035806500d21e1427981210da21e042ed85c908321bec5dc83950f06155422584590aa101fe2bc816700d601a403f878709aa1e142ea82f90ead01fe00b841b000e058c14084ed1b5201fc29b83b9011a1f0421585550101023603580690f0a16fc26a857903062e146d0828b0a862f8c57b87a880ff0a0403f85530e76144428480170836001c0b184ed1b5215e403580691ad6023203fc07f084a005c20d800702c60a042768da9000e02060358069016e2dac3c2407f802e106c0038163050213b46d4840f0102029403f80b78e561f040bf86d50c42178469c86b70b5a140c22340a58836001c0b18281002e13b46d4857900d2142428885530e76023427987fe811b005c003872b0f821b5404685e117be1f1a040c41b000e058c140801709da36a403580810b52060c39587c102fe19cc36a40818836103c00b800702c60a042768da900fe10ac3e0407f86a2106c035806909aa1e1469984f30b7e0a2c5f184ed010215e4032807f06fa0bbc29c8da080ff0e141528c52802f1f3400b81670f12001c396806b00d215ec26a807f0b6236842eb85bf0daa1e143e181bb0fa501fe2a28762803b135434940178f761eb4003872d00ce01940a3806700d618846c68142802b150c73b40078e7e059c00e8006801f157412d80cc800f003c00380e8801f003c00387470ece019c0348014801f003c0038017043a019c03487470e8a1d4c2aa87f2803713442858588802f003c003874108561e0410e874c801f3a8400740158eae1384376400f800e019c0358069001e078c660400f800e003c2e185810a8e05440a98154801f01ac032806903c6316a003c00700ca01ac00d800f042200546db8c3f002e0f1c636401b802e003c00a8007003601a4032818f1b6e30f462e838707a22e5a00dc017001e00541c58de50542046c00b8de5002a001c0338065189a313c62385ab0f8a109c3de4017802a003c00383891ade151c03580651692084409c80c91736006c29e806500d601a462d8391071a274c07e873a801f029433780a5001e09c45ae400f802e04a400380a50512151c4df8dcd001e254403f8108801f02dc1bf83f51b9a01ac03280690d362d1c62d8211059e077c00783850d9e318c637838318da16ac3e787970f9213544318459095e21c2052c00700d6019405280f904b6317a07cc01501f1029600a80a501f30b341a982cb1c4902960038065014a0054144806b00d2316c108827118c626640b08c51030a03e44088c6c81f3019c035806500d216ac637838518d6110c3ce87b102fa1f02052c0a5000e08440358065002a01a462d82710252266407c40fd8d5e073462b40f980d6019462880f5087630fc636882f01fa18ac61040a5802a36bc1a94015800e005420e82891bc5005600a856507ea14e4052801507ea03e403380690f8e1dd4436880081f3)))) (q (q (ReplayFast.packedGroup 6 0xa24552414f829e054421b844c82a311242f2414f886e323a004c56d141206ac00441398376003207dc13901f5042609c8108822704e4089403f827200fa0a5c13906e9031609c80c4829304e416341478272357a0a1c1390331043e09c810e827f04e40ac412f82720692090c139137d036609c8e3281a304e41de40cb82723552064c1391329030e09c86f6817f04e45bd409f82722dfa047c13903f501fe09c853c80eb27b4074406993aa2432033c8fd068a2492032c41b0019012e0b480c8801704e421085cd050a13b40058d55010619bc4658a37037a0812018c28900610036006813f1b32237a006c00d117900ee25580b0801b0874006891707aa2422006c8a500ca019c058803b0096003448e8e09095e13cc02484e311f5019e09f86130a960034144804b00ce0a2c146800f119d019e09f85c9001a00ec0338a9b0842012c2a285550d1d019e04184ed161a0e94523406588da00ea025c13f1242012c01dc13f0aba087401d86c300ce03cc05880650fee0fbc4b240658076019c09f800d0a0e1614361855d01e6019449080b100d201d41eb89f680eb13ac1448579051a016a034c4d500e9019e01d813f0d8620c41ed8ab2807700ec48b806701620f5c4844067827e153403383d51041019e1f68908807704fc033803b07ae2432033cad5124214fc03384d515bd019e2a28da11a7239fc56f40658b4a01fc09f402f872e02c2006c02b123e00bc361800c805f00bc016405d85b202c2017c02b005e0f94058800d123e152c03280f70286023c02e888910d6222c26e85410aa613d40338865051a1ae2033c91f00ba050c00680f707ca02c4032854b1116023c44484a50b9215e40a2887d08fa220202ec143001a0f94058854b00ca01744cb89c902f2154c27a86370d960a2c4c882810aba184c061805480bb050c00680f707ca02c404785c900ca10f402e806700d228e409084df13fa051454c40698286003407b83e50162017404780d30a8a01942bc806902f219c405b89fc80d30f9403285790162050c51c84b9013d017626e8139001a034c2e4890904ea366c034805d119d02de0bc863b105a35a2006c91702860034040c3d511b9003648b8081016e21744c8800d028d02de0408917109a051c0bf80b709aa200c50040b78a8a15e40bf812f119d020642681491242050c015814b117a15140408a3f12a602dc1458a3d0a8a135427985550d7102de117814302da032c51e81cf14721354279845911e9020648b88bd0a8a00ac0a4814b124215e4117817f010200bc05f828b05220a3c5d0816d022e073c06587b915d2135427988f51ac2117422f80d901a2087c05b40cb827208bc0b681df174235fc27582810b0a157402a82510186250c4fd8bdd0196281205fc17f054e19b469c84c8805f050c0174081914a05fc2a289210af208bc48c84dd02be020431d85bf0bc20a2c5d0816d022e35fc0e780bf1c522ba4419855d04b609420a5c14312b5027e0a18a3911ba027c622805903560b3c1268a188293245c2d2814787ba01920a2c13900b9050e6cc813f8056247a09dc049034d04e62cd8593089e211a04dc4a5013504de1df8d9a826700ac4bf4125824a24f2098c9ad159d04be146863a815f13d42a982310d722ccc318860b02ea25ac10a80ae8243203435d870c810f116404340478aa6011a08dc4f30d9a1c1c6f38e28823322fc33e88d0822b0f9c3a54109845e04ca083c4df167503f641281148173382c05c40fb858a26f207cc29b020d004600888be81e712e45b240e5805624d2046c1af0119037e22d88e881ab06cc0d440cd9bc217343a74005883e001402240ab8a92298a037c0ab03850006000806e8053000401440c9800219d205bc0011b9d02be0008db2815700042b740138002004a052c0010ae10256275800514910236272847080971694025407f8d86019403f83d7104101fe1f280648097242403284af07d201fc16c84dd1072012c41986c3122d01fe03f83db0fb501fe03283e90d8622fa03acab707b620ca035c4db044a2932032c02b00c901a647d82db12110196490891f007722f4032803a80cf2b742a58ad480cb019c2ac890901ae0fb448b854b16ca266c48d84a31232253426e824f012a233c2bf822500c9019e31a825b0059019623e8d6d11f61594426403b94b619fc36183d514d100be4ad88a4803b0c1c058401b81f63a0a00bc51b118d005644984f3112d002e04186b08013033c01d40078a861622000c02b0002059c3be81670002001c1ed8714800f059c00080170d861e041ea877c80030874398800b0012001c0b3806700d60194000875f0eae1c7445f875d075a05fc23940018036002c00b80010012059c00a802f01b6007409f876e805f1e9c485877d02761a9436a401d80ce01ac032814e8037000400b8009000e019c03587270e4a1b2435685fd099e1c7c00ac5c30155002e033806b002a18846c6865b0016005c00085c30ab200242a3800702c61d7c267876f0502363c3618e631cb6376407284530df203ca00ac015000e059c03380650e42006c3ab4015800e019c0328015003a052406a81790e31007639283db0e1d0056361801680170ebc20240018012001c033806b00ca00043de872f0f5e1b2435685e1016d00060058001005e002448587b100ce01ac03286c90d5a) (q (ReplayFast.packedGroup 6 0x378404582030b9e030c0458203025a0a0c04781f902b9023e09686848117022c33780bf011601dc0c0809509e6023c136819a811f025403b818108b215047408579075e15540f687051b7a1b8c11186168117213c03b8181011e022c05f85790a8238f2045c08f017e022c04a408f8252045c05f807703020a0c04781210b9e025414c80ed03ce04ea047c22f0852069c58886a90bbe17543858095048a38a44f985b281170d146e440778116027404a83f5011e0a0c03b84f3013a049203bc0f509d601dc1a285450af62b2c6d08d870b7e132c6a4851f039e205411c408b813a022c1418585040602bc5dc820b0b9d022e045812d1bc1022e04e800b1026002c1fa809d011602c406380d502b1031e1fa809d001602c42758b53037e039404a83af1bc2045c06f8114816314ac0588b910ac612f2058c1c901ce0252045c3f50116167c1fa800b01160e9c0a380e5016213ac14185851bc20a6411789fb02521ed406381b508ee0524049895502a5031e14183f509d63904345807d0409022e0a380e500160fd404e809509d639ac5a9808b096a06cc0da82cf042a04541a281551a5a04d406341598532276a0aac827025237820a3c48513c6381c58e8e22826b10b41cc817681cf0b3c08a80c7875e0d1406e868d1b1a08dc1ff40bf82ee0f540ba40b18b2e206a04ec0f5011e02fc04e81111b3a073c05884fb01c902c627785450aae025204ec28309d602741678425028e03d42a2809507ea04542bd8345141a183c485409d87ea0e2414184eb028e03d404a808f018e0d14275838d070602740728e4116a6084c0e48c391a4a02c469440c7850613ac0a380c6817f04b408f40af840604b414180af00fe003429b82cb017d0276278857b0e920272063c3f5022902fe27580210f2a0adc1e740af825a080c108403b87aa213a002c005007602ae1d1844c800b039404a845b018e01e40028425086e082c1d781bf12be01de0be81fb034d00ee07284bd0076002c12385cd015e04e42b080ab00ee3a2423f8135071602fa03bc0af015601e403b82470b9a112414282af0b6e0902055c07909d60a142b080770b02001400585cd01562cd422483f903ca11d414e40bf990e322c1fd8c76815f01e400284eb050a002c07282470b9a031c0df84fd183e02fc0ac8c8d037a02540738627042a34bc1a2817d034e38542a98257113d01e605784bb00f2062c1428155027e06fc27e8c1e831703940c0824701ea07344a640af8302070c03c81d701ca115c1238151015e04e406c83ad05ad02be0c581e90a82039415181250af202ba0ebc2470302039422b81c300f2060409581d701e9092e08b8210848f091c6cc8249802e0662123c5cd0842113a122c4f302f909066448503191908f6251861100f108de216842702ed08d610e813081630c240584233862602c2116c31d016108ae1f780b0844f0e6c058421f87ca02c210cc3dd016108561fb8352826b0fdc09a400d88220032108c4130019083e1a7800c841710cc006412d825a0032103c3b90019080e20e800c82b31064006414389aa3ac206ac0d502b103e607c814283c70a0c0f142018a821ba20fdc5430951063e1ea818e83e70fd40c041f18c2e27cc47241dd833a066c0c381f303b907b60be8e7f0129077608f8ba3037a0a2c0ee41e7895e02c20f2c339062202c2035c06b025504fe276813e83c708dc17641dd833a066c6ef8186805700ac41a40638056018a0edc02b140500560158014802f00ac00b40ef805603ba0ecc02b13110756015840083a700ac28b41cd805638ba0e5c02b140d07260158488838f00ac16a41c38056269a0e0c02b17ed05060158140837f00ac58141bd805637a20ddc02b13d506c60158750835300ac3e841a780562a520d2c02b12c5068601589b2833b00ac515419b80562a820ccc02b10a90656015888c832700ac42d4191805626720c7c02b1381062e015873c831300ac4b64185805626320bfc02b149d05f60158aae82f700ac509417780562bea0bac02b15a505ce01589f882e300ac3bb416f805621ba0b6c02b10d105ae01588d682cb00ac44b415180562412098c02b129504ae01588ae820300ac42f40f58056231a071c02b11cd0366015891281a300ac44340c7805602b400289ea815b00ac55540098aea36846c3865b0011029606b8d9a80ab00ac0d38629125d011614f80450b8a06ec11785610b022e8402a8d3701a20e8204ac02b1271023e01580c680ff04ac00640578b0a08bc03f401b816a006a027c29904fe0ab2022c5c5173900e60528640801710842e6878d001613ac02281cb01b2013c16e8647173e08640b280390c71013e2e6800b03960fd42108077008a13ac6cc804f1cd602b41058094809f002c21080450f1a054402b804e80c72b3c54a81310361002e005838308c5002e00583a31601013e31c86470f1a08640b2803980c60e441c28b00801718e412c84210f1a0a1c4aa80f50c7202c400585cd0c8e09140e3808f007212fc071804f005a24bc4828e35020103d66cc800b0f1a0a1c21085cd007e038c178888312aa00b401c84bf05aa03d4245416787ae02c20b1c5451b41058608b81cf0d25057e14081fe82b313ac140822f0366077c1a08e9081db16140aa80ed06c10556276841f017d014602888e082a730c419d80b082a3) (ReplayFast.packedGroup 6 0x8740714009945e008405c8141001203d2010c02102d500262bf800880430154031401780de17140a240118056028a006c001083e171404f80f909d201e2000c001087a00f408580ad001a366c000843d015a00342bf8017022a0e6451785a70d6601142128447004203446d0865b002204f458b828b0125011659a801080430f540004017800210f408586bf0023000421e811500420004006803d044a02b421e857f145e36846c68d71019e011c00b85251646045c0088792802f00342bf8a2f015a00042ba8d87007a15b40d580210732005c2bb85d50ba20112023c00d0afe28bc05680010aea361c01e856d035600841cc80170aee17542e888dd008b025406e8345059e0b6c59c80b1030100860008081001a00f411280ad0afe00841248d70804300041cc803d001a02b42bf843d145e368432d85770ba215840228021026e022c1b3811700da2c5c54b8816808b003451780010afe10f40228425020e02b401e8da10cb600840088117054a2c5a008c0ad002237fc10e8188808b02b400880010732003401e82250afe28bc2bb85d1008a35c40678047022e08441a189450df9011e006857f145e02b400085751b0e00f42b681ab1b42196c2b08b170dda205c0e7821d10ea0622022c0ad002200041cc800d007a10f42bf8a2f1b42196c2ba8d870ac215b40d58045022e2c5c3768817039e087443a81da808b15fc1088343026e183a01ec18f0001005e75380018002213c04a801703022764006815102720d142bf8e77172636342778046802f171400680ad0b02048c00b81a10156366a00bc5810b8a048c09c800d012a02b400b80e5145e03d423084eb0afe15dc36f85d1079e39ac167802f01b9005e09c8345001a15fc05684f1167217543cf8577020214344ff4001800207640068095015a011401e81a50f3e366c2e880cf02720d142a283af03a6259c08b80f100da005a01ec0450272171404a800d03a202b43cf85e30baa0a2c01e8d4900fd011611a819080030004427403d89de13c4044848080030254000809501ea00340e88247027228240d18655051617546f880e5093213bc6a481508003091c09c800d015a04c40d281b1011e28241a286550c9e00042ea8d8d0326132c14384210a3a101408b803c802f192c24f86fa801b00340b58061028100360b58005001a0254022813900ea005c3c940758502396c0e7811f022e003407a8545015a15ec09c85890be616c42ee81dd1ae2030c28f8b890f960d6c4478792808b03d42a2800d012a15ec056804500ea0d1405581dc80eb02b4140811f02c2396a022c00d0089011e2e2856105a611fa010c0cf017a00840e58d9b09c2137c26e81db03e60452011c80f032e21d2002c2810b0a366403a8de1053200142b1804701063a24011840308a60422023cd99033e011a002c9731b320014085408380de278c0fa81f701060334085408380de0a041598926808f0a040378047056604741ed80d8808f08bc07a80bf012a003427984d5008e020c0c084f300de37dc41e40838af215142758bcb1c8239ac2518b33059e089c0ca80591215011e04a806f05460a040f48047030213ac04a84d50a8a07fc0e78082808f039422d8553018e098408d809b0c12182c02384f9179a119c1048221031a1932061c0d111ba1dc4485406f824a01bc0c08095037606f411780c2818f1b6436b8dbd1a7207c2061c4590a820a042bb8da10baa34e42aa81f080df03d40068199012a06f406c80b90a8a169c3828da10b7e15d46c386c5045e0a0406d8d6d188a016411480a10a3e14540d58033059e07c47208bad02fe06a407281bf09462ce4248821b057201ba05cc4d5012902c639b80e4815f138404a8249024a13cc2c640ab834e036c0c3409d839e163204bc4250421020e07280830129023e21881408113157c072405b884602b4008c0d9040615f402d8a2f1b42363400880888117366c09b80cf128a2d8a044c7590129016e211815080230224210820308460044213819a8023137c2cb84250ac211ec1458a2f0842080c2be859d00c61684008842711a2016c45f40118afa16242f98da10cb6109c08c801103d604ca044c421046e080a041c1bf0aad01fe10e819c807b00f42108089183101562ca800d00a901f60068075028101de006812a80eb00344f2406380421614087800d02810086074800d801a0a0c03a8111039e398c0968117012a01dc0c0802109de367421284d700c501d6006811103be0a0c7318129045e158403b858509da020c211813f00ea0d8407d80b880c7371c4f081a6804301dc0c0883d0129003604a80f5001a04b41d7811700ee06042a08967004201dc0c084d7001a04b42be8818804305f412289c6801b2e8c337802100ee060404a845903761094006807f075214ec13d81cf00fa1b4403185df0eb2054203fc08b011e01dc0c0809508b206ec006807f03c603d40e7807d0b7e15f40b1408f88420a0c01e407f80ee00840dd8425051600340c0809508b208bc0a5827b01ca06fc0e7807d12f21b340ea860905ed0086337808b08420a0c0ae8dff019e00840368077038600340c0822f04f602540e7845900fa1b34368869f0bb62b1c4bd81a680fb133404b82448043022c03b80ab038d0036045842105060574045842100fa082c03f800d040e0082045c08b025a))) (q (q (ReplayFast.packedGroup 6 0xf6c021400380fa01140058395000601fc03a84a3006a17bc29c8455009d002e022807d0032000c00e802b006616542cb8035001a0cbc19386c10592006c27e80030372005c03f8555001610fc121802319d1003600b800d068601e2006c003003a00cc01a85ef003613f403f855507261094005c539003e18c2001c01b00fa01ec27e801d005600cc03e803500f6128c2cb8595002e01fc00d800d084a002c1cf8019087e000c36080270726083c1b68aef16c22492005c00d002e002c006801d00fa01ec00b803300fe006c1c3832f07020c9c00c843f004634446178d0500ce1922011c4f50181003600e803300fa00d4015801b006e00340258d1907060e2403d8023045e094c2c580c5009a2fec5f2807f0aaa18c2026c07d003a00ac2cb859500660dcc4ba82eb066a03f2025c07f00fa01ec00f4037803a00ac019807d006a16642c585950046305c384812f0225000e03e801d00660cbc03d802b0b16005c011800301c2300c0648057006e34241e58ca4806f0cd41978035087e22fc48588d100960efc09b8077010a00dc4e880ea80970f1467f400380fa00740198335065e008c001804d002e0bec02c88bf121601dc1df80d701b6341466b8d03042e029c025407799020f1463e4059888a10fc66e402380b2007401585990b2a00cc00b80810045016600e8033002e2c7401c8076809f15e4461892b011a22aa022c04500b200e4015804f00ed020601a807680ff006c00a407d802e01da03cc00b00f20e0c1bf8d0e80f3006c03b807b001601e403e83910712344203ec4fd1a3101e6281801880170f1403b807900320e0c0058d0880f700e402c400b870a3434106800b0a02342a005c337066230ac67f800b02d2336203cc077003614142818d0b1a1a00e427e407782ce08644854075803a00ca039c02d00e308ac012406f91fe06bc450406d804200b2000c65d029e0002007c00f0001003600682a080d700340db4065801a1f8a031c50700010186006889c80bf26c4000405b961a000202cc4c30001014e2b58000809f172400040478ad20002022c55b0001010e00688dc8083003446d403d801a22d201dc4b3000100e625b8000806b12e4000403386d60002015c34b0001008612d80008027184400040118022008400984d51109008600884dd09aa13844518ac307ea010a008c0010042242c008855d005300044ee85450af22c7c0a18910804b004c42540218032000412d810c802300441f080010032096c3ed40118002006445f825b0fb6004411588ba802300042e480990aba03cc11e85391182004446140198002006431a8e2d004213f468b40218002006431a80151c5a007a00ec55d0001006e31a80008033000400c855b100a0d2c2ca8599003a02d400d820500020064402801d0ab60d2c2ca85990036339c38182190485006e00d81b8803b000400c84c3185a08cc6838495000608b4680838f1a2e2014242802103fa18f46738041038a31846eb85e7166d006600e8019004a30b200cc01d0032017a00ecd07046630b400e8d731a0100961168dad1a0100860108c2d020a336a010ccdb01fe040c65182fb18fd005e3098000802b245400a83d51251005600080150d8600b200ac3db1229004e00980010d86242c10c80010d86242c12d854d1c5a2434487863509062452009c0130cba00b2009c02d043e000445d814f002626c447c4013801a034c46e81790a8a137c6cd8623029a01cc48a88cd114615e405b401189ba1152006cd990001002e0148cd88013007c04889368003000407a40058aee15d42e0869f0175000606c803b00120004009800502d5000600081bd00160024000800d009e278c12b81cf015e1fd2006c009048e0042000c0090026002c000800d107e059c0b940138016066405c857f044a35b406c400b8a8a00240058581000215842e381570196060404a845900d6002c01080008017004c004800b124d004e03e8013012a07042a280b9019e368432d8009050e02e406c812b02d6029464885e3023a045c145825707e6056a009c1c1002302e4077400981ea03640098a2f017202542bd80090b1217cc00083d502ce00540298010802b0024009816707aa213c0008017130a0092009c0e30172002401580d9007203d42a180950af616242fe85f300f61c1400a803309e6004a019caed02f5004e2a1857b0b1217cc06d823f0aee17542f08035051a0a3c0b88d6d00b208a4050858d0a3e00cc26582b90ae6004c30e864303de145437a81270c6100d62a186b90a2a35b200ac09502ca05b400a8187051a2a8c01a81830b66045c0328343012d00e6037814080570364022816b017200240158543012a01ec382803d01c6025405c8009005613cc2a182310d3e361c022828f01ea01bc02381170756087401c4055878208ec28f835c807300242bd80b90362064c0e9888f0d2e0f0411480a10b1a01c40f782d10071011e145800900de02e410e81d3013a3882022c0b9001200ac2a182311b0e01140b78aed0321011604a807b0e0a0a3401ec55511c900ae04a857b02ca001c2f9802b02f62bb407a402b82fe01bc01e4009801200040158124807b08740c2402b812a28bc071802b001202e40a884f30af2016c73b8d390cb616fc01e828d13961ae441185b306861454212824b14e900f603b816a8057) (ReplayFast.packedGroup 4 0x940248910802f003c00e800d006a13b401c80010012256400f802d0356035c1f68017028a057c04e8924802f003c01a8959003e00b41f680d7002e000400a802983c2016a003c90d07da017c491400595b6128c00080150af200a400f802d005607a40188553000a010447f8735120606b42bc8d9b16661ae42c680a90522260a002c0051122001c2ba8d71166624b42ea85f30d3e148402a403192560014480402b81ae00a647c890d010e2442006c00d00d6007c1ed802c801b00342bc8022801b003c251800d1176000401388c1040235d4461803900b9009e00a8adb001e00ec461855309ea326c01a84a30c622ccc2128395044e113445f400d801a008e0008014801b003c2518023001a007c01687f9007200a406b80b305850036011800f004e25640158039001a0a24210801d003603dc018803f04ce032c1158020805700a400f8513005900a64868201121d009e00f805112b21a5a011c5a5001e00d40118027003e01ca013c00f007600d403184fd00120ccc1098bba80470204007c01f001e00b2009c015100e00f2007c3db001e004c485402191f200bc014400f887a1972001c00f0005007e0108002803b014c001401b808e000a00cc22b0059002e10e800a8003000400640179b362342006c06d0005002e0018021005a)) (q (ReplayFast.packedGroup 3 0x230c003828b00260a04001400789ea154c26e8adb0d7100162d28579004e0006002806b000e003c006801f0002001400c8015005a2b6c01c80350bde00240d789d511560fb42a984f50052090a004c5d300c1001e0028001002a007c0168adb001a003c0038039006a01a4006806f12c215e400784a301ae00c423e8064800f001400f802d045601aa002c001002a003c00d8005000e059c47c84df005e004401083a6800f001400f802d000e0fd40384007800a003c2518167003a2432002c001002a007c0168adb001a003c2518039006a25640048005000e007400b85790a2a154c6b689330092214a00ec001002a) (ReplayFast.packedGroup 0 0x46000445d80051182003c0058899000600e40b340038b4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24084 : (runProg 6 (evenMask 217) (s24084,get4 s24084 0) p24084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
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
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24084 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4795 u90 90) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1126 u88 88),(R Z5562 u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2318 u46 46),Z6648,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385⟩,⟨⟨Z292,(R Z5013 u106 106),Z292,Z292⟩,⟨(R u126 Z1535 126),Z5696,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,(R Z7134 u28 28),Z2611,Z2611⟩,Z3645⟩,⟨⟨Z557,(R (R Z5143 u20 20) u84 84),Z557,Z557⟩,⟨(R (R Z1815 u67 67) u107 107),Z5862,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z7743 u28 28),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,Z3880⟩,⟨⟨Z777,Z5297,Z777,Z777⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6244,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u126 (R u121 Z3151 121) 126),Z4443⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4860 u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5598 u106 106),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u126 Z2390 126),Z6725,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z5062 u20 20) u84 84),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1603 u79 79) u87 87),Z5736,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2665,Z7236,Z2665,Z2665⟩,Z3713⟩,⟨⟨Z620,(R (R Z5171 u20 20) u84 84),Z620,Z620⟩,⟨(R u44 Z1836 44),Z5976,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2947 57),Z7798,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4071⟩,⟨⟨(R u65 Z851 65),(R (R Z5353 u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2058 103),(R Z6324 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z3209 126),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4900 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1369 91),Z5631,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2461 44),Z6912,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R Z5773 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z7337,Z2722,Z2722⟩,Z3782⟩,⟨⟨Z657,(R Z5197 u90 90),Z657,Z657⟩,⟨(R Z1870 u108 108),Z6052,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4187 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5380 u90 90) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),(R Z6412 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3263,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4966,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1447,(R Z5667 u106 106),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6996 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨Z467,(R (R Z5120 u20 20) u84 84),Z467,Z467⟩,⟨Z1734,Z5826,Z1734,Z1734⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7469 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3833⟩,⟨⟨(R Z704 u80 80),(R Z5264 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1945 u46 46),Z6148,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 (R u91 Z3057 91) 121),(R Z4291 u90 90)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5417 u90 90),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u44 (R u43 Z2249 43) 44),(R Z6548 u28 28),(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,Z3328,(R (R Z4756 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5573 u117 117),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2325,Z6661,Z2325,Z2325⟩,Z3405⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5030,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u126 Z1546 126),(R Z5703 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,Z7165,Z2620,Z2620⟩,Z3663⟩,⟨⟨Z580,(R (R (R Z5149 u20 20) u84 84) u106 106),Z580,Z580⟩,⟨Z1822,(R Z5871 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2933 57),(R Z7751 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3884⟩,⟨⟨Z783,(R Z5308 u117 117),Z783,Z783⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6268,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4463⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4864 u106 106) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),Z5603,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2404,(R Z6808 u28 28),Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z5067 u20 20) u84 84),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5743 u117 117),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u56 Z2671 56),Z7260,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3738⟩,⟨⟨Z631,(R (R Z5177 u20 20) u84 84),Z631,Z631⟩,⟨Z1848,Z5996,Z1848,Z1848⟩,⟨(R u121 Z2954 121),Z7818,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4095⟩,⟨⟨Z859,(R Z5358 u90 90),Z859,Z859⟩,⟨Z2083,(R Z6337 u80 80),Z2083,Z2083⟩,Z3230,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4909 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1376 91),Z5637,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2482,Z6926,Z2482,Z2482⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),(R (R Z5779 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z7378,Z2738,Z2738⟩,Z3801⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5204 u90 90) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1893 u39 39),Z6080,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 (R u121 Z2996 121) 126),Z4211⟩,⟨⟨(R Z943 u27 27),(R Z5392 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 (R u43 Z2197 43) 44),Z6432,(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,(R u126 Z3302 126),Z4691⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4977,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1469 u30 30),Z5680,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),Z7020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5126 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1750,(R Z5833 u117 117),Z1750,Z1750⟩,⟨(R u126 Z2815 126),(R Z7530 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3859⟩,⟨⟨(R u7 Z714 7),(R Z5271 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1951,(R Z6176 u80 80),Z1951,Z1951⟩,Z3106,Z4375⟩,⟨⟨Z1076,(R Z5522 u106 106),Z1076,Z1076⟩,⟨(R u44 Z2253 44),Z6576,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3352,(R (R Z4761 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4839 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z5583 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2344,Z6680,Z2344,Z2344⟩,Z3424⟩,⟨⟨(R u7 Z311 7),Z5050,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1563,(R Z5711 u106 106),Z1563,Z1563⟩,⟨Z2635,Z7179,Z2635,Z2635⟩,Z3677⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u44 Z1826 44),Z5918,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2939 57),(R Z7758 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5332 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6276,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u126 Z3199 126),Z4487⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5613 u106 106) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2425 u39 39),Z6856,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3472⟩,⟨⟨(R u1 Z398 1),(R (R Z5072 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5761 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u56 Z2683 56),Z7276,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3756⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5182 u20 20) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1856,Z6020,Z1856,Z1856⟩,(R u121 Z2958 121),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z5369 u90 90) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6356,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R Z3234 u64 64),Z4623⟩⟩,⟨⟨⟨Z141,(R (R Z4915 u20 20) u84 84),Z141,Z141⟩,⟨(R u91 Z1390 91),(R Z5653 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2504 u80 80),(R Z6940 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3564⟩,⟨⟨Z446,(R (R Z5108 u20 20) u84 84),Z446,Z446⟩,⟨Z1717,(R (R Z5785 u106 106) u117 117),Z1717,Z1717⟩,⟨Z2744,Z7390,Z2744,Z2744⟩,Z3808⟩,⟨⟨Z686,Z5235,Z686,Z686⟩,⟨Z1902,Z6104,Z1902,Z1902⟩,(R u57 (R u43 Z3021 43) 57),Z4245⟩,⟨⟨Z1032,(R (R Z5399 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u43 Z2207 43),Z6460,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3317,Z4729⟩⟩,⟨⟨⟨Z265,Z4990,Z265,Z265⟩,⟨Z1487,Z5686,Z1487,Z1487⟩,⟨Z2582,Z7028,Z2582,Z2582⟩,Z3616⟩,⟨⟨(R Z514 u27 27),(R (R Z5131 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1759 u106 106),(R Z5843 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2826 56),(R Z7591 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3868⟩,⟨⟨(R u7 Z722 7),Z5285,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1969,Z6208,Z1969,Z1969⟩,(R Z3120 u108 108),Z4393⟩,⟨⟨(R u24 Z1088 24),Z5531,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u44 Z2258 44),Z6596,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3359,(R (R Z4767 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4845 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),Z5590,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),Z6704,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1580 91),Z5726,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2657,(R Z7197 u80 80),Z2657,Z2657⟩,Z3691⟩,⟨⟨Z609,(R (R Z5166 u20 20) u84 84),Z609,Z609⟩,⟨Z1831,Z5960,Z1831,Z1831⟩,⟨(R u57 Z2943 57),(R Z7767 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5345 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 Z2044 56),(R Z6296 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3203 126),(R Z4515 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4887,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5626,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u103 Z2441 103),Z6869,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3500⟩,⟨⟨Z410,(R (R (R Z5077 u20 20) u84 84) u90 90),Z410,Z410⟩,⟨(R u1 Z1666 1),(R Z5766 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2706,Z7285,Z2706,Z2706⟩,Z3775⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1865 u108 108),Z6039,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2962 121),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6392,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3258,Z4641⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4933 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u91 Z1427 91),Z5661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2512 57),Z6975,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨Z457,(R (R Z5114 u20 20) u84 84),Z457,Z457⟩,⟨Z1726,Z5821,Z1726,Z1726⟩,⟨(R u62 Z2780 62),(R (R Z7446 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩,⟨⟨(R Z700 u80 80),Z5252,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1928,Z6120,Z1928,Z1928⟩,(R u121 Z3045 121),(R Z4265 u90 90)⟩,⟨⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨(R u44 (R u43 Z2245 43) 44),Z6484,(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,Z3322,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,Z4996,Z270,Z270⟩,⟨Z1497,Z5691,Z1497,Z1497⟩,⟨Z2605,(R Z7080 u80 80),Z2605,Z2605⟩,Z3635⟩,⟨⟨Z547,(R (R (R Z5138 u20 20) u84 84) u106 106),Z547,Z547⟩,⟨(R Z1764 u106 106),(R Z5849 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2836,(R Z7596 u28 28),Z2836,Z2836⟩,Z3876⟩,⟨⟨Z770,Z5291,Z770,Z770⟩,⟨Z1974,Z6228,Z1974,Z1974⟩,(R u62 (R u57 Z3125 57) 62),Z4419⟩,⟨⟨Z1112,(R Z5549 u106 106),Z1112,Z1112⟩,⟨Z2308,Z6633,Z2308,Z2308⟩,Z3376,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,Z5565,Z1127,Z1127⟩,⟨(R Z2319 u46 46),Z6652,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3386⟩,⟨⟨Z293,(R Z5014 u106 106),Z293,Z293⟩,⟨(R u126 Z1536 126),(R Z5698 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2612,Z7153,Z2612,Z2612⟩,Z3649⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1818,(R Z5864 u117 117),Z1818,Z1818⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7745 u28 28),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,Z3881⟩,⟨⟨Z779,(R Z5299 u117 117),Z779,Z779⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6247,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u126 (R u121 Z3156 121) 126),Z4447⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z5600,Z1235,Z1235⟩,⟨(R u126 Z2394 126),Z6746,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3454⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨Z2666,(R Z7252 u28 28),Z2666,Z2666⟩,Z3718⟩,⟨⟨Z621,(R (R Z5172 u20 20) u84 84),Z621,Z621⟩,⟨(R u44 Z1838 44),Z5980,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2948 57),Z7801,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4079⟩,⟨⟨(R u65 Z853 65),(R Z5355 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 Z2061 103),(R Z6328 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u126 Z3210 126),Z4551⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4904 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1372 91),Z5633,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2463,Z6915,Z2463,Z2463⟩,Z3524⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R (R Z5775 u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2729,Z7338,Z2729,Z2729⟩,Z3783⟩,⟨⟨Z663,(R (R Z5198 u90 90) u106 106),Z663,Z663⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,(R u62 (R u57 Z2971 57) 62),(R Z4191 u90 90)⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5381 u90 90) u106 106),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u44 (R u43 Z2191 43) 44),Z6416,(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,(R u126 Z3291 126),Z4667⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z4968,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1459,(R (R Z5668 u106 106) u117 117),Z1459,Z1459⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3595⟩,⟨⟨Z477,(R (R Z5121 u20 20) u84 84),Z477,Z477⟩,⟨Z1736,Z5827,Z1736,Z1736⟩,⟨(R u62 Z2789 62),(R Z7472 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩,⟨⟨(R u7 Z707 7),Z5266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1948 u46 46),Z6152,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4307 u90 90)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5513,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z6560 u28 28),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,Z3335,(R (R Z4757 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4828 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5577 u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2334,Z6664,Z2334,Z2334⟩,Z3415⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5031,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1553,(R Z5704 u117 117),Z1553,Z1553⟩,⟨Z2623,Z7170,Z2623,Z2623⟩,Z3670⟩,⟨⟨Z586,(R (R (R Z5150 u20 20) u84 84) u106 106),Z586,Z586⟩,⟨(R u44 Z1823 44),Z5878,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2935 57),(R Z7752 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3885⟩,⟨⟨Z811,(R Z5309 u117 117),Z811,Z811⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6269,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u126 Z3195 126),Z4467⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4866 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1253 57),Z5606,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2407 43),(R Z6841 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3469⟩,⟨⟨Z387,(R (R Z5068 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1654 u88 88),(R Z5748 u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2672 56),Z7270,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3739⟩,⟨⟨Z632,(R (R Z5178 u20 20) u84 84),Z632,Z632⟩,⟨Z1850,Z6004,Z1850,Z1850⟩,⟨(R u121 Z2955 121),Z7825,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4107 u117 117)⟩,⟨⟨Z864,(R Z5361 u90 90),Z864,Z864⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6340 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3231,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1381 91),(R Z5643 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2501 u108 108),Z6927,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R (R Z5103 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),(R Z5781 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2740,Z7380,Z2740,Z2740⟩,Z3803⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5206 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1894 u39 39),Z6084,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3018,Z4223⟩,⟨⟨(R u91 Z958 91),(R (R Z5393 u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 (R u43 Z2198 43) 44),Z6440,(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,(R u126 Z3303 126),Z4707⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4983,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1470 u30 30),Z5681,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2556 u117 117),Z7022,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3613⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5127 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1751,(R Z5834 u117 117),Z1751,Z1751⟩,⟨(R u126 Z2816 126),(R Z7568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R (R Z5273 u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,Z3115,Z4379⟩,⟨⟨(R u24 Z1077 24),Z5524,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u44 Z2254 44),Z6580,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3353,(R (R Z4762 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z5586,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2345,Z6684,Z2345,Z2345⟩,Z3425⟩,⟨⟨(R u7 Z314 7),(R Z5052 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1569,(R (R Z5713 u106 106) u117 117),Z1569,Z1569⟩,⟨Z2646,Z7183,Z2646,Z2646⟩,Z3679⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u44 Z1827 44),Z5926,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2940 57),(R Z7760 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3983⟩,⟨⟨(R u1 Z828 1),(R Z5340 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u103 Z2024 103),Z6284,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u126 Z3200 126),Z4489⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4879 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5615 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u103 Z2429 103),Z6858,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3475⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5762 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2694,Z7278,Z2694,Z2694⟩,Z3759⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1857,Z6024,Z1857,Z1857⟩,(R u121 Z2959 121),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z897,(R Z5371 u90 90),Z897,Z897⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6368,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R Z3235 u64 64),Z4627⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4916 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u91 Z1391 91),Z5656,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6945 u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3566⟩,⟨⟨Z452,(R (R Z5109 u20 20) u84 84),Z452,Z452⟩,⟨Z1718,(R Z5788 u106 106),Z1718,Z1718⟩,⟨Z2772,Z7391,Z2772,Z2772⟩,Z3809⟩,⟨⟨Z687,Z5239,Z687,Z687⟩,⟨(R (R Z1922 u69 69) u117 117),Z6108,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z3029 57),Z4251⟩,⟨⟨Z1038,(R Z5401 u90 90),Z1038,Z1038⟩,⟨(R u43 Z2215 43),Z6468,(R u43 Z2215 43),(R u43 Z2215 43)⟩,Z3318,Z4731⟩⟩,⟨⟨⟨Z267,Z4991,Z267,Z267⟩,⟨Z1490,Z5687,Z1490,Z1490⟩,⟨Z2586,Z7048,Z2586,Z2586⟩,Z3618⟩,⟨⟨(R u91 Z522 91),(R (R Z5132 u20 20) u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1760 u106 106),Z5845,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2827 56),(R Z7592 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3873⟩,⟨⟨(R u7 Z723 7),Z5287,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1971,Z6212,Z1971,Z1971⟩,(R Z3121 u108 108),Z4399⟩,⟨⟨(R Z1101 u30 30),Z5534,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2261 44),Z6600,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3372,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5591,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u126 Z2382 126),Z6705,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z5059 u20 20) u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1583,(R Z5728 u117 117),Z1583,Z1583⟩,⟨Z2660,(R Z7200 u80 80),Z2660,Z2660⟩,Z3696⟩,⟨⟨Z612,(R (R Z5167 u20 20) u84 84),Z612,Z612⟩,⟨(R u44 Z1832 44),Z5964,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2944 57),Z7777,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5348 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u56 Z2047 56),(R Z6300 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3205 126),Z4523⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4888,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5627,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6875,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3501⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),(R Z5768 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7290,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3776⟩,⟨⟨Z652,(R (R (R Z5189 u20 20) u84 84) u117 117),Z652,Z652⟩,⟨(R Z1866 u108 108),Z6040,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2963 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5376 u90 90) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z6400,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3259,Z4643⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4935,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u91 Z1430 91),(R Z5664 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩,⟨⟨Z459,(R (R Z5116 u20 20) u84 84),Z459,Z459⟩,⟨Z1729,Z5822,Z1729,Z1729⟩,⟨(R u62 Z2781 62),(R (R Z7448 u28 28) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3828⟩,⟨⟨(R Z701 u80 80),(R Z5258 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,(R u121 Z3046 121),(R Z4271 u90 90)⟩,⟨⟨Z1047,(R Z5407 u90 90),Z1047,Z1047⟩,⟨(R u44 (R u43 Z2246 43) 44),Z6492,(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,Z3323,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z271,(R Z5002 u106 106),Z271,Z271⟩,⟨Z1498,Z5692,Z1498,Z1498⟩,⟨Z2607,(R Z7097 u28 28),Z2607,Z2607⟩,Z3641⟩,⟨⟨Z548,(R (R Z5140 u20 20) u84 84),Z548,Z548⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u103 Z2868 103),Z7671,(R u103 Z2868 103),(R u103 Z2868 103)⟩,Z3877⟩,⟨⟨Z771,Z5293,Z771,Z771⟩,⟨Z1975,Z6232,Z1975,Z1975⟩,(R u62 (R u57 Z3129 57) 62),Z4427⟩,⟨⟨Z1119,Z5559,Z1119,Z1119⟩,⟨Z2310,Z6636,Z2310,Z2310⟩,Z3380,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4816 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u88 88),(R Z5568 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2320 u46 46),Z6653,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3388⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5017 u106 106) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1541 126),Z5700,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z7156,Z2613,Z2613⟩,Z3651⟩,⟨⟨(R u44 Z564 44),(R (R Z5146 u20 20) u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1819,(R Z5865 u117 117),Z1819,Z1819⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z7747 u28 28),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,Z3882⟩,⟨⟨Z780,Z5301,Z780,Z780⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6248,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4862 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z6762,Z2401,Z2401⟩,Z3455⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z5065 u20 20) u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u24 Z1614 24),(R Z5739 u117 117),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u56 Z2667 56),(R Z7254 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3733⟩,⟨⟨Z623,(R (R (R Z5174 u20 20) u84 84) u117 117),Z623,Z623⟩,⟨Z1845,Z5984,Z1845,Z1845⟩,⟨(R u121 Z2950 121),Z7803,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5356 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2067,(R Z6329 u80 80),Z2067,Z2067⟩,Z3211,(R Z4557 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1373 91),(R Z5634 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2472 44),Z6920,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),(R Z5777 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,(R Z7357 u28 28),Z2731,Z2731⟩,Z3786⟩,⟨⟨(R Z673 u30 30),(R Z5200 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1879,Z6068,Z1879,Z1879⟩,(R u62 (R u57 Z2972 57) 62),Z4199⟩,⟨⟨(R Z940 u20 20),(R Z5390 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 (R u43 Z2194 43) 44),Z6424,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,(R u126 Z3293 126),Z4671⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4971,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1461,(R Z5670 u106 106),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z7016,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3596⟩,⟨⟨(R Z488 u106 106),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1741,(R Z5828 u117 117),Z1741,Z1741⟩,⟨(R u62 Z2790 62),(R Z7491 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩,⟨⟨(R u7 Z710 7),(R Z5269 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1949 u46 46),Z6168,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3071,(R Z4311 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5517 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z6565 u28 28),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,Z3341,(R (R (R Z4758 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4836,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z5580,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2336,Z6672,Z2336,Z2336⟩,Z3420⟩,⟨⟨(R Z298 u69 69),Z5040,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1557,Z5707,Z1557,Z1557⟩,⟨Z2632,Z7172,Z2632,Z2632⟩,Z3671⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1824,Z5898,Z1824,Z1824⟩,⟨(R u57 Z2936 57),(R Z7753 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),Z5312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6271,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u126 Z3197 126),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4867 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1254 57),(R Z5610 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2413 43),(R Z6843 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1655 u80 80),(R Z5749 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2677 56),Z7273,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3741⟩,⟨⟨Z635,(R (R (R Z5179 u20 20) u84 84) u117 117),Z635,Z635⟩,⟨Z1851,Z6008,Z1851,Z1851⟩,⟨(R u121 Z2956 121),Z7840,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4115⟩,⟨⟨Z873,(R (R Z5363 u90 90) u106 106),Z873,Z873⟩,⟨(R u57 Z2089 57),(R Z6348 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3232 u64 64),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4913 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1384 91),(R Z5649 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6929,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3547⟩,⟨⟨Z436,(R (R (R Z5105 u20 20) u84 84) u106 106),Z436,Z436⟩,⟨(R u65 Z1704 65),(R Z5782 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2741,Z7383,Z2741,Z2741⟩,Z3805⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5222,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1897 u39 39),Z6092,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u57 Z3019 57),Z4227⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5395 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u43 Z2200 43),Z6448,(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R u126 Z3306 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4987 u117 117),Z247,Z247⟩,⟨(R Z1471 u30 30),(R Z5683 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,Z7024,Z2560,Z2560⟩,Z3614⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨(R u126 Z2818 126),(R Z7589 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5275 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,(R Z3118 u108 108),(R Z4383 u106 106)⟩,⟨⟨(R u24 Z1079 24),Z5525,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u44 Z2255 44),Z6584,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3355,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z5587,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2346,Z6685,Z2346,Z2346⟩,Z3427⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5053 u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1574 u27 27),(R Z5715 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2649,Z7186,Z2649,Z2649⟩,Z3689⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1828,Z5942,Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z7761 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3999⟩,⟨⟨(R u1 Z830 1),(R (R Z5342 u90 90) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2030,Z6288,Z2030,Z2030⟩,(R u126 Z3201 126),Z4491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z5616 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2430,Z6861,Z2430,Z2430⟩,Z3491⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1659,(R Z5763 u106 106),Z1659,Z1659⟩,⟨Z2695,Z7281,Z2695,Z2695⟩,Z3763⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5185 u20 20) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1860,Z6028,Z1860,Z1860⟩,(R u121 Z2960 121),(R (R Z4145 u20 20) u84 84)⟩,⟨⟨Z909,(R Z5372 u90 90),Z909,Z909⟩,⟨(R u57 Z2100 57),Z6380,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3244,Z4631⟩⟩,⟨⟨⟨Z163,(R (R Z4919 u20 20) u84 84),Z163,Z163⟩,⟨(R u91 Z1393 91),Z5658,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6961 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3568⟩,⟨⟨Z453,(R (R (R Z5111 u20 20) u84 84) u117 117),Z453,Z453⟩,⟨Z1723,Z5817,Z1723,Z1723⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7413 u28 28) u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3823⟩,⟨⟨Z695,Z5247,Z695,Z695⟩,⟨Z1924,(R Z6112 u80 80),Z1924,Z1924⟩,(R u57 (R u43 Z3030 43) 57),(R Z4259 u90 90)⟩,⟨⟨Z1041,(R Z5402 u90 90),Z1041,Z1041⟩,⟨(R u44 (R u43 Z2243 43) 44),Z6472,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,Z3319,(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,Z4994,Z268,Z268⟩,⟨Z1495,Z5688,Z1495,Z1495⟩,⟨Z2596,Z7051,Z2596,Z2596⟩,Z3619⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨(R Z1762 u106 106),Z5846,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2830 56),(R Z7594 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3874⟩,⟨⟨(R u7 Z725 7),(R Z5288 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1972,Z6216,Z1972,Z1972⟩,(R Z3123 u108 108),(R Z4407 u117 117)⟩,⟨⟨Z1108,Z5541,Z1108,Z1108⟩,⟨(R u44 Z2262 44),Z6628,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3373,(R Z4774 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5592,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u126 Z2384 126),Z6708,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3446⟩,⟨⟨(R u7 Z338 7),(R (R Z5060 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1586 91),Z5732,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2661,(R Z7217 u28 28),Z2661,Z2661⟩,Z3707⟩,⟨⟨Z615,(R (R (R Z5168 u20 20) u84 84) u117 117),Z615,Z615⟩,⟨(R u44 Z1833 44),Z5968,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2945 57),Z7780,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5350 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2052 u39 39),(R Z6304 u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u126 Z3207 126),Z4527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4896,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u28 28),(R Z5628 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1675 1),(R (R Z5770 u106 106) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7298 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3778⟩,⟨⟨Z653,(R (R Z5192 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1868 u108 108),(R Z6044 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z2964 121),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5377 u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6404,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3260,Z4647⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4944 u90 90),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1439,(R Z5665 u106 106),Z1439,Z1439⟩,⟨(R u57 Z2524 57),Z6979,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3591⟩,⟨⟨Z462,(R (R (R Z5117 u20 20) u84 84) u106 106),Z462,Z462⟩,⟨Z1730,Z5823,Z1730,Z1730⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7450 u28 28) u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3829⟩,⟨⟨(R Z702 u80 80),Z5261,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1936,Z6136,Z1936,Z1936⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z1049,(R (R Z5413 u90 90) u117 117),Z1049,Z1049⟩,⟨(R u44 (R u43 Z2247 43) 44),(R Z6536 u28 28),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,Z3325,(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5004,Z290,Z290⟩,⟨Z1499,Z5693,Z1499,Z1499⟩,⟨Z2608,(R Z7130 u28 28),Z2608,Z2608⟩,Z3642⟩,⟨⟨Z551,(R (R Z5141 u20 20) u84 84),Z551,Z551⟩,⟨(R Z1788 u39 39),Z5855,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z7673,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,Z3878⟩,⟨⟨Z773,(R Z5294 u117 117),Z773,Z773⟩,⟨Z1976,(R Z6236 u80 80),Z1976,Z1976⟩,(R u62 (R u57 Z3130 57) 62),(R Z4431 u106 106)⟩,⟨⟨Z1121,Z5560,Z1121,Z1121⟩,⟨Z2313,Z6641,Z2313,Z2313⟩,Z3382,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5570,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2321,Z6656,Z2321,Z2321⟩,Z3390⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5019 u106 106),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u126 Z1542 126),Z5701,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2619,Z7161,Z2619,Z2619⟩,Z3661⟩,⟨⟨Z574,(R (R Z5147 u20 20) u84 84),Z574,Z574⟩,⟨(R u44 Z1820 44),Z5868,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7749 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3883⟩,⟨⟨Z782,(R Z5303 u117 117),Z782,Z782⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6260,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u62 Z3181 62),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4863 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),Z5602,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2402 43),(R Z6791 u80 80),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R (R Z5066 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z7255 u28 28),Z2668,Z2668⟩,Z3735⟩,⟨⟨Z625,(R (R Z5176 u20 20) u84 84),Z625,Z625⟩,⟨Z1847,(R Z5992 u28 28),Z1847,Z1847⟩,⟨(R u121 Z2951 121),Z7810,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4091⟩,⟨⟨(R u65 Z856 65),(R Z5357 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6332 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3229,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4908 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1375 91),Z5636,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6923,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z5778 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z7365,Z2735,Z2735⟩,Z3787⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5201 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,(R u126 (R u121 Z2992 121) 126),Z4203⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5391 u90 90),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z6428,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,(R u126 Z3294 126),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1464,(R Z5671 u106 106),Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z5125 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1744,Z5831,Z1744,Z1744⟩,⟨(R u62 Z2792 62),(R Z7526 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩,⟨⟨(R u7 Z713 7),(R Z5270 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1950 u46 46),Z6172,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R Z3093 u28 28) u64 64),Z4371⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5520,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u44 (R u43 Z2252 43) 44),(R Z6568 u28 28),(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,Z3351,(R (R Z4760 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z5582 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2342,Z6677,Z2342,Z2342⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R Z5047 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1562,(R Z5710 u106 106),Z1562,Z1562⟩,⟨Z2633,(R Z7173 u80 80),Z2633,Z2633⟩,Z3675⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1825,Z5906,Z1825,Z1825⟩,⟨(R u57 Z2938 57),(R Z7756 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3975⟩,⟨⟨(R u1 Z817 1),(R Z5328 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6272,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u126 Z3198 126),(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5612 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2417,(R Z6847 u28 28),Z2417,Z2417⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R (R Z5071 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5752,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u56 Z2678 56),Z7275,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3754⟩,⟨⟨Z644,(R (R Z5181 u20 20) u84 84),Z644,Z644⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨(R u121 Z2957 121),Z7842,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4119⟩,⟨⟨Z882,(R Z5366 u90 90),Z882,Z882⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6352,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R Z3233 u64 64),(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4914 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1389 91),Z5652,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6931,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3563⟩,⟨⟨Z440,(R (R Z5107 u20 20) u84 84),Z440,Z440⟩,⟨Z1712,(R (R Z5784 u106 106) u117 117),Z1712,Z1712⟩,⟨Z2743,Z7389,Z2743,Z2743⟩,Z3806⟩,⟨⟨Z683,Z5227,Z683,Z683⟩,⟨(R u103 Z1899 103),Z6100,(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u57 Z3020 57),Z4231⟩,⟨⟨Z1023,(R Z5396 u90 90),Z1023,Z1023⟩,⟨(R u43 Z2206 43),(R Z6456 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,(R Z3315 u120 120),(R Z4719 u117 117)⟩⟩,⟨⟨⟨Z262,Z4989,Z262,Z262⟩,⟨(R Z1472 u30 30),Z5685,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,Z7026,Z2581,Z2581⟩,Z3615⟩,⟨⟨Z493,(R (R Z5130 u20 20) u84 84),Z493,Z493⟩,⟨Z1757,Z5842,Z1757,Z1757⟩,⟨Z2825,(R Z7590 u28 28),Z2825,Z2825⟩,Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5276 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,Z3119,Z4391⟩,⟨⟨Z1082,Z5530,Z1082,Z1082⟩,⟨(R u44 Z2257 44),Z6592,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3357,(R (R Z4766 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R Z5588 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2347,Z6688,Z2347,Z2347⟩,Z3428⟩,⟨⟨(R u7 Z335 7),Z5056,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1579 u27 27),(R Z5716 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2652,(R Z7193 u80 80),Z2652,Z2652⟩,Z3690⟩,⟨⟨Z599,(R (R Z5165 u20 20) u84 84),Z599,Z599⟩,⟨(R u44 Z1829 44),Z5956,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2942 57),(R Z7762 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4007⟩,⟨⟨(R u65 Z840 65),(R Z5344 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z2042 56),Z6292,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3202 126),Z4511⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z5625,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2435 103),Z6864,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3498⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1663 1),(R (R Z5764 u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,Z7284,Z2700,Z2700⟩,Z3764⟩,⟨⟨(R Z650 u69 69),(R (R Z5186 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1863,Z6032,Z1863,Z1863⟩,(R u121 Z2961 121),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),Z6384,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3257,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4924,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u91 Z1426 91),(R Z5659 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨Z456,(R (R Z5113 u20 20) u84 84),Z456,Z456⟩,⟨Z1724,(R Z5819 u117 117),Z1724,Z1724⟩,⟨(R u62 Z2777 62),(R (R Z7445 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3826⟩,⟨⟨(R Z699 u80 80),(R Z5248 u106 106),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1925,Z6114,Z1925,Z1925⟩,(R u57 (R u43 Z3032 43) 57),(R Z4263 u90 90)⟩,⟨⟨Z1044,(R (R Z5404 u90 90) u117 117),Z1044,Z1044⟩,⟨(R u44 (R u43 Z2244 43) 44),Z6476,(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,Z3321,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z269,Z4995,Z269,Z269⟩,⟨Z1496,(R Z5689 u117 117),Z1496,Z1496⟩,⟨Z2602,Z7066,Z2602,Z2602⟩,Z3620⟩,⟨⟨Z546,(R (R Z5136 u20 20) u84 84),Z546,Z546⟩,⟨(R Z1763 u106 106),(R Z5848 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2834 56),(R Z7595 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3875⟩,⟨⟨Z762,Z5290,Z762,Z762⟩,⟨Z1973,Z6224,Z1973,Z1973⟩,Z3124,Z4413⟩,⟨⟨Z1109,(R Z5543 u106 106),Z1109,Z1109⟩,⟨Z2295,Z6632,Z2295,Z2295⟩,Z3375,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4849 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5594 u117 117),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u126 Z2388 126),Z6712,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3447⟩,⟨⟨(R u7 Z339 7),(R (R Z5061 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1592 91),(R Z5734 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2663,Z7233,Z2663,Z2663⟩,Z3710⟩,⟨⟨Z618,(R (R Z5170 u20 20) u84 84),Z618,Z618⟩,⟨(R u44 Z1835 44),(R Z5972 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2946 57),Z7782,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4067⟩,⟨⟨(R u65 Z849 65),(R Z5352 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2057 103),(R Z6316 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u126 Z3208 126),Z4531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4897,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5630,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2459 44),Z6911,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),(R Z5772 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7322 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3780⟩,⟨⟨Z654,(R Z5196 u90 90),Z654,Z654⟩,⟨(R Z1869 u108 108),Z6048,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z2151 44),(R Z6410 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3261,Z4651⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4950 u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5666 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2525 57),(R Z6995 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3593⟩,⟨⟨Z464,(R (R Z5119 u20 20) u84 84),Z464,Z464⟩,⟨Z1731,(R Z5824 u117 117),Z1731,Z1731⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7466 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3830⟩,⟨⟨Z703,Z5262,Z703,Z703⟩,⟨Z1937,Z6144,Z1937,Z1937⟩,(R u121 Z3055 121),(R Z4283 u90 90)⟩,⟨⟨Z1054,(R (R Z5414 u90 90) u117 117),Z1054,Z1054⟩,⟨(R u44 (R u43 Z2248 43) 44),(R Z6544 u28 28),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,Z3326,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5010,Z291,Z291⟩,⟨(R u126 Z1530 126),(R Z5694 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2610,(R Z7132 u28 28),Z2610,Z2610⟩,Z3644⟩,⟨⟨(R u44 Z553 44),(R (R Z5142 u20 20) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u103 Z1797 103),(R Z5858 u117 117),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2884 56),(R Z7741 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3879⟩,⟨⟨Z774,Z5296,Z774,Z774⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6240,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u62 (R u57 Z3131 57) 62),Z4439⟩,⟨⟨(R Z1124 u88 88),Z5561,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2316 u46 46),Z6644,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3384,(R (R Z4789 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24084 ok24084)
