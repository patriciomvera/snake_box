import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 8560262118987189125158) (lf 57349)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 139646433149012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 855760899175350284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79791760533807327459983364) (lf 85770967367708) (lf 8560262132181328658494) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1103478675661520916) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 8560027921910960783380) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 918836583665713163) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1103509465343000646) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 7010555464011580047382) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454868) (lf 94564040146968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864796144299327646) (lf 1144014369366638646) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859779) (lf 7969741112153366380552) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 891820483057057824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204357) (lf 3473785) (lf 8560145030894435418160) (lf 1204357)) (node (lf 10773132750418740527108) (lf 819740899725983772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 1026943867054456918) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857051963562) (lf 909828289194442764) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 16443179040) (lf 7449731143) (lf 7449731143)) (node (lf 206716307046488) (lf 101165002522644) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403111059) (lf 112159514853452) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1144008871808499756) (lf 16644571321) (lf 16644571321)) (node (lf 745557) (lf 7305541231908302716936) (lf 745557) (lf 745557)) (node (lf 3211535) (lf 7231979443291280621590) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 102260219002904) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 102260353433658) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229124) (lf 1044936277747367944) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309887) (lf 6494019616045590200356) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 85770966892568) (lf 972881985465417790) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1116978477548601372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 9150612004428334268512) (lf 57730333745161) (lf 57730333745161)) (node (lf 139654017630414) (lf 5682272796012252938260) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112711552966797) (lf 15436177510) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886352016) (lf 136353133035596) (lf 12886352016) (lf 12886352016)) (node (lf 5839167571) (lf 1103489671985922086) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 8560181044298291658772) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 136347495645195) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 1144026463994478644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424664121374) (lf 8781316786604770230280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 8560262110191096102934) (lf 3162395) (lf 3162395))) (node (node (lf 103364630315148) (lf 123151745450008) (lf 103364630315148) (lf 103364630315148)) (node (lf 13624729795) (lf 918844281186779208) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 8560262102494514708488) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 7305766427282834440228) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 123154362794008) (lf 118759604551760) (lf 11074183301)) (node (lf 1417261) (lf 126455380754476) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 134699301863432) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 7969687075554907602964) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 16643981402) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 134703329247300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708313116862) (lf 855766396733489174) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100615985488019) (lf 1116978477548142616) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705591) (lf 7527109351664846848054) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 891787497707929608) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8191327230915257237530) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1035953265466703896) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 112156226519116) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 882806693175001126) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 1044928579018293290) (lf 548869)) (node (lf 11476967587) (lf 774704903452196892) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 136347495645268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080077512) (lf 972854491231813644) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 79174032212100) (lf 1035913685531148316) (lf 1044942872669454404) (lf 79174032212100)) (node (lf 130303739076749) (lf 126456051843126) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 134700107169812) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986798647) (lf 747678907372978196) (lf 7986798647) (lf 7986798647))) (node (node (lf 96766755176584) (lf 1026922976333217803) (lf 96766755176584) (lf 96766755176584)) (node (lf 7010591510958326464662) (lf 9371783753541599313964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1103512764146368586) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 5771788312) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019321196298398) (lf 8486529194683838267446) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1603338648727339076) (lf 7305676339897124077576) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 108857020432416) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3219847) (lf 891809488611885104) (lf 1204359)) (node (lf 94569074278532) (lf 837755298638151708) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 1035953265466703958) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 855760900383555596) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 13691314252) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1103475378200330276) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 7305766418486741418004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 9328836692) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 9150620983040286703660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794701) (lf 6051198663690790535176) (lf 794701) (lf 794701)) (node (lf 3326223) (lf 8560145016600784257046) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 105558888153112) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 1026922976333479994) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041038983332) (lf 8560145008904202862600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 7010555471708161441828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 1138712) (lf 891820490707484740) (lf 2483134469)) (node (lf 126455045701766) (lf 1008892084881145884) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906183) (lf 9150621013826612281444) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047094321) (lf 7010438369321756573716) (lf 7047094321) (lf 7047094321))) (node (node (lf 385041) (lf 17046683655) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 15301640276) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 1103509463195516966) (lf 5973385285) (lf 5973385285)) (node (lf 69826438225983) (lf 1044916484390387732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10470203524) (lf 1035953267949748324) (lf 10470203524) (lf 10470203524)) (node (lf 12685107357) (lf 125351037141044) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 855768595756744730) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 139646433132568) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1008916274136907848) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 7305793448880598712356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 10470121500) (lf 1044953873154637912) (lf 1105927)) (node (lf 26941055082509) (lf 12482723892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 1103463281961631756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 101165002129428) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 5637570571) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 126459138850916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 134705074077790) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018081) (lf 972859988789952534) (lf 17249018081) (lf 17249018081))) (node (node (lf 100066162565254) (lf 12885426200) (lf 100066162565254) (lf 100066162565254)) (node (lf 96114251527134608588390430) (lf 7527136373262611120182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140752589668568) (lf 6125057697579801018376) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195179) (lf 91264834125856) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732825) (lf 10469408796) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 1117004865827668044) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 7010438364923710062604) (lf 7047274597) (lf 7047274597)) (node (lf 3342681) (lf 972878685722574886) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 101166881570864) (lf 286731)) (node (lf 12013854883) (lf 85767678754844) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 1144037459110920276) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878283) (lf 828753600296828940) (lf 16040878283) (lf 16040878283))) (node (node (lf 109960827576452) (lf 1105972) (lf 8560262136579375169606) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 12482936890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 1103472078725873686) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 828759098391920660) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 105562176667712) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 900814489246040108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007624) (lf 1103509466550960216) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293449) (lf 882806692101259286) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 136347495333912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 864793388674187322) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603338648727093284) (lf 7969786148149640167432) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 972888576092618784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7969903263730184568880) (lf 1335435)) (node (lf 1026915284114751620) (lf 900805693018800156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1144050653250650198) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735143) (lf 882782498147827724) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136398098442) (lf 704523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 13422510152) (lf 4362477613) (lf 4362477613)) (node (lf 1071978770998051014) (lf 1103490771363348516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9445854497302812360888) (lf 7305793440084505690132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004497941) (lf 136347495596043) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 1008908577555300404) (lf 103916399583387) (lf 103916399583387)) (node (lf 630813) (lf 7010429355525432049672) (lf 630813) (lf 630813)) (node (lf 3326229) (lf 891795194960723990) (lf 3326229) (lf 3326229))) (node (node (lf 2214830093) (lf 109956800512024) (lf 2214830093) (lf 2214830093)) (node (lf 5033730115) (lf 918839883140268096) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 7453376393276635529224) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 882806693040783396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 102258473893899) (lf 999906881764573252) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 11543150636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 1103463281693196296) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 8559964871516177481748) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 94561490010123) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 737366) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 134702523875376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141304358887647) (lf 693636808134836246) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47830836387863) (lf 819740897712504856) (lf 47830836387863) (lf 47830836387863)) (node (lf 864795044787617948) (lf 123151745466420) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144037465621381278) (lf 7969669054559328321544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277089) (lf 972862187813208090) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 126450683002904) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 109957203279944) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 8560181053094384680996) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 882809985938522174) (lf 581639)) (node (lf 1351106279510409228) (lf 704564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1103490769752735756) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 909808493555613716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214731789) (lf 6040223755) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1103509464806129726) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 704536) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117051) (lf 918834385179476022) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 8560027915313891016712) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 107764488110112) (lf 3440941) (lf 3440941))) (node (node (lf 87045020344130017658339344) (lf 109961632350236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026930679425286276) (lf 1117004865827717196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 828747003226963980) (lf 8121032805) (lf 8121032805)) (node (lf 3277151) (lf 7231979452087373643814) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 7231979457584931782704) (lf 548899)) (node (lf 1351717) (lf 1116978477548339228) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1117019159478976596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248842) (lf 7010555458514021908492) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 352267) (lf 12214255627) (lf 8781695136252470034526) (lf 352267)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1103500666028621846) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 8560081965106489327636) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 109960491597896) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 94564040474668) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 5460866824533992112136) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 100061195714584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 900822185827434554) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 891813890416492552) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 1044953867785797664) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3539327) (lf 8560262124484747264048) (lf 1597603)) (node (lf 56628540203047) (lf 85767947452444) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1144037459110920282) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 8560181039900245147660) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 13690896460) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 1103512761596231716) (lf 6510223437) (lf 6510223437)) (node (lf 2105589) (lf 7453376399873705295892) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122309) (lf 136348502523990) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816351084699) (lf 109956934729780) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 666607517010395144) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 8560199059796312801302) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 112155823800344) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 1144019866924777536) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 8560181037701221892104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 999900283352629284) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 9060384792) (lf 1044943977549987910) (lf 13221568645)) (node (lf 11611234467) (lf 11543429164) (lf 11611234467) (lf 11611234467)) (node (lf 972888033719779464) (lf 134702523547656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 94567060389932) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 17046683734) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 134701986218032) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 693636811356061718) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 85767678558232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244511) (lf 126450683035700) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 7305604282303086018568) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 855785094605422618) (lf 3309861) (lf 3309861))) (node (node (lf 10671579287) (lf 125351037190168) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943859833552900) (lf 9150593976835685220424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 828755801064947750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 7969885257028256448574) (lf 1630343)) (node (lf 130304007577771) (lf 15435874356) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448837) (lf 1103464382010146836) (lf 5436448837) (lf 5436448837)) (node (lf 8523817079) (lf 828752501322055700) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 100061195714571) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1103509465208782916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7010510428015306260502) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 94561490010136) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 100061598613558) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 122058139484192) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972785569808) (lf 10469720092) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 47833655337027) (lf 123151745466452) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 693631313797922828) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 8560145025396877279270) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 8560289140584953397286) (lf 90117)) (node (lf 3422871587) (lf 139648446742556) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 123151745499220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 882782497342226444) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205138888510980100) (lf 85767946993675) (lf 8560289153779092930622) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 12214501430) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 134702523645972) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 828753600833699860) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731940489) (lf 102260219002891) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 7084387488397454164012) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1103512763877933126) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))) (node (node (lf 10330573011789929414664) (lf 1116987273641295896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287689398) (lf 1008906378532306998) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1859747) (lf 8191102041038283653128) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 107757508788256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335429) (lf 3506553) (lf 7305793455477668479024) (lf 1335429)) (node (lf 10773348923200854310916) (lf 819740900128636956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1035951066443415638) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 101164465651724) (lf 1941733) (lf 1941733))) (node (node (lf 1663115) (lf 12885426187) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 134704670638112) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 1044936278552674324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 112159246434380) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1008900880974168108) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 8559919828922833928200) (lf 745549) (lf 745549)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 102260353220632) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305118384) (lf 102260621869114) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041039229092) (lf 1071957875511640072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 85763786211339) (lf 999903583229689918) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1144000075715477532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 9371972933313251541088) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944145) (lf 6272568606372032331796) (lf 7449944145) (lf 7449944145))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 704596) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 909808493958610964) (lf 1941693) (lf 1941693))) (node (node (lf 10470203538) (lf 136348770959450) (lf 10470203538) (lf 10470203538)) (node (lf 855786745484361882) (lf 5772050484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 6051207670890045292552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 8560289131788860375062) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 125351037141016) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293511) (lf 855774094523088932) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 126452897726488) (lf 127555697705040) (lf 13221666949)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1103500665089097736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 747678904554356756) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 100059182432267) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 17046683738) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 134703463465030) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249067257) (lf 882787994900365334) (lf 17249067257) (lf 17249067257))) (node (node (lf 819742003734659206) (lf 1144000075715018776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705583) (lf 837769591886659638) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490649) (lf 74772159660040) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 101166075904032) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 1117018059967332376) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 1008918473160163404) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211609) (lf 891813892429758502) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 855785096081817648) (lf 155655)) (node (lf 12013838499) (lf 774704903854850076) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 139646433181780) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040960203) (lf 828752500785184780) (lf 16040960203) (lf 16040960203))) (node (node (lf 900799099506311300) (lf 11543085063) (lf 7969903275824812474438) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 139650191573046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1103500665894404116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 7969741118750436147220) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 864785692495446060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 134704670638160) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 8191147084731138834454) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 123151745187864) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 9371972910223507357750) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339044) (lf 8560054936911655288840) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 972886377069330464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3416479) (lf 7969885249331675054128) (lf 1335431)) (node (lf 125355869642914) (lf 864776895999770652) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 1117018059967332438) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 7969849200743446724620) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 1106004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 141303956054201) (lf 855765298430066708) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 6040485899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 100061195714612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794653) (lf 6124985639985762959368) (lf 794653) (lf 794653)) (node (lf 3195157) (lf 7305793441184017317910) (lf 3195157) (lf 3195157))) (node (node (lf 1946378253) (lf 1026926274868150296) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231119024) (lf 9371981919621785370682) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7969786163542802956324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 94560952975371) (lf 909834889216999492) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1026906483659063324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 9372063007504822370404) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317522337872) (lf 7305586274501646270484) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (node (lf 12550856883) (lf 15435874388) (lf 12550856883) (lf 12550856883)) (node (lf 5973385237) (lf 1103512761730449446) (lf 5973385237) (lf 5973385237)) (node (lf 1720444884563640414) (lf 8191327227616722354196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 1117018060974129252) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 126450682986548) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940110) (lf 7231799291609604079624) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178785) (lf 882790193923620890) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 6040502296) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1035937872303784008) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 882795692287361060) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 1044957171689521246) (lf 73735)) (node (lf 1351106279510458404) (lf 12885426228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893214411) (lf 1103478675124649996) (lf 13893214411) (lf 13893214411)) (node (lf 1859795) (lf 855765297221861396) (lf 1859795) (lf 1859795))) (node (node (lf 927828394321723526) (lf 9328820276) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015777091763) (lf 136354743648356) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 134705745166440) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 999881586956828694) (lf 17249018049) (lf 17249018049))) (node (node (lf 819742003734659206) (lf 13422362648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251522628260181950494) (lf 864791189650931766) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17181712606) (lf 828752500516749320) (lf 17181712606) (lf 17181712606)) (node (lf 3244331) (lf 101166881308704) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026932878649893058) (lf 1144026463994544204) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755045) (lf 675616915288408076) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 999900283486847014) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 972878686393663536) (lf 548875)) (node (lf 15235080355) (lf 1008892084880834588) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1035953265466703956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 7010510422517748121612) (lf 16040878251) (lf 16040878251))) (node (node (lf 1138699) (lf 425995) (lf 1044946171204337738) (lf 1138699)) (node (lf 8707709974640019669132) (lf 12482986042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 7010555462912068419604) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 918828887621337132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034163400) (lf 1103512765085892696) (lf 15034163400) (lf 15034163400)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 139646432870424) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 864793389076840506) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425541) (lf 8560081958509419560968) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 118753162035232) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3441023) (lf 972874282441506864) (lf 1597579)) (node (lf 125355869642884) (lf 900805693421453340) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874309) (lf 1026943867054456922) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 8560172032700990390284) (lf 7449927727) (lf 7449927727))) (node (node (lf 112709673787525) (lf 1138774) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477585) (lf 125357748158536) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 134701180911652) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812229816) (lf 7453367392674450538516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190542357) (lf 139646433132555) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 105558888153140) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 1946329101) (lf 109956934729752) (lf 1946329101) (lf 1946329101)) (node (lf 5033746499) (lf 9371864829330008408128) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 891787498379329544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 891813892295540772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 105557411430411) (lf 1044942878038360132) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 100067101294636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595131529) (lf 1103472077786349576) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 693635708623208468) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 837764092583575563) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 15301640278) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103489672657010736) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 6493947550754970746902) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47832447000599) (lf 837755296490422296) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 126450683002932) (lf 1564735) (lf 1564735)) (node (lf 1144037465621381278) (lf 8559964864919107715080) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326241) (lf 999883785980084250) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 136347495612440) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1008916274136924232) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 8560199067492894195748) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 837755296490422283) (lf 7969876249829001691198) (lf 1122439)) (node (lf 97318390292645) (lf 737332) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 134699570298892) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 81369229426708) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 126452897726516) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 94563637559340) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1103490773510832196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 737304) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372703) (lf 918834385582129206) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 108863999754272) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 112160655638556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878448541828) (lf 1144026463994593356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258185) (lf 7010456379322219577356) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 7305766428382346068006) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1144000075715215388) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 125351037190230) (lf 1646665) (lf 1646665)) (node (lf 130857723248810) (lf 855785093665898508) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 614411) (lf 12214951990) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 12885590080) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1103509462121775126) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264484952) (lf 855785094202769428) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403094675) (lf 109960223211592) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1008900880974118956) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 6124949611188743929864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 999900282413105174) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 1026920777309929496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744825) (lf 918836584202731578) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307766132901) (lf 101164197216264) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211583) (lf 1044957166320730144) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 882809992917844030) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1008892084881096732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 1144039658134208602) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 7969903243938975268876) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 15301959780) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352044) (lf 13690945612) (lf 12886352044) (lf 12886352044)) (node (lf 6510223433) (lf 1103475378334548006) (lf 6510223433) (lf 6510223433)) (node (lf 2105581) (lf 891794095449096212) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 139647037456470) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 112155823800372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451415) (lf 7969660047360073564168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 972859988790345750) (lf 3326231) (lf 3326231))) (node (node (lf 103364630364308) (lf 1144026463994478616) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624713411) (lf 1026926274868363328) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 972852292208951304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 1044936279626416164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 9328820248) (lf 1071965575314260038) (lf 10000375941)) (node (lf 12550774955) (lf 11543461932) (lf 12550774955) (lf 12550774955)) (node (lf 1044945627757707400) (lf 1103489669972656136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1666396739890462770) (lf 7231817312605183361044) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 94564040146955) (lf 1187975) (lf 1187975)) (node (lf 169328347742228) (lf 15033172058) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 1103500667773452336) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118878) (lf 8559982887014198624278) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517546404981246148614) (lf 1008892084880637976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956091) (lf 136347495645236) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 747672307484590088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 999900282681540634) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 139646433181720) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 8486529204579442917448) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 666609716033650700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 828759099599880230) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 85770967351324) (lf 8560181067388035842110) (lf 1122313)) (node (lf 103915460059301) (lf 16643981364) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 134700106776596) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7010501419716539875348) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 100064886947894) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 819749695819005996) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1103512763743715396) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 918828887084204056) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866551) (lf 1008906378532257846) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 7305658325498614562824) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 127555697704992) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 125351037157460) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608659657) (lf 7969687071156861091852) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 882796791798988838) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 828759099868315690) (lf 155653)) (node (lf 6644097059) (lf 774704901304713244) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 125351037190228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 891789696731185164) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205143287027277830) (lf 85771235835932) (lf 891820483728162884) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 12214550582) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049668) (lf 1103489670777962516) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523800631) (lf 7010510426915794632724) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 102263910203450) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 837764094328520748) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 134703731048522) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7453277321781414592534) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454856) (lf 100059182432280) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1144019871287689374) (lf 1026920777310224438) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 1044942872669356064) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3539321) (lf 882802289357127728) (lf 1597573)) (node (lf 125905692565667) (lf 8412535038512355262492) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1117015860944044118) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941709) (lf 1044936278015803404) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 12886040640) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 134705744511008) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 1071957876316946452) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 112156226453515) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1026915279752085548) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 5534689829625983565832) (lf 745501) (lf 745501)) (node (lf 3260687) (lf 855766397941694486) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1144016568389681176) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 1026922976333430842) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003056068993060733092) (lf 7305766411889671651336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 7010528450110397169700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 85771235328024) (lf 1044939579503476798) (lf 4630585349)) (node (lf 127005875298467) (lf 85767947468828) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 9371981940512506298464) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944113) (lf 6493929535256949604372) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 737364) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1103492970520854566) (lf 6107619411) (lf 6107619411)) (node (lf 140753864851644) (lf 972858889278717972) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10000416900) (lf 139646433181707) (lf 10000416900) (lf 10000416900)) (node (lf 12953559227) (lf 6040485940) (lf 12953559227) (lf 12953559227)) (node (lf 105785658223678075989245982) (lf 6124994647185017716744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 765696601867157530) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 126450682986520) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 109956934828104) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 7969849213937586257956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 136348502523928) (lf 130854232637520) (lf 13221798021)) (node (lf 26941055131661) (lf 139649520484396) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1103509461182251016) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 765693303332274196) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 102258474123275) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 125359358771296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 16443179088) (lf 1777753) (lf 1777753)) (node (lf 17249067233) (lf 891795194289324054) (lf 17249067233) (lf 17249067233))) (node (node (lf 86871553228934) (lf 11543085080) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705567) (lf 837769592289312822) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589668568) (lf 972852292208558088) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326247) (lf 1044925280483049504) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459926) (lf 1144039658134208536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 1026932871938080844) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 6493929530858903093260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 909828290939273254) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 882806693846089776) (lf 548871)) (node (lf 15235063971) (lf 819740897712701468) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 1026943867054456916) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040960171) (lf 7010501415318493364236) (lf 16040960171) (lf 16040960171))) (node (node (lf 109960357789828) (lf 11543830572) (lf 972886377069412422) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 105565599039546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756131000460) (lf 1103509461987557396) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114800375) (lf 7305676346494193844244) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 900825483422728203) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9371810775139363586092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297449857048) (lf 134705744511056) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227913) (lf 8560081966206000955414) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 125351036878872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 9371981917422762115126) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134550210374361710628) (lf 828759097586614280) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 1044943972181000224) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3359103) (lf 8191246178216592326704) (lf 1597575)) (node (lf 1026915284114751620) (lf 864776896133988380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1144039658134208598) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 8560145011103226118156) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 688139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 13422461000) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 134702523777060) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 7969849205141493235732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 125351037141003) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 100061329932340) (lf 105016045559979) (lf 105016045559979)) (node (lf 696397) (lf 6493920521460625080328) (lf 696397) (lf 696397)) (node (lf 3227925) (lf 882787995705966614) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 1144019866924613656) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 7527172407557188288576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616135) (lf 882780299124572168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 8560081973902582349860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 9060122648) (lf 107764488208452) (lf 2483200005)) (node (lf 126456052375686) (lf 1035913683048022044) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595147913) (lf 9372063008604333998182) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522337840) (lf 675621313334919188) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 253963) (lf 17046683659) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 16643981396) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1103478677137915946) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 8560262109091584475156) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238247673875) (lf 10469212184) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559197) (lf 136347495596084) (lf 12953559197) (lf 12953559197)) (node (lf 123160269275294) (lf 7305586267904576503816) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 891797393312579610) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 123151745466392) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1117002666804412488) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 8560172045895129923620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 85770967089180) (lf 1071984267011932264) (lf 188423)) (node (lf 1351106279510458380) (lf 13690830900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980291) (lf 134702523580428) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 882786895388737556) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 9060401204) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 139653278580836) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1103489673596534846) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 1044917583901622294) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 13690830872) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 864791190053584950) (lf 106115691405495) (lf 106115691405495)) (node (lf 17181712600) (lf 7010501413119470108680) (lf 17181712600) (lf 17181712600)) (node (lf 3309867) (lf 855780690384781344) (lf 3309867) (lf 3309867))) (node (node (lf 35736342700049) (lf 102265050841116) (lf 35736342700049) (lf 35736342700049)) (node (lf 918844288368394372) (lf 1008918473160212556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 8559964867118130970636) (lf 8121032807) (lf 8121032807)) (node (lf 3211615) (lf 1044936279760633894) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 1044936280431722544) (lf 286739)) (node (lf 12013887651) (lf 1026906483658752028) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1117018059967332436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040681643) (lf 828755799320117260) (lf 16040681643) (lf 16040681643))) (node (node (lf 106507) (lf 1138740) (lf 8560262138778398425162) (lf 106507)) (node (lf 8707709976289488437388) (lf 125356808634426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 1103490770423824406) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 792714903646765076) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422740499) (lf 918844280247222279) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184567) (lf 918828888023990316) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644833497) (lf 1103509466953613406) (lf 16644833497) (lf 16644833497)) (node (lf 3178765) (lf 909828289865531414) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 837769590141796376) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421881) (lf 8486367067296275890234) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425509) (lf 855785093397463048) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 127550328799264) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1044931877553176624) (lf 1335443)) (node (lf 1368103) (lf 918820091528314908) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1035951066443415642) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 7453376395475658784780) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293082253) (lf 1138778) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 126457259802696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223439) (lf 1103500666968145956) (lf 6510223439) (lf 6510223439)) (node (lf 9187586568371679461560) (lf 882786896194338836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801155093) (lf 123151745466379) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 105559156588596) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 8560181045397803286550) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 1026930672914726936) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 105558888316992) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 7969885227341442498568) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 101166076264484) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 109960223064088) (lf 1071964475802632260) (lf 10000343173)) (node (lf 10994520702001000833034) (lf 105564659515436) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128107668906121) (lf 1103473177297993736) (lf 128107668906121) (lf 128107668906121)) (node (lf 811091) (lf 6272586620770541846548) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 15435874390) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775720983) (lf 1103490772168654896) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388959) (lf 828747003898052630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 918820090991050776) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244535) (lf 123151745499188) (lf 35738356244535) (lf 35738356244535)) (node (lf 139652943691934) (lf 6125012661583527231496) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195173) (lf 828753601236353050) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 139646433148952) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1117002666804428872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260753) (lf 1044925280483409956) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 900805696709787676) (lf 8560172060188781084734) (lf 1237127)) (node (lf 103915728511147) (lf 15033172020) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 1103509461450686476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 972858889278324756) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 139646432870411) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 94564040212524) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 134703328395332) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 8560027923010472411158) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 15301640216) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117047) (lf 9371864823832450269238) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876195) (lf 828753600028393480) (lf 1876195) (lf 1876195)) (node (lf 3178801) (lf 12348686368) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 10469670940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026932878649892996) (lf 9150611993433217990732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738633) (lf 7231817308207136849932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 855775194034716710) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 855780691592855600) (lf 1106053)) (node (lf 55528894341157) (lf 7084369465202851627036) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 126450683035734) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723052202) (lf 882806691430170636) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1155211) (lf 12483354682) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 12885606464) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 134701180551200) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 882806691967041556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 112155823800327) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1026915279752036396) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287405265141786) (lf 828739306377019400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 1044936278686892054) (lf 3326221) (lf 3326221))) (node (node (lf 837756402579759242) (lf 1144014369366392856) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 141300197744817) (lf 918836584605384762) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474179749) (lf 972878683709308936) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 1105931) (lf 891817192172601406) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1026906483659014172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1144040757645852762) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718415) (lf 1044912086343876620) (lf 17114718415) (lf 17114718415))) (node (node (lf 112710479093893) (lf 15436144742) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879678096) (lf 125358016593996) (lf 11879678096) (lf 11879678096)) (node (lf 5436416017) (lf 1103478676869480486) (lf 5436416017) (lf 5436416017)) (node (lf 2105533) (lf 7969885233938512265236) (lf 2105533) (lf 2105533))) (node (node (lf 83418980840614172431630340) (lf 139646433148939) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221082) (lf 112156226453556) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451407) (lf 8191020976244990836744) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408153) (lf 1044917583902015510) (lf 3408153) (lf 3408153))) (node (node (lf 103364630364300) (lf 5772050456) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161584323) (lf 9371981922920320254016) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1044909887320621064) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 1071957877390688292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 9060401176) (lf 111063023091786) (lf 11074117765)) (node (lf 12550758563) (lf 123156845821996) (lf 12550758563) (lf 12550758563)) (node (lf 1044953874296258696) (lf 1103490769484300296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023669) (lf 7305604288900155785236) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 1026915282369413164) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 15301640282) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1103509463866605616) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708850118846) (lf 792716001010778134) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517546408279848181766) (lf 1026906483658555416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356211743) (lf 139646433181748) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 101164196823048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 1044936278955327514) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1117015860944044056) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 9150611991234194735176) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 7969660049559096819724) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359063) (lf 7010555472807673069606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852209157) (lf 85767544340491) (lf 972881979022901310) (lf 40133852209157)) (node (lf 95119232770189) (lf 17046683700) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 1103472078591655956) (lf 5436448781) (lf 5436448781)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 100061329932299) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 819749695953223724) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 134703462613062) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 8560054944608236683286) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 94563637493784) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551866527) (lf 1026920777310175286) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 130854232637472) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 125354795368476) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 126450683002964) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 765688905285763084) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 8560172046994641551398) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 1044936280029069354) (lf 286725)) (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 126450683035732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 76971182915596) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110510650499205) (lf 1026906483658555403) (lf 8560181070686570725444) (lf 110510650499205)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713499443340) (lf 1103490770289606676) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 7305658332095684329492) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 102260621656075) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 837764094731173932) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 1103509465611436106) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 792716003158392854) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 102258474123288) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 1035927976699183158) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731139018789) (lf 7010528434717234380808) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 909835981346619424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3187075) (lf 8560172052492199690288) (lf 1138823)) (node (lf 125905692565637) (lf 837755298235498524) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 1144037459110920278) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941677) (lf 7231979437793722482700) (lf 1941677) (lf 1941677))) (node (node (lf 42334217707533) (lf 13422362635) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1103473179177041956) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185305) (lf 7231979442191768993812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013756563) (lf 1035940073810214988) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 1144008871808548908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 666607513789169672) (lf 794709) (lf 794709)) (node (lf 3293455) (lf 7969849206241004863510) (lf 3293455) (lf 3293455))) (node (node (lf 2214830107) (lf 105558753935384) (lf 2214830107) (lf 2214830107)) (node (lf 1153027620231151800) (lf 1144016568389894202) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074083391570215076) (lf 7969849198544423469064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 1105944) (lf 1071961177267748926) (lf 1409392645)) (node (lf 100066766635142) (lf 1144000075715493916) (lf 100066766635142) (lf 100066766635142)) (node (lf 110514274869385) (lf 9372063005305799114848) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449747505) (lf 828744804740546580) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 15033172052) (lf 3959857203) (lf 3959857203)) (node (lf 14161559698) (lf 134701315129382) (lf 14161559698) (lf 14161559698)) (node (lf 2089087) (lf 999880487445594132) (lf 2089087) (lf 2089087))) (node (node (lf 85771907383428) (lf 1117015860944044039) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107373) (lf 123151745450036) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 6493929528659879837704) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 101165404782618) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 136347495596056) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 109957203263560) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 666609712812425228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 8560145024297365651492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 999917876880851032) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 12214255668) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 1103512759717183496) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023635) (lf 792714901499150356) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 9060384820) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 126458870415456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 134704671424600) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 82468741054486) (lf 17249067201) (lf 17249067201))) (node (node (lf 100065692762246) (lf 426008) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 8486340043499488362550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313240) (lf 1044909887320227848) (lf 15101313240) (lf 15101313240)) (node (lf 3162411) (lf 101166210138144) (lf 3162411) (lf 3162411))) (node (node (lf 18143888220177) (lf 94568469331996) (lf 18143888220177) (lf 18143888220177)) (node (lf 125907571875973) (lf 1035940071327039564) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 828744804203675660) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 101166210482214) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 891813893100847152) (lf 155659)) (node (lf 11476983971) (lf 864776894657495068) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1117015860944044116) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906463915) (lf 8560027917512914272268) (lf 15906463915) (lf 15906463915))) (node (node (lf 109960827576454) (lf 11543863340) (lf 1044943972181082182) (lf 109960827576454)) (node (lf 8707655931444491223180) (lf 112162668904506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1103512760522489876) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 765693305882492948) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 918839882200645639) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 900814489111822380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 134706147213392) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 855785094336987158) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 126450682724376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 7527136375461634375738) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 7305703361494888349704) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 111056043720736) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3383707) (lf 8560181059691454447664) (lf 1204363)) (node (lf 125355399856260) (lf 864776896402423836) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 1144040757645852758) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 1106006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 13422477384) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 1103489671851704356) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360920) (lf 8560145015501272629268) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46730922074131) (lf 126452897726548) (lf 46730922074131) (lf 46730922074131)) (node (lf 105016045559963) (lf 102260219002932) (lf 105016045559963) (lf 105016045559963)) (node (lf 696349) (lf 828743704423596040) (lf 696349) (lf 696349)) (node (lf 3277077) (lf 8560172038198548529174) (lf 3277077) (lf 3277077))) (node (node (lf 2214830101) (lf 918844280247222296) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 918839882737614912) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 8560172030501967134728) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 9328558104) (lf 972885284000301124) (lf 4630683653)) (node (lf 1400875) (lf 1116978477548650524) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1103458883646619656) (lf 128107668906181) (lf 128107668906181)) (node (lf 202317119488048) (lf 7969669061156398088212) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 385035) (lf 17046790270) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 17046683732) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 1103509463463952426) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563509310) (lf 8560289130689348747284) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30238650343447) (lf 774704900767711256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 139646433132596) (lf 12684992669) (lf 12684992669)) (node (lf 139653010940062) (lf 675614716265152520) (lf 139653010940062) (lf 139653010940062)) (node (lf 3244321) (lf 84667764310042) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 125351037157400) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1144024264971288648) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 891802891542118436) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 7305793463174249873470) (lf 319495)) (node (lf 1351104630041640972) (lf 688180) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 927853687049044106) (lf 1103486371706159116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 891794094777696276) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 9328836660) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 134702925742142) (lf 66526963769431) (lf 66526963769431)) (node (lf 1157564758855778496) (lf 7010501420816051503126) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 13745439023113) (lf 688152) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 8486367065097252634678) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 104465953177632) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 1026932871938129996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274569) (lf 6272586616372495335436) (lf 7047274569) (lf 7047274569)) (node (lf 3244383) (lf 1071957877524906022) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 1071957878195994672) (lf 548883)) (node (lf 15235113123) (lf 1035913683047710748) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1144039658134208596) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15235375275) (lf 828759097855049740) (lf 15235375275) (lf 15235375275))) (node (node (lf 221195) (lf 12214919222) (lf 1044953867785797712) (lf 221195)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 134700241387542) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7969786154746709934100) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 109960223162440) (lf 5570224147) (lf 5570224147)) (node (lf 12886417590) (lf 94563772039212) (lf 12886417590) (lf 12886417590)) (node (lf 16644776136) (lf 1103512766159634536) (lf 16644776136) (lf 16644776136)) (node (lf 3195149) (lf 101165136740374) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 864791188308672536) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421873) (lf 900822185693216826) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 882806691161735176) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 999917870841004064) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3506559) (lf 8191327243009885143088) (lf 1597587)) (node (lf 56628540137507) (lf 918820091930968092) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166948361) (lf 1117015860944044122) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538181550126) (lf 891789697402585100) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479126669) (lf 15033491552) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 136352864600136) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1103509463061299236) (lf 5436448841) (lf 5436448841)) (node (lf 9445854496202495295672) (lf 8560172037099036901396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801187861) (lf 125353386082390) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 109956800512052) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 7453151213295266594824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 909809593470238742) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 1117002666804314136) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 105559156752448) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 8191246156226359771144) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260741) (lf 972878685588357156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 112155286503435) (lf 108863999836230) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 11543412780) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044953874296258756) (lf 1103478674856214536) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811059) (lf 828747003763834900) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 94563637493771) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 16643981398) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106488855) (lf 1103492971191943216) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 7010456384819777716246) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 85767544340504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 125351037190196) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 6493947543058389352456) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7969786158045244817434) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 123151745499160) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1144024264971305032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 8560289139485441769508) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 918820090991050763) (lf 891817185193279550) (lf 1368199)) (node (lf 97318390292621) (lf 15301640244) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1103512759985618956) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 1044916484389994516) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 837769590141796363) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 6863008545114027376684) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 1103500669115629636) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 15435874328) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117023) (lf 100061330178102) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 7010510420318724866056) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 118759604551712) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 10469687324) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 6040502356) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 7305604284502109274124) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 7969849215037097885734) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7969849220534656024624) (lf 1138821)) (node (lf 55528894275589) (lf 7527091322972686172188) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 136347495645270) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757540335786) (lf 891813890684928012) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1269899) (lf 12482723851) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 12885639232) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 134701985955872) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 891813891221798932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 112155823800331) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1035922479140995116) (lf 136352328261814) (lf 136352328261814)) (node (lf 794715) (lf 7010393326728413020168) (lf 794715) (lf 794715)) (node (lf 3162383) (lf 1071957876451164182) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 864793387331960856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557171377) (lf 9371864826031473524794) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497435301) (lf 999900281473581064) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 7010510435711887654948) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 9060401163) (lf 104465953325118) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1035913683047972892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1144050653250650202) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452495) (lf 8191327223218675843084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835717) (lf 15435874315) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 126457528238156) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553310987325458780586000) (lf 134702523793446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 8191246162823429537812) (lf 2007277) (lf 2007277))) (node (node (lf 85771907383428) (lf 125351037190155) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 1117004865827602484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 8559955857719852957704) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490073) (lf 8191327228716233981974) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 6040485912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 918844280784126024) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 8191327221019652587528) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 7231979450987862016036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 9060433944) (lf 1044946176573243466) (lf 13221601413)) (node (lf 837764100167843978) (lf 125355869110316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1044953874296242312) (lf 1103492968507588616) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007267) (lf 693635711844433940) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 15435874394) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1103512762401538096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061708849987774) (lf 101165136347158) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517546408279781031942) (lf 1035913683047514136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1117019159478976564) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 882780298318970888) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 8560172040397571784730) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1144037459110920216) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 9150620998433449492552) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408215) (lf 855785095410728998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 85771235786780) (lf 1044939574134571070) (lf 9739988966106397196292)) (node (lf 103915728511141) (lf 102266795671606) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 1103473178103300116) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 738671708118220820) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 100061598367755) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 819749696221659180) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1103500669249847366) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 828759098526138390) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 94563771711512) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551833759) (lf 1035927976699134006) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 1044939574134423584) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 126454307012636) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 136347495612500) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 101164465258508) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 891803991053746214) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p33245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c22906c06b01361bec8f7520b8e861ef2904d1a903ed481e1d98468a40b018c0a0514fa29e035a88fc29f223d1f2641487c8a4070284075471f80d6035c38f88270e12020c0038232a2a3035c8a881588f7f035c38f8723104e205c38487bf01020024200520180ee03aa8ffc435097d47de0e7809723ed47f606f82bca3f70b843b151f9895e15528fbc11305c245ea8fac03f015d47ce06f82c0a3df124403583b323dd47c603591ef8852100a8f5d1eb01ad47b618085e0a3d71c8c8bf80828e531ca406b51e980d605cc0ac51e781ba0af28f2d17f0fa51be603586f88e6b205c39a51ab82e646aa8f1c71f01ad08ce119823ca3c30d6c53f51df87720fb28eec061027d476603591d8a3b703dc042c06b01094766021807ea3af05cc07b82990ec547560e180dd0d920da489ac38b05811d8e035915b0fe61d8c11d8015000e44d28adc06b0e221ce48ad514fa29e09023cfc8070f3d44de06b913703ed44ee00d80d722761bd23b6c7f30ed9474e08c91d082cf01d40b351d180ea07840b251cf826604c459747b5902e1ed28e6c3a906411f163d187c4a3970c4c18e51c987320b028e3c1190289471640e9107a20e464a3adc75b01ad470e02e827d2383082411447218e42035a89ec32501ae44f40c651bfa30207c28dec2f1075145161039144a37701848c551b980d603bc0558081236f45fc38c4251864a09428dac535188546ce04c82508f0320ac3c051b1823607028d7c35b071d46b6418879390561e4a8d5c06b01ee071c0f881572353454c3a751a781ba0b028d2c81d058e4422871c07300aa438a8d1c105233146863eb87a30e39467e0308144a2df0274082828122dd46763fb87a8a2f30d6c8bc519b904a20728ccc2810579465e06e80e522ad20de03a811902cd207633c869c8fd720ac3f547f7903e2072393c72701ad1f863f087f7106d1e9616382d68f230e3c3d28790a32b1a0c29c86cea3270b1c16a51918bd642ba885c2c906c20ca2416c82f105a442a8c7c72b10521c2a8c6c4af0aa11bf608186fca317081c114512580ea077c8925179858e45e28c4c0d722761da23b3c8270ecd461e412869ca1c3015c870518583c615523afc8170ebd460e1798168a3031d3c8bfc8170e1905a603a8168a2e301bc8b8517d82e607c28bdc06d01ae45440af517985aa43dc1945177905e1e428bac0e9071145ce883869ca2e3010403f47818f020b5238bc8290e2d44ae32d912b0ff145be02e80c2a2bf0264037820122be094c8b6c75d22d720a43b4514fa29e1d7a8b4c06f22bd452e0e281a501ae02b43adc71f104e1c5237ec09d00a6030a37dc7c501ae1bf439446f38eb61d8c37986fb0e121f0c8a551678e46035a37cc0d70e3e1c8c37986f90e121efc8a5d14b010545961d7916381ae100c3919161902e1efa8afc201047945761d984db08111cd639a8156a2b701fc0028156a2b302ac15a87170eef20a43bb515780aa02228aad15101ad45368a680d6a2a7205c39a51518e6a453e40b8722a29b1c9486981568efb1bec3be514b8012100a399c8270e654526036804301ee05cc8a3c07f2237035c88d8708a28b01dc17882468e8f201c3a35131a2621d6a8a1c1cd02ad4506413875a8e8720a43a1513f894e15523ddc8270f7544f63a1913b90521c8289cc74b03e544de88d874a833b027c0ce4761820602220b1c11902c51cde39b88070ec144d60ab807f22671ccc898c8270e1144be3a6912d90521caa895c82f102944a637d8762a24f014c044512585e6058a891c105057908ce3b180d70df61c9a115c22b004608ca890c4510119067e04f819ea23f080411d419f8242067a88ec2b501ae1dd488dc8270e3d204603b8207048d0236039808c8e031c0440851198cf21b3488bd0a70d35445603c83b90829444e01280390451444608382bca153027c0cf478f8cf242a2382c7050f1d43de87b8790a21f08441098670a1db0d3487647078e0e20b2886c0b70919442e33c86cea1e743cc3c8510985ae441e40d910590561e0237fc81d0dfe440e3d4838e8e0f1c1c40c869ea2030aac1c750ff8d2219cc37583150d6543f6866803a8f4b1c1c3d250fb8d0a1b3a87cc7a50f1320bc3c447838f060e4437f87a8a1ef20bc3bf50f582a60b9a39fc68d0db91c0e381873ea1e720bc40c50f18dfe1e3417347dd905e1f72877c81f0f0543b605b81bc90171b2c325882d105e202a875c6e30d6143a6342835f05c9439e010803707d9439603990e3820e0222870c07308aa02322a7c3c10a9d437e86f8dbb084e36d286fc43b1b7a10ac6d950dd868e0d0286dc0dd01be153286cc6e721af0d2c362443b887610946dc441180f2104286ac7c121a7201c39b50d1882616fc2e48670a19f038c073803aa19b082c1068670a19701e42528410a1931ab428c50c7895e03aa862c11f098d430e34786b4a18300dc0a350bf80e6022285ec11902811ade28786b6a17701cc229808aa17312fc3dd88270f9d180634686930c01153e05184a508dd152e2a780e90a9542de6f481751c5542d61a786c4a1670d3436250b1841e097a857c69d0b16206c3fdc82b0ff542b603181c0a15719e42f085e50bce18bc854c69d0d9a429e40c90a5905e20b2851c1290335428633f869ea13f194c16a509d8562193a84dc2c906aa0c9a135c2b104d5) (ReplayFast.packedGroup 6 0x1f1a973c02104514b96876834d01d602740de52e38772110c208527983e249e405552e180be03121b5c32506d54b7e030822ea5bb1c5c3de52db876610bc96cc40325af483c04152d580da136c86f90d502bd4b4e023806d01e24b3c41492d18e661c52967c1ad01554b3633a822ea597011407c843901054b262bd8618a58f01142118403258b483c04052c380a60312960c1d90242066295fc0df0af6190295ec0ab24f207ca95dc1072177016485d52b983a60b840ab52b781ea012c23d80aea4e7188c93952b580ae115404552b380b60512958c1df02c94abe0218082a44b160c91245d58b9e175433852ad8d8e15521e2c3c5078619c289ec099054244f28c4c09905420c948c452aba26208f2954c3bd07d94a9e0108164a54b14d40f952a383fa4764898823aa543112c045529f888a104a94ec4950f8d4a6e03a81df01d50e7e1cf86c4a53300fc21a847b01024a5e8db80aca52b189430f50f9a1f20e3a949c021217d4a462ba85a0a51b0e141c3834925194a3e0f18380831b0c9415087410ece063400a8256831b0c940e7818ca51b0b2c1a0528b86de03aa944c1e3218d1d5e0ff82530eae088a943c641250b15ec30f52838ac212fa940c3af0801207e039881ea4ff189c149527d82ca00dc208527b83e602b493cc7170e99499e2579266a4ef12ac20c52758956105a939c5750c3d49c63968718a4df077c8f4526da30207ca935c3b924d312ac20852678db21902932c0350289498e1638326a4c311ec056525f87e218a4244525d807208ba92dc2d5220a49663d3838ea4af15840f952398b3a48e2144c289050e1b121cdc39b0d8949561dc8410a4a31f1c39487090f8a4942929c6ad0a2d494604180090801156e2ad84d503e646a40ac524f89b6057a89cc7c722714936266813aa4970ee420c52498db21552923c0832262447a922d17f0105490e25683b90825490602b90bea47f16c491ec3af080548ee0ef8162851f12b4075428b851e1b0c1455239877211141f852378c4a1b1291ac6d9070d48be356922ea46716741f8523183be05a2917c5570a31487e8bf8084a42345fc03f520d87720fc2903c76d04a50efe3138290877b0efc1de8670a3ff07443e3514380fe44cc8a1476b8da60e1a3abc7570ed547de02a90bea3eb04648cb8164a2b303cc024826922b147c62269212a3d304640b251e38892105a8ebc173228546e635686068f37016c8e34311a2d61e6a184c3090cd20c42391c0770e45430601290c0a2b302548ac475b812a1d6a119c06f0465453e037914ea29703c48a550d180f243428afc49924191bce03886f2a293071c8a44251813209428aec0fb23fd455e04d9206a24f0a948fb50df89364572417c095237120ae2f390de9053071c90f482780f2484240fc107224d205e0e391e8902b071c8eb4813892647c2404c09523e9201e14f915e90070184114443b887a10ea35bc6730d6d020e035808280ff01ac03f408180d602020c6c097031908ee037823a815f025405742538132094a0c7c097031d064604b8190880b01c4202440380e2100a055c0950155119604d8464880301c4200440980e21022203c071080d08fe037823e848701bc121423d80de08f2120c06f0481057e036815e82b301b40ac415b80da056a0aec06d02b9055e036815688c7026c23144678136119a056c095015902c604a80b084af026412b4469813611a212ac09904a9200603a91568f1b207c3c6476f90561dba00dc81700351f9640b87e48eaf205c3ab472d902e1cb23e3c82723c51bc641386f08f5f209c3e347ad8f5e1eb23ccc7af0f311e1e3d787868ffb204c40147f590261ff232dc82f0cb51fce41788008f471e8c3fa47e98f461fa23ebc7a30fad1ee63d187b88fe31fcc40447598fe61d623f3c8070fe11ece40387e68ea3201c3a846f590521bd23aac8290f651bde41487548cb7205432d401b8dee006a37ac6f500351bc6378801aa37f03dc03591bea23f01bc88f5143822601b48a15227838a489a875c67321d5430e33990c2a2e3019485d446f814611ba063c09d018d168e33a85a2848f01dc123424b80ee092a124c0770491093603b824c84bf028412f50b1814242c2357c6730d5d104e03c841282d701d40b5408f80e6023a062c09d0189030e04e80c282cb01d40b245a18cea16822d4c6750b51169633a85a48b4f19d42d3408b80e6022a358c6730d611ad633986b48d6719cc35950a3813e428a0cdc09f0335066604f8198882b01e420a441780f2105a865c3c121951cae37286c48e1b03f40e2810f02f2068c02091710e161c3441488170e561d3c09d852703e548b631486c4a45705fc0f951bfa37e01fa914c2610451058e03a8162a44f025c08781a3031948962c0803a8ee7204c3b9522381f245c23bbc29b01fa0e3415a47698eee1da23d0c05b027d106603c841887571fcc3d043a387561af41d147cd8f461f323a0c8270e81488604a80f304d20124055521f821a05b40ab521d85260414160521b840e08ba90cc2070459485e06e80df0aa946268c48256a42b015c872521380e6015c0454725970e17a45c240d78e4a035a3b0c05300e61d82908c44d01150226015802301111d6e3ad80ae81230164048472f900e1cba391c06b01ae01ac3914735871a07c2391c2470e460b7439a520f8f76)) (q (ReplayFast.packedGroup 6 0x3c440b98f70a4e3108c8265233805a007491952118b3a4f6a7a6d2110e3138160d692709bef37dc7a681a91c0937de0d681a31bed505e39981569dcb01e403a8ee502de39baa0ac6790d95504e31680c109194d8e0e69362a8231e0440d540f843a1642938c0ad24e204eaa06d4091b311e0e3c187a4a81701e40398d3f084e34d296cc019000e4b629fec07900ea01cc6a984271a9943ae34690ea9d6301e49fe8429086a3ac29fec07900e634d420e8d32a27701d403993fc829b053c0a6913aa81310a421a9048a80f4b740564599805a00742cc83f0a80b1a4418a9398a4b70b1492d52c7875e4b1aa01ce4105a950060b98846a7fb39a49fe8d2f00ea01cc9ffc16d1a914ff603a8e6900e63572734ce6902e605e47234e699cd205bc76f473784861cdc0af53fb9a9e05b469c53f9805200740a24f7982e63de29fbc57b0bc14fd631886caa7e70e2c9f353f1871e1eb441c53ef869e4c5a9f6d10505ad4fae0b981791c994fa69f183f0a7cf036c160486d84e60ae2431c371068a0ea2420c86d10812156431885507fe21729f2c62b0b514f8e03c807727b94f8645b93df8a4e22aa9eec5730bc14f6e00e802b045d39563608e54a7b3115404753d7a17e008c12353d58e1e1f042148401001202029e9c6150c2e176a9e8c29904654f3e379823ca79b0d1c19e53cb83b205929e4c3af083e10029e3c1fd278b0a9c11e53c38806035411e5245897e49143e94a1580a62852890c05922411f2e3da87caa78312b420953bf8b9a4d9a9dec63b277715ec2ed53b984f20af29dbc481276b0eec23753b38d2a1b729d8d10f048d4ebe06193ad86921b120c8c51b03214eae03681d50e4d0f261e48670a753036c06c83bb00c600ea98cc29f048528f6092816a942b040c045498d869e06f44aec1c1023642a2473c165062521ee1a29318909b213443d895d026a28f243dc131026e270a426c98d142a04cc5a448419082216409b884c90db239c436813510f5239e099813111cd4e9e03b8249006203aa9d2c81b0ff6162286bc3450d891f6634986da8cab1bb486b458f80aa02321fac3d107ea134432a86590b1e390416b43f58fb21f6c3fa878707e94de634a837526f14e8e33c869aa72f15cc9cb53a1869e18b40608290a73f0f7c1f3803aa73b0d7c1c8528581460284942539b8d1e4e6637586b0a5574aac041525f81460274019801f24be121a9cbc5fb0b414e561a986dc9c2b09a470a53938062091a9c8c0a3013a1894244538f8c8218829c6c54d0dc14e2e31786cc9caf39a472b81a51ba14e2688287a4a70f0b5c9c2c787104a1a7a9c1c09d003e0284018822f05254dee33a862b0d89390e2c58e418fea1e126fec2c505ad37be1b0878e925317c445d490584ce098c70c48eb9c1a09947d44885912a087445d4871814237bc43881a503523992438cdef013a02846e681a31bf9213e427886f869a216e04e802f003e027c0a281be909f211444288710a5e23ea422c84510de213c09b885a90df04cc09888ea908b2114437813510fd2216482852f0a422212482c02f003e04fc9bd80a1013e216c48288eb05920b5c3bf878912521a2c0a982e71c860c9472050f58d1643d29c0c7870fb54dfe04e802f003e027c0a281b8a6fb007c0188228a6f70384017816aa6f31b9c36f53738b7a19c27a2c34b013a007c050803121b2395696682929bdf0274050809f1bde3d140d68e54a5b7126496d4e01803e00c41174df39be64dcc73581a91c0143c687888329be737cc7a45377813a027c7a38df1035a395a9bac03f010246dc4044df9835a068c6fc4e5981b20af26f9ce59035a37ca9b9c1a3034a374a704c1a91c114dc61078248a6df44cc0ab536d80be031a9b5cac915720f3c55644df8ca2195426f4217842a085c338536981320a5c3935367840e0922378c06f03fa1bc294fc3b9253d4d962da8406a6c7044c8a853618136126c3e3535f854a075c8b3422183fa08829aec5590a854d6e0828277018d4d660ed833703314d5e34086cca6ab12b420b535384e6082412f482d905a20629a8d20301d6027c1a0534f88ea11cc6ea534d8c9a4d2e3808820a58b4b1420041779bba05dc6e153498c4218942375347862e1aca9a2c49308524b5c2035343807e4d0623a80aca67f146c231533da36e02aa926c04f24994cee312861aa31f10dc266918f01014ce608681131b89463e8c7813aa66f049c854515180da454299ac06526671674117533180ca00ea8d9c1ff04ce46ca997c57d265b1a5c338532b856e0d2c31680b905211da614b82b50ed246ca994c29703fe098c129532781be0924011808aa64b0764090816aa62312949885155838e45540ae532383b60cdc1c05321866e097a98fc285263b0414063531ba1de1ea298cc36d05960cea98bc0c103814c5653d85f114ed4c4e2b8858a82931bac3624143829200840a153118782104a1fac2d90cae163a1f5c3eb004a0fd2987c05f09024c361dd83ec8a3b14ec28e530b858a0d7c17353098f2a43bc3d2530784b64372982c5750c314c0e2bc803aa60319e434f52ff87c6123297ec7550fa14bee40d869ea5f319d491652f78af215dc01d52f5868e1b128ced19d072109b6158826ca5e7096c30d52f184b60cea977c2c706554bb603787c322c244a4975d167002208f2974c09b093a) (q (ReplayFast.packedGroup 6 0x1d46a681c7021a05b40ac91530e9e039401480ff03e606840d1819b1ab10cbe0d680f1015907b603e807300f201d46a68d9927c236cc0f68db502e210ec279856d0d5221920f6c07300f201f403a8d4d03da05b46b041ed80e601e46d993e10aae366403e8d6101fe07b4039807918ba106c28b86ad0dd20cc426c86c483db01cc03c80751a9a071c08680771af6039403481ed03e61d3c3a691530e8620a495c82dd1b4a0e541c08323065e489c6ac41ed80f201cc0d68d2101ca036c03c8073005200740d081a31296030a08ac1ad24f5039e02380f11c0901f6073807d00f201cc0f6807d01ce0454198c07900e60b7c6d58db3086636e216fc2051b5e10746de41159d0e045420d90c8822b039c08a807327f2349a08ac0e700fa01e4039811503db36646cb841d1b350456073807900e604549fc8d34822b04542998331022a01f4073827f09b607b213fc07500e6352c20e8d4e840b109c6d641ed80fa039c74385b7022a081413f86c505be1b9437686ab093e072c272893b1272244433c869f0bee2084380865b03da123216fc0731d6234e20f6c911107e139406d807300d221740f481ed11020b7ca0981b522320afc2cc91271aad196e2fb883f022a127c0e58e8709ca01a449184b710ba192c0f682de8b6f01cc014801d028a3142198c6bb0ad509fe03a8073066209fc6928d530cb61ab4a0e433180e610849fc8d3284ff136c039802b066223644768d3f1a46196c13f85b70692364c12f88b691db1b04361801d00561ab411486550641236600e802b050e08a2198c4db0d86106c19886c300e634fc6b885a90b6e2364476821d126d0816073807700e64fe469540e7840a10d4073807927f23aea6a0c2e1102934de0b983a1a4da01fa198c6ad284108de13480ae840b01e403e80e700ea3caca008f80829b15cc2d040e780fa108c21480751e5a39f408a407d883600b400e83ed005200740a280e72832045403a807d09b6393203ec0e7022a506424f8f830836163474384e500ee01d4102842f1d921ab47268e8903aa0cc46ed848109063b0c1d983a11d2a026c14c80f9085e01a4746916700fa45840a68409002a08dc8bd433188361634356847106623a54694d41f07434f9c1cfc3a1073d0cc6077803f00ee3a24034801d00560a641fe875b1cfe09842ce822c840b01cc69c40e7822a506424f8f831d0e106c03a80730852109c6928d3f09b60cc49178073040a167469484bd01cd081604a809b1a32120469b40e780e601dc69581fd040a01d469281d500d21ca43d1854304661b1c07380730b5618c43208d40866350642148f83084e01cc69f8e870d5a0cc2a0ccf831d0e01e49fc8ebb00f201cc69a843f1d82502e35693858836145a8d9c1fd047545a61cc93e68b7318c42dc51098c620d7c9ab508d9a5e3a7c2148ea09f073e0c9fc8ea09f073e0c00e8073005210a40a28d2e9f0701e49fc8e9e9d8f19f434f4ebda2121a72747c0e50dda1b941c34e8d81f20a643e391510e12001403f4e87a7f201e47438e8d1d7a10f475d4e8d885a10a47624e8780f201cca148d349cfb136c4574e4b885a10a421790969b17080411945b7805200742db4d3d853e46ca698c21d05b639042c84d2d853e45a213fc27f100520b6416881c929735641a38198916f362c13288d887fb0a640fe82690eb602bc1fe87190ebe08f23fcc3811b49196e014801d027d16de1a781468b671a34357459992220ac446c458d805a007433a83f089bf137c2dc4115a7f2045226ed3850f491366016801d07e218a41f643b59f0210a47c1433188361822171c81b220a37f2101c2e120ed045e08b843d087e424208bd08d0882423a08ad3df116e045403c80731a6a3aec21f8ec1087a3af407d8eb1190e3afc03a8e4b00ee3a1c9ef841b01b600b400e85631cde071c0b992330b320fc473e86c50b0a010c0fe91d90e161c3c37b8751044607cc0fb826103420e2c1a880c31bae06941338e5d06623a3208ac115085210bc76493df116e106c08a8423283210b421493df01b601dc03a802d003a3b1c7268e891d6a3b142b18e7301ee071c9f592330b320fc473f86c50b0a010c0fe91d90e161c3c37b8751044607cc0fb826103420e2c06183511bb606941338e5f06623a3a08ac0731a7a4f7c03980771a5601d46928d2f01ce01a469381c7285a34ec69c8eb12816124c213841d01fe1ab408a83ff09b2137408b82050406025404d8d19276e34da102c07300ee34ac06d82a5053234c48e48d2c8407071c06b87270ea244a4101411780e634ec69786ad00ee34ac0fe8205022e34a43fc88190b3a163434d894a8407071c12182dd02a60c7c1c581f6822f0814101865a822b01cc03b8d2b00ea3494034883f12720b7c17182a505c2459c8bd9161002e045408b84090b6e16cca1742e380e6509c6a042df8b6a0a9c8b391610812005c1db83b522f60b8c16f942f8d36196c40c542d82ea50ae26b885ca85334ec2128d38a84f34c43c786d9127550963e0916121a6459c00781589b5b10846d654238ae6168aa10c6090c0e15cc2d3541f81b6182431582bc829b0a6403487210e4e4f4437a91290b6e16cc08a81170476196c0a688190d3621928a5c097229550761a68320a8370a948fd45e3a20a0b6a2efc5e30cca177aa0cc02d003a19d41f88c84a7b7) (ReplayFast.packedGroup 6 0x52291ac3e30b4d48ce1f2848c85c70b8c850522fa33a4282915c3e9044e169a911c7f7103948463189356a37f0fa4246515580da45528d6d38105b5245e03e89168dc3185437051898d1a1b7a0a3c11b028d13e627c84fb09ce2f528b4c4ef1379457e1b0910b235a1b3289ec0fb2489445e07892bc8ab7072c2ad50fb839e44f286fc1cf231104f6027813c876b127c1da41118bd604420c2c0fd0309045607881149cab1afc72a45b98d0216e2482c0fb27a923ae48288eaa19301bc9af50bd81ee48aa842c49526b93ffe07d93449ff7075496a436b85420daa7c1c0fb22bd196e313865a846f012411b4205885e08120c8c1d10321088602182209f0312849b24f3781ea4982799c047259d1476262851c9e2703d494c425185420942781c49922ad3bee03890de905f00fc41748f3892223ca779c1dd03350cbe023832e9de304849e54ee58bd24c4a758c35f21f53a560f19234905301b44144827820e209a404c0ef10111ade37486b69bf71b9c6fd4e8f8c464c1249dc1dd127516de2e085b68b671b8c2d94e8983ba428a39fc6e30e7d3a1e2da8d469cff025c04c92ee9cfb12ac9714e4b8cd20cea704c7f70d3938162fc86b10d5e17742ed82f109564b8c40885a49bf70dd49d9413d899a04f26ddc035004208ba3dfc7bf0006004c9624db5a5b208fa6d6c66d0bc1369e2ba8d938c46168a6c8d3490c3536060b9941a9aaf03e46a34d4fa26602026a4c057231510161d784048eef098c3bb4d47a5b24f3a6a1c201263134de37286de946f1484297852d146d1aae3558e091ea134ae7348d9c989b1a1c33e8683189934a67348d491cd205d46ae4bdd8be62f72693c5f30bde17dc6244d25885207b2691c6970ae6176a415c5ed1569045e08b882a992b041c160443b822e36f421d8dc0822f392c08b4bdf95662f762fb8aea95570f4c1e88aaa97b717a42f985f117bd252e5ee85ed17b5208e01f8822927704a4854493983fa0a9411d493782064b0a497c055217908b6104822c924715fc01d46cb8cf2445c36548f3876211cc231486587120e1c42ec345068121562e293c0904703bc99e807e8e070144219858707ad1bee312858108da186237ac9e713fa08744f4465b84b60a322dbc6650cbe19ac88782488b1b017c06143fb886211ec02580f509260ebc1fd93c90f7a45843aa87d307aa13f425f43fb886211ec02580f509da13c41ea92fd097d0fe627684f109ee303a1dac09700e2134c0e886fb279105461d7849308f6012c95b875b0e3205448b0840085bf041c9ec427f811e023406f8203804a1042088c67b0ae24e9434e40e58b6a4f1203ec07502220b7c072807d040610b47748179108d080e03a80731aa210946a74185835a080a088c2df076a01d40398d4f27fa039413f81112422350a088c07505be01cc1da8d4f083616dc072827f0b1a4ff4356807d1a52351c0808427092601dc6a284e500d201340fe8847118620f4457829907fe0fe433e93d1047a1a6c3ae881910461bd43ee8703022206140e584e0876b106c07282df04fe01d403e812d005a00740208429085e3cf477393eb01ee0fb491984711de64764384870b0f5e1c5c1978deb261e3cdc24c83b308c909fe03a827f084610a479642df81ca01e442a82df08460ed432d85b701ca0b7c2118429085e215484486ad0836217403b8ffb00fa05bc03483fb1a52409216fc8550cb601f42db80e505be05b49c280730d5a24dc2108d5e85bf215432d85b701ca01cc47988650d5a0b7a479c65b08361a6428b48558cb616dca05841b0cb616dc072807d124621540b7802d003a0fc447993e30d4a145a479c07700e624dc47985b11ab523ce497813511e524de0398d66924701f40b688558cb616dc072841b005a007449186a527d22152491c41b0a2e196a383c7070d9504560238114922307f49e848ed835e07ca46cc6ff0d4122de16e9322910306b4430c0f124f10fee0e380f7021a488c14c870922fe1ccc8a0881707fe0fec975485d8b1a33d241dc4c70ce1196e32d807d02de211a355c1ad034637ea32dc07d0cb603940b8942a8cb7039432d86ab07f62172355c65b00e601f46b280771b0216dc35582dd05c2369c0398dbb09762184747856c8d5720ec0e38073021a01a4355914d01fe36ea41fc27705791aae03b80731b020a641528d9122d2369a32dc07300fa05b46b245b780fa04b489d88468b3307541d0c4db02b1080e13480aa83f30ac41c941ed83da10d421c908e83db421421f908681cb01f407281ed025a3b9442341ed80fa0394020841b00f201dc03a80f702f207b410183a1038e3bec7988f03086a10fc25d92231e563cd4385870f0dee1d440fc807500f201dc77d802d003a48cc1f88ef10b0a07f415882228743039403e817900f201dc03a83a11ffe3cc481485b724450e86072807d02f203dc02084bb0741080e0f680e501ee01f4020807900ea080c25d865b0b323c4a32dc41b00fa03940f68203087e10f432d93f30d55196e03c8075192a3ccc32d8f348d5705e402081c7237d080e0f680e500fa01e403b807520ae3ffc798810d27ce0e2c1cc82032355196e3568d288b6f071c0bc80f70e1e1d449ef81f28b33071c69b44d98e2e02aa198c1c701ee34da0f6c07d03422102072c07900e601f40f68d6127c236cc2ab807300f2)))) (q (q (ReplayFast.packedGroup 6 0x507416186e50b4e086401680a3052202d49f1825b069e4b54a57541d869e437419d81950ed54b562f384e50c5e507419f83530f1e148496a8b4ea95f13942f3862f04b60d3c075819521ba0cfc16183530f1e2d7696a8b5ca7c74f8c19f941d832a03aa9f1d2890acd4cbe12d834f0596507499786408ddf189c2ba825b0c3e186c254846f07762fcc34c85a10bce00b42a7862f069e4f8c05a82910556325437786390c0e1164272934d0d4152ae36b86708ddf1a6433a86eea7c71a645f985750c4e096c30d861f0952028c1a7867527c61bbe37792f4a7c703ac1be94ae97e752c433a825b0aea189c30f861b09522fcca55866901460d3c060922b08da0a4c86c82d10c824f8c2ce848ca96319d4a568528a95f065419f54ad8c4e1952a55c0a3069e437419d819501d600b42378c03073a4e825f9c34f016a0adc14849a997e650d24d3c4eb134e140c4d44e4389ca2fde376856c97ab0af41d44bb5843a390a4d3cbb509ee269a5e6c4e50ad926de5e689b70a0213b45ea4b278a422c9a588c5f106be1e3a4dec4ff0a1226f24bfcb1109d6140c4bf4b11962e13dc4be4b0f961e13fc2758b10961f2c5c2798b0e97a32fdc27f84eb17a12fde5fb84f3178d2f365ff89c709ea2f324dbc9b709d2274a9efc45d27be42faa54cb410a462d72a53c26910452d7e06e838696532ca410e8b5ea94b1b942b654a3863a0e9a5b9c5210a5a2dcaa50d3cb1505527e2908b5ca15f0874857549d8d2e17729d1d34d2745526e10e8a568acb14cc2b24bf18d1e1ba428785fd0d5d2fa6374850f0ad9245e48b85210a462fa248bcc090a5a2fc203ec07d0a42245aa4cc34906fa065419e4f119e221ab479754978dca15aaa01d4030b15248e2be8922a92b2b1c2908ada8fc31f842705493a34212faa48c7af0e292e0e2908b82a91f140c27589cca91b1ffc3fd87ad101a0e3ca35864c987330e46084b238a422c8aa45c0bd03814d7e162935ea913087453249cb8a3e149c56247718a6e14e44e5426f843a1dc413754878a4e295aa42c5270a3e3012a41c2b1213a1eac1c75481a6360b5aa3fd1050e7951f6253854ca8f701e41475479a8022c4a9a3c68d268d51de1e28418a8eb06ec95981bca8e7168403282288b6717fc2d947ab8e021eaaa38c3ff212138162b98e04a71b1b9c9c6546f824a059aa36c6930db951ae31783530e7d51a61588a9aa8cf0ac454f4b55a25a1ef25a3cb470a4e147c5a24b47968e14845aa526580464992a32d39f0b41302e28f85271815518e178833aa8c30e1c19e545f85621932a2ec0350072131aa2dc3e70b49516606f8552a85720843fe85ba97c715cc2d24529a85614a25f0c02300720fb2294cbe30a52147c5f0532d8cea15cc9964bc9977e14a45e4545785621bfa48dc3e10b4d01f603e891aa37f18a405e91bea8ab0b1433f82e4981f0274051848897b3027c013945297a7065c0a2450585a20cea27ccbd309f214144e383f917fd2f4e6078bd317b1303e5fc8c0f09e62f225eccbd909d230925a8c6790cfe19ec5c6498b8cfe19f459649899312262c27b8b509313141c2778988a8a70cf419f80a105a1514604f80a1067d141628384ef0a0a26ca168c2d105a600eaa27c4bb21395136158838ea68f1b8c9a3544b8d761b72a24c13b225e07caa23c6e706e21b7a405c63110154fc69f886cc91cf0db416588e6a88b4d3440e54438c6217b432554418bc2177497ec4ad082143be31492fc980719d431493ac97c7300c2918be28ee343bc3b8543f85960dec19e541d85960dec19d50af8cf242baa05c6e328151b861a286e10dce5072857c81d0f0342bc40d86570f01500e3299402a76714dc9d94a5d843a2972a1ec21d14c550ee29d8537184950e610e8a5aa86f19b419d4e439c860b6aa1acc0b0a462faa5bdcb790a3e2dea58dcb190a3e2c6aa19c21d159128e651c851f0a4a28ea51ccc030a5628e237fc6ff0d3950c6165834294ab087452a4a498a5e29225f7c5210a5a2fba59ec5210a5a2cf2a17c13508752926290852714912fce290852d17e5308629d8c20a85b14842938b54a8571484296852717d930e629085271871309e2758c26a853139422e49938266264aa13c65d0cbe176aa0fc4db1bbd50761b88e4aa83324446e554118fe620628c8c5710cf64642981c5a90b460fa4981510186a64402720ce4105b52f4e27584ff17a54f2e9e590a0a8171a3436d45eb8cf617aaa00c21d27fb0b1416a43c9878e0f229fac34505960db419e45eb8bd61a729f9c2cb265d4fa683e9079083a41ca9efc45700b21172725ce4b0dbd4f5633c868118914f3e86e833b03b6066a9e5c2c5282110ee21d869ea78b03a41c353b38a72306a9d2c34b02910ff607983fca3131b8c8c4522f86be48ba977c18725dd4e1601b802502894e0601a90a8a6cb0b1416c535f826a0b5a9aec6730dd21b129abc32119594d26342835f0d994d160968187037d43de87b9262a6330d6c40e90f324c54c4e34985e4a60b17b49619223a44620ca97ec3e3272d4bae0ec812103354b56a0886a08dc30dc437052cf8be219320a6c5f902994b0e34093f4a57b1a3c2ed52999d4a191c75050efa1de0b6a4b1c137026a258a21dc5e31035045e08b843aa4f714ec61152798a76410a930c025045d491632e86c48dc31b9c37041498ce6) (ReplayFast.packedGroup 6 0x18e46fd55538c56168a702c6e30e7e3814a0554b783ba52daaa8c6930c7217727a1c1cd03a23d0a775c1cd038a0744775554f8aba07d28acc38d05364562a24c6c303793d1e01c80310056008c1a485048fc3081c96f46cf8d061f843674ef3821a071ca2447cb876211943e583d69763014c5d8432786c20b241934df184b60cfc19d81271de52e565ca8f471be155362988236977b18a42d44b95835a37c2120c2a504812dbe5de8b9506c22dba743c4a11d0d4b1626b92c4aa9703bc0415549839203fc3944791a1360d543c84f4b8dce520436f4e03879e16226facdf50352068c7014df59bea06b47a54dff9bfe375a9b4cdcf1b9637146e38dd71bb201bc88f81c501fa126489493689cdf00940454e619bba39840d28e749cb7396c0d28e6c9bff39bc0d28e5c9be337fc0d18df09e8f06a47a35547aa8e2bac2f48aeea87b2baca1e8a7aa6974d2c32755478be217b45745545a72603aaaa1c04301011dee3a8877a9b6f0d340de4db19b6e146c6d855419d9210a4760553f894e4ed2a72c1c702e65392a9ec1752a77135c4ac5539841e171c1244ecf9d9e136c7604217842e097a89bc29b226d3b5e0e48ed6aa6f0ecc24c8402aa6b00fc040432985920ca2a99c1e102d148260e39208aa63071ca979209a412055aa97c16d1ba154b623d832f0e0654ae3dc871caa53015c11782290c561682a92d5250b623f042c3906eaa4f0d3c313935caa4b3e7c2c38ff0aa471ba42b6525781fe495aa90c5730bf2168aa8fc20f048d465e08c919702d5547602a8144aa3712941e08418aa334bb420195178026545600c8232a507109494154ed8c4653b2a89c4a30c6d0ba6036806f05d14fb609a93ec8f031e04a01c65128051e063c0869caa231aec0a6550f848a08a2a86c4a708dd542e31885ed1bdd20d63fe8834aa13040424a911caa0f1ba428786aeaa0b16d42d790589aaf0a646ab5503836a066a8f5c06b23d55406050809d0516223aa7fc4730e0535960ea84d51ac953f624f93c8a9f7124c26b93c8a9f312641d98400a9ef043c0e2818ea31f01048c754f5839a0562927c1d5249d53ce1d7841f29e313341ea52d1865e4b4441454ef804a11baa76c5750c3553ae1ba831ca32b03e404150f18af64bca7bcc68321e246526cfcf1b1ef2367a420c8411bf953a61638328a9cf0a1415e54e581ee07c48c08080a113108c844534ba6961a72a71c16f02da359aa70c4db102d537e164835505c9537603c807700ea1a5ca5f866d06254bc61a392f0a9b74bcc12d9436a5e7189c97954d98bb209220c2c04703090dae0e7836aa58b05b49624a498dda15aa51cca49147148ae316922a8cb70d1c32d423781e608da799c0f11e650896315822482a301b40a843fd80e20ff28eac2a923a94536036914ca84b01b4a124e058d1e3812962c1c71ac9241621a80450101205e0b989050852434c40b8017000a4b12a6bc05721f9535615b80eaa9a715f420854d1a1ce4cbaa67c0550115533603183eca5f719f497d54cb8a9215aaa64c127033546768ce869ca9030ddc07551e1a9024782a63c059011953161ad93f0a51b199c334812a97b30d2404f80a101c24a345ec4bb18206031a5d7cbaf176214b45db54c38b52168c2bb83eca983175c3384bc9869a07024cac35b13292f0e5e485270a5a2f0aa5fc6970bc108962bc82250b4552f60e081bd0236467a626c03b032e514a596cc4d16594ffe17c8670975f14842918bae9cd339a46ae93ff1a5d52ee131838ea973098c93153818d923eba802c09f01420d027d1c6bd038138568028e151f4541569c0825ea0a340ec82886c920a93ba60518ee8a96f078c19e4af786be0d6c57b4a8f951e14b454853e38aea4f8aa5ad00b1c3609a47d753e38b464f8ca39c0650b4150ee38b8f3780963cda973c66d041651ca958c1db215140e601a92e69dd30eec01d4d519aa239d469d81731c9d359608681589aa335946a881791dd135960b6816f1ac90f1e1e3846e986f0c3c958830a983f50ec60f8539186d20567cc8dc120723d0440a9000a967064c0dd530b8d0a4c2a9b1c4db26c547861ad839098731a5c9d18670955301040404a9995162a641aa8aa8951b2a348f08a809817302c61c54b1861e52be0928670a83b2b3c2908ae2a7c715d430f91c10b454e8e16682cf00752a361af836115191c1e33c87069d1b01bc74653a1818212225ccc4ff1731276e8209013071a3dda4ebc35b064d26961aa89a4939b05e46c647718ee2275c29d89cc93ab276c29a89d48f7f01c43df532f80c6051296aca6f09d629c25b5cb9106c22daa92dc69116b9446608e811f0ce12fce18b86b096bb0b3c1854b338402437a4c6c0eb016a263256cc67d15b12cb633d8c2e8fd70d5492d46ef94da14b4537451d96e62a0a16cc2d90a3a14a216cc51d05b2189c1a7935d122d14765f985750c4e096c30f80a3069e030491593a108da0a4c11282c101b600ec0cb81bc85b32fcc2ba862704b6186c30f84a908c218bc1a7867508de0eec1e385a70b4208642f3932f0dde1b14372941d05864b541558281038206f4096818727c61394350881b220a1fac16c8b5d2952147488c8b3306be2cb25aed3a316b94f8e2b385331352488e9119414a5ab096c2ba86270c362fcc33a861f095211bc1e383bb0b424cbc1a786ef0d8a)) (q (ReplayFast.packedGroup 6 0xeec1f848dda2a25094467c0170801231e86e81db067522ee4af8a3f026a285a45ac995132d22ce4b189931435229618992e704552286293852b13e9226e44d81ef03d627ba44dcaa103d227ea44ac127033122261248312910b2e045d38355177121fe5358a55154521e61a6814290eb10a420e8dae90e3041c047486980c6471a427d0a121e6426a424c6ab1cc10d0eac688ba804f009c2fb85ed10924dfc427852f0a6224841a18918909f21d444490ef10f214b443f48499252009a1a8c32106190d0e051809d07c6121a071c43f08723ad2013c027013a00bc00f809f028a06e451c4027804e038c01988c708222fc420c4311868a4012175c62d21690ae6019841883db19a433685da835705bc74d4189858e4782070c5e7085e07b2053c35f1be5009e05388c706220b7401380d901460274017801f013e179c4528343109e0bc41758895109203840c488a106922014434813f057207a4098887126d206ac7294189804e0c441a185e7109e0bc417580e11092225445282dd01460274049802f003e027c1918351069e21a409f81e902621fbc4388e531b8e39c47318499031203bc2d8829f229d0d469bf835081c3038480283852b1a179c45d87f90bd22302427c69101c243ac35883850d7a22121a1c0270622027c0509431114200bc00f8895028a2124452809d013e0d0c0dc88688687028404f81e90262394c73283251cd50c461888027062d0c4607080270142027c2f390eb070e0c443588669068603840718555070e229444d88cf114222d4459835524f10c462f390eb01c6028c05086bb250e1872013c5e7280a213c01380e101c603642f394052a8a028404f894306e2219433683111a3d223e33a862b0ca922161659004900b028404f82cb21b91fbe6fb8dfe814f563405347ed9022508a368c0e1109e0e02188c6691b5908c66e485871ba9029e05380d9003e42fa053c231014e238436888c1118e16b42d886c705ba027400f80a10062027c2f390eb049208bc6b48d731aaa346c6c281ff04ce1fb46bb836b062209423f6c6c705e61b646a287ed1b0508c647088c10462029c47086d10bce16c446380e1006250141c28249119e228469e8d768463029c47086d1003e0284018809f0596437411888c10b621fbc46e8885049235a23f7c6d10b62007c018823111c200c41248895111e08746b440a791c21b443f78d5901c61904018824b014635f424c809d1a36027c6aa80a11ae601c40708d850b5a187431086270c4a19b446f892710ca348405480a721f635da3f7c0310496028c05086c70fde35646b98d7d1b0a12641d985ad054618dc4a4880522c217cc20147ef8fde35662d888c09a43027c6aa80e1005e044c69047ef805e0384018824b0fde34860b58d448fdf00c412580a31afa126404e8d1b013e35540508d730d8e01c408987ed1b061b646bb8d7f1ab603d40d290fa8fdb027c6aa81cd014635f41d984990066007c26d851b0a8a1fbc3f691610f921004231841b084211c41f78d789a3f038c05180a1271d238607080a1013e238468f8d210cd21a5c4324d218bce4eec2f388e127ee347c01895591a42038c05180a10bce4a1c35d86b1118d347e47088c70bce347c347939327ed347e04f80a12862179ca028d1f119e228469ec35b1149347e00f8031045e028404e8d1f1b0e35b413380d9058254024a1c0a1013e242a489c0a1013e0d1c19f490b868a0cfa470c5e70ff1217677d920b03211fe6349857b2ab51b462f38db10ff2027c6ac80a11b12317406c89431a7a1a4c9dd86d10db2369442e83250d86242c86b92f512260afc47082b11b1d34f64a180e301c21552690c0e10142027c17888649287027c6ac80a31285217604f8d59014236240138033003e3694a29832512151fe604e80d9003e028401885e70ff250141178d6f10ba0b04145485d813a34840508d8904ce223a3fcc68f0b560284018809f0bce091c2f0866d0ff2217442747f98062091c6bd801f2b3a02846c487f922da34b23fcc0a11b12080404f8d59013a348407082671a7a094419187f89b6323042f488ba928736c44a1559d845e35ba981c6292605566e31485a0ab330d1c13b834103b603aaabdc34f2af5565eaca85250a42289aacaca290a5e2e8aac9c575006e096c97992732b2312a4237558d8142028c93955818cea5602abbcc652b1a34324ccc4a90c81261621484352aed25464c28999026e2542ac7c46b0c3155deabb8d00ab1b10a4680558b81f64b1aac4c0fb01f23362ac3c10d02b508fe0fe823eab0b129c2578618a2e719fc8b993fca4bb019492e83f094bb2974572558389962b0aac0c281045555fe32b82d4a867295c33a9432aafb19d43398608aaf753541d4557984b621ea895d12b0b1155de67c806529e555d6153829919bd55ce0fe9571853208f2ab7c717065d1ec63dd87b0aadb12041f9540781ea53e423a9406aad703ec482520d80b24832a79c675241930664c8821d13c5286652081351431305660a85e91831304e2f685f11825273e28189ce93bf04dc4fd49d5809e53ca3b8c77113aa277aab4c6970625559e31395658af6186aab1c57b0c72186aab0d1190075557e185830f03be52c40b25395871e18bc9ca555d843a1e02887c6710bca443caac555b8c72176aaacc2fb048d555e17893b0aaab) (q (ReplayFast.packedGroup 6 0xc401593570bb2154c6d28dd6a6af083c6e682071b9200e4018802b1292375c26d8ddf25124d5c08453338bb2252285ac2a31bc60a5c6e7855326ad3a260ef816a9b6b10bc2d88db49b07547c6e64307820e092485f86971b86371c9b98de1007a015c02c82311ba20bc46e98dd51bc2376c2198dc701fe01b4083808f060e112c6eb8493075e42d43de91610eaa43cc1eb8dcd27a634f2183cddb1bc2115c2ec8d82842316dc24980fb08520844a29803d008601146e48dd5040e4cca108c07118d21c248bf87bb080616ac9b88249049a373401a821106020c1c3388dd321e6070c0eb81cf1bbe37147448f472151514e2148d84a863091c01a8166a83f0bfc33883bd024a131aa0cc49127b70ec423253d18766100a9ddc00f02ad4e3e3228dce8e6f074c03682e10022459c8bd875f002a090a008c00f00221cda9b9c1c703923a566e183011ba5154e2e38de101be037406c85531a3245f45d545538bb2375c2e38de101da010c21780830aa61c225d5cbab1b9d154e6ed85530926125c6eb85d91bc5154e6e38ddb01da037c06e87330f76010c2d5809918d24dcc6eb84291ffe204c6c280170e1e1d449c780d105420a8c6e98de30ba2175c9dd8dc302e6136c0ab8ddf05ba1b6474a85530716155c0fb53bb860205ac9c9c123295d4e3e03591490f8e370c0e281c91b8a374c1809324a6e7376c02185cd1bc210fc6c285ab0e1245049b98dcb0bb217346f193758c8637829b9c1ff053e08f2898d13101054d5e6ed937301da041c68c8ddb1b8e4d5c6e5938f1bae4dd4124538f9b8e041c68c8173038e02640358ddb01da10a440b84db2a86377c384917f0f8e43cc1518dd326ff499c6f153758072037c20c53738922124c9b4cdd92a36375a9abc09902e6071c14f92a32292506c16e8495092e37446e98ddf1bc64cc61cc8e94a55705cc72952a589b6394a8c1d1831ba14a1e0bf8084a493078c92452799ba245146e4520b9bb6041c6e7844d1cc547ee22685cd264e104a8f0c01f014603640138dd91bc2022c6ed844d0a82375a8e3c5ab0c8145f6039810701d544d66e68273057543ee0e4829b0f8d43ce04c82a122cd43761de9330a16b100c2d585b11b9602241244e638c9237822a0ce6b01fe01c4248809b1cc6373c74385411f42459a75ad13503ed398e7318ddf25764d3c6ea810701fe124416f90bf1bba008494187d322c253ec8e88dc29cc74aec9a780ff0922157425f87d322c253e426982df1bb9150624883b322c2100c2d594f901fe01c404d8e871d6a377c0e5855d09b61f1c06b8dc30f9e1f9c7318ef10c8e037c6e28de30c82146c36385409d6b3ad47d0c1c7038a370c7788dc49d6b3a1c038809b092203fc3e387cf1d6a03fc2488ddd25064d3c77dc453298d3ad6248809b08aa43846e48ec31bae3ad42ab90db011d3b0e93a85ab0b9a506275ac4910f9e44846ea934f083a12fa743c29705320a746e68dcb2a72378a735c41d1baa016420d808c9ccb07f414c849300e2040406f84af0952377c6ec809b1b8e072c2ae93d10f8e16c43e78de11cc6107485d8dd49cc7124c25f90bb269d2d9e0ea81d116ce370a730c6471b9d37de0218d8484a3083c103828b1bb6124c03882611b8e03fc6fb834b0382094472bc3991ba1394e0b58dc284a3083c6e68099042207ec01a8dd3067635fc15081990e4209446e24dff892e378a6fbc20f040e32541454db1840e37240448213041e373410c80df020e373c14582631b6211342238de10b4a08c452f4db1807210426d6c41101be022a6d2d289283d363e3238de29b170ebc6ea4d898c8e376a6c3c6491b9d361607d80829b07190c6f14d7f8392371a6bec2f51ba135ee1788dd09af3111c048401980de1ca411987cd003211a2436c0df10d935de04c8d8a9ae737349918dc49adf00640724d6d82020a9c6b4c4291d0d356e2498dda932b16bc51e89948483376c2d58299147a009c03d82ab18d21c7c2498497092a375c6f18ddf00f2371c08492891ba635046e181e10482432a51ec00300224aaa2e7c09b09221c7a120c40d004e173c2d58079147a0b7412091410e12020c01e8165181b049461c4bab8c92376a51ec16b147a048c2ea4b959b8605dc8fd4b8d869207025b7d3711b992d9e9928dc4961b070c0b44b098c86376a196c32d069e097a2e1c5c326e52c0e222885492b70d3c05a81c092af255c4ad84fb12c12c06281850718192be65ca8e5695ef2dbc5d58355171926b65b7835f06b62d9a4d2c9a515f22c0c1b08b0c934b2bdc58083551611267645a89a5135922d645a899c9ab342845c549c981ee45f2463c347118d25e645989c8929f253c4bc8a09026a28124bcc13102662bca4a7c97d129e04dc4bc4d55a7b6365a6a2d34f1d6934f669e8ec308ee376a69ec47b08e63762690c32504ad346e68d8fa105363e9268dc29705423ea262fc17302b92ee662d899718bd29562568a54954319d490d4a55a9b2176401c8418947f071c26b815c84a345ac1284a1b81de4dd250bc67326ad265e02f8675077655b24cac2a70e3d264e0e690d30e8e1d440ac92a5031d258e3398321190525364b3896f026e25324afcac915d613ac5694949895a10624a1c67306323162494d37126ce0a4a493c4a322912486339832118b12466339831919d5238602f94f291bf) (ReplayFast.packedGroup 6 0x378c1d08dc30112372c0ef81e101d216ac2d886411bc2462430345438112372c1d08dc303be374c15281c303b2371404b8ddb1b8e03fc0f08ddf00de3e0468c84290926035c3f3916722c2157407489270a853e067c091faa10b10749404f819bb6124c1d08dc303b2371404b81c30112372c0378dc701fe077c6e982a501ae1f9c8b3916103c2377c074841b247e37742699085124f101c7c086c70b5619046f143a19bb6124c0448dcb00de070c1d08ddd1b8e03fc49384db1bbe078c0ee8dd31b8a4ce415282e1012e459c8a6916102e634648fd923f883611542288de1247e3752493cddb1b8e03fc24980891b9601bc0e180dd102e346499a8dd303b6371404b892726ae459c8b084070836023a9abc9271bb6371c99a8dd303c6377c2ae849301fe205c68c83a11bba02246e582a7053e0a646f18dcd1b9e4d5c20d8451080e37548b087d3097e185469e53579bb6371c24980ff102e21c468c49279bb6371c24980ff102e34641d08ddd0112372c06e8926a66b376c6e3849301fe205c68c83a11bba02246e580dd054a1cdc493c5b127b237821d0cdc709ae376c212849301fe15840ba83a10e761f5c3f484bf0a5a142a1d0c1750112372c51f83a1124d47ee06e808ea3b303dc6e35133a26602128adc1df1b8e05cc6e14db1a5c637526c5c0891b9636046ef8441010a1c248bf87332192374c0ef81db1b86371426a933929e934868f180891b9601bc0e19147012e37140ec81db1a41265615389949b0302246e581c303c2078c6e187bf1ba534865ca8dd2924f0b846e947bf9b02371a2a9d51b1bb110ae07e8dc68743070c0ef81db03c6370c99c83a11bbd057607c91d88227077c0ed8dc722b6370a044c089266a3742044c1131b8603746e380891a420572044d1fb0112154a202cd7b1ba5022606e808882bb47ec16e815d1bc6370c06e87bf1bae10ac2d58249004600e4202808a8f7f36c41dac5cd049105766e183b50492091c0ae85c70aa61dde8eb8d188aa737841838baa876b037401190bf0227371c6e18d1901ee05cc3df8de302ba081c1078dc91b9a010c03f87090e221ccc3be85531ba6044c3bb83b48aa7070c0ed8553267205623dfcd1902e603dc0e194f3124e362c0018005008645346e4829d05461efc6e793571b99362e0b9892701ee070c6c5807f001e4dba6c5cd8b00d6070c07b89272286451c6e282a903b6374a9dfc0e901ba4e3e22582038406022a8fdc0dd27ad455639d87c5080d34860ba808f08aa3772215c0dd2176375416e8dc71bb612841d780ff083a34842018dd30f82076c0f190d32672493c6ef44059b8e115485d91fb1bba37546eb8ddb147e4354a7d4231857a373a0aec2490b8e3784a6c8dd7048e0b742d581c301ba10141188d19085e10ac6ef849f1afa370c26d914921aa0572215c1e103c6370c0898dc68463378485f912100ae2f8c1188974880b53646eb82490b8e37846ee842b048e0b742d580dd22aa4e3c6ef81e11b86371c08984d7147e42fc39d80590f8a10146ea538fa9b2375c2698970a2ab37740ef81e31b86377c26a8970876b37848aa8dce83cf377406e91e31a32371c85f81750046370c6e881e71b960bd412341e79bba478c68c8dc702ea370c0ec8dc5012e06e406e90bf00ae372402c81c3054a07f41da8de104624e3c11981e713fa2f8c4ff538fa3c6346406e8ddd217e371c0ba8dc303b2371415283b51bc2009407485ab0b6210646eb527f89a653f42a187e70f810ed60bf8d1921763754047844d1bae376c07f83b49b17362c8f1cddd02fe371a6c5cdc702e6370c6e88d8b266a372a6c5c0e929e649fc6f081731b863744356938f1bae03dc0e1806b03be374c15481d91b8a025c8b3916123c6145c20d844f1b16100a9c7c4490a2d478e2d585b523c6375a93fcdd129e649fc6e591d71b864cd617a9430a4ff0a9c0e18dc701ee265421f8ddaa3af05cc6e3514989b6101a493c2dd01ba091ca8f82071b9a372404c82a32292249c0448d18a2930b74a8f8dcd0546026412382071b92008c12680dd217e346408991491bc212842e68dd6a2ab03742e382bd05824dc41a5927e9a43070c15484a11a42136c6ef81dd1b8a4ce404b914c9a4350948aa809918bf004c6e684090b564dc23dfc1131bc2346407b8207277e4d9c6eb85ab0b8e378c25092c7266a3752089c1131bc6346407b8dd3038601ac3df82dd10223724021824d048e547c03f85d903f63734384917f1bae0a848798767093e377c0ee8d211b891efe0898de31a3203dc0e180e90f7e3724021914300fe3714384870b03ba1ccc3aa8ddf18be055c26d84d5002e375c6ee85d925c6546c6ea8dd929fe376a3dfc1131bc6346407b8dd32a02375c21787bf010a377c38481dd0e66456e8eb8dc482274e3c68c80f7022637140ee94af1bbe128c8ad82dd102237248a491d5aa3e02646e6515b9ba6377c07b81c322b60eac8ea55018bb24d9a3dfc0f70386037421784db093e1efc14d82a11b9e3734109c2730579044e074862f022600e4109820f1b21044ea578d19022653ce24b8dda8227044c04b81c30e4552be68c80c905460aa414e8dcd1ba6373c10781df03b6371c6e18dc502e64d5c6e4804322864dce16e8246a6af20441bc93529b4b03ec8f5492783c6371c4938dde8aa7083c6e682071b92))))) (q (q (q (ReplayFast.packedGroup 6 0xdc28d81910e8a1d248bf87cd08d2119c00483b3269e375c97192fd1bba106c2a940c99b960a646e78089005e36c48be8d19054a374c0148dc701d6376c14f8dcd054e378c06a80c9006e00d4634825f056e0e041c282cf0db2364431c8ddf024a25246e194e11bad36c66e58ddb053e373414c8dcf054a374c1538de30192042c0448c69095e377c6d88ec307120e1416e82cf1b8e0e2c1cc86130aba52c418295311b853b0e1538de3095237642568dd7076612bc6ef829f1b9a0a946e980d502160c8c19b8dc50a3606443a487cd08d136c6153863d1bc5364636b86130ce1362e044918302ed36060eb8b0d05e6374a6a7c06b0ab2125411c87c70f9e45743f38d2188e2153a5b7c1651b85264e01c84192a36252420a8dd91bc612ac6ef848f26ea106c224844d088a377468c8dd5269e1564022913c801f074c8bf806d047243cc6e687090f76052c00780170f8e0a9414d8dcb1b9e264c68c93710b5617644098dd69327083c9b8951f0b8e0c1a494c1d300da08e40b9893513261c248bf87bb0e66055c00780171252378c52a8dd70926204c87985ab16dd264e11c8c69120a37541de8081083610a421f8dd71bc2173420a493583a601b411c80030012001402181571b921cec8a993670f8a16ac4098dd70bb2378c494c4970552459a493cd7f1ba516f6044816484ab15740e58dd7092609542d68de108aa3774318927e84ab15740e585331bae124c3218de108aa37742b384d324fe18d449a82548423028c04484a722fa028c25385bd1bc6371c6eb8dd50836346422d82110b5616d46e585b726e2092401c8d9084230ebc249807104724b1c20181730f8a37446e182112a663bc46e582f31b8a0a9c6e980972a9116f62538dd71baa106c044917d08b6371c04484a722fa3464249823918d2249c2d592c702e6370c03a91d12a66008401b81250b7a30e2493c045092608e430a92671b9a374c04c81c9054247aa413c7c51baa022463488271bae124ca7d93c90c8e370c2698de31bbe18440b295331ba22456167812527fd209e32486471bc2378c3f4c5c52a351f9e11c8dd91a7a124425f479f895a02248be801f004e209c6f046f98b5616c46f084552371156e08391c88aa703dc1e1c17f01010e861d083c18396371a1d0c4290472128403882a301321f1c38483a1078616d46e5936707810f0e04c82a3094208e421486f8874308e421485ab0df1095611c80712576371c6ea81cb083a45920c5c2bd04c218bc2db849307ee31a425382031bb247bc3de87c322d61f243f883a10b960f0c6e682a31e063e0c31b825506460d940c58dd31b8a24ec88743c3894e37648f787c50e2610a411c827307834abc6e443a1a6e209246e681fb04870a8c12942038b56080c6e5824d05820af41a589290c56180c18a8dd08407080c68c85ab092608e403880890b6a378c257864124ce1b1c6e98243240603ac6e6809f0402437c6e24243854a01d46e181d305c24f9c6e3838b02e60da43ce879f22a64eec06b42038112371c8f085411bb2129c8be41e7a84a1002067d269019e378401288271b9e3a1c6e380fd0782376404d83b91baa0f0c01b808918d2376c2438d3d0922079c6ee8561086212fc48a87cf0f8e43ec0e381c51ba6370c6e2927502d64fcc95841e79b8e03f47d08ec321c23722067d26907820ee46ea8ddb090e34f421989ae8113033c68c808908360e846eb80e901ba080a067c0891bb60e846eb80e9087a10d46d88ddc8113376c11c80cf092a377c0448d811a3102266ed80cf092237641d08dd701123774089c44b219502260448dcb1bb6033c24a8ddf03c6374c0f08dc305c2371c0ee9339047215840ba87e72411033e6ed82390386044c6e385531a32079c6e981df03b6078c6e193391bbe157406782431bba13542ad81590e761fa4297850a8487154c68c83a1277e375a067c0cf1bb608e41d08dd70112372c0e180dd02ea3774225921310e237244888dce83cf376c11c81130aa634640678dc70742375c0448dcb00de070c07480dd054a035c3a882431b8607846ef855d0fce07dc9c781e68fcf03741c5838d0582373a0f3c1e103ce377a121c0891b9601bc6ed8239019e070c15291670ebe0e846eb82e1048600549df914d0e6f05d46ee40cf9bb608e41d08dd70112372c074809b012e033c6ec8dc5078207640ed81dd1b86374c6ef873709aa10442258ddc8aa7371c6ed82390112372c2a980970006003c6e281d903b6370c6e981731a9e4ae22a9cdc71bb608e408980891b96070c6c0871f1bbe0a946e981df03b6456c6e18dc52672021438781a7132508e607f8dc6822716ac1d08dd71bb6044c68c8dc70472111c2258dd51bba15841d08dd72a36376c6ec8d3d0762150e25f87d10f92119211cc3a11bae03a420b41138b560e846eb81c301d2044c2a1841326220ee46ec8dd50136249a089c0891b960a9411c8dd322b644cc08945438b560e846eb80e90a8637748f185531baa4a7c6f08d8b000634822a9c0451a41150e1d08dd70386110c6ea804523d6026c2a943a19bb602246e581c309260e846e181df03b207846e98dc51bbe371c152809701fe3e0468c84290a861f9c2698ddd1a8e16c46f0844f1baa249e02291ea8fcf02246e583a11b86077c6e982a51bb6371c07f8f811a3210a42498d470b6a) (ReplayFast.packedGroup 6 0x106c6e4886d08211ce61798d190196119c2d580c9006e10ac26a84ad0822106c39bca3d0e3d13566c48de2893b101418242f385e6119c014802f0112103c90580ea85e700dc0108dac819f037c20840cb8032370c01080cb1a320bcc0658d19091e00a4017808901d6482c06784699bb612546ef42f3893a0232065c0191b86475c23480cb091e00dc179446980f6123c18282dd0032370c38491411bb6125c24a8de31bbe11a46e582e109aa374c6e893310211135623385ab0052022469692031b99119e01b8419060a0b7400c8dc30192042c01b8035091e12ac25284ad0496377c6ec8ddb1bc6372c0ea809b0472119c8a884151b86106c24e8d1902ee26542248de088cf376c11c80191b8601b424784ab1bbe075406484a51bb2026c3e38709060a00dc0a984d5082a3774221844b1baa241468c43058032370c064810b006e0c1424784ab094a12b46ef8dd91bb6378c0ea809b047245ec26a8ddd08ce1054224937488cf0c142558ddf0032370c24781d51bb608e408580c9094a376404d917b09aa37742568de3081e374432192531bc10c1601b84110032106c39b90d30e1e1f9c68c87391b96119c6e7882702ee110c22483051ba9209e215808488d3125c7d08de288cf00d423384688e731f9c68c873721a61c3c39c9129083603246be8d8b1b9e032c23447e78e6e1cec3eb841b088e112c6e38ddb1baa37742b087e7104e373c234879f1bfd362e20d80c91adf35bc0414d7da32a35be003823a8e6f00646e187371667071c6e347378032370c08581570eee127622587371b8d11a600c8dc30192042c01b8029005e022463480eb22fa03b46ed8d191b8e05cc0e38157229a434c04b80030e1e371404081270252106c21f90d11bc1119ea7994d91bc5101601a9372860b4b2c6f042f3810a106c20840199b8e0c146f194f3003106462028dd8803304846e281c50032375c0c88dd905e610162d5951a85e710146e580c9005e00a404482f301d603b400c8dd7032237641828de3024a048c01b8c691aee373430b8671161237842e4841880330c146f1802f0052022417980eb01da00646e984051b9604846e280c90b6a12842344191860a378c017802901120bcc07580ed0032374c2028dcb02423714064849d0322375c2da8468832306441828de305e60494091803718d2106434986710b7e2c246f0419188ce375c1828de3093a00bc014808905e603ac07680191ba610146e581211b8a03240858037083216ac0c885551bbd119e1828de3080a372c2da8b32860b119c179864118d202240908123024a00646e983051bb216ac2ea8b331bad0c163088615060a19c2599c02f0052022417980eb01da00646e984051b9604846e280c9093211a623481c51b8d11a604b914f05ba48c20c8c06f012e07448a780d705ba1d1c1c483230321119e017802901120bcc07580ed0032374c2028dcb00de04846e28097024a048c064803718d21b5c36c86711bbe07443088dd90936146c39487cd0af644ca182c6d7060a2192179cf810032374c2338dd105e62c32233c48f080a372c03781211b8a025c06480210e4e459c394912922c21f341928de308ce12946eb8ddb0b6a35bc24780df0806204c23444678242371404b80c9091e10146e5806f0e521f34192801908ce374a234cd190836022a233cdd91bc6123c04b80c900de1ca43e6916722fe458474784670a36377c2558dd71bb616d41d98403096e1192233c48f006e0084234846707660ec42388dd71baa0fbc20d8447088634646c58084864b123c25684af0952375c6ef83251bb100662028dcb00de04846e280970192073c6be8f810032123c25684af09521ca46eb8ddf1bb21f34192c51b22ad00666be8f81024237140e784051b96025c0928123019202246348b330b5617546eb83251b9a443c30a8ddf1bb2127c28d8018864b032410083251a5a1d748b58256a21f184c8b28670966700dc6be915b1f0204846e284051b96048c092910f00de022463491650ce2184c59951658daa15528adcd7d1f0204846e280970192073c2028dcb00de00dc0918125221e1ca43e68ddf22b6376428d913388d20ecc899515b9b8a01bc30a8b3396663732887d10f1bbe127c899c9491bad443e63489491bae443c24c8dd8a21f190430886d50ce1435624a8dda9afb35f47c0c2391bb535f66f18d7d0242371404b80c9039e10146e5806f1f021ca43e687270fe200dc86a8ddf221e16d42d78dd71bc2546c20a8dd9088a376c28d88f31ba9443e36480c92a2543567c0803724ee375ca9984051b9616d40908dc5012e03240e782dd229d3e06250849d26d135f60448d7d0d2e05a26bec125024631a42bd8670880b35f47c040c9806a032412390d51bc610146eb80c901aa042c0448c6905ba0b3c88785ab0b8e18e431d8d911bc204946e185551bbe493c39d87c52292109c6ed510f8192437e01a8248a1ab032401a8247055243546e94fa1806e4cca202c0c91f421014064803705524ccc6f150d59af603227d0c0c91f0300d41234f03832237620afc15f21aa53e2735c4291cd63462761cffb1b8536c61248d918ba25302064cdcb054a374c6d882a71bc603249248dde8193372c14f8dcd054e378c30a8dd9054a374c06483371b8a0c8c14c8dcf011200bc6d8917d1a32371c6ed80d50216)) (q (ReplayFast.packedGroup 6 0xc1e1268dc71bb60bde6e882dd05ea0bc417b82ed1b8624a46e94177853210ac008808922fe1d7c0428d7d02ee0b740b54241853210ac03585ab0b9e28f46ec87c70482125c6f085c51bc50c166e181d317290c0e2ba85a685bf136c5b740198392006212bc5c7274d035e1dc8b02819700442de40c983964d8200cc38d03ed00460658dd71ab6376c6e380d71bc60c947c0801105be372c0658dd70032370c03680c9021600840e3881722a2459c68c817522c20eaa06bc0cb1bae0b7c6e585b51f02004400c8dc301922ccc12b40119f0200646e18b3300220c941818de280230b7c6e5830505ba0c1c6e980cb1bae00446ef838105be372c06b8dc50032370c03680c9006a35dc1198dcd03fa0cdc99093231b924d4c130838b223a373a1c0c5ab0b6a4dfa182c3071ba600446ef83051bc60c9425786d9238e0e02183c0cb1bae00646e184d71bba0b7c6e5806d01920b841828de3064a459c8bf875f070216c41ff8de1127235bc1838dc88703032416f914f1b950c1e8708d18860b0b7c6e580cb1bae03242da914f0607032c6eb82df1b9616d431780111bbe00a401780890132026c45f8dcd1bb2129c07592170c2e4c4a16fcddb0032370c16f83051bc60c0c3bb430581ae37140948127006a31a46d842df9bb63e0406b8dc50252049c00c8dc30192042c01a8c6905be34646e381c70606378c6c8832504960b748a6430381ae37140948019006e0084014802f006a31a41238249187217041838e6085bf00646e18ddb1f020324085803506061c8c0e98dd3006a0b7a181c0cb1bae10a40088ddf006e022404d80031bb20204253846f0e26153423887d70aae12fa008c0350022372c9b980111b960c1400c8dc303aa032c6eb84db01ae371409481270192042c01a8c69249e1cec3e28f8122f6026404d80131b9a376420485ab0496185c1818670860b374c0658dd7021600646e18305249e1cec3e291530022372c0ea84db00da03247c0917b21e6317a182c011080a372a008c0191b86004417083051ba500460658dd70702378c2da80191b86075426d80c902163e04008917a860b0c146e783810a66022416e8dd107320e1ca05831e87030c946e383051b9e3e0400c8dc303aa032c6eb84db0192042c8a8917b02e654bc1708d190ab6374a182c0191b8607540658dd709b601b4064810b004210ac1828d191b8e0e046f1832522a21ca40ba87c50757377491f808c870310ac00c8dc303aa032c6eb84db019216d412b4305885600646e181d50196375c26d80c904ae16d46f18305064b026404d86371b990c1600c8dc3019207540658dd709b6042c8eb915084af4bb4a8b840881af032c6eb80191b8601b40648097039a035c6e583ab1b9e095c21585ab060a377c26d849f0e521f14a8a8408860b0c146f183251ba61b6401783ab1b9e00a4044842b0702485c07543258756373c06b8dcb0032370c170832487570c146f180d71b9600646e181cd012e032c6eb80c9021600bc0448f81070245f468c8dc71bb605cc2498dd126c645346ef82dd05c24cc46e94381860a378c00c8dc3039a025c0658dd700da032424784a9095e1ca46ec8ddf1bb61f141c04257860a378c00c8dc3039a025c0658dd700da03246e7842b093a1ca43e28257095212bc6ec8ddf1bb60e061d984db1cd6100212bcdcf085600646e181cd0192025c036849d0e521e8c390916b01ae372c1d58dd105c2374c16e83051bc6061c01b8021005200bc04492491bbe13546e6846701ae372c10080cb1bae00646e184db060a378c0e680c9011231a436386d30a8a146c6ec860b04ae0c8c1c083950d8913560658dd70032370c1828de31b9e0eac16e80d71b960b846e992491bbe136c21581cd0192025c036849d0e521e8c39087430216135436385450a3618de30a8dd889ab02241c4861506463c0a24ec0191b86035c6e583ab05c2374c16e83051bc6061c0658dd7006e0084014802f0112127c24c8ddf1bb21b6430a846787120b4443243ab8196375c6ad8dcf064a374c21583051bc600646e181cd012e032c6eb80c9021645ec26d8369a4ce377a192c42b060a378c06b8dcb0032370c0e680970196375c03680c9005200bc04484670e421c9c89387c90756136c6ef832501d6485c3638369071a371a233c0cb1ab6375a182cf81060a0dae6c48dce860b00646e180d71b960dac6e882e11ba6032c6eb84a1039a032404b806d0e4e1fc418285b501120e641c386c70c6d0dae0658dd7094200646e181cd0192025c06b8dcb0b6a453a182c0cb1bae128406b8dcb0b6a00646e181cd012e032416e8f81229d035e86f803501ae0b7e6bd824683db1b6490b40d79f0216ac06b8de10b8e10140658dd71bc6128400c8187251a370c0e6809700da032408580350e5245ec3e284db09ae377c6ee81ed1b9e091c16f8ddb059e0c3468c86ad23de145c6ec844f042107b606b8de10b8e135206bcdd30196375c6ad80190196061c2f381ed1f0216ac6e181cd012e375c03680c902160224393872901ae0eac3e290d3080a493c6ef84af1bb6109c20183b31bb24ab41b582f38c2a37320f6d28d03da176c335812a819700646e18b33093a372c01b80191b860c141708dd30192119c2d580cb05e6346416e8dd10e72373c1cc8ddb047235dc6e693231b8a025c119871f03fa) (q (ReplayFast.packedGroup 6 0x110c0bb4233808a10d46c242139bb643546ef806701ca372c14c842b042234640658213060a374c1018dd700f2125c2488de31bb2028c944421388d2080c6eb8e7d1baa376c1088d19008a034c1018dd700ce03946e58491086a36146ec87090482546a101cddb07ee019c0728dcb0532084468c842b011235b41da84290926378c6a385ab0406373405080eb00ea370c109883d00d61f1c8b391eb24a21c243af8007010a054c11d421383a608cc6e9420381ca372c1088d1900ce0a64249842b0852351c2d58d6d1bc60fdc1da80110406374c10982331b864a6c04f8dc503a247446ef423383aa0da2109c0e51b96080404c8493042234642148067053210ac035801101121f1c8b392510e121d7c042823b02a62dba101c0e51b96080404c8493042234640338299085601ac00880891afe459c3af82f3047503966ed8067055603946c38de081cb019c07285c71b1d03960728dd700ce0aac0448e6104920eac9d340e58b9a0e02033c2111a32373c1b58de101ca019c6e585cd060d019e6ed82391b9e039403c80670112374410992030406123c25584a5095a37246ef8dd91bc607f404d93c7054e44a412b8232842737446ed82391b9e039403c806706d637841088d1900d602246e68099053e34b4894821301d6123c25587271bbe095e6c093ab1b85084e05188c10b7e171431042038426373a072c0e51bae019c0448ddb0406376412b8dcd0142480c9008dcb05be01d46e182111a322ccc7c182a50505095e6eb8067042234646ed82031bb247bc3e191290582095c6e5829f1a860ae47c182dd161a370a12bc24f040603941b58de1011216dc12b86208407376c10182c085e70b741708e5285bf02249f392028407039404480a32402372c6eb80670406378c07580751b860bcc15cc4930422346411c806b1ba20e646e9892705c243cc3af8d4284070a9c10142839cae374a101c2111a3208e46b4418b85ee371a072c0671bae084468c8c691bb6039415e82c1095237648f787c50e26514c0218dc90506062a072cdd7042234646ed8c691bc603946ec84a71bbe0e846e693b90582062e1cf8dd081cb123c6eb8067042234646ed842904724b643798de301ca372c1b58de108c2062c258406785820af426a8dcb0b560dac6f080891bb615141018dd700f2019c6e68099053e0b7c6ef84ab057203aa16fc4451baa11246ee841b042234641e08d4e80cf0dac6f0844500f20844008808904e6480c033840b1326433a101c54508360dac26a8dcb1bb608e41308de10422346400880890b6a124c1018de31bbe16f46e6861504e637646e4804301061c243dd82df29f116f66ef8239042234640358099053e080472b8dd303ae481c393454586d613546e58ddb04c216ac6f082111a32181c30285850a8a375c2da84290406378c1118dc904e6395c8c48641095249ca111c1fd0086361411187590e2115161b58de10b56181404493110a8a16f42568de28b7b18bc747454580f203ac019841289ab16ac2de436b842234641b585ab0a8a13522dec211060e34622a2c36b004e02242d785b11bc651ec6eb436b86d6151445e423f847e156e02191308a8b37441b591c90422346403b8dcb00ea47646e185e7002202246e994dd03a608c4a0d45418f8a1c4c6c244d5860e372a1b5c36b1612378a1b5c027042234640448ddb01d608e421f848f095a12a46eb8dd923de1f0c3e291290e26135496d80431b924d9c1b58dca89ab009c6ed82111a3212a46ec84ad1bae47bc3e287130f8644a42578ddf091e10fc11c836b1b96175c6c282111a3200446348005008a010c6ea8dc91022081c86e82dd05fe3b0a1b5c2111a3200440448db5010a0b74118d2ab1b8d084611885ab0a8a08441b58dce8423376c1088e62846308446f0854109aa375c1088de10462372c2d88bab06d713546eb836b1bc608446f080271b8e01cc04484671bb603ac6ec82390926109c25783b31bbe100c2ae91610fa612fc9a7825180b242fa118c4d51bae08446f08089049215146ed82510c9208c22a2c2111bc215060838baa89ab08446f0836b1bc61e7c5d5449d853a459a1b5cddb26ea08461b58de30422375c202c44d10aa009404642118422373c7438ddb0472371c0658dc3038e01b424981e71bba115424e952f298e375420e88a722ce458420284090df2372a24ecdc70196370c6ed82390422373c74381e71bba11544b58ddb0472032c6e18dc70422373c74381e71bba115420e94c71ba9079e24981c702ea109426b81e7002623721b5c21106d5079e0ba842503cd095622685cd264e105a108cdc723c209541088de284ab376c6e380890f3e119c6eb85411bb1084643892bb1baa376c6e3844d1bae09542a08ddf04223762233c4a922f9079e0e384d703cd1026249841d247910162499121011a3754011841d075e09242d58402876b375c6e584051b920ed46c74405853201c411c848f01be004404486471bc612a42578dd91bbe026c1d98e6b0782546439387c722ce16c4894870922c2378420092a509a60b746ee8d6f256a34621dac299095237642578ddf1cd6026c11c848f1cca346402183c123d50eae6f184a91bb212bc6ef809b00e208e42478207041e37246e6829707561c9c3b6932887572d9c0ea81d71d290e064c983b4864b12ac20c80390491) (ReplayFast.packedGroup 6 0x264e0779534931f00fcaa5494b82e2359249cc4d329f924d60d194f691bb00cc46e48c18d32230231fc6e50c7d24a63119290833f07640cf492780e6535a0a8c41d02a124161a48c4c91bb007c5ec48c18cf22cb245ec7e7136d02ce05992329177432c244428f851e18621cec06121f90e5e1cb839d0d8922dea0690568c9b0abc319864c916b0d5416442e58f1a0b92453c5850c051fb634787ed27b921b62fe939a85930b2487a4865a69a1a7242ac6310f1d20fe31692f4906b17e4a02420d841a165496f48279efa3c7c0b98da2902f1d7438b87f3aa9a4882310c6392592188431390b08fe315c496188350b711f9e3f384f313791f9e3f384f70a062f123f3c9b109d626ca3e6c06307e11f0e0a981808f7f19cc37590d68f473904772479f9ece3bdc0b98d748eef18949d643038c460c0a3b6c04b07aa1d8ea9580ac8b1708743fd91052afe162a2b7c56f0ca24e2c30d4759a20e4c023a4ce811eca383c77a8fd31faa11d4968474783c61b648fc4743891a11ba39cc493102d1ca60e381f28e4f05ec92b4723826204d4515471f8b8e093231fc6930a8e18fc36d468787c62ef226fc6870fba1fcc26f46f98dce0e9a31bcead1d2e393c69d8e751a823a2a1e6c637079a2af2379c063270a0fc2369c0a504ca38521e2c3c508211b2e01a803917c24c0c1f843cda6d618dc1e68ab28c6f2aac9b5460b9176182c0998137131d182e4e281311695173e37690d68b7f05ec92b912f249916f624d933e8b6f06f402d81ba8a8b0d1c12d959305b24f3a27ec11b03350606098818128fe37f226ac5e50bc218bc2f386ca8963187c14984a9276d127660f8c46891f123c2f485ef1565123e55a85f315d1033669380cc88d3015c0464463a5ee1692215c62704b60d1c149440b8ae617eca2d43f9869e06ea1e0c67d0cf630721dac67d15a10eae2978a32874304cc09a8a1287030fe41c085030a0e2fe21c0c3f9184a0fe427e8bfe86d73c5c750816f1b350da660e853918690bde17b89dd138e139c4e9432583ba51f2183c1dd21510c166948d2a85ef0bcca4789c085e713ec8b442e18cce19bc18642df8dda0d341d34199869a0d140cc42b98d223bc4186428380ee0642139c62f29d9095e80082e11e810906313825b0c3d08e631693a08463050c73442138236540a108c0fd0939083e76a81a51bcd080e45a899d06be0d844cf418f869a0ea20c5c055254105de24a80f508ea146c0c787490e8e1f3438d8463001202b2072c0ff253903365ed894a8197017c77440898c8212a430f4011813a0d240084067820a20fa008c0bd1899003e23580078c4a4b22002c00f05ba001c6e580cb1b86001403388111b9242d46c1400f8422019c08480071b9600140658dc300ce003c6e980111b9a42d493c4011801e374c0038dcb0196370c1088d191b8e05cc03380ed0022083c0668dc5228600f40218dc904e608a2007c0671bb6001c6e580cb1b86084468c8dc702e6001406a80d101da0aa449a8de300fe1c240079416800f37440658dc3042234646e3817300ce03b40038dc9008600141528dd30532373c1cc829f1b9a004415d8275062e0b748a18dc503824d62003c005054a374c14c8dcf07320a7c89a4005842200140848066800b022400280d30196370c03380ed04223464a798ddb1b8e378c24a800702e6377c6e58dd12662506c6e94089800a034c0658dc300ce03b41088d1905ba02246e58dc702e61d8a044cddb000f356c6eb8495092e377c6f185d9064900160658dc3042234648eb80cb1b862ccc04480071b9603940658dc300ce03b41088d1900d6451c0028043229a372416e881081cb019c0088099012e37346e2820f019b4d644ad9320800f032c6e182111a32475c0658dc300ce03b41088d19019a0e2c003870f0ea2371c0e389c90a5607da003c06701da084468c807f01ca000c00340cd8112032c6e180cd1666001a072c0cb1666370a003c0e51b9e032c6e1806701da037c1088d1900d61f1c8b391471d1a1c243af8007010a08f420d83ff0b56105c6eb40cd8196370c03380ed0422346404c8097019a37346e288b70ec5039604480cb1b86019c07682111a32371c0e387631ba20b741cc80e50132025c6b940e58196370c0338dc7038e376c07680df0422346403587c7228e1c24022808501ca37542148ddd25c6375a044c0cb1b86019c07682111a32374c0e98dc702e60224a0d8dca811305dc1088d190112010c4088dc8811305dc0658dc31ba6074c1088d1900d6019c076818b002202241189146831705dc0658dc31ba6062c6e582e11131062e8ea817782ee372c0c58dda8323081c86e418b8422062c68c41778196370c6e981d300ce03b410887bf1a31039621e928680cf03946ed82031bae01e403380cb1b86074c0e681d51ba637146ef809f2512363a072cddb0426080c6eb806701ca372c14c82111a3210ac0bb8dd5008a10d48f58a3d013606420bbc2391b9a028410982031bae01e403380e51b960a641088d19085601ac04483b902ee459c04d8dd9094a03aa11dc41b219505de1018dd702ee10446ed82031bae019c2568d8e8473376c10982031bae019c0728dcb0532084468c842b00d602646bb91670b5645fc1198dd5077205dc9e08d8e82ef084468c806701ca372c6ed917f046637541018dd70836)))) (q (q (ReplayFast.packedGroup 6 0x204402b93670d2e009c550820700e606442ebd1190b3f15cc117417180e6015c1038453005e009c408873b26ce1a5c550819102e244642b987e082e301cc02b82071542114c223802f004e42fc9b388110d2e1cec1de859f27a60644085845103a616ac16e8761242a106c095882910c219ac09485db0c72485c2b385d70fde1aac0b887710c9240b20b8c16d02e23e2a355c0051cba3ae40bb8ebe8baf074c36c8323216209842eb885d0d56256471d8ffb1c7d25669698f511f2205dc7cb46d983a6052c2eb885d0c921b622ebc1d302be192474b415f8bae135c0ba815e90c3009c550857b1871057e0af8e7090bb05c42eb482988a64d9c095859f1022074c16e876108a2111c68c87278922124c75c8e3521163e1c0d68727235220a22cfc81100ae0d4c9b3869708a600bc0138073040e1cec22892150ec2052c1868d570b3e352414886bd069628ca39dc2cf1ac91b667848f57205640c442e90368baf35cc0ab41cf8c923b4c3248f0b1c8a3b746f28f05034605da0adc2071a4608ba095c15b005e009c228844700ae485440890bf0ec20b7407681b90db20bfc0e7812b1a561cec414816d1bf2454c3a781f112b2175c83e838d2065175e2eb84d7071a40a239dcf4f1f263e2470381a902e254ea095c41b088e1144017815b0db2015c90a8761004e0bfc0e7810d037242fc07688110d2e0b745508073228a0bec8618191025619ac2ed89bd0e763d3c7c98f891f1e07346ad473b838e20a40b691530e9e37e4830896105e607ca0e7c2071db23cec7838deb1dce07140bd81cf071a3c948a28f1685ff015c40886971542081c03982ff032204946b446d98ec206e472f8e73000a069436c8e4d1a8e3a8236ccebb2a7a3b122ebcf2509ae41da2bec6452021136653182b1154d056e22380571542081c039881126ce056c2e88bd9045d056e6918d56805f056c0178f3d1a8e418a0e7c1a3008e48a4430402f80ae081c117857d1022081c12485d10b56175c90a8d4f0836111c6b6815b0e76124c02b8aa100e60f8c0178bd9283e394479c8f0d1db64f4408087bd0e2e073c6f6827d1761073e02381a9268100be1ef82070afa09242d592151a9e106c2238d6d02b61cec24981cf013e02740178e511e723c3477e8edb1bda4f44080804704ca06a426c87bc805f015c0178811040e092455082ff098e36420e7c3df0afa204410382490ba248546a7844702b61cec02b8aa100e64e7c60682490ba216ac249807108363ce47868efd17b2026c9e88101052e3b6c8b0916703863d0c0e784af0aaa1b64794457d840e15f26b7c64720d9353e10389bd0afb091c103857d049126f65b383e31aad1cee79a8d4720b1056e4088d6d08a2111c20d8057040e0b740ad8ec9212e423c0b884d72b0e08bc39d83e30f8a53e48498b671a4609220adc207049226f4228841b0b56353c249815b0e761f1420384d71f31056e16e89bd1ada114473b8f99021a05c426b815a9a9f26f42238f8c97b30f7c04f939f025230e24decd6d08a2111c20d81c717b2204416e8d4f26e216ac2be89bd10521cec8a987c50e9e35bc8488727034206b471c827d0df935be2d586151add26f67668ec1092626f46b9c4d722a9353e90a8d4908a220449b3869705ba35b402b8d570b3e353c85f4d6f892635ca6a7c26102060a4435e834b0d5e0c8471292d31d4515f634b844700ae348c6a785db243218b42be83f297b3081c123841b088e423c228909709ae35b476492c50e761f14a7c909305ba48543b08e3d26ce4b4c34b93d317b135b66b78811059e015c1038d6d049135be02b8d6f217d35ce20393d109ae42526b7c057040e01cc06c8d649adb047c6b4d32d045d35969cf822e9a9f353c6ab4d5b89ae057a6abc0572435353e6918447272d351e17a88109a87477490285a69a83090425492f29a770174117425384020a7c1294d2b9a5607340e381d31e9134ae69581c5039e3b82695ced71da106ae0d58d949a53020c4c7804100090efe1a3825b077d349e2fd8d229a33547c9b8869727a531a696e92b698bf02848634c4d812e47fa623c44d082d310e2148d56984330846214c3f868a0cea61ad0a1214e4d22612d1d106252ffe03980552ac12fe6a448a7c97db01641f94bdba0da54147f64bd9a01238f4132903480ff010407b817900fd2f1604c829722cd2eae12d94ec972b19a433685dc8b1b12242c6848496df18b42464a4f8a42293a5b3c4a927692d366d383e30c0d2cce33f8ebc965b18e49644b0d8bf6508a584c3e30605290e04e828a92f30d1c1a58384916722cc4bc8a4302622d3a581d3890f4d28661129464930f019491c477b81fa0ad43bd81f692a7473c4a989869323264450c813302622d324c8c9c712c204dc4c8432986aa0ca2574c5f10f012ad673b94e31dd92aae81f900b0c8e411a51fc52f13fd06260f48188947b19b4167946494671abc19049539466289c09a8952946704dc09889a094273a6c7b7816d1e1d0a8615282a11fb1277610c917893a7048c74449c98cda19a42ee82fb0db91fc660f8c3e897712ec25b8bec8c4315ec31045078bd21fc2179c50705e5270624f914883cf03fc0f349bd82ea28fa43ac42710e903e61a38df0810b03e404249b78c524bfa4d9c4732831267e21f8df6933b124c84244678146119a4cac57b2aa1) (ReplayFast.packedGroup 6 0x4de42578dfa9aef12bc0754923924652fa6b9c4f709d6270a6b6d193263646ba6b4cac90a422b7226ec4dd1acb14845d44d5ba90a2b926abcef10625353e12294be956312bc558430f82320c3a383c53909de1c1a6a4cac91a8f14bc4fe48df868e536a11cc2392826019446f4d2b82da3bca693c34f10e9137628184dc9a4b054c7bc4bc78dda063a1d5c3ab146214bc2928bc69a3318ec075433180860cc23e1c63b277a129496445e58bca4b22278c1eb09e21f0a0d4c1a9105d31a60ca898c920b2414634847508e63872634d04b08f63882482ce2320ba11dc82646d186ea1b444824c5fa56242a42a48d369873063ca7583ac981b42a46db4bd7825a4fba1a8c2cb06f650fc778835085270d3c1494bcfa43a0a325e0cef103752efe0ed81ba803b007462f439d803a0e72147c01d051d286600e8a18947b007451e4463803a118a365c01d0d95248e00e89228023007400840cb803a032a59cc01d21b92cde00e959895630074abd4aad803a30e252ec01d25ed26be00e8f4a8a0b0074282498d803a5352482c01d2901232e00e89049187007477448b9803a4a2a457c01d274522ae00e898c85a3007416848a9803a4e7a44ec01d2405225e00e935091230074972488d803a4a22075c01d01d500ee00e803a87a70f4c4d74875818206f22f2d0cb0bc91e0e0f481310f05219e2c5880c90c33b3c728485d8c5a436242cc78b21e9211e31693a4908344141589258875714841d5483d955a148455842938c5a030414947d982464492310c7f9132a153c31047ab8f562f042908bbe8f57148c2968bc689db096ca1b824086cb2f5c2758bce86c72034a2f4273803a4892117c645071d067659c84eb166d053e31c90f081b707e43d5945e80fb093c13940798c721f6203bc6270d8901d62bd86390c361aec3ec40738c521232034c337033900ae122949c80534e4c0b2401d908e22ac457802b00ea01cc014801d09da05146a8402b8056217403e402d875e0f52015d3f9108e44ec015885900ee01d41cc806910ea00b433191ca80d3036c01582bd0cba2164313839e805b216406d8bc929ce0e7a015c891118601f403c8073005a0074015884100d2116c4558a5d045e0fcc4de886080d301f4461884110b201a433a862b0caa4f82034c14f00fa230c44b88410bce20f442c834b04c201dc03a86030d2e303444e88672ad219b403488cb0dce0ea2034c07700f217943178859071601a440e90ab288a488c410836306ca1c04a84864a90cf1a5c42c807900ee0d4c1ba88cb0af642aa420c01d005608a444688ab0a5a22a458488b906d717c4aae414f80fa230c420867f18d2206c0a79105003a00ac45588b9045e500444689bd10cd053e03e88c30cfe31a440d910505ba106c03c807700ea01cc014801d107a22ac52e8847028a0c7409a836b1d3e391c74e8e911a5e3a0c9b28493029e0144080829923d5210633f8c69103644144204c6980f201cc34e869f0bce50a2628c6ed069a0eb226ec13509b9303642c807700ea0b2c1b6831297bf05cc0b68c5097b3450438491949667124c200485990b2230c03e8be927c12ade1aa94bb2135216642c8a758d320c8252ec3e310cd28ce1628b32937b0d3c060862d052925861a7862b26b9219e29688a890c314bc433485f8dca51b242cc86110be21624acc1cb03e5217e430852110bd255e28b904e91cf145c182487590ce14bc4554861a7f244ea42ec50f27c121262f8867f10c920a62b8942a867318e49894121a582048499281d911cd085e3388339042d20264048dbd2112423a404cd2510ea36e23f0d46b071d1ceea99923123111c9e1f1959a8af315e410385a28d5711d440445d783821b0c24645d394ba29d22e8c5d10352069473945d1800a068c703459f9f2a38f49698ec88b2f38940d68f7a880f1ae436083ac85ff0bfc2f88bde85ff2f7455b42f784c6382a107c3f107da18a4a1140cf8772111c067402f805e11a20e7c47b009610741d784090f620f5a0c8cc69081105de25383c682e31284203415f892211d425f91a1015d052e1d7814a82b70e0417b414b80e212848b1412b80ae08bc2b99528805f4d9c01782070256171c2e895288257052c12a812a8297204402b9367040e349c117412ba6ce00bc10385d32a5100be02b8aa1040e01cc229802f004e20449b386970e7606442eb814b1022015c85f93670d2e114c0178027154201cc103873b088e0644085876102560bfc0ad921b061a165c6918bd9137a07b476f8ed51e2a379c78d820f038a05da0adc453005e009c02b90bf26ce0bfc095814b10221a5c5508073040e1cec22392150322037c06e876102be056c3fc855482bf114c6a7415ba28a042c550815b1b2204a469581ce8297015c9b382070b3e114c02b90bf26ce111c228802f00e6081c01388110e761a5c355812b02962a840c8810b05ba1d842ed8671137a04a40b8830d03da1f84393815e8fc3052c0e38eeb03aa3d4a0afc45100ae42fc0f6856708a6430c3b081b90b564854223841b02be192436c902b20623fec81b46d98702255a0afc84902be1fba0b8c41b08a2114c017921510221d8402b8073040e009c39d93670d2e2a84223819102e21aac2ed89bd0ce204a4095814b021616ac16e91451a561c9c32486d882bf21740af46d9a03e406c42e8e928d57)) (q (ReplayFast.packedGroup 6 0x3960e580e4930b10fc4c24a6d89264a0a51fc1cb2a9d05f60be918e9347188c9f14505a8a214124d0c6e512d9140e4d084eb0a06268a4d0c9a109ee2e824dcc3d1079e26e2512c16f1e810d961b284f309fe3002511c9c30a5e148451149c396f2149451049778d3a25b641287ad10421c04158939528bd225e272856d02b520ae15891ae8a3f2dec2938b82881714bc51242c986c20b221bec37d112d0e6e5e4811b1b6d042e01585ed02162a24015810b1b8a35f4877851c8217042c2f8869915924c544d4897482173714085839b0a3e042e6e2882b21de15cc51f867f0056179c34c831d0216102c34f88250f5a25dc10c8be32aa60aec4b68a6f14ae51a44b78c2505c6404c0bc84511b1925b6296896d135229b24bbd3cb167a270a415c82b1b1226a44bb440ba1de0d346288dab2846102c98f81c11b6e046c0a24daba97a25c4140c2812639309e91883a697cb51a452b4a3f97ca20ac2f68a3e97cb37145f290ef146d309652b81f915352f962f88d4897a3483ca9b4b958be2273a3b5c1db0ed52c06337866927622e5257bd3b3160113be27784fb184d26b64d68af697872fbc5d9cbe50a4630123d5c7ab16f90da61b4853724f52e7e5d98355173d287e50f8b710a62288250fc52f0a5a287a16fd2170ad5081618e82de81c303841028dab086636ca59cc6790d992c8e33a86290e552c6e2908bd0957f050c0024a558efe1e2487449c3a94229ba4d4c67f058a04d428193868ff337f4985816d245d142628484ff13851eae2908b848c4314b42918b188a9b0d3c9bd430ba90e2c8c58d42e18a8e03aa113c3e12b350896a7692730c7a11ba015cd7d00561eac17082250a2219d434a822713520a1c372937b069e28da143c62b0cea0f8c395828716dd0896113802b044a0dd43d58d7d0cea1a642b9830b0d2a009c8898229115e081c190955e85c30b8428f430b8bce18ac1bd8b2d0ff2432c877862085c335f41cd8d7d0bce0b8431585730b42089c01582250f561a5433a8027178623041f082fb05062ab488c812907f228e2170c51f0f56089c1148207004e35f481c8a5d222600ac34a85e707365102113c02b0f56179c012806500ae089c288851f0dca116c93b856a844f00ac112837f004e1eac1ba8d7d044e179c03285732b3614a431f80eb0576015c02e8108844b1eac01586951afa19d434c80270bce0b84288854d135218ac1128a3d04920c2c86c8320935340e48898229098e43322a6c51100561a542f3802500ca015c28f8d3724ee116a170c02b0d2a0b8437286390db90bb64c6834b07510b866be85730f5600ac34a86750d32009c2f389a905c22afc2d082ed064215341128a55265a2ce4547c125061929566be80270bce28f45e1454d84524b9c122830a85db179c2b98027157e168434a86751af64de46fd8a8f044a0d2c37c82ed1b6a28f448a956914aa1532176c67525520bb44604a8fa07208a49738a8e957f1a5435d862b0dbe40e48898229115e2a3e1228c2485c315cc34a8675004e179c877959b11820f841228aad045200ec09282e110ba0c824d4cd7d0bce0194494497180ba01840e047ab8f5635f428885e712e11eae6be86750ae6009c3d5840b0bce2f8c1ef8aad284618a436184c7218a04a40dd8a368a9b14542a680dd27bd23062b993dd0772510221dc6ed216500ae6be85e7005614446c4882b12ee140c09a88c1087608644b8c6870bda1d66565852d157d00ae0858d7d1b7e00ac315903922261d64263932c8eb335f41658dbf1b8a43bc10c86ef151e1d644d4410b82162b0c27b896e821713ac2818970805736fc6be8dc5272e019433a802707be22bc2f3810b0d3237241908655272e0f7c03285730d2e19d481c82290af200ac9ee84c70ba9372634b8dbf1afa37149cb8065004e372445485e7182235f49cb8d7d07be009c6be85730d2e19d45569119024a37367348dcb92de14844b94dc9804e4e5c1ef8065115e15cc34b86750bce15e4aaf4dc78a5e27da6e2c5f7107936fe6be85e71b4d36f608f932e946f28dc55c853113e91eae6be85e7284618a42fb87aa8217042c28f477180721dc250cc62b143136262f68a7892ef17b44bb482b8bda2b2a3b8c037004a444c3158db48a3f17b428f8ae68a2317dc415410b9afa042c1cdd0ef0a51042e6be85e70ae636f431585a102160f845e1410b8d32144427c85e71afa36f43158dad0ae6554c11382250d2e19d416e802700762ab40859119024a04a43b883210716152c6c48f971ec23b2c79f8dbf034646aa1cac395073536f66de8d7d0c522f0e2fb8bc29b7b35f42f394230ae6168403286970452444c6de4dc38a5e280a6dec579288136e621784271a7136d601385e7115236c652e85a08ee3152c182877120cd3046223802f27b913be60884ef180136b623494c70b51306e5fd8521183535ce34a837f0a921b7a619d301104a1eb440d879306b61d64a5c91ae939f35cc4e78bfa938b30cc5fe84f7138930ce28184eb13a1147e28f8527180d308601080c69603308461945b78b6e031c6db4ac7960225d24efc9df158d117e997951d08bd368e290852d1575363ea1c8a729b170374a2c4d89a18a35443b8437986f203aa6c3c3b925f9361678b81731b35360e2ef85dd0956534a6c0c28d1a760a426bfc5550ad535f62f88d689af7) (q (ReplayFast.packedGroup 6 0x4ac41024b279c863b7c350881b0b162edc3768e4d069a1a6491b8eeb149214cc5938eec9dbf2edc3768e4d069a1a6491b8a490a663bac77683531dbd3bb6331834d296e2f1c8fe85549dd71bb41a68ee9863a373a593c353105a2c9c5904edf905a3086a4f8b4e936b00e4930461d9dbe232a2dbc5b7184242a21bec625068e096c21580bf017230bc04e82d10a0a26d41be863d08d61872589c34704b6196c2158c2f013a02fc1688505278a2c4a57ec1af2739262e57e898a9dbf09742824afd8cfa19fc76f8afc9dc318b49c886550cc6197c45c4edf843a500a45cc25b25e2350499588b89bdf207440d87931bde0c9c317824f26752d2e5a5950b165d0cee12d833a9dbb08643c04edb85963b5a76cc6e513a61a5431e82e10db53b5e97891010cb53b4e1a982ab0dfd3b462bd8aac9d9f053c03c49d7849e275a766c63d25e5383e4b68af496d303f469549b980562da21e9c9b907a502a610e80a91c1d25fe4bf89cf2aba4b526a9c6e5299530be2c08c2e85db03641764c1188a63042621c6bb1aa52cde2498c4292a706844a94a3d859a28f2589c105166d044658981109d8b1a641a686e71d893b2e606828508753b1618e83ac9d871b9ca5143a5869a1b9c1d286dd23ce47f432e872b27193afe12d80f91c953ae62e9852b8a561bd2759c2c5058e29fa74ac63910bd3a362978ace9bbf14b46ef4c698cfe2e02485c25b09da242c46f84a918d13a2e3048cea9d1317c452f4b9994ca2bb4aae8a7c874b0d3418e83a486bb0d742758b989aaf0b2c6ab833c82bf03d40af4e87864241a2610cc21181939de28b856c8b6f0d342db4d43a232350a5aecb5d23a20c22606c39b181939d6873932f0381399637683751af6274c17646f986ea1be21f3c3e707be232a19cc5751cca0ce2738ca6b14a229a44158a7c89630d1c12d84b08ef70a6c1c6877a853f0a7c3ab4e6b83ba03aa732c5c51cc7153c7474e61a6e2518a72ec45b1079395e8908e569cb718e4a76437f86fe03aa72bc6c30ec21232729c453091939463b092150521094e88f916d04a5393e28a93de9c9b368c71a45e58af61792722c46b01d5390691a86069c7f0f845de463d8c7a03aa71dca910a422a4a140c05d0501006e097801a9c6b2ae46efc523158929162fd8dde8987130c2608a44969b2d341814de38c46092c6f185789ae33d9477a81731ae12ede5db8e218a4a14bc56240798dca18e403c928f10bd01d603a89949c170fa42d34df781b2022a186c695061a474436f4225844a0eec9394df59bea396c0024d51a7d64fea28cc51909f235426f8c6bd0ad5379e30d861d0b0211ba6edd5330dbd352e0b68d4a9b67010ca29483b877a20ea6aecde70679282e6ed8a0a971336cc24240758af618e434990b100ea186c947944a96d317b45c44a0b9412148450549818c4a1caa4bec9810a4225f255ad5411a7d0e1e992946103be0cf219dc33b070e26d619d81db068107960da81e493633abc794816d1efd205655a88151a7d0f4e4d883d31369230e461848896c32d841b0835f171d2d865b0835b16d131169f48c4520e210948374c45883e10c483b4c1f9aba31147b843dd87ba18942368484981330246f8906f086641da604d07b1bee41fa5b5ce2d20fe11ec83a4117942a146408b4a4f81be1902172c6850d9a0b94419436986d2307a520ca4f145730242928a4089e713cc5154885910a2dac1ad835f16c5381e312848c9bff05d47874dfb8b0e073a6fbc41d20e937c6213842120e11ace37486b2988b108c7b94c3d8b8e186a61dd1b5187530c60ea8f5a985f11b494a45359b423dec0b98f1c86d30da461e8535185d307e1b48c448fe3426424ecc1f093a1fc429a8c309bdb189c14a4deb9e5e107479a4dc18c120bfc6e041ab83563c3a589c3cf07a22c4a6f2c46d24e5370628c8de4944b3b345128dc09a8b3e542148f8c956b2ad40bc81731ca134f669e8d451d650fc601b83f09b5f3e146d781731e5d354e0f1856a902b538c6a94257a102095c40a4de79de20c226f2c4f920d1378ea8f871f29d937866f08d748b5b16b42d785b120b516b67f185ad1fdd37867f184291fcd0226044861a9bbf432c2e28e8e9bbb377432080890b02433a6eec61b0c3a028c1394ddb8a5e295a6eccfb308523ed26e8d00f201a108c6c645c98b920f12404c041007e0012070c0e1101122de45b8dd124e2366a6ebd27526aa502a69bd2312a6634da6eaca8302a62b0a6e9c5f92735293e2978a4e9ba3502420e8d969b9f0eb41d391e707113726a08869c9b8b2c1c2908b04976f27e429089f4945728ac2928bb69b7f072489c4db5a3262d92598ca151ae928be10c917289e714bc517419d833a13fc2798b4286bb2e5c2798ba085cf2cbc2938b3082ab0d740aa82e6945f14845174db3aa3611626d5c1dd227d2ef63149421177918863108b129afb1154224844f1b1a403cac5900c9ae727a42978a6e984b28542c781c08e471c8c4b44bf382ce52cc0b446d186e21b42365c0310d95261620d898494db03fc5364a3f81fe28fa39cc0f70e7101a60ed806889db0d1c27649d38dca35ca113c577044d0bf617e89d2896312c430d42b9862a0ae25c1c06b228d2dee3748bf2966f027459b415181ea05421fec04907f91fb62fc87ec8da70aac36946cb80461b2a59ec0fd21f5) (ReplayFast.packedGroup 6 0x6646d6825f1be61bd40a84c418dd60c543b090bf01b20374083816b075230b4361834b03321ab48908df3188236c41154c4188c61bd461fce7b02da3bba61ec6eb062a1d8401a8021217e023408383a90d860d2c1a2822904be00b435691211532112c2d4815111d71bd40f585d282a33f0c7d28fc11c1a3bbc7df8d1b11d60542016ca991859006e3da9073188a41e401683af003530ee840817b1d5d30c6047808d0b1e0374010816b185b30b40b681751d5930b6724817b1e4d3066840817f02f605d46d48eaf232e3ca2608cc11272d2d2e356901f02f63db257bc5f92aa5275e24e80b30caf2d2c57b8c2c8aa30d1c37383710aa23afa2b7c65713ae15ba605c62924692fce1a386750aea2eac12d922b185e14141689307118e0cec85194aa97a71bb497c4bc182161a725dfc47b217210225ccc5c526a9233e248847322b90cd619a9336893f1ccc3dd84db093e233c2cc4b95808a0204ab580f71ed12e26a2e90cc96972bdc61d4a9982ce05a401080dd217d2a365468a9892cb25941e24b4794b20ac454e45e58c7217921f8c02107e12c9e1e4846e956339cc6b1816f1dcd2a3e20b841501be39ba359c6910d65108e70f8d1d08463872521ce9f1a5e108c74e430f9de206e209fd0c1027e22bc18746dba4ea4d5436d4a17902e46ca4c1c64920c9199e60c89828c3b199c30e49db9fc6127c7f549a580561e3a4c5cea11d3a107474f497f8bf21ac24b4c2b114bd2596255856a8fdf25941588968897312e462545d19bea1fbc20e85d11e9e17446fc8e5e897312e4620497d8ce625f2405ca8f0ce112e69ea8bf51856312425c85391015080e101941292fb1b8c17544df8c5e137a4aec6910dd21ac24a1d51b222a1212416c623087502262ba80888fe315ec8588c3c8e6f1bf45c446f993965252198c34b0df10c361988964859b00d4166830c8da347a45e042b985960db415c93f48cc71aec36183ac86e70d341b983a68c3b19ac337955e88d70f4459d43e585964bc21c3c2cb06f64bc21c1c54b0fe10cc610e8966817f02fc1f28b6e86170284521407981662edc33180790b0a2e5403c858512fd080e060834f27de20b40de41e58bea55720e8c0bd246501e65db80b30cc601e434c80b3063e0aec18585570c4a2edc2c285f120d218242b686bd03a21d8472941d184563edc7bb81a11b3a21fc19889db0da23c6203cc6990a2e1a64059831f0616155c5db81a10b0a08ac2f881d10d7a395c2b5953300f23dec7dd8da106623c7203cce5706920c7c2ab86250342180c2278079091a0e0c0db820283a31614115841b0d3202cc18f82bb061618945db847103ca113c0e880bd091907962ab81a1202a33ac7bd90631f7603f43628563156107464ae858504560c2c5db80b307ba106c9c88699063e0aec31281a10892113c22a848d221a121423589430ad61ae40f294970c3a0b441c381d1177e03aa0e8c6a1104a1eb41a985ab0b0a08ac34c80b3063e2edc95981b5218a00d40e885c3048e262c4be8d9f104e1e7c25187371f4e0e3c43f473781fa0a7439b95191b3125f64be955d12cd262e1158f63072221fa0f2c58504561a64059831f0616155c5db81a100f20e0c0f281bb264a080e73482031ede3ebc78783311b2907964c5869b104a1eb40598699061601e41c18bb727220c7c15d81e51a322aac4d2955d1ce1250e2ab95330ac648dc50b894319420cc4649495d8b0a08ac20d869901660c7c15d830b0aae2edc23881a10c06257480a8f7b20c63eec2b18101156341ac24a81cb097e1f443ea87170ea208dc51f81f31c4a0e343b090450da214d24aec30b176e02cc1ee86990636155c3128471034215ac362953324ee106c6728ca119c6324c07f8493038e12fc3ea875103e605cc62c85f108aa33aa36ec19706810c2e2f880b3176e0c2c331c61701820d3ca5e461781820d3c3128293137a4fbc0de825902360b0424493a909190c2e185955d168d02ce2f880b283cb20dc0f24581a5323a42059cbb71c9a02cc30b862d1e8a0d34373924510ba198c36e80c127de36dc08d92b10b011b7637383712932511c55886dc83a307446188ed483a307340e88f1a8c2f2edc05986171d89242e0e0882d82364cba30bc61701660dc41bb8bb71c9a0d3415e86fb816e257487646d1a4762fca30bcbb7069a1a6476180b28b03491418386de85cf180c67540b3976e393417380b28aa3242c1df451fa65e12321cdc44f28250b9e9f780c11b6e046c997941281670b9c2c2822b1c9a18941cd8bb70d3202cc32f857b0b020e5430183531f762e642e9882d0a6e363a059ce4d0c4a02cc9428d1e86df1bec99d825d007502ce1738699073639343128bb7069a161418e8dc106de147c3018551016e43b40598bd30381154668c85508a3f08ac7dd851f0ba50dbe8f3836f0745147e7bd851f20d615748314581869a19b480285830b02004446590ad0b0616043368625187e004430b848a8aa3189472286188a3f18942a8918d2b1d0b9e726839b05ce0e6c2bd86d085cf2c9c1738c0b1bde147a368c6d1164f557418546d1981650b45a5851e874b0464a3a439b976e3934593839b018236dc52481dd1dc230321cdcbb70d3221bc3128a490a8e15241d280b7221a2f241cd932e874b1b4431e83a4964f2edc7268699164e03046db839b1dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac79282f502323fd42d8892315dd04ae09594c708a6006c16782dd0ec204bc14c86491f8e285c716412f823e531c22991210036192440b8ff88257016485f80d9298e111c229912100360b3c08f802f1b7a04ac3248ff882570a64324907b19e242040f38f2905de0be408c83bd0739006e097801b00b242fc083812a803704bc0c890e3020e485404790bf003607ae83e817b1d55006e22f811f059e30b417a83a102a207f4037803d005a1d840f58c3b089a006c0028ea907f63ab200dc17b1c56025423d801b0e320cba0f5c5e703d5117e839817b1d4d07ae015858712522baa0c8c12f025704ac80f817b23ea3a4a097c7612242064420d8455089604bc90a802f203a386480c902120363f7407f84930b622efc20481eb28761ef2097c19108961154890811f059e1d840978fc71f8638347d48fc11f7e438c23d8c3f1cf60cbc17a87191f3e45842d88408832321c42c7808f011a3a4c06e802102da0594780412fa242047c167802d08aa112c097907f20e241dc80e802b0b0e438c755816d1e4a0bd47fa85b115d62f8c577412f8896115420d9121023e0b3c3b080ff025e00ac0c88457823e00b4190412fa0ea41ec8108e2d16d601441d790e3012a3abc4d881ad065e0bd43b687151ff204bc378419188aa4484016876103221a1c72b85fd0b520ea4871845708bd16a635d848c88af448401687610bae115c2d445fda042438c75785d71321064607f844b08aa106c890802d0ec2064483a907b204238b45b583af21c62cfc757813502621db20c8d121005a1d840c886bb0d860ea487181c10bfa264400245fd805a16a423d8ac08b5300b475381ad1401064622a9121023e00b43b085a90321117e01687611c4e115e2c38aea861f0bd47094191861e064470c8c6f073d0c3e80c8ced073d0b3e08f802d063906462c3847b17e904ae80f81751e01047e3b08e1b0256448481f903b009611ec08f8a131d360cbc38c91610f6a0644047808d01ba4a9a0c8c41b08aa112c822903d075e0c3a08fd03f0b1e015422a90bf208a041c0c8402d805a047c095c12b208205ec8fa8e9a823f00b422b903f0ec2047c08394b51c363ebc890903b256e11ec38c87b5059e163c22a844b208a40f41d78702859f00b422b810701ba19cc5098a9902ca00d4167925b024a09246c88aaa88af00b43b08e1b023e3ebc04790bf00b2015481d8e9b02f641049ec844b207e411481e83af2a59047e0169215023e40fc0c8c649201504ae6ff9040823f11a40168761023e04ac2268efb2082386c81f903b07f640f2095c6b50d22306208fd0e1208900b6016811f005e11a40c8812a83df42040bd81751d5e47d479441918bfa1a3c22393f68257015c85f80dd01b211a45f885fd005e1a3c09586af08ae1af4375840d11361b443058316825711a42fe802f0d1e112c2f0857f0255047e0c8845f224207bc08f887110b23f0c3248fa890b3161c80c864920e1047e0f78859062a00b40c8845f2242009c2d586730ec22fc4225889500aa4e14a8e811f1da1225644a8fc31c1a3efc7e08e7b08f6102496e832e912b161c4578ef10372226a0f7c859062a00b40c885e708be44845f1889517e22a8c0f78ae4912b00b40c885e708be44845f185e704fe3024559485988be2a6444a8c3f032244844578587005a179c5f18a77150e0b145648ad327da2162457cf2102da3a9a44ac45f005a06442f3868f0b1e112c44a93f6914b21e41d448958d1e19cc9d8811f2a39117e0c885e7005a1a3c35786bd0ec21ba4375889b1f4606f408d845f0b1d064601685ab0ec206442fe86ad1862163c0478c2d020e0bd41d0888902f62d2c71580871f8922260028e93010e39ea1d0cff702f63a120c8c02d0b561d847168fc70742408413480871ff2205c0c8907b089609fa40bd081183205d417a8f2883231d84716912120fe064483a43a18ec238b401690e3020e26c4757808f217e06b45f8802123a241fc8418ef10aba06e41d08a3a810f07f440b9570805b021c89086ad005a023c04680df004a104c604883c805b021c89086a50d5a00b43b0850f03321b0c1a7834d062e30f485f80d9112a4e14a8e91f5115e00d444448958ec206e47788895005e229244ac5a9112930f61a6834f0d861d8402b80550b5206e47788895987a30fa305c8af06250c3e20485e907ad0bb6742816d1df1021e0168761010e47dc1874087810e1a4401687610c160bb4357460b805a021c06f87610c1643fc3548efb112a17fc620819983320702620c34f0ada08ac5478c3d8ba607bc43f4a8f9f863f047068fbf07f63f1244ac7610b1e0c3e1878c2c8c171a443058c470d5d182e3b082ed8d7a3e8c0ccc1bd02365472043c02d0ec2021c87183170dd6063a043cc2d264a06e2016c02d0dd21d840cc86ad0d4a4484287858f011e023454780dd00460084604824902ca021c18982cb112a37cc4f84087811e0374046802102ca037c2c7831705da021a0ccd523005905467e2817b1cf500b644d8315028600b444d8315028630f462080230496015c02c86eb0ec21ab454c89b1187e05441a583a910e2112c9f281991d0a3aac0028ea71d5216c46fd41998c16549442641518286226c61e8c4100ae0c5454c8c3f00b20c0c475408780ae016401280230ec2037406f8107010e0ea420986c3068a) (ReplayFast.packedGroup 6 0x3d9c06e84c68a331e7c0bc91d31d05141e6ba8f6709db264c263c79f091705e424544b98f3e122e8f48e8288db3d5422bcef11ded0ff61978e8287eb3d9c6ba879f02f2058c74143e78af2091a1eecc8d0d890ea610c8da6873f17a41064383a22640e4263436f8d120d7c31893f0837f06fc12792ee86db1ab4815436982f24a8a1b3c22b05763eb219dc68f0a2d0c8e34786ae863727d4537813112dd0c4e08d8bb6862310f489e411ba7de0d3c43a811b018218ac28f42d985b20cea187c35b01820c3c3d391050f261e949a294e8861f46bc1558875137a061c4ee40f991be13b407c86e113310bce315825b01110b3e33a882c851f03dc89c4257826a0fd2109c3b108ee16f4a4880ac82b712dc1fe4117822e056c6f58f3c82b710842138f2c822f3cd479884331e5502f633d88290bd502a634c802b01660c6a016c02d015210bc2138d6281533e2421f8d60802312bc2b540078022188c2ba8007057239340548e411b4d02a6726887b04ba00441a286230cea1b14abc91c3045201942d44011802200ac1a280072af20db415c86030456393431280a9196e3eec91b85cf0dce0b3c01586770d3a152c40d8fd70ff60da4772865681530044abc8e4d0c4a0ae4003860300560d1443d825d0596092418893f506da02a491b85cf0dce056c1848313073e199405e81971d7102f62e9852b0c06045c05e82f30a2a066412b4117832a1894301803b06de11b4527848907ba0a3c85f82130a32045c4b5415b9de24fd2054c011005621ec12e800704920db416e8cf119920a94054879d0ebe46ca054c02b06da33c4191838b05ba0d9c0e48ca48023001cabc82b9002219d4aa3860300cf08aca1e8cb680230d1443d825d0596001c12483112af24fd41b682b900220c3c77886650d2a019c2e7839f0152152c24e815b0706369c2d383e70c0d0e0e4b8822885bf46fc22b415baa8e180c115943d1fad02a605495470c0608ac2a5849d1f36122c7eb40a9815208a403080570a2a056c4c886368153369c2d3851502b626440a18efb0c6d019e1b68007068a21ec12e824900220c3c34a957905721aec311860d0c4a0b7c30195470752019c1158a0115d6298c53d80a915810b7e1b682b905be08ac30195470972152c24e838320063f5c5948bf90b6a141a245c8eb0ccd00461b6834505963572003c87b06da0d1400880070d7e1ae472683a900ce1222003d5790d2e15ec008887b04ba0b2c18893f5068a19c40948e4d0c4a001c0cd80dd0b19001e0038625025206542458d19007602dc2cad3850381122ea4580bd1b7a122a16fcbc705be0af2008d57906da0d1400882bd07524fd4165857b0d2e1ae433883c982520f24263401190f65554307857b0d2e097416593f506da0d1406e80df0b2a1ae433883c9078e428c00890c50381165643d93f506da166c90b85948b37037c1a28197031e019c0e09385265e1d0a2caca49147112c634c8e3f1c99117e1a686750dce48b222bc62914ba246c46543d78c5e26921ded0f70f490cee2ba922b0cea0d1c12d92f3048237941688999260e22e4463833b21463b421d0c68f12fd0e76315857509620c0a1b1c5730bf21a3c4089440861f0d1416742f985b23afa177c67525e90bb61c38bf2859f0b2c7308d56841f00ac857420d8b160d8a0f7c62b0cea43620c8c6970ae6089cacd83e92882543c107411f8852047a0c2c9691545054631f89d301d504be00f8df682570c5c3488320823f2024040402d9a8a359a00dc761023e0b3c00d812f032208340a8845527b2023406e802103de05b401681651bd100b60978761023e0b3c00d8191041a054422a808d00424f6406e81650059021e14c91b2805b047c00d812f032208343b082cf02a24f6406e80df08aa0234010802503de05b4043803d025600b44578c3f1e463c940c2825588f6079a043c45504aa059420982ed187e16ac04341ef825e1d8408f82cf00360644106815108aa023401e802500424f6406f80dd02560aac01680051cf63a9c755826908f64adc0f38ea904aa104c2d5888902ca0bb20f3c41d03cd054616e8c2d02a20bd41d0829923661d743af87170ef207bc715817b000908360c8812f059e047c02b90e1217e30b406e82f9041a19843358028841b064409790e100ae42fc167811f185a0be417780dd02ca00d4966867103d716546dd4191825e04ac00d82ab059e047c01687610b1e01548fb8455089a036406f81eb151e00bc190820d032247d40a28035006e04746dd92cd17fe55a42cd8695149e11bc30c41eb825e163c22a801b059e0b743b081eb053246cc3ae875f0e2e1de40f791f5216d07be07e8269244207a415a41eb825e113422a841b0256006c167811f005a1d840f581ef073a0ef423d830e877b3fd483e82f502ea3c921ced0731fe205d417a8f20861f012411b871d03ce1f5c536907283df0c3c85b41eb9fe641e417a81751e45079e38c87b522c20ebc20483d70b56229a0c8c7610b522292097c12b00360b3c08f802d0ec206440f390711c5241fc015847f025d079e0c881eb20fa05d48fa8f248323006c32481ef0256006c15584571c9a1d8472b85a9075104be15587611582395c2d491cc8257006c89094c708a604ac0f58649187504ae02c90bf01b2531c223845322420b3c08f802d025641f483f907702ea)) (q (ReplayFast.packedGroup 6 0x476c7f380851c2200347f480091aea3d9c0bf8561020a3f6c00180ed0e1e1d440f680191fbd06c62488fe4810b3d9c0048d75007e00347f480030b1a3f9c2a9870b0e2e02147f083ef045902160048d75001a3fa401f858d0aa61c2c38b8fe701ba11ec79b832f0b3500267f380091fc6041c7ed86470c923fbc2028fec8013040c708800d1fd2000c7f380851fc20fbc7f384931ece040c708800d1fd2163406e8a6d0fa61f448b08717065e3a0c0d880090802135c2bc41b1820638441168f66810b3d9c0818e111fce03b423d804b14da1f4c3e891610f6a1c5ca7d89d5015a3bdc74181a1125d0036001800d1fc6021470881b104fa3f847f381071fb6033c0388fe7092611ec11b81ed1fbd08de7b381071fb602547f38b3d0e2a192411b8fec828301540a0427da24206c6042800d1fc6000c7b380d19c2235d47f384930b1a03b406880690fa606c47f0827d097e0fbe2388475078f54fc7f2427d8abe3f9a116c0ed01ba0cbc2cd80ac836306c478940858006163408181051aea3f6c03480850e121eec001800d020601a40b58fe11ece04147ed8d751fce3f8c24980710b1a191c3248fef1fda113c0cf8fdf24ce16ac8f7930f1fc9067e1a9838d167a0e8c486416b9ece04147ed81031aea3f9c7f1849300e216340768045258e02042d5870922fe1ebc3238fef24ce3f7c0e490f3136608b47ec40699ece14646ba400d80063f9c06f8cbf00d23fb40068e11020a01fe3248fda801b32fc06f800300d23fb473e8fe11fce11ec0068fdb020e35d403f86431fde05aca3b86d50c8105ae7f08fe708f60294001858d01da32fc2ea816b1fca124425f81778aae436a03fcf670fa61f448bf871700fe0ff20b5ce0702ed00360018fe7197e037c00680698892172493a40039fce3fac001855d1ecd00363248fec80073fac0068fe3000638447b38069012a01c47f384950b1a03b40e5816b01ca459c39087cf01a245ac25f8d7508e211d423d81071fca3f847ed80590c923fb422983ee82d701a47f384950b1a05ac6ba81071fb60a6c14b8fdf1fb209f43e987d122c21f2430a8fe5076611d4a7c85bd09b63d5477b8337033d09f62c68fe701da12fc23a822d8c2a3f920b5cfe7092a163407680d10fa611f425f40d180f6163406e822c80d33f9c24a858d01da01a47f283b308ea150a034cfef00d23f6c083807102d60342116d17f09d905ae0348fdb1ece041c6ba8fe7092a163407680df0c662efc7f0816b0fa6075625f8471276905ae2c680dd22c245fc4e0899309163bda068cf67012a3f9c2c680dd01ca1c2428340698c8e3f9a001c00d1fc63fac7f381051fb6000c03480cf8c8e3fba034cfe5020635d47f38feb0b1a033c0348fe0819f12540228473227901a67f283b31ece072c0828fdb00e23f9c24a858d01da01a47ec8bc522c219242008fed09a63fa4227883c80d3017c7f28f67020a3f6c0818d751fce01a4067827d045a16744d140cf9aea36cc7ce40698766026c0388fe7092a163406e8cbf0e121eec59e91ef08023f7c2d584db149e3bdc36b86130051000e7b381cb020a3f6c0388fe7092a03b4001917f178a191c06840138c2a3fba001cf67039604147ed80711fce12542c680ed000612fc324864708e23fb47f786151fb20a5c5e2801322c201a2009cf67020a3f6c0818d7500e21634076801300120ebc39085531fc245ac7f4805f089e0fba034c58d1fce04147ed86471fde125407684bf08e218440818d7501be037465f84011026136c2d58ef7149e0f1c2378671006e1a540b540039ece040c6ba80711fce12542c680ed0f9e000c08284b8801b3fac00680691fca033c708810503aa3f6a067cfeb001a01a47f280cf1aea041c25ccfdb053a0a5c068cfef0c2a3f62067c0d10b1a03b47b380cf1d0605e40d6926d1325033e0348fe51fce12542c680ed00fe1c4c3eb8d21097d01fe03d858d01ba01fc4c940699fce12542c680dd07861f4c3e8917f0f921c5c0348fdb020a041c7088f671aea11d419784b9132501fe8f4879e80d316347f3829b052e3f7c7ec807f1c2201a47f0898f019e35d2034c8f31e6e146c0d080691ea901fe2c681031aea3d9c042807f0f3e49bc74143c38b1a3f9c07684bf08ea11cc7088fe1020a3f6c14e83c2801b3f9c7f5800d1c22040c0828d751fb6174c323864903aa3fbc7f68fe501ae233c7f045d39aea01ac7b38fe7092a163407687cf0007000c62685d30f3d000e03587d30f9e45fc0728003010107567f386470c923fbc3f48fec801b3f9c7f584950b1a03b404a800d1dee01b40ea87c70f9e12fc23884750bfb153c7f2400d801a3d9a2f5cc4d0ba73bc47aa43c38c923fbc06b8fec801b02547f38feb092a0f0c3d780e5001a174c7f2847508c9174e0358d752196546c225844d0ace2a647f690c30056251a1e1c58d1fce03b406f87090f9e12fc23d84751fc23f9497190cb1fd2111c6ba803f078516367f380df083616347f48431084a3f8492a8fe28b5301b477b459b89fa3a0a2c6cfe701be16342cd8fed086616a22cdc58d08362e642c680df1fde166c2d4d2e31fc1166e7f384351aea041c3238fda8b1b106c7f38de11fc61074a638fe087df0eec30a83ef1fb216749948f9c846f08dc8708f9c8af7167492e44fd8342069427e8f548af347a477b452b9aea) (q (ReplayFast.packedGroup 6 0x106c21f8fed299a261c43a80ce80331be40d08557014a00647f0804b1aea3d9c7f3803f083605046f086bb077222eca66403f81de00244c9803f0e1e3fac3a88958828315b42b58e7d1bc1012e7b38fe70df200647f0804b0002051c7f481a10aae00242b380d31fc61094249813f823a200477b411d838e1ca426b811d0e95034e223926a80330064025c0f11ecd00660d086f90aae00040258fe901a6062ca678fe71fc6106c249801881a706840048d751e263f9a025c13f1dee06840698fe3083e012c23d8fe68097012c0048001024e20046ba40d39ece04fc77b804b03421be42ab800901a611c4056871b0ea207cc0e4926f1fbd034e7b3804b03421be42ab800902b202b438a871b0f5e1d440f980d30a9e4f6c7f2413f809606840a087c10e3604fc0568fe308e2056623b85fc8283068437c855700121d443948f66827f53ec7f34127932603bc94b411d8f761ccc200801702b100fe07f8009007e264c3858717015a4d0c23883c6820703fc00480eda43e1f4a072cd750012487a068c2c514aa37f2067c70f001200047ce815d0005032e2f485ed13c500260048f66816345840b8407b8c863fba006c26102bd002600080091aea003477b816d23ee3a0a024c001217d003677880091aea00040068e8302f601247f440698002012694991211fc23d5474181a323a23fac024841b08963f9c4ed80ff0aba00643b08e1080930004047400d801235d40008800801301ec03481791d061e7c004800d028606840748f551fd6046407b932f1fc201149c292b31c225124246821308de3f92006c07b098d002603d8ef10f3d000e15e8fda8003036406e80030cd23d9c0008e11020635d400681a1001205e41fa8e8300b604fa004c0011c22040c6ba806b020a3f6c0048feb1ece072c7f3855d092a000c2c680ed01ba02c47ec804904c2476c3bd87090e1e3f7c3a8833503ee3d541578c4c816301ac0e58495178a45fc8ed4049800238440818d7500d604147ed80091fd63d9c0e58fe70aba1254001866d0cd219bc0768cbf042a097c10b83331eaa3f7c04b838d226d0036000800d1c2100060048feb1ece3f9c2ae84950b1a03b404a80cb097e1f443e787d50e2e1d440678a3f015a0004024803f01ca3e746ba92151fb60ab405840cf819e3a0c7b380dd09f9032e7f3847b01963f82067cfe700123fac7b3855d092a16340768047035a00647f080cb292602b2065cfe701be11c423a93b51fc902168db92b6803311eca498f36801b3f9c0048feb092a000c0768103020a35d47ed8f6700d6003417e8fdf071a0a6c51f85eb0e9500367f380091fd63d9c2ae810301da3bdc3cf87290e9e45fc0064009800616340768f6701a200247f080cb1aea14ac5ca870f0ea202140678e111ece049c7aa81a31d06000c08e80190f41049e00c800301ba5322067c0191ece000c06e81a529923d52065c0191ece000c0818e11019606940d68f551d06049c0a040cb9fce041c7ed86471fde07b47f381031c2200247f08f370e361d440838fdb0032000c7b380d10cda19a407680dd197e3f7c1d1838d145a07c40148b5d1dee054c50e401980123f840018f6701a216347f380ed034200647aa80cb020e040c7ed8e112892012c23d8f37221a1c6c3a886471fde1d1c7ef83a3071a0a6c48781f5175a452c2b084931fd2112c7f140cb834200247f080031ece03442c680ed1aea14ac5ca870f0ea202160bb81f2803306840048fe100063d9c068866d0cd219bc2c68fe701da32fc00c8d750a5601ac5ca8f1322fe3844082816b016a02dc7ed82170a9e3f647f28491178900660d080091fc2000c7b380d10cda19a47f380ed01ba32fc08381031fb63844025847b1e6e006438d87510c8e3fbc3a38fdf071a0a6c0fa84b5005216a43ad400980063d9c068858d1fce03b40048d75020e040c02c8fdb1c2202540428fe91cfa11447f180710926032c06781471d0606e4023801901561c540cf87c71fbe0a74116414788a2163a067cf67001235d402c81031c2202147f480cb08a216344f840cb834206940d68f55028e3a0a042c0091aea040c7088f6701ba082c06580091aea040c70880031ece03447f392570ea61f5c04280cf07720eec7f18fe508ea29b2042cfe701963d9c00180d124ae1d3438b8561001235d40818e11020e3f6c0769117015a021423a83bb1fc903460e481c71fbe0bf477b40cf8206384400186690cde036465f8049008e3e74741811d124d032e7b380030cda19a406e8cbf02ea00a477b40099ece3f9c06e807b00d614ac0678ef7038e00247f4856101963f8c00687090e1e1c4c3a887d7217a06840688fe5041638442408a36841706b42cd40d19fce03b404d849107861f1a065c4d70e7100267b380cf1dee071c03d852b00d6000c7f380ed1cfa3f8c24980d1020a3f6c004917f178a3f6410a820b0136025c7f28f55024e032a105c07b1ece39f47f180d1020a3f6c03580cf1dee071c7f384930a5600248bf820b1fbe0844116c7471fdd082e03d8f671cfa3f8c06881051fb63f9c249852b00d62cf4384800c819f000c09191d0810b000c06c826104d209947ce8fd904160194168825e8033000c33686690cde32fc1308265042e3f62006cd75001316348ed4003810a38447f381051fb6033c0068fe9001235d47b3817f0b1a) (ReplayFast.packedGroup 6 0x3d547f480191d06002400080c509023f9c7f084310ab2133408f850d0d3203b409e86d8823f0064741810f00121f8c896813d249903d60558e11001a014c03f8feb1fd2006474180011fc6134c07a80c508e212047f38fe1133a1ec44ea40f580fe3fac7f48fe309a6003400c8e83007e3d5408780ab1c2200240d081471fc212047f3811f155e114c7f68b670b5a177c4e8400d80fe3fac230800d1fcd01fe00c8e83007e3d5408780ab1c223fa407a84811fce3f8403f8d7501f604f40be407f81ea02ac70884811fc23f9c2388fe900323a0c03f8fe313aa1ed43e9817080ff03d40558e11024e030400c8e831fd212047f084cd009e3f9c2188471007e3d54087800900fe3e740af924d14621cc422687b91fda161c1ed415f80323a0c09ec1a31ecd01fe07a80ab1c22049c0608fe7000245bc8f8807e824f00640558e1101ea12047f080011d0600fc7aa810f08e23f9c09381210185049e00c8e831fd2133402784310012014c02e8d751f3a55ac3858755225a0f6ca4d813c81eb129ca7780f51fc202ac7088001018a04860d08f6700323a0c7f4803f1eaa043c0e285bf1fcd03d601f80ab1c220064000936d07f24b8201fc0a3000200fc7f584a71cd502b63da87d314d900fe7f38fe908c2006474180090ab238847b381cb01fe07cc3a791530fca252c77b81d9023e00fc051800101d500366ba80fb001902ae00c8e830123011c7b3405980323a0c023c1ad0005005e255854f08e2028c00c8e830002432c20d80eb022a07740f1874b0ea63d547b38fdf0fae068c0c68fe71fb2185425f84971fdd00367f48fe500323a0c6ba804100123f9c21e8559092a0204384870f0e261eec3d987d7097e11c401f8017001900fe2ac8fe500323a0c00484a51fc6134c265850a802f3fa47f385591aea10f424a800900323a0c02080810e261f5c0ea400d9fc224e42a78fe2800700240bb800300ca00346ba80171fb6208c13081a4802f00340bb809104c2005c20d8de1077247f42084017801a35d40bb80191d063f9c0238009024e11c423a8fe5077654347f5815f1ecd00360bb800300ca0064741803f021a3bdc0878f5503b23f9c023800122e23fb4045841b08a23d9c7f485610c8619247f78fdb08ce3f9400682bc800700047ce801704c209a400140179fce03d400c8e83008e02ac38c916102423fb40bb80ad00b200fc0878f55013e005c00480010116106c22884471ece3fa47f18561222e124c20181c9039616b47ef888d1fd504860568177000242ea056c16b031602466ba80191d0600fc0868ef7021e3d540bb80a5001220bc20d8de10772105420893250d2e47f48f98121069e070201fc0091fce05dc01f8fe90122047c0568d75105e09840c58065033e3f6c0d2c26523823f620cfc0010579062e1308001057a05aa056c177000235e47f3809102ee0eec056847100b20fb42298fed17da19247ed92151b4d02b67f38fe3007e3fa407a80191d06011c056871d0fae05c65368f66823f109411d8fe2812300fc7f481771fce03d400c8e83008e00240008fe508ea02b438c872d0276047c6ba8171083602420b8c1770012006474180471fce3fa47f28475023e35d407a80ad0e3a1f5c2488001097e139ca038d791fc5047e21e8126807f3f9c07a80191d06011c004818b1aea00fc7f28f4d268500fe0c58d7502ee3f9c07a80191d06011c052800902e23f8c6f0811f0e121c2c3a0912d02763d9c7f380191d0605dc0af803f1fd6155c1928521126a3d520c5d12102ef3f9c00c8e83008e00247f08f370e321cb40bb84cf027505de00c8e83021a043c23641718886432a0b5cd751f3a0024a538fda82bf006474181ad0aba00fa0aec0fd0e69051e49c8b55249904fe26d845681db00040768d7901da3f9c1dc813f25fa3fbc20884ab0002191c7ed8a49058104fe7f38d7501f6006474180410012106c222844301023fb43878751027e009c000864328f63fba09fc5570ace045600c8e83001207840ee8ef71ece3d540d1872881db155c7f380191d0600247f080ed022a070c09f8d752ad603ec3878751028e12547f581dd1ece3d540d181f2828f00247f38d752ad61c4c3eb855702823f94690915c827f03a4000938e822b3f8400c8e83099e3f9c7b380ed00323a0c7f08557001204fc7f584950396051c6ba844b21963f94239811502b32854708414781fe155c004956b0e1e1c4c3a887d703e645740d08471146d04fe0768fe10aae3f9c00484ab027e3bdc0a38d7502823f94865850f0892271ca99802b1fd9051e225927c828355ac8f288ce827f12ac7f38f6701fe00647418fe1009e000469581a326ee03aa076c0191d063f847f484cd001225ba03fc07f1fd9012e02285528093002420d84471aea03ec07680ce8033050c37c85570012068400c8e1100b606d47b38f55038a012c7f08fe701fe07cc3a7917f2ad601246ba404b803238447b381b51eaa07140d086f90aae00247f380ff03e61d3c8bf804b027e35d46f091da827f3f9c0258fe309263d9c37c85570012068407f8001028e3fa4212813e809700040258d791ae9012e00c8e111ece06d47aa81c50df2155c00481a11fce03fc0f9874f22fe012c8ed40cf88e212040d884be80970ee400c8e111ece06d47aa81c50df2155c00481a11fce03fc0f98751036e)))) (q (q (ReplayFast.packedGroup 6 0x72c00c8e8300121d3c03d81f28003000c7f3855d01fe072c0048001002e3f6c01f8fef003a454c3a78eb4803b0064741810d002a3f8400580030012007201fc0591c2200547f0805f000232fc15482a31fbe3f649ad827709060e5c15f40179fce191c00b8fee803b16646c38fe2802f0064741810d002a3f840018fe70aba03fc0e580090c920abc7f681f701ae1d3c7f191530b31005600580591c22000c7f3855d001a3f9400481411661002e0018fe70aba03fc0068fe50936006474180090836005c7f1800b1fc2013c1d88473028212fc6ba87d308961ed4a788fe88017005c7f1841b00b238440018fe70aba072c00c8e830002110c2238fe91aea002c0248014802f106c02c8e1100063f9c2ae80ff039600347f2800900020ecc00e8fe1002e3fa42698b330f8245843a887d3007e495a00ec00d1fca0ecc0018fe70aba03fc24d800908e6050425f8d750fa6004c8b08b32802f106c02c8e1100063f9c2ae80ff03960024000845101ca1d3c3e9803f03e500560d092e08027000c00c84d3027e136c0348fe8801701042a991812179000e0068fe5000612447f3400380063fac00980151fde005c7ef81c900063fa47f5800d1fca026c00c8e830002002c6ba804101ee154c025870f05421d4400e81150ac23f9a005c0191d063fac00a8fef0002005c7ef80470016014c150801d03ba3d540d1810f03c23bdc0e480031fd200247f385610b7e04747f080d31fc5002e0018fe91fd600347f280191d0601b400580711dee3f8c7f380d31fc21334239807e80a73fac00a8fef095e005c7ef80031fd20064741800100b2384404e8053034639ac7aa4053839200347f2809b0f8e1d2c00492571fcd005600a80591c21012e035804a802b000c7f580150027004c7f34015802e3f7c15481c900063fa40068fe50136006474180151aea01ac02080f70097446c2a94015802a3f8400b8fdf0552000c7f48feb01a63f8c0388fe7039200347f2809b0012000407f85612a9244e43eb803f8342033c9704015802e3f7c15481c900063fa40068fe5013600647418009099a00fc6ba801500da002c77b80531c22012c03f84731fcd01fe0068fe507620064741804f00120f543db872f027601ee0d081a325d63d52029c47701cd00560068fe50136000c7f480171fbe0724154803f1aea006474180150096384407884772ade1c82025c41b142900560018fe9002e3f7c00a804781fe3f9a00ac00d1fca026c0e482a9007e35d41d880191d061334027800922ce1c84974872d0f6a45ac3a583d508e211dc7088053126e2ec40d0826102ba49347ed801526b6090c7ec403f80d610dc07b911b0095005e0018fe91fd600347f280191d0600240008fe700b203fc2b08e11013a22347f780171aea01040a0843d0aa63f8438487130c8e017c3b387d71fb6033c063935b050209847ec8f9d03fe090a00bc0591c22000c7f48fe71fd600347f280191d06005c7f1803f1fc211cc0568046807f3f9c0008feb00b2384404e888d1fde190c7f68453007d011e23989d4807f01640ac4017800202740f184ab01d5004e7f4841b086210947f0926b1fc5000e7f580130006005c02c81591bc1005e7f5883d0007000c20d800d1fca004c7f183b3093201c404d80191d0600240008451089e3f9c6ba8fed01fe0104040802701ca1c243a287bb0e66100c2d6888d1fbe072459e90f31fb200740ee81e11eaa3bdc08781a3244e53943c8815680073f840068fe500263f8c1d9849900123f9c239800308aa005a001cfe11fce106c7f18fed00063d540ee80270002190c6bb8fee800700347f28fe708e60064741804f0932068c0018e11007e3e742c387ca807f000432491991fb5004e0068fe5001239f47f083b11fce124423980130896005e6ba956b0e121ebc23240138956104401280011fce39f47f0883d011610d46ba400d80323a0c7b3800d008e3842006c0911fce3d9c00b8feb0aba12540098fe301fe11c4006807b219612fc22581031ae9005e0098fe31ece3f9c07f800d21961124a8d80170aae26542a5401380323a0c7b3807f1eaa068c0e28097007e03147f380a30012000407680eb03c63f7c1548013054103b6249807101fe157c89c407f818a00040518e6b007f02447f3803f1fc210742498f6701fe11c400c8e8300123fac03f81cb0aba07cc25f81a30fa63d548b0813f133903160488fe7007e3f8420e84931ece03fc23880191d0600242538feb00fe072c2ae81f3097e06840d187cf1eaa127c9758ef681233d9c00c8e83001200047f380ff012203a42538feb00fe072c2ae81f30342068c0628f550042066a048c091001a32fc0768d75126e2ec41a780f50ac601da07ac0ed1aea2ec449b809100320c941fc40ed9fce3d9c2af80091fce00fc7f0956b0e1e1d440488f6701fe028c000811501d502ae04b81c503460a3a048cf671fce03fc00c8e8300123fac0e5855d11da01fe01f8fe1001a00243a7917f2ad635d403f81131fc501fe3a5807b001200fc7f0874f22fe55ac6ba91611fd63d9c0068019133a04fc24f806980d23bda03dc03f1fc2106c20e90cb1fc500fe00c8e83007e0244708403fa76e0034987844f1fce3fb4254807a801b02ac708800d00a603d401f8fe10902111c986403f824203d40558e11001a014c03f8feb007e) (ReplayFast.packedGroup 6 0x25c04c865306560b5447240938f26024c1c68095032a247c1a089030672051c496433984de06541c6891f00f200ac04a88250f5a23a41378edd067106561c68095104a1eb48828521032a0e4c10c8397065e14bc16d8bd711050e5e2908924872714844928521127e0ce6137822d066a3b6c03c41958a4202544928093028e0cd204ac8ad067202540ca822c871b14b44564333845a0e2c313825b0666237a116c26f045a2f04137867b117e19e433e88a306de555449e436f84de19fc33e88fc86a3057446643419cfe23a219ac793065e0d0473f833486831e4c4818e7f065d0cd62908906845b228c19a822c8673148446d422d912609bc059881b0f2639fc116893f120e39341a28bd30df108b629085251c9a18944968675045a21f219ac8a31126206c3c98e7f000e227a197c8f10a4223a2137c26f065e1494297892a86674f146f3432f9106148443e426f865e09bc37c433185620dba12cc67107920cf20cac0990ede09b205dc62b029901c605a80bb018206540cb825b00e209646ee426faa4e09ba191c6e90ad509be198826f069222b4191852111e10c8e19981350a420c8c4834333812a0264429884b10a239fc3cb877304d909be374867311260ccc456852d04de48dc42b426f826a0c8c469890125f2025404c813504de0c8c4844333a6ba1ba433983330c4a247c291892a866714b4290877712490cc637c86ed118a19cc19883332a4e235c468884b026a0c8c469852d0eee2352199c6f9118a0ccc1988339108e14b419a43398a5e21aa19ac52f10ed0cce37c88c50662235c43e8531108e247a198c8ad112614bc1988843069a4d74296862510ad0cc62978095013204d413781350a420c8c296833110e6221c43b834517a50cc649f834d0dda4be4492432f9282148449843258a260852191d3091cfd0c362c282fd8d32002a17cd09b100e537a176cc891902191c6474237a64a08da16ccd511561096601c86270b06096415f42d1931a198a15fc61b2b22187a156c1bf00fd0aa60a18027108a3a8a151d1bd07590a8664186c484ab095495b4293840e34ea147c44d04fd0a065f48629023d09f611d814284ef050c8cf82eb207109ae8658486848f54cc2b4424382a6024211dc761033101664a88059144204d45064237868a0d043ec833e845b10ec37c42278ec2490414a42179b76467a099c13312cd08565fb86f88427291c2978c00842317c42f689b902a630a2105cc131829032e06589e10be22bba0ffc5470ad507de40a8dca83eb354421f84331a9634ca0f8cee31abe05bc73641ed87d6372c1e68d5483ab089c4da41cf832e30bc3bb82730c4a14143b5861a80ef0d3c03b41c980561a720abc67f027f1fdc5e040198ae617e441a80190b4a04fc3658246828f0b640ab8146838b00640c541bf863604cc09a89e8836f213420d83cf07a20f4c51a8131167506d628785b2836327fc2978aca82af1b9c0ab41af8e3e0f9a0d6cc111619069620d848e834717c4325419f8ee226d20c6c57f1a9d062e2b98af6801f18ec007417f867226520aac68b02a905f62fc8be282ef0d6c2b74171859615120afc67f06be057a00cc5f906c6089c00c911282d7010c5ec808682bf042c37f415d805620720acc3150661055e1a5837105f1051e08d82ec828337646b540498d5a1a3c31187c3009104fe34785f91182169209ec5ed02771a7440d88210ede1c0403ec26b00fa517a093c3df272d048676484351d6d047e50a94c70919047631885ed28890456a418aa681df03bc99e8d28822746b4268410f8e46283a086c695068e0d42081c6e710c503d62fc832281db143c37c40e7800e02ca072c6391c09035e346851681a7148452640cf82da3532062d4730b4502b62bb85a681474e047dc409b8b5a2f6a048ca6714a60874543408197f22bb203fc30d12e901ee9188dda80e33464878406d93222afa034c4331a65016609981311655014e5d88198809f1a645a68e4c80972c2472640498ae6168497187ec808f0d3c06081bf052500fe33d8dc90b750066315814d2a421fb403291de802f0d6c4d2401386be4fc2006c4452229002e15d822b0026005c0068019007e557400582b114d500fe00c800d002e004c3c08a50803300346c7887f00320ac400ec52114ad006600c800d0026005c538955d14b1006600680130576007400c841b0026005c33e934b10ca125c15d8321202a180c22a844f089216ac6c6900d201e010c1d785410805006600b82bb0c12006200ec321061a13dc809400d8576061400683211ed50036006818505760c844ba817b02fe05d47488d8d23ea3bfa006c185002e0aec006860300330c8480a400d830a004c00b86a1104a1eb4006887f07260aec2d58321202a404c304844f08921154806900f202236340e784931c2e35f40bc81731d221e6c77f400d830a08ac006401780264c5401585f1002b2a1c4ba89a91591004e26c822b287a003615d800b86423e9a004caad2761000e15e866280033d9c02c8e11001600040358b308003000c7f3855d01fe00347f2849b0396026c00c8e83001200040d79138800300547f0800b00023bdc00b80131b0e3fbc14e803f1fb5004e00580591c223f8c0098a151bc1004e0068fe5076645fc8b08fe701fe006474180091666004c5548d74802f000c7f3855d01fe)) (q (ReplayFast.packedGroup 6 0x188cac68a3d2abd01762fd90ef1cc6348a01dc6970ae60b2c33a955e801f1a5c00382cb2afa173430482bb107a003c02e82c6801f18247268629181e182408a8e4d177a0fa42e084b105961a5cabe85c7048a00ec4058efb1c9a001c15d8e8f001e1204084837880bb16142e682452afa1a5c00382cb20724df48dd802f050608a4521803d00ba108c19982ef0fdd0cce0798d971b320ebc267847f03661d8c1ec42ef82f2307a163d37d058d045641e800709b20aec53182ef06a6173480780070bce0454214841d1b1a3bec80642ef8c12173434b8cd10ae60b2c405958d058e20ec18142c7a07200bc1418dd084af151c44e41db879e11aa0acc1db03ba462207cc6ad116d039607c8add15c603944b98adf02b2026420d8ae31bae006412b85ef153e2b4427a83ff058e0aec0f68264858f29cc371854d070e27e454981310f061e941a9877f23121cfc29984de84cb0db4817415995c6006412b822706a60dec4b98a7315c62a7c5628a93058e4fb40ac87a703da0e3a12bcae30d1a4d1c5bd85f912e62b4404c84e514e60994542401994e625cc00c80f915b9006657182150132106c00c82ef04ae2a12177c09909ca2b44132c2c50d16054c56284c127da1f7c27183ff15bd095e18a8375044d03e607c8ac482b3368c4be8bb681f3056407c826515c503e604c8ae30be603e41c581ed01320f442f98ae3291a363c2c840f9968a03e458c415982b22a7c5628dcb14e6085427280991b1e095a0acca9f158a2b8c0ac8dcb150a026429383d10be6161456d8ae3042a1a3404c841b1a6e211c1f58f1102a62b42166c50104ad03e6158858b041a1e9c3f0409995c60b34199809901f21be20dad3fd1b6903e653986e501f220f42a6804b050e08641da81b483df1a7440d9105232656520dac10b0d3a206c8829193145214c45ce40f98dca18ac177409995c606d41668333013229cc37c80f90be207bc76e83470dca2edc42d842b0cb601dc082865f1aa63b320f7c3b501f217c434e881b0f264414574821903de2a4c3d2812d008e2eda0f7cae301f228dc2f886e503de07fc5718a37069e216c4e988aa84cf037c45541ef8dca099c18f82e700ed03e65e18c050a5e080c52540998df20264539834b0c4e07bc07c93831cc903e61da80b3158a13744ec409986e2244c1b88099029e03e2199cae3036a2b82166cae3036a0b34570432f86921caa179d0ef122d0b3657182cd05e6296a195d0f928a90bce0da883d0016042c72682f30432012a179d0ef078204ec54f42cd95c629cc0da8ae3059a2edc22f8e4c85a3464c8b98b64859b2b8456e8d8f15d1099e76786f8836b29cc41e8dcb158a04d42938adb17e206d456f8add0f46363c132c52d0a5e2aec4be89f881db03b410a42278dc61a3436f82cd04922d720f6d46714b50746a8386f881e30d249ae40d980260ac4a27909d03f2193446c80ff096636fa064c0c904ce09a466640c99952099465540559c2a1b4c1338fa6804f51d40a14005800a1d841a5887108d2198c14a40058ec2032401382b7242a07b412890bf00aa036473c8e9d000a3a842c3847b16de2af206ccdcb1c9a18b40e881be804f032401382f30ec20d2c1d683a30cc60a54203822705221b9c017805701ba0cac95f825b071252fc30e840d1559032617985ab1b961d841a5826107163dec71280f1065e036406e80df056e0b441d69015052a0a4483186e70dda00bc323800120da01bc14c8615056a417c3ba8d8b019241aa197c7611c4a094485f905300aa3a8c0bd8f3320d21c64225916120c6102482c42f39b961d84130838b05e63dec712832f056e42fc01080551d4605b42cb8f331e3a1c6c8e8875120c628fc835432f85e60d2c1d690150cc6089c3738a4f1ade418a179c1c70696551c31581ed075a089c3738a4f065507b615b921504a24f920e3c34b21d61bac9cc939b042a501433284e5038e0eb41d382b706a607b417986b7242a554c6e58d5b0bd20cba179d2132aa6123a0f6c34b0dd6501410a8c2705e6143c4238dcb03da258411842f386961baca028c27074e0d4c0e3821509ca4e6c87582f3065e372a179c24d000216bc6e585e9104e0bcc6ad432f95122bc456a8ae702a6349429c86590d9d0cae1958983202d0cae321857c838f0d2c3759405184e3c74130838b075a3dec15b81c706561d8485f8e25007a0154751816d11010cae1a586eb280a309c29a8dca85e71904179917484df0864027422d981639320cac9cf18550576342915e81330dc41a686e70aa2096c72588df016a0cfc0ee863c812f04b402340958d86120c4859448802709bc009881b012a072433e88b0812b004c40d826f113219fc5e040938c8a2072009c095012609bc19a8013070e0d42009c0970432025419a865b073a0cac049826f0d3202641b7869d0026053c1054013845a0aac199862f11f2004c4994099845a0e2c1be8b12812f024c1378097065e441404c88e927fa23e204cc09501264414137838702ba072484f88f4812f02643c99105045a025c0ca83291cfe238a197c3390a4202548828335065e0e1c9fe88fe813302640e443398a42024c882826f065e25149fe815d11fd0cae2908095012608b41c5826f06720cac19a894502ba2c4a19cc5210a5a2492195c09506fa0cd20cac8e527fa23da04cc793220a) (q (ReplayFast.packedGroup 6 0x148410e8b14819b1a3448b80cd0df2199459180d707c6302c70391c31be21b5499d40d78df2033434686e50d2a1a4c332865d1b96035c1238623169a022c18e827706090336346891703ca1a343498aef035220f40668601007e18944a1851703a906a601f86c7035107963468ad68353106c0d441d589d251c20d4c521013106762908b5a807f1a34566803f1c99044634e881b10421dbc8828701033900fe01f80ff0df2044434a8a9b0dca1a4c33b86650cba06b434e881b10421dbc882870103521ddc137819d833a464c15f41c98d3a20643c4881b220a07245798b0f160a37f442794df009a0a7a0e4c69d104a1eb440c87dd10421c0440d8793156e07e484e835d165e2e8c5d08b97097a0b8c10d84c507fe34ac27141a98df2044407f868d0cee199434981ad007e1a5454d86e5035208640258e7683531a7440d88210ede1c040ce91731445067603e8af2807f1be408886e50d2a1a4c346867704c215340ce80ff0352378c02783190002086401f869d1036441451b8b23050e09ec303900704a64ff4537403f809e36242f6803e833b1be437281110a9a1a3451541118d1a2b340e48bb30cee067434f881b03921be437286930cba2edc0ea8077107a17d4088858b0ddd04460888b1e833b1be4372865d03e62edc03b81d5161e20f40f2819c83ab072437c86e50d2a2edc32e80770cee1b1c20d81d501321a7440d91050a461bbca3c851c83e707245e141d58d261a3410541c98d2a01e456441ad8bce17b42fb8727179506a6332866925e21b5c97940f981f203820cac8b71079015670a805505ee385a0bfc1431b9606fc2c041718bce1c9c2884127869a1bea07fc0ff0df1040e5d48521174903fe07f8bb70d3221bc09381711492151c4c68103115505c61bb8204824f2edc4378e4d024e05c41b88c0d149202dc17041718d322edc07f8204824f1b9c1bb91e7031d03fe5db8d7b06ea4de437c886f178e001c4e9898d1c9a0d348f382bd112202dc8d88306819f263415b8549135d03161a686e71871021e09c82e2803b372c00e883c80a73aec69a843f1d8100fe5448aa515aa2a5c37c82190fd64ff488287a706aa0e4407e82c50efe1e2434594df22ee426c45a81550aae00fc0f9874f0ebe34b201fd3fd0efe45dc0d3832880774d2475884a306be0b143d687870e0a0e3c1c893fd21d203f40e58124805f17fca83402d8c621b1c2f4857105ba0bbc01f9305023a46444d28821010e1ff4380875f0b72510c24981010229007616c8815005a10fc21380cf1a69003e7058e4c801300bc726800903220074003869906421a64007803a805f1a5c2b9801d100a0b2c33a8d410482051c593401d80121f9c02981a1001200bc34b805d104a1eb44108701103644140158e4d1c761e9437c8127003a20f40628a9f0aae30cc0fc82b1213a517c1c780ff096618bc1a9835906ae217c56788c9029f04d400940c58df220943d6852105062a6c8d789a1283900760298e4d023600740624127869a2f4a062c0531c9a046c52d4053805e014c54889f50a4a017440d91050f4a04c44df40538a5e14844fc4009801203142b9822d0bf643bc017805305960e0c996405380ba206c88282192326049c2818052824f464c5c8852d171d014e02e881b220a0864015903905aa467c6e58653285e08648c98dcb05b6254c513834d00a606ec7788814801317ec01586970c5606b42b98127045a0b1c062802f00ba206c88282192326002487786750d3256340b88ed11432431448a8baf1b96140c512888f0a290316004838b14e9022e23494c70b4d00be37c8e4d029e05fc1a980c5005e15cc34b8a45215629f2017c17f05e218a40a780c50bf61a642b98697005e003c3f8402f85e20c0431486750d320b1c08d8655035206540178a150116325414a80dd12f106564738966818b05fc2b9869700561a646c98195033a03140ea944105e2145c83440c582fe06542b986750d2e188c49480c511820bec9544195829e05fc1a985730d2e00ac877800905e21774317878f295105fe37790ef033a18a40a785730cea1a5c0158d73023606446108a4502fe488c26a862f0fe23a3c165834904b105fe539853b0a422d0a0a7c63f0cea1a5c3118e5b1d2a05fc4c090ef0bca09141968d7280bb099c01586a1029e072433e869900ba22f4877819480bb099c177805d1d2a18fc0e4814f0cfa19dc60d817f8c7219d4747817f05f62c9a133c1c900561a8433d89c480bb072401586a10cf619f402e8c2309f62ff202ec14f00561a84563802b0d420bbc31c869900ba13e20a7c58505de072433d867d0d320bcc5a9814f039219f401586a105de19ec5a9955511de1a6400589891db2274c1da82670a4a28420a7d555029e002a179c02b0d42072433e86530ca20bccac182d685e71e143fa858909922b0a177c02b103a2b640e442c7a456393215fd3fd036a14845b1428384c207b4290946883a3148459a41a98cea350a009c0132271052e009814a831b004c5c1416f80263692094c0132a1104960098910822b004c86440098bf61a5c0e8800900560bca004c1150ae608b42fd8573297e00bc6d0818d21de106c33a86970c46563449487c3018a049c00488a9024a04a488c846f057e3c747ae8ea31346470c0b782610352389208ac5fb00ba15cc33a86970bb2) (ReplayFast.packedGroup 6 0x1140218cae804f23842424011aafa0016002801f014200c404e8e551cb100163608bb704762edc0368027000a314c6e58c9d00220742002c005176e372c726815500fe04f409f41558d7219cc0e7413f8cea35a209ec0bf28661484a1c40bf94de1484539407f87364fbc6518c6300fe05cc64c4027804e372a036c6c12b0252f2013c02700d901fe3608ef10749009e62c8ca10d821ae435f813d02f207641508119004d01b665086c10d721afc62c813d02f247a41504005800a01b40858cea80db01b40028673063a00ac65280bf0ce60c841cc8cf1063a0b7433a86c10d721afc17a816523d233240108dbb07ba0a948728cb718ca03dc1b4406d800a00fc33982ab0cea1b0435c86bf234e01b418e8399005601746788ca510421c0403f814307ba213445980bf03c2345436492ce80ff19cc18e802b194a1b0403f947503b202fe64d81551b9501fe339831d0056329433a8e4d1b76064c0b08d27196e326c0aa807e80db00fc36086b919d60e9c01581e30ad60672008cc9d0ce60c74360817902c631f40ec8161004d0016008813f234e372c0b886c10d720af40368005074e077c09e406d835201b40a186730406245a036c6750ce62b346e59315026a1b0463d8c7917be207c85f8251033201b405f8c85191211ec0d641a98ce60c7436081d902c251d4520413f8ce6372c36086b90d7e32946758155063a326c0ec816128ea050c4c883dc802319cc6e581710cea1ae40e0943d01d60b0409f831d1af60044aa381a91a2a15ac24e401182e21ae4339840f284e0044727413f8ce619d432f865d0d821ae4675800519420e9caa38c59027a103c8f6813e838319cc6e586b90382073e272856d070107060b886c101d607048d194bd176d070633a86b90ce632dc65a95470a2a103c008942682e319cc33a86b901ba037c0838105112e070415b8171039e372ca1e8c9d18a607460b1817923d231f20e7c6730cea1afc01f8e4d091a073c040807f2602206c88281d1262a00aca1981351bfa02420e8c6c10d721afc6328ca502f205cc1ee88691935073e3398cb7195a0726015831c8383041c06e8dcb0ce60c84650892102f204f48f48962833b1b0435c83a703c6067467441b58ce628020d6c673158106a632f86bf2b09067633a867313ad05c633a8e01131a08aa0b1c67502f205cc63c8217192104f609e8c9282ab1b0435c86bf02e605b463290e307b904fe36086b90d7e05e40b982a102c6324a033c6750ce6019a09ecc5902e6328209cd43d18f903f66868c6501fa20f2088c6730cea08ac18e8cad287a024403f80b3159226a453b410d8cea29da07ed577248610d467c401386be0b1416b91050f4e0e44297835f0f161e9c41890e921ea05541c78eb126920a9c07e853f002503ce15894c481b318c410640a381463ef206bd1090075034e16786f8819b0d240e081bb014a065c1368271049e08647a382de819703cc13482b480a72ad46dc8052813f050c7d881b71cf101d604f819704e60d2433a86231c9a169c0e783e104ba0cdc465403f8df200fc2a39496807f01d45db834f10b600fc4e980cd115500fe01f8bb700ea032c372807701fe3b3c2a68699063e0b9a065c6e500ee03fc767854d0d320c7c065807b0422324a066c0ff0d32043204cc34f07e20fac997931680eb2edc07f803f01b201d41da80d30d3a206c8828111019a04e404c813d164a4ff403c80d6827b03fc1da869d0dca0dac4b68bba82731b9409e40cd81fe01d406983b50d3a1b9406641118dca2db44b68afe81331b1c04c84ff02e203fc1da869d103644141688585104a1eb440c87890f2628cc09c8111160e079458541118dca25b454f40d38d8e17dc04c4075833a036407f81a90a42034c2ba81110bce17b403a81ad0eb104462c280d901fe2a6c5db81a10dca155c01f869d0222206c40c896d027e08643c9878915f6012c0e482f88353036433e867f0a422dda0cecbb702e21484069c0d90dca03fc01f8a9b033a19f40698b7d163a2d2415889770d32179c10589951d2a08d41a9832a81a7036403c85f10d3a034c40d419d962e2d0c1b58bfa82e319d4311832e827f1b9401f8dc512da2a6c2908b9281b303645db86991c9a563476c80b7294a26dc28b413d9c1e2cd206cc0ff05f9034e3778bc30b161882066c03f153625b458c408795f224141188954809f145c743403f809e1bbc027803f010e1a340ce4087809e00fc34a808700f214845ab40878cee1a3434980ff0df21b9401f804f169a021c2a68d72810f074410c852116b204f457a404f807e1be437286950d261a3433b865d019a3934043804f0eee2f3406982191699034e06c85ed15aa034c97d40d98d36206c069d1050a4206d2027c04f010e393431280cd007e1a4c06984e516360f8c39b8e0681a71a5401f80cd01fe021c02786930cee288c162813f13524f2c171869f0f52203c10c81371032012c085878905d2034c50583ab01b213ca027c6f9010e39349c880cd007e1b9434986770cca15340a3804f02e2086429081ee810f3934066869500f2306c06686951c9a01e43d580cd007e13ac32e86950df2393433b86e500f206a476388250f5a20643c4881b0f264f2c04381d50eee35940f2c84f156e0a7ca6f41d5807e0334726869500f2351a0d4c0ff0a422eea06bcbc30a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x11602186bf000a1b0433a8067045636040fd82910ce600c42d5802718c2315432486472ae2319463387650c1217143e2841b0141010e02191c304124b340328061007a19d411582610062009c339804500a231846278c5b0c92191c95b847b18ca319c0f385c518b9014635f848d0cea01446398cf519120f3420d81b301dd01462d586490c8e014467c8cc119f62cdc2e28cf280a316ac11987090e161eec38b8409256e31d463b85c518e101160028cd918ae31ac66980850465010e01885ab004e001433a865f0cba1b0433986bf00ce336462b8cab197a010c0fe80510bc2011466e8261052a0bfc5ee899f0446103438485f10b0e45045668ad719a608f402f844301aa0fcc66d847109ce0c42028c00500ce32ac0138cbd03fa315c021958919b219cc01885ab0cea179c304805108360984957823f04461c2438587bb22821bdc11e93c7044255d442482c50b8a2b3466a8fff0812204c34584c1076e44aa033c673004e00c42d580050cea1b0435f806700fe318462a86490c8e55cc6328c670eca182402885c50f8a106c14a80a198ba54dc2048bb880ff00c4339802700ce16ac00286750d821afcac4807f198e19243238cc91996182402885c508360a5466192af0e121eec8f78409198a265c660407f806219cc03380430b5619d4ab9875d22821c5c384919508362f7406486091a1a028411988e119f1019e2d5802718a6329c6598b370c92191c6588cb70b8a32e2028c0310b5619d43398609083601442f38027000a019c62b8cab197a562411f92af287a19fc384886522824f1a033c5e70b56191c0338c53194e32e459b85c51961019e08086750ce650f401f80810f1e488c14d849503ae049462a804302dd0146013800518c2331c0338cd8808b00c42d58027000a19d432f865d0ce617742f0804517ba01443248c61198e019e65995890ab655ca028c6730cea0bfc00286bf195650f472685f10c2a1214054844319b5011632f865d004e00c42ee862f000a16ac33a8c6519ba34346648cb700ce5624ab9803f0ebe02043c79223092a0452018c027000a19d433986032a8e319466e8d0d1992562414c86471a2e03f420d80310c2a341c0228cb702d64abc16e871112321df41c582b504c20442022c6750456470c1308c75131e46dc35540318ce619d4aa386031a1a0014ac486c10d721afc6678045040200c410c805115de2bac77287ff0f0e01fc16e92470082085c1ee407f8ce629ec0028cdd12320e2c8c9876880a319cc33a86032a8e333c022880704a646448b9810c806301140028cdd0cea1b0433986bf196e0a34111943d02d6002c16e80b2804f001433a86c10ce61afc11a80310c06551c9b88cdd1a1a01140138cb7051a50f45308a5f0c8e02f2013c0050cea1b0435f8207004d011633a82610456001466e8cb704c6333a018c05100fe029403f80af0192011402880b10061032633a867308361824abb40b18cea08ac2d580b10c5e171c6868d0100ce32dc249803f1c9a010c04084711ffe1c1c89e40b1907a19cc33a800b071608ac2d5865f0cba176c22780b10c8e32e46898043287a032468184eb1ffd0326a198a6e8163343c67e8cb3053a010c8ca87090e221eec3be9537019634144cb8c72806319cc33a80af008a08ac028807f0b5603242e386090062106c0588cfc819355dc72e4031806216ac33a865f0cba19cc2ed86090836191c68180fb19f502be028807f0b9a176468686471a2d0116028807f008a02966328c610b8e191c633404580a201fc0228cfd1a02171c3238d02808b014403f85ab000a1b0435f80450b8e3434abb883d08b6055414a8cb7132e010c8ca80a51a0d011602885ab0cea197c32e86730bb6182420d80af0162032467d804501f710243e2871323290326323805081630014ac486731a1e33d414e814b19ca0c7417882f519de074c64b40af800a1b0435f8155052a265c0578cb31a0a010c5e89194815f191c65c8d0900864654052d20f23dd014600285ab00fe315c66e85cd19aa171c66f8cd9014a31ac09e8cab000a315c0218cd919aa10a441e80fb0b5601442278cd325ae1022028c00519b2315c66a8429107a116466d899719ae0ecc02840a5800a337466c80fb027a32ac0218429107a19d436086b90ce61afc0528295001650f47268471091a113c66d80af01920a8ca8f40af815e286c38c84f7016104f600286750ce6055455082930456334c01e8c6b04c2095203fc005027a315c66c843f107a179c3218cdf0bb2117409f8673000a0c74190851500560bc45e3807e827f0014668813d8bce16ac09e86450c92343c2ec8cfd085e20f422d813f02ab0194550413f800a562433a86c10ce61afc659804325b634144cb8c73052a09a4744943c827b192463040a98cea19cc4af40a1996e001466e87f318e90146021841b0b56001405087090f7645042018051094232f42e38cde8143106c0028553193d01460fe93c2806300c462d805118a501fe566852f036901b605489ce804f36041154011936a1042002c011004e001433a867310e20bfc6324027800a01fc86586bf00da009c45d406d8022001433a83eb00d902763048d0c80ff0014abe8005107a19cc03f8d01085a145c688407f800a20f43398441085e145c67f406d800a20f433988bd0a2e33dc21c8d108063) (ReplayFast.packedGroup 6 0x1e4c3fd867900f2009c01f809d0076028459588fb16e2189c701878102ee08640238b6280771a6441e80490bea029440e88190f12206c882807907d6009c18f809d0df2155c5db81a10152076c01d8b3a81530d7c33c93fd1bfa087c98586ff16d24672052c04900f200fc41e85f506ca1a8440d9435220a14b45ba89bb26be2d02050c03f16562e048578afa813b20f4024802715360f4427f869900f20fac04cc31f12ad01fe2fb94568093009c41e85090092004c2908b48809300fc03f88190f12206c8828049013a02645be87f91535027603f8825103242944cd80d71355026601f807f103644149af87aa809300fc04c4027907a012405980ff004e02665c589e51352305a013c0b30a1203fc03f881b220a009c009852116fa0b8c09686f9000a02cc5be834d01fe01fc40d87930dda06ec0c3910b0206435c3128bc2804f21340138dfd081501fe9808d5880df001404a843a80cf14840094057800a52b2024c0b314ed009e5a48dfd16f9006e31181af004d006600d8f6e8027004c00c8a9e807712dc8264019958a14b437c8abb000a00ec5db80570dd6012400c86c70eee019c1a686eb010a373c03f806e810b18b40608099091901fe0029175072a310c6bf406f978e479c8fe85551491019e1a686eb25f101265db803b00921bac03382b9062a0dcc37c834d0dd64be46288c0d12c201fa033cadd000a2edc01d8049062a1bac1b982b9069a019c1d68ecb0df1019e1158d8f00ce012401d8315176e1bac1b982b900de3144606807f820a16da037c03b00920c5402b883d09763ed2033c03b00920c5415c8bb70dd60dcc1a681270006052202bc03b010a1be2024ca9f002729cc4e58012805f17bc41e401380761be4374807f005e004c02b80490139015e00986f91b9601fc017806700ae0d7c037884126bd01be01d86e9180a012607a80490741004e03f802f00ce015c0098c0706622de2009c07f005e2a146e5813500ae4d7c068877f00de429400993490c62307203fc06704c2015c6e5838b0076161410e86f90dd202940548135059a0b6c41e87850a1e1fd403f80a10d22541c11581ed0576179c7d584c9281d02a60338057180e18c41cf40a58076019c10e8dcb17e220f41668ac480ff01fca0040a18b0a019c02b872501b22e1a04ec02f1709019e37c806714b5021628795230075019e002803b0dd201dc5db405780ce2b8a017c02f14b62edc02b811b0139015e37c802f164a015c5e18bb7069e00ec374830f00c22ea2017c6f900762edc0338ae315ba00bc2fc8adf0d0218c40798a930c4603c2017c03b0dd21a440178261176e2b4456286831b46300c0c88a9315be18c407940678df21b1c02bc0e5007501461a983d6808f196c769805080870d6c02193188077011c5708057150a2a7c33f8a7302ae20cc033815f22124d2401d8645230d015e0428add00ae2edc03ec11b1c99015e52d8e4d15c2011c02b8047153d015e005805d10421c0440d876f005601f410c8056810b011c2c2800b010a08640238bb70c2e027655d852d158902165398ae915c1011e570809d016603fc571804714b6083c5394047800a2b8404e80e7295a2a4c570809d0166017440d8793005603fc5718bb714e602148d28219025a011c294409d976e034c56e408595c203fc5718a73238a2a4a041c4b7107901fe3bf90a50aca3ac2038c3d1107901b62ff86912a0d019e01f8ae280c3001441f405780122d32028c25b0c4e0d1c19f8b13085601c451b404d85ae01163bf9105214a1e9c11786cc808719e43c791a5238a1bfc31a804d04c61d5a01ec5ed10a900c62f68031100e5154172878d0c8a440a018d2630f221e6432288391671009ea8f9564800b1ae40028673112d0016018803d006219d43398043004e509caa38031000a345c66e86471a19009e01384552af9010e01386730896145a01ec0051a26336c3238d0a8063009c33a86c10d7e00c402b822b259a08247284031808604b401e80310ce6264401386730ec22f241904043804e1b0413e86bf000a1b040218295007a19d4339813880871d84013403d807e18bc01e8533008a014491180431165014601886730391011602280270d821afc612811f146d011602280310086050c645867500da01140218143191600f4299803f0c5e1ae4911856d09dd01160138455008a010c0a14045800a1ae435f86c11902322432483dc8087009c360823a807b1be435c856a8063009c33a8ce5006220f401e8433084e33849068ce2807b00c433a86731d1500c66728027006233ac226845508a6338c6738ce11b960fec3b08c6c80630014668864919c9009e01380050cea19cc01885ab0086011462b8ccd197a562469691410e1200f420d8bdd0c12337201ec0050cea4abc0418cab007a01046dd8145190101163398043006216ac01380050cea1b0435f8067045636ec1308d81004607ec022958900c2331c14c95710ebe45043bc8709056a0e2c028841b17ba0272030c0052b121afc3608675045636040fd802304c236ec2d586b90c92018403f838b010a020c020814518fe0f741768b370b8a321a042c7090e2245043be9571056a0a5c65d407f80c219cc35f80050d8219d41158d8103f6008c6dd85ab00a21c248a0957106420002030c6750ce6106c304898480a3020c020814512c5)) (q (ReplayFast.packedGroup 6 0x441403b8e3a812b007c03c805d1036441404587a500ea18b437c9597012a02f4279409580ea01e402e881b220a022c16b82c30bc608643d288250f5a3b5cacb408b9ae6022c03c805d10361fec01580750c2e08642c883cb2825022e0298074810f0d34069407580260c340598e4d0c4a00ac03a80870df203343c085251409021e18686f9016600ac02e881b0b16393431280cd1ae501d62c2830d1c9a1be43128013019a01d203fc2dd16c22e7a03dc67f21361e443ca86451c11013633c804d1d7901ce40e8819214a035c412406f81ee0632014c215107a1b0c0378c25005101a602b86f880cb1484566405f8a1e0852029c6f9007318b404e40338b82172c02340298dd215ac20d803300520384934938500d2372a019c41b23a200dc03d40298d5a106c07c9269270a3732008d5230a1e20f4019805301f2014c01980292a460c8c2a385490a1e004493a926924fa00e4012938500be0192034c81505b207d421f84331abd0196114817d107a07dc6e583cd03ea07c202fd5230646143c93493850a92151c93e80af00a70c8c2a385492a46143c097917d2a46143c50a803300520c8c2a4883d0022017c35690e1051e014c2c780551316019418182ad013d019650a8c2503720d2482a4053aa46017c35695230a1e2854019883d002202342c7898b0042014c4a7405faa46143c50a803300520c8c2a3883d09ca0044875846900d20194046858f0042009402f846f037217444a78d3d140d01a6a91850f04fd019603480650866107471c8fd104d20992032c0b900ca109c71982691f9901a60348073084240947e582691c6101ce81a8fd504d238f2034ce37205209a47e7405380be06e2019d5230052143c1f58be1012e548c191850f0052439c8e894d11cfa44840644029aa46143c92f83230a8e152434680eb005202dc019809501e212241dd80530372039c99b893b0aea011a029c7cd265e15d405040338c4a4432014d5230a1e497c19185490a8e03ac01480332a461ab419185470a1e20f4008805300d24b8c8658b99090e041407940698456050c0a082ad211900cea9181430646143c41e805300d239f401940698286007c03440539cae0352014c62900e600a4a9183231cfa050c287883d050200ce00f80528053548c1918e7d0286143c2c98029011600ca039c6292a460c8c287883d002201cc0a686fd24ea03e203ac5250de901967e482691c5d017e346815918be2e340cd401f837e2532008d523003e143c234850f00be375c31f92550176007c287805f1bae18fc008405f803e1a3406c850f107a004c374807f00ca0d3c0a180f900be167402985210635019600f86e900fe1a3406c850f107a4dec07c805f87d601941f8862d118500a6346873b13a600a200fc6e900be007c06e8107020a548c04380a50c5a123403a95630626050c287883d034a18141f8816503ed021ea91850f00be007c082810701be03740658dd724aa432c208927d031600dc9c2895b0a1e20f40cd80b50d5a021a05ac01300d221340db85f31b5e37d405a40cbaa46143c41e805f003e041c06e86e901f20fac873932f0a9a0594064c01d006720f4356908d0462253200fc05f003e0854160401f80be007c37481fe803f143c41e80c9003e00cc097841101960fb407c40cb81960b02064c68d01d6033c8d340af8d5a373203ac27904ea02ba02fc6e900be0a2c03a856b0a92095a03ad4a500ea017c08440758a1e20f406f80dd00be0984346858f298e023413f895b0046008401281650336032423780e300ea2cb41818249034a18145bd811705ba167c3a480ef083a06dc76040ef9ebe02e48438e331ffa07340ad40e380be1b0c6f640c98c5a047a05cd027084e408a05ac52312a901a605a80e300d234e205ac1211a7d01ee93480f880bf548c2878a1506161a3437480b500be02e4065856b0a8e01ec76c8b7a80f71ba4356807b02a20dfc113407b8d1a01ec077405f8616548c05a850f142a1ba46a9856b0a8e032402f83eb21ce18aca6181650d5a03be1188dca819320f407c927d107a03e46eb868d019203bc07989c901a103ce356817e81df050c41e868d01de062c2e281f7079a372c0df81f51cd903be18180ee816b143c50a86e90a9a02d44be83eb0a1e1a343748d5301de18fc07540ef907a181436d80e081cf06e41f88306812f188ca9380f104be089203bd1930f4a086404b4005800a01da072c00512c903660028b8881ab00144c040d3800a48da068c00516010336002843a8053001401440cb800a2172064c005078902f600285ce816300142e140af800a1caa054c0052aad029600282ea8143001488c409d800a195204cc005275d01fe002828880eb001486c4049800a1b12023c0050ce1009e5d58a68801f004c2908a83008e009c08580130a42012440c90a510361e4c8828bb70df239343148575001e0c0c1678a9b26923ac4317853329da3a3c12784810ad60c9c7d186bd025a06f46fe8075165d011e013810b107a004c2908049104a1eb440d8793220a1dbc7268bb70236563401f804716422d3c5c08a330cfe1be409682cf15362adc03f82b1174e0d4c0664049807e2074634869c808f00fc5a793fd170100ee540813b14a5009e024883d004e1a6403c83eb007613fc1e88098807720f402485f5014a207440c90a51036) (q (ReplayFast.packedGroup 6 0x3a8200bc6f90012005c287858f011a023c750802101ba059402e40178012418435980171d4220dc0248f16802f05ec7ba400f94de050c6e586f9146e000c0048131153607a400886e9159e0624548806105762f9473340038df2015c0158003059e28da001c00900be000c10a80170022155c033831500f21394375802d25f2003c31483450052372c6ea8acf15062b2c54881810c62069c0ae402d807200ae004822b00be000c03380791b96295c564821d0036002402f8215002e1ab418a8e81106e163c6b8402980124d743df80cd10f2372c0048017062a01e44f689eb140600ac1b08064802f01ac004804d0052050c02980791b9601dc016805f00ea000400b82a9038e3a8c02785b10b5e3a7c7528949095a00dc0cf81671cf200ec1218e46809f27fc57384f11511005e03b802d00ea00046e580290286014c022821508aa11242278ea11a5e3a7c00b8493075e08cc38487bb009e16d4752864101d205a4118402d809a00a40a18053004a001c697800d1d3e00b40d84077801200a40a18053280a01dc012807d9a5e3a84006803c80eb014c126400d801a01a674e80431d4101360348ac2804b531c047808d1d3a3a8406f8025009a104c74f40698052371a029c02911420024014807910da01a403a939b0bce050c750808300fa01c42978d3113ce014c4f9407d801221b4034802902863a8404180751572014c00480290286374c03c822b293639e203ac0091ba600a46a44069800600a44ef8078805301a400486eb069a0eb4888800900ee00a403a83eb069a1bac1d691fd224606542ca841080eb0024375834d075a00a403b91231cea00246e98009069a1bac1d691fd00ee01d2014c00901da00a4192407980f21bba03dc02d1d3d01e610a8d7300ee144c014c009069a00a49ae407781da0022007c077001218a441a9521001e0d8a03bc009106a0712022c00900221be201ecd2f008a3a7a015c009042a1ab435284e5062a27d44f589fb13d20b140089507140627dc342815309824fb439e878b0fbe060c16484e309c227b41fb803d0a6600ac4304075882e0652039c0090d1e17e41d088c12a2101ae00186f880cb093c1de404b8096365c0229048809701340218d98809305d47ba400fa226003a004c009002500ee20c924b006e0094231401d8ae22ed2003cea3000e3a7488a8e9f00963a82003c03b1d41000e00f86ed0ad604b45e486ed0006037c082818f000e00448c24007825a0d340dd8bc90006041406280df03ba1552001c12d069a06ec5e4804900063bc43b08dcb1cd2015c0ee86ed063a001c8548021010e031a001c34d17921bb4001805f069a2fdc61281bb1de221bc44686ed062a1ab4352801d049a02a4068866b01ca4af200ecd8324ea0072024c0570dda0d345ea4003875a012408282850005017678b816d1ee9014628b833b0d61013e20d8402809b107441e404b884e20f2022c4291079010e21a883c807f10fc41e403d885e20f201dc433107900c6280883c805b0ffc41e402782f2009a015c87b046d00561a48014804f01ac055401b8be620f200bc143003e3a7200ac2d30db900260048064801f18a41f080ac8013272c004400b811627a2004cbb7001e005c34c800914ee0054551800b1786017441287ad10361e4c882801700ee030454a83bf22020f9200ac6f90dda021c72640098df20b3c03e8e4d0d3218a401f800921de46fc5a691c10111002600780090d32181c007802b0fce013a007c01b004e00b400786f9069a03fc34c86ed1dd1003e00d80271ae6005407f8eb3001e00c451b400f907a003c2fb821905aa45cc3c3919b151500c607f90ef16a2042c00f8ebc802b005c00a402d80d2006a013c01b002e009c37c802d002b005453b402d868a2f4c51b402780361be400b8027002a1bb46018e4c804f005c1678a76803700b401d8031005a01f400d89e913d6055c419803f1406057c06b9349104a024a00dc031005a1a6418c803f1d1a005c00d8a67004e29fc0858042804f005c1a18147143d006e130835f007a011453c801b0002201c01392d51869009e317807b004d01161af82c502ae01343d48afc806301140188a231ae600fc0258be502be2b3a025c2c5009629944f3835f026e0132025c2b102be370a022c4f3006300b4018803b94d62a0454d803b107a003c2fb8a2e8077012c10c89a7279500c6016803114a60ac401f8a83151619e408e8a89008a20f400785f7043200ea022d0ef16e500c605f81a1007e50740ab88330f520b141af815f1d624d24026944d07220acc5f282af0946072c445814e805b005c34c8a7715ca2a1c00582c5002e2a8c5db867f04c20d3c00286e515da01cc1af804500620b5454a821904b6189c5e7401780ce377c00b8075016600fc03c826115362dc45f5867f0be220745888631103620643178be70f261e2487882f91735005e033802d0c5e005a016cddf00f200fc5f5802d17ce01d40288b9b00ba206c3c99567049e02549318b3a812b01d46ef807900a22e6c01f8beb06b601a454d401780ea377c03c8051173600fc5f5891d00ba206485288210e0200ac1308017134a50540d194450536075c0944051807e2fac0168be700ea0f9402890f081171e944f6407980ea18b404a80c100f24fbc69381970a3d01e603c805d103601d404a808b0f26) (ReplayFast.packedGroup 5 0x106401293cd067a0d240618018804b000404d80b9208e365474d903d1ede1284153804102f201ba00cc00302d203a40b3803700be022420c80bd0c8200d41258837264a2be404d89fe802f2a640014015847208aa001c6f90006372a004c4690af601a469740078086005a001c02d002a050c00180191c8e027404a80c90012001c01289c300563a740388a86805700b404e8009012a0fac92e8e7901220184067402582a600ec1af8212800f00640168003013a025402880150286002474d800701524f6200cc015003d001e00a82308007005400f802d002a050c04e8025005a00540a180031d36002404e80c7082e0062001c02d002a050c04e80090006001c0128d2f001a002401680150006050c04e8025003300f400b4003916601641af80c1000604cc0434015805a02740048095002a2854438808f224211a40468c250b1e15ac0dc85d70152256c01183491b56097c482805500fe00644bd4015805a02740048dcb0056005c01f80170096547c016809d012a09346e6801500a217349978194809700ac0168dcb013a0024025803f819e36540d5803f00864114014903a809700ac004941d005a02740558dcd24ca4e14465802100c6016c05b804b082a12ac256826b00e60f34828402b801200aa05bc02d013a4e149978411009501ae53082b100d501de1658076814f025437c407f80fe03145ba402d805a1be2040c081016e1bd405380908023013c0bf40038006043a004c011001101b6036800880ff000c03f40df81e2002206cc003168d035e0018be481ab000c09540d380060612068c00306cd033e0018a8c819b000c8d340cb92ba0022064c3a10011031e00193c4818b000c5b040c180061c8a05ec73b001102ee4b080088173000c4d640b7800621fa05ac003110902cea908008815f549c00440adaa0e0022055c00311b902a60018b5e81432fc4004409fa6ba002204ec50f0011025e3548008812b1ba400440938d460022045c691001102263478008810f000c54d4079800627ba03bc003070901d600182ba80d7000c55240658d5a002202fc6b100110176353800880af002437480050bce541c00d40058092015c406858b000a295a02bc0030092193c0028be480a7000c00486e9153601340298afb10ce4272029c00513850136004801b0bd20132027c003062d01365f88b7e8093003c4fa403b80062a7201cc00314d500b6a91800880570024374856b03c6000c9e28554802f005c6e54029a65e1bcc00486a30b26028200bc003002e366c7ba81791b0a3a8408c926f233e4acc01491e9207e3ed471181a1234e45648084029802e366c0a18f7502f2)))) (q (q (ReplayFast.packedGroup 4 0x1c00f80bb00ea002c09a8acb010e295c06b86310011002e53c803914a218c41588009939a036a003c0010df200b404e80050006032c3028007001200a493288030605002603a8001019600b404e8d2f1d220034035807b01b1001e00086f9019600b404e80950a9a050c03e40059b9602540648009000a2b2453b8135000e02945f740078002032c016809d00ea034c748858f00523634003900c800b025406480090002032c2f3802d013a019c537800501062ae400a808500ea035ca4d8fa6801301246e3802d0002007c0a1809d0196002473c8049012a13942608d4900e214b429784d113e61bd43ed80610f0e002a001c0010116023c04680dd004600841248165186e01dc1844001800651bc0b380350246006400080330495000600180bd02d2059c9188019106e4c9400886c3002600ac016800328de03a409180250126011c02e802101ba54cc00b800103d6507401380a3279a02642ba8080804f033ca0e9047208636547ac8e9b1ede14dc29e82a7004d00ae00b834f0692479c00080cf1b2a3d648058e9b0e1a3dba008c00328de02f40b480e902ce048c00c8025106e4c940dd8010804b02c43204011800605a406680108033029c0018167024600dc010803502d2070c07480dd246220dc05e9325002e017c044824b0c82) (ReplayFast.packedGroup 3 0x342008c04516ee270c341801101be004c57d86230c4a2df45b8804d00a611e46984013815e270a008c0b516c60ef43d2824f0efe441485287a70d9a4844415862f16fe559c57d400f808a5072006c2dd0009000604b8000801701940004009801e2822003c045159d00160278000800700040a180d5009e007c0018dcb0df2012429789e9000a02b4050806d0bce27fc00e89fc800b000413080750562012429780311d2e019474c802f000a27fc2b98a372b3618a446083e9231602ca002c03104c214bc4fe89e90dea01c426181128007021c29780788003011400086f90196179c016809d1b96507400280030c0a)) (q (ReplayFast.packedGroup 2 0x2fc0048067010d0026033800f0012003452b8a91160620aa006c6f9001a003c008808b015a005c315862d0029005e37c8049069e027a004c6f9001a003c008808b0012005c06f8048802f025403080ad0c56005655c8ac90106015a004c08b015a004c004862301bd002600180088027035c564949b0036) (q (ReplayFast.packedGroup 1 0xc06b8013012a003c6018e34801f021c54883a91ad9003600480bf026a38d400480bf026a04b49f78048800f002405f8135000d000e001894e8013) (ReplayFast.packedGroup 0 0x1be40018001001615b2001cdcb001202fc09a80050116001c37c80ad001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33245 : (runProg 6 (evenMask 217) (s33245,get4 s33245 0) p33245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,Z7628,(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4919 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z5760 u106 106) u107 107),Z1787,Z1787⟩,⟨(R Z2713 u120 120),(R Z6937 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z163,(R Z4086 u107 107),Z7792,Z163⟩,⟨Z1114,(R (R Z5089 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z7093,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4379,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5221,Z1384,Z1384⟩,⟨Z2257,Z6646,Z2257,Z2257⟩,⟨Z3335,Z7239,Z3335,Z3335⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4776 u76 76) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1600 u87 87),(R Z5472 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6814,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7461 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3862,Z7703,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4956 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R Z5796 u107 107),Z1821,Z1821⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4136 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7132 u28 28) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4516 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5276 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6724,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3384,Z7257,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4816 u76 76) u106 106),Z652,Z652⟩,⟨Z1650,(R (R Z5542 u106 106) u107 107),Z1650,Z1650⟩,⟨Z2607,(R Z6846 u28 28),Z2607,Z2607⟩,⟨Z3611,Z7501,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u76 76),(R Z7737 u28 28),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5019 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,Z5841,Z1838,Z1838⟩,⟨(R (R Z2876 u87 87) u120 120),Z7037,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z293,(R (R Z4172 u20 20) u84 84),Z293,Z293⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5146 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2086 57),Z6418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z7156,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4643 u109 109),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5372 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2425,Z6747,Z2425,Z2425⟩,⟨Z3441,Z7288,Z3441,Z3441⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4861 u76 76) u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5655 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6879,Z2643,Z2643⟩,⟨Z3647,Z7532,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u76 76),(R (R Z7759 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5068 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1871,(R Z6010 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7064,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2212,(R Z6538 u28 28),Z2212,Z2212⟩,⟨(R Z3261 u125 125),(R Z7193 u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z531,(R Z4749 u76 76),Z531,Z531⟩,⟨Z1566,Z5420,Z1566,Z1566⟩,⟨Z2472,(R Z6786 u80 80),Z2472,Z2472⟩,⟨Z3503,Z7392,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z4889 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R (R Z5709 u106 106) u109 109),Z1744,Z1744⟩,⟨Z2663,Z6899,Z2663,Z2663⟩,⟨Z3722,(R Z7589 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R Z7680 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4927 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5766 u106 106) u109 109),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6942 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4104,(R Z7810 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5097 u20 20) u84 84),Z1121,Z1121⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6150 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3033 57),(R Z7102 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4399,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1388,Z5234,Z1388,Z1388⟩,⟨Z2262,Z6670,Z2262,Z2262⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩,⟨⟨Z602,(R (R (R Z4790 u76 76) u90 90) u107 107),Z602,Z602⟩,⟨(R Z1605 u87 87),Z5494,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6822,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,(R (R Z7469 u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7713 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4971 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z5802 u107 107),Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z7004 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z267,(R (R Z4146 u20 20) u84 84),Z267,Z267⟩,⟨(R u7 Z1149 7),(R (R Z5126 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6354,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,Z7138,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4556 u106 106) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5305,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6734,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3390,Z7263,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R Z4829 u76 76) u107 107),Z657,Z657⟩,⟨(R Z1656 u80 80),(R Z5560 u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2612,Z6854,Z2612,Z2612⟩,⟨Z3616,Z7513,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7741 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5029 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨(R u56 Z2897 56),Z7044,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4185 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),Z6442,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3231,(R Z7165 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4676,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R Z5376 u90 90) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,⟨Z3449,(R Z7298 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4867 u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5665 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩,⟨Z3663,Z7539,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u20 20) u84 84),(R Z7764 u28 28),Z88⟩,⟨Z1088,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z6030,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4275 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5178 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R Z6558 u28 28),Z2244,Z2244⟩,⟨(R u126 Z3302 126),(R Z7198 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1578,Z5432,Z1578,Z1578⟩,⟨(R (R Z2503 u80 80) u110 110),Z6793,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3519,(R (R Z7418 u80 80) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z770,(R (R (R Z4905 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨Z1757,(R Z5715 u106 106),Z1757,Z1757⟩,⟨(R u56 Z2667 56),Z6908,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3732,(R Z7593 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R (R Z7692 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4943 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z5773 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2757 117),(R Z6961 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7828,(R (R Z193 u76 76) u84 84)⟩,⟨Z1126,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1126,Z1126⟩,⟨(R u7 Z1981 7),Z6178,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z7118 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4434 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R Z5249 u107 107),Z1392,Z1392⟩,⟨(R (R Z2289 u106 106) u107 107),Z6694,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3357,(R Z7249 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z625,(R (R Z4797 u76 76) u90 90),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5511 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6835,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,(R Z7475 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7719,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z4992 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,(R Z5816 u107 107),Z1829,Z1829⟩,⟨(R u56 Z2830 56),(R Z7011 u104 104),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z271,(R (R (R Z4155 u20 20) u84 84) u107 107),Z271,Z271⟩,⟨(R u56 Z1197 56),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2024 u104 104),Z6374,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3119,Z7145,Z3119,Z3119⟩⟩,⟨⟨Z452,(R Z4583 u106 106),Z452,Z452⟩,⟨Z1481,(R Z5333 u90 90),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6739,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3420,(R Z7273 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4839 u76 76) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1666 1),(R Z5600 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6863,Z2623,Z2623⟩,⟨Z3632,(R Z7523 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3995 u76 76),(R Z7745 u28 28),(R u1 Z45 1)⟩,⟨Z1044,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7051,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4191 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u58 58),(R Z6494 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3245,(R Z7173 u80 80),Z3245,Z3245⟩⟩,⟨⟨Z500,(R Z4736 u76 76),Z500,Z500⟩,⟨(R Z1547 u90 90),(R (R Z5383 u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2451 u109 109),Z6760,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3472,(R Z7303 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4871 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5672 u107 107) u109 109),Z1726,Z1726⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,⟨Z3690,Z7550,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R Z7771 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7076 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4283 u90 90) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R (R Z5186 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2249,Z6594,Z2249,Z2249⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩,⟨⟨Z550,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z550,Z550⟩,⟨Z1583,(R Z5454 u106 106),Z1583,Z1583⟩,⟨(R u57 Z2509 57),Z6804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R (R Z7445 u28 28) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z779,(R (R Z4909 u20 20) u84 84),Z779,Z779⟩,⟨(R Z1762 u106 106),(R Z5730 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2677 56),(R Z6922 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3754,Z7597,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z7697,(R u1 Z17 1)⟩,⟨Z864,(R Z4950 u90 90),Z864,Z864⟩,⟨(R Z1817 u107 107),(R Z5781 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6983,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4131 u20 20) u84 84),Z7852,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6218,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7126,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4476 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5269 u106 106) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6713,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3375,(R Z7253 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z646,(R (R Z4803 u76 76) u106 106),Z646,Z646⟩,⟨Z1637,(R Z5523 u107 107),Z1637,Z1637⟩,⟨Z2598,(R Z6841 u28 28),Z2598,Z2598⟩,⟨Z3596,(R Z7484 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7728,(R u65 Z33 65)⟩,⟨Z935,(R (R Z5013 u106 106) u109 109),Z935,Z935⟩,⟨Z1834,(R Z5822 u109 109),Z1834,Z1834⟩,⟨(R u117 Z2862 117),Z7020,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z289,(R (R Z4166 u20 20) u84 84),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 Z2044 56),Z6398,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3200 126),Z7152,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z460,(R Z4614 u107 107),Z460,Z460⟩,⟨Z1490,(R (R Z5354 u90 90) u107 107),Z1490,Z1490⟩,⟨Z2407,(R Z6743 u104 104),Z2407,Z2407⟩,⟨Z3428,Z7281,Z3428,Z3428⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4849 u76 76) u106 106),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5616 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6867,Z2634,Z2634⟩,⟨Z3641,(R Z7528 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4010 u76 76) u106 106),(R Z7752 u28 28),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1866 u104 104),(R Z5990 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4218 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2204,(R Z6514 u104 104),Z2204,Z2204⟩,⟨Z3257,(R Z7183 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z515,(R (R Z4742 u76 76) u107 107),Z515,Z515⟩,⟨Z1556,(R (R Z5392 u90 90) u109 109),Z1556,Z1556⟩,⟨Z2459,Z6772,Z2459,Z2459⟩,⟨Z3495,(R Z7353 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4877 u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1737,Z5691,Z1737,Z1737⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,⟨Z3712,(R Z7568 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,Z7778,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1106,Z1106⟩,⟨(R u46 Z1935 46),Z6102,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3019 57),(R Z7085 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4331 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,Z5209,Z1377,Z1377⟩,⟨Z2253,Z6622,Z2253,Z2253⟩,⟨Z3322,Z7218,Z3322,Z3322⟩⟩,⟨⟨Z557,(R (R Z4768 u76 76) u90 90),Z557,Z557⟩,⟨Z1591,(R (R Z5465 u106 106) u109 109),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R (R Z7450 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z784,(R (R (R Z4913 u20 20) u84 84) u109 109),Z784,Z784⟩,⟨Z1767,(R (R Z5754 u106 106) u107 107),Z1767,Z1767⟩,⟨Z2694,(R Z6927 u104 104),Z2694,Z2694⟩,⟨Z3775,Z7603,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z7630,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z4920 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R (R Z5761 u106 106) u109 109),Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6938 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4091 u109 109),Z7794,(R Z164 u20 20)⟩,⟨Z1115,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1115,Z1115⟩,⟨Z1969,(R Z6130 u28 28),Z1969,Z1969⟩,⟨(R u57 Z3030 57),(R Z7097 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4383 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,Z5222,Z1385,Z1385⟩,⟨Z2258,Z6650,Z2258,Z2258⟩,⟨Z3337,Z7241,Z3337,Z3337⟩⟩,⟨⟨(R Z570 u28 28),(R Z4782 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1601 u87 87),(R Z5481 u109 109),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6815,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R (R Z7463 u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3863,Z7705,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z4958 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5797 u107 107),Z1822,Z1822⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4139 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6334 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,(R Z7135 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z427 65),(R Z4518 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5285 u109 109),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6729,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4817 u76 76) u107 107),Z653,Z653⟩,⟨(R Z1653 u80 80),(R (R Z5543 u106 106) u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2608,(R Z6847 u28 28),Z2608,Z2608⟩,⟨Z3613,(R Z7502 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3975 u76 76),(R Z7738 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R Z5020 u106 106),Z943,Z943⟩,⟨Z1846,Z5842,Z1846,Z1846⟩,⟨(R u56 Z2884 56),Z7041,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z294,(R (R Z4182 u20 20) u84 84),Z294,Z294⟩,⟨Z1235,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7158 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4644 u109 109),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,Z6750,Z2426,Z2426⟩,⟨Z3443,Z7290,Z3443,Z3443⟩⟩,⟨⟨Z705,(R (R Z4862 u76 76) u106 106),Z705,Z705⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩,⟨Z3649,(R Z7534 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u76 76),(R (R Z7761 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5071 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1893,Z6014,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z7069 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4255 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1361,Z1361⟩,⟨Z2213,(R Z6542 u28 28),Z2213,Z2213⟩,⟨(R u126 Z3291 126),(R Z7194 u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4750 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1568,(R Z5421 u106 106),Z1568,Z1568⟩,⟨Z2486,(R (R Z6788 u80 80) u104 104),Z2486,Z2486⟩,⟨Z3505,(R (R Z7401 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R Z4892 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨Z2664,Z6900,Z2664,Z2664⟩,⟨Z3726,(R Z7590 u28 28),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R Z7688 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4929 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R (R Z5767 u106 106) u109 109),Z1792,Z1792⟩,⟨(R u117 Z2748 117),(R Z6949 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4121 u20 20) u84 84),Z7819,(R Z190 u84 84)⟩,⟨Z1123,(R (R Z5101 u20 20) u84 84),Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z6154,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3034 57),Z7103,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨Z1389,(R Z5239 u109 109),Z1389,Z1389⟩,⟨Z2264,(R Z6674 u104 104),Z2264,Z2264⟩,⟨Z3352,Z7245,Z3352,Z3352⟩⟩,⟨⟨Z615,(R (R Z4792 u76 76) u90 90),Z615,Z615⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R (R Z2582 u54 54) u58 58),Z6827,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,(R Z7470 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,Z7714,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4981 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,(R Z5805 u107 107),Z1826,Z1826⟩,⟨(R u126 Z2816 126),Z7005,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z268,(R (R (R Z4150 u20 20) u84 84) u106 106),Z268,Z268⟩,⟨Z1182,(R (R Z5127 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3116,(R Z7140 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z436,(R (R Z4559 u106 106) u109 109),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5317 u90 90) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6735,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3413,Z7265,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z661 46),(R Z4832 u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1657 u80 80),Z5580,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z3617,Z7518,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3983 u76 76),(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z5030 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,Z5862,Z1853,Z1853⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7046,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4186 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2149 46),Z6446,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7167,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R Z5377 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6756,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3469,(R Z7299 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5667 u106 106),Z1712,Z1712⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3665,(R Z7541 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R Z7766 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1900 117),Z6058,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2961 121),(R Z7073 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4276 u90 90) u106 106),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1368,(R (R Z5181 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2245,(R Z6562 u28 28),Z2245,Z2245⟩,⟨(R u126 Z3303 126),(R Z7199 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1579,(R Z5433 u106 106),Z1579,Z1579⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6796 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3521,(R (R Z7434 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z771,(R (R Z4906 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1759 u106 106),(R Z5716 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2668,(R Z6912 u104 104),Z2668,Z2668⟩,⟨Z3735,(R Z7594 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7693 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4945 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5774 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2758 117),Z6962,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z194,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7835 u104 104),Z194⟩,⟨Z1127,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1127,Z1127⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z7119,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5258 u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6698,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3359,(R Z7250 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z626,(R (R Z4798 u76 76) u90 90),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5513 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6837,Z2589,Z2589⟩,⟨Z3591,(R (R Z7479 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7723 u104 104),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4994 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1830,(R Z5817 u109 109),Z1830,Z1830⟩,⟨(R u56 Z2832 56),Z7014,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z286,(R (R (R Z4156 u20 20) u84 84) u107 107),Z286,Z286⟩,⟨(R u56 Z1202 56),(R (R Z5132 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2036 56),(R Z6382 u104 104),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3120,Z7146,Z3120,Z3120⟩⟩,⟨⟨Z453,(R Z4587 u106 106),Z453,Z453⟩,⟨Z1484,(R (R Z5343 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4840 u76 76) u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1672 1),Z5607,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6864 u104 104),Z2629,Z2629⟩,⟨Z3633,(R Z7524 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3999 u76 76),(R Z7746 u28 28),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),(R (R Z5058 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R Z7053 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4199,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6502,Z2194,Z2194⟩,⟨Z3246,Z7177,Z3246,Z3246⟩⟩,⟨⟨Z503,(R Z4737 u76 76),Z503,Z503⟩,⟨Z1553,(R (R Z5385 u90 90) u107 107),Z1553,Z1553⟩,⟨(R Z2452 u107 107),Z6762,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3475,(R Z7304 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4874 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5673 u107 107),Z1729,Z1729⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,⟨Z3691,Z7555,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,Z7772,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1103,Z1103⟩,⟨Z1925,(R Z6082 u104 104),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7077 u80 80) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4294 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R Z5198 u90 90) u106 106),Z1373,Z1373⟩,⟨Z2250,Z6602,Z2250,Z2250⟩,⟨Z3318,(R Z7210 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z551,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z551,Z551⟩,⟨Z1585,(R Z5456 u109 109),Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R (R Z7446 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z780,(R (R Z4910 u20 20) u84 84),Z780,Z780⟩,⟨(R Z1763 u106 106),(R Z5731 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2678 56),Z6923,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3756,Z7598,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7698,(R u1 Z18 1)⟩,⟨Z881,(R Z4951 u90 90),Z881,Z881⟩,⟨Z1818,(R (R Z5790 u107 107) u109 109),Z1818,Z1818⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6992 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6226,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7128 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5270 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,Z6718,Z2310,Z2310⟩,⟨Z3376,(R Z7254 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u109 109),(R Z4807 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1639,(R Z5532 u106 106),Z1639,Z1639⟩,⟨Z2599,(R (R Z6843 u28 28) u104 104),Z2599,Z2599⟩,⟨Z3608,(R Z7486 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R Z7733 u28 28),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z5014 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1835,(R Z5827 u109 109),Z1835,Z1835⟩,⟨(R u117 Z2863 117),Z7023,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z290,(R (R Z4168 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2047 56),Z6402,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3201 126),(R Z7153 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z462,(R Z4618 u107 107),Z462,Z462⟩,⟨(R Z1495 u125 125),(R (R Z5363 u90 90) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2413,Z6744,Z2413,Z2413⟩,⟨Z3430,(R Z7283 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4858 u76 76),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5626 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6874 u104 104),Z2635,Z2635⟩,⟨Z3642,(R Z7529 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4012 u76 76) u106 106),(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1867 u104 104),Z5998,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7060,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4223 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6518,Z2207,Z2207⟩,⟨(R Z3258 u125 125),Z7186,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z517,(R Z4744 u76 76),Z517,Z517⟩,⟨Z1557,(R (R Z5395 u90 90) u109 109),Z1557,Z1557⟩,⟨Z2461,(R Z6780 u80 80),Z2461,Z2461⟩,⟨Z3498,(R Z7359 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4882 u76 76) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,Z5693,Z1738,Z1738⟩,⟨Z2660,(R Z6896 u104 104),Z2660,Z2660⟩,⟨Z3715,(R Z7578 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4082 u106 106),Z7780,Z141⟩,⟨Z1107,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1107,Z1107⟩,⟨Z1937,(R Z6110 u80 80),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7086,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4332 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R Z5212 u106 106),Z1378,Z1378⟩,⟨Z2254,Z6626,Z2254,Z2254⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨Z559,(R Z4773 u76 76),Z559,Z559⟩,⟨Z1592,(R Z5466 u106 106),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6811,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,(R (R Z7451 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z811,(R (R Z4914 u20 20) u84 84),Z811,Z811⟩,⟨Z1770,(R (R Z5755 u106 106) u107 107),Z1770,Z1770⟩,⟨Z2695,Z6928,Z2695,Z2695⟩,⟨Z3776,(R Z7607 u104 104),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R Z7633 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4921 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1789,(R (R Z5762 u106 106) u109 109),Z1789,Z1789⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6939 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4092 u109 109),(R Z7798 u104 104),(R Z166 u20 20)⟩,⟨Z1118,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1118,Z1118⟩,⟨(R (R Z1971 u104 104) u110 110),Z6138,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3031 57),Z7098,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4384 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R Z5225 u106 106),Z1386,Z1386⟩,⟨Z2259,(R Z6654 u104 104),Z2259,Z2259⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4784 u76 76) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1603 u87 87),(R Z5482 u109 109),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2560,Z6817,Z2560,Z2560⟩,⟨Z3568,(R Z7466 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7707 u104 104),(R u65 Z23 65)⟩,⟨Z897,Z4960,Z897,Z897⟩,⟨Z1823,(R Z5800 u107 107),Z1823,Z1823⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6999 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z247,(R (R Z4140 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6342 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z7136 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),(R Z4523 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5286 u109 109),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6731,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3386,(R Z7260 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4825 u76 76),Z654,Z654⟩,⟨Z1654,(R Z5545 u106 106),Z1654,Z1654⟩,⟨Z2610,Z6849,Z2610,Z2610⟩,⟨Z3614,Z7503,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u76 76),(R Z7739 u28 28),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5021 u107 107) u109 109),Z958,Z958⟩,⟨Z1847,Z5846,Z1847,Z1847⟩,⟨(R u56 Z2885 56),Z7042,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R (R Z4183 u20 20) u84 84),Z295,Z295⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7163 u104 104),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4647 u109 109),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2427,Z6751,Z2427,Z2427⟩,⟨Z3445,(R Z7295 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4863 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R Z5663 u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,⟨Z3651,Z7535,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u76 76),(R (R Z7762 u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5072 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z6022,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2955 121),(R Z7070 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5172 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R (R Z6550 u28 28) u104 104),Z2242,Z2242⟩,⟨(R u126 Z3293 126),(R Z7195 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1569,(R Z5423 u109 109),Z1569,Z1569⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6789 u80 80),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3506,(R Z7409 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z754 u80 80),(R Z4893 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1751,(R Z5711 u106 106),Z1751,Z1751⟩,⟨Z2665,Z6906,Z2665,Z2665⟩,⟨Z3727,(R Z7591 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R Z7689 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z4937 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R Z5768 u106 106),Z1794,Z1794⟩,⟨(R u117 Z2749 117),Z6950,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R Z7823 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5102 u20 20) u84 84),Z1124,Z1124⟩,⟨(R (R Z1976 u104 104) u110 110),Z6162,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z3045 121),Z7111,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4423,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z5246,Z1390,Z1390⟩,⟨Z2268,(R Z6682 u104 104),Z2268,Z2268⟩,⟨Z3353,Z7246,Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z4793 u76 76) u90 90),Z620,Z620⟩,⟨Z1614,Z5502,Z1614,Z1614⟩,⟨(R Z2584 u58 58),(R Z6829 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,(R Z7472 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7715,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4982 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5806 u107 107),Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z7007,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R (R (R Z4151 u20 20) u84 84) u106 106),Z269,Z269⟩,⟨Z1184,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1184,Z1184⟩,⟨(R u71 Z2022 71),(R Z6362 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,Z7141,Z3117,Z3117⟩⟩,⟨⟨Z440,(R Z4567 u106 106),Z440,Z440⟩,⟨Z1475,(R (R Z5318 u90 90) u107 107),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6737,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3415,(R Z7267 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z663,(R Z4837 u76 76),Z663,Z663⟩,⟨(R Z1658 u80 80),Z5587,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2619,(R Z6858 u104 104),Z2619,Z2619⟩,⟨Z3619,Z7520,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u76 76) u90 90),(R (R Z7743 u28 28) u104 104),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5031 u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1854,Z5868,Z1854,Z1854⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7048 u104 104),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4187 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨(R (R Z3233 u61 61) u64 64),Z7168,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z496,(R (R (R Z4733 u20 20) u76 76) u84 84),Z496,Z496⟩,⟨(R u126 Z1542 126),(R (R Z5380 u90 90) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6757,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3470,(R Z7300 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4869 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5670 u106 106),Z1723,Z1723⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3670,Z7544,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u90 90),(R Z7768 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),(R Z6062 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2962 121),(R Z7074 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R Z4278 u90 90) u107 107),Z334,Z334⟩,⟨Z1369,(R (R Z5182 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2246,Z6570,Z2246,Z2246⟩,⟨(R u126 Z3306 126),(R Z7200 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R (R (R Z4757 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨Z1580,(R Z5435 u109 109),Z1580,Z1580⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6797,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3524,(R Z7435 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z775,(R (R Z4907 u20 20) u84 84),Z775,Z775⟩,⟨(R Z1760 u106 106),(R Z5725 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2671 56),Z6915,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3752,(R Z7595 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7695 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4946 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z5777 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2761 117),(R Z6972 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7838,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R (R Z5109 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u7 Z1986 7),Z6206,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),(R Z7123 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4469,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1427,(R Z5260 u109 109),Z1427,Z1427⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6702,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3372,(R Z7251 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z628,(R Z4799 u76 76),Z628,Z628⟩,⟨Z1633,Z5516,Z1633,Z1633⟩,⟨Z2590,(R Z6839 u28 28),Z2590,Z2590⟩,⟨Z3593,(R (R Z7481 u80 80) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7725 u104 104),(R u65 Z31 65)⟩,⟨Z917,(R Z5002 u106 106),Z917,Z917⟩,⟨Z1831,(R Z5818 u109 109),Z1831,Z1831⟩,⟨(R u56 Z2834 56),Z7016,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z287,(R (R (R Z4160 u20 20) u84 84) u109 109),Z287,Z287⟩,⟨(R Z1203 u20 20),(R (R Z5133 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2038 56),Z6386,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3121,(R Z7147 u104 104),Z3121,Z3121⟩⟩,⟨⟨Z456,(R Z4595 u107 107),Z456,Z456⟩,⟨Z1485,(R (R Z5344 u90 90) u109 109),Z1485,Z1485⟩,⟨Z2402,Z6741,Z2402,Z2402⟩,⟨Z3425,Z7276,Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4843 u76 76),Z683,Z683⟩,⟨(R u1 Z1674 1),(R (R Z5608 u106 106) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6865,Z2632,Z2632⟩,⟨Z3635,(R (R Z7526 u28 28) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u76 76),(R Z7747 u28 28),(R u65 Z63 65)⟩,⟨(R Z1047 u53 53),(R (R Z5060 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R u57 Z2945 57),Z7056,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6506,Z2196,Z2196⟩,⟨Z3254,(R Z7178 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z512,(R Z4740 u76 76),Z512,Z512⟩,⟨Z1554,(R (R Z5390 u90 90) u109 109),Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u109 109),Z6766,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3489,(R Z7322 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4875 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5678 u107 107),Z1734,Z1734⟩,⟨Z2656,Z6893,Z2656,Z2656⟩,⟨Z3692,(R Z7559 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4076,Z7774,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1104,Z1104⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R (R Z5200 u90 90) u109 109),Z1375,Z1375⟩,⟨Z2251,(R Z6610 u104 104),Z2251,Z2251⟩,⟨Z3319,Z7213,Z3319,Z3319⟩⟩,⟨⟨Z553,(R (R (R Z4762 u20 20) u76 76) u84 84),Z553,Z553⟩,⟨Z1586,Z5463,Z1586,Z1586⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3545,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R (R Z4911 u20 20) u84 84) u106 106),Z782,Z782⟩,⟨(R Z1764 u106 106),Z5741,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2680,Z6924,Z2680,Z2680⟩,⟨Z3757,(R Z7600 u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7700 u104 104),(R u65 Z19 65)⟩,⟨Z882,Z4953,Z882,Z882⟩,⟨Z1819,(R (R Z5791 u107 107) u109 109),Z1819,Z1819⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4134 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6294 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4513 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5271 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R Z6721 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,(R Z7255 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z649 u109 109),(R Z4812 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1641,(R Z5534 u109 109),Z1641,Z1641⟩,⟨Z2602,(R Z6844 u28 28),Z2602,Z2602⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3903 u20 20) u84 84),(R Z7734 u28 28),Z35⟩,⟨(R Z940 u20 20),(R Z5015 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,(R Z5831 u109 109),Z1836,Z1836⟩,⟨(R u117 Z2865 117),(R Z7029 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z291,(R (R Z4170 u20 20) u84 84),Z291,Z291⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5142 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2049 56),Z6406,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3203 126),Z7154,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z464,(R Z4619 u107 107),Z464,Z464⟩,⟨(R Z1496 u125 125),(R (R Z5365 u90 90) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2415,Z6745,Z2415,Z2415⟩,⟨Z3433,(R Z7285 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1694 65),Z5646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z6876 u104 104),Z2640,Z2640⟩,⟨Z3644,(R Z7530 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4014 u76 76) u107 107),(R (R Z7754 u28 28) u104 104),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),(R (R Z5066 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1869 u104 104),Z6002,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2949 121),Z7061,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4232,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1341,Z1341⟩,⟨Z2209,Z6526,Z2209,Z2209⟩,⟨(R Z3259 u125 125),(R Z7191 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z518,(R Z4745 u76 76),Z518,Z518⟩,⟨Z1559,(R (R Z5396 u90 90) u109 109),Z1559,Z1559⟩,⟨Z2463,(R (R Z6783 u28 28) u80 80),Z2463,Z2463⟩,⟨Z3500,(R Z7360 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4887 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z5696,Z1739,Z1739⟩,⟨Z2661,Z6897,Z2661,Z2661⟩,⟨Z3716,Z7579,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z156,(R Z4083 u106 106),(R Z7787 u104 104),Z156⟩,⟨Z1108,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1108,Z1108⟩,⟨(R u46 Z1939 46),Z6114,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4335 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R Z5213 u107 107),Z1379,Z1379⟩,⟨Z2255,(R Z6634 u104 104),Z2255,Z2255⟩,⟨Z3328,Z7236,Z3328,Z3328⟩⟩,⟨⟨Z561,(R (R Z4774 u76 76) u106 106),Z561,Z561⟩,⟨Z1595,(R Z5467 u106 106),Z1595,Z1595⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R (R Z7452 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4915 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R Z5756 u106 106) u107 107),Z1771,Z1771⟩,⟨Z2700,(R Z6934 u80 80),Z2700,Z2700⟩,⟨Z3780,Z7610,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7650 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5763 u106 106) u109 109),Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6941 u80 80) u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z180,Z4099,Z7801,Z180⟩,⟨Z1119,(R (R Z5096 u20 20) u84 84),Z1119,Z1119⟩,⟨(R (R Z1972 u104 104) u110 110),Z6142,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),Z7100,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4391 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,(R Z5227 u109 109),Z1387,Z1387⟩,⟨Z2261,Z6666,Z2261,Z2261⟩,⟨Z3341,(R Z7243 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4785 u76 76) u90 90),Z599,Z599⟩,⟨(R Z1604 u87 87),(R Z5483 u109 109),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,⟨Z3570,(R Z7468 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,Z7710,(R u65 Z24 65)⟩,⟨Z909,(R Z4969 u106 106),Z909,Z909⟩,⟨Z1824,(R Z5801 u107 107),Z1824,Z1824⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7001,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z263,(R (R Z4143 u20 20) u84 84),Z263,Z263⟩,⟨(R u7 Z1148 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3114,Z7137,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z430 65),Z4536,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5291 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6733 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3388,Z7261,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4828 u76 76) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1655 u80 80),(R Z5550 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2611,Z6852,Z2611,Z2611⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7740 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5028 u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨(R u56 Z2888 56),(R Z7043 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z296,(R (R Z4184 u20 20) u84 84),Z296,Z296⟩,⟨(R u57 Z1242 57),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z6430 u104 104),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3211,(R Z7164 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4665,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R Z5375 u90 90) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,Z6753,Z2435,Z2435⟩,⟨Z3446,(R (R Z7297 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4866 u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5664 u106 106) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6886 u80 80),Z2646,Z2646⟩,⟨Z3661,Z7537,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4050 u20 20) u84 84),(R Z7763 u28 28),Z87⟩,⟨Z1082,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨(R Z1895 u53 53),Z6026,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2956 121),(R Z7071 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4274 u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R Z5173 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,(R Z6554 u28 28),Z2243,Z2243⟩,⟨(R u126 Z3294 126),(R (R Z7197 u80 80) u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,Z5426,Z1574,Z1574⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6791 u80 80),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3517,(R (R Z7413 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z769,(R (R Z4904 u20 20) u84 84),Z769,Z769⟩,⟨Z1754,(R Z5712 u106 106),Z1754,Z1754⟩,⟨Z2666,(R Z6907 u28 28),Z2666,Z2666⟩,⟨Z3729,(R (R Z7592 u28 28) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7690 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4939 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5772 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2755 117),Z6957,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R Z7825 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,(R (R Z5104 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z7113 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4425,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5248 u106 106),Z1391,Z1391⟩,⟨Z2285,(R Z6686 u104 104),Z2285,Z2285⟩,⟨Z3355,(R Z7248 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z621,(R (R Z4794 u76 76) u90 90),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6832,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,(R (R Z7474 u80 80) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7716,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4983 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,(R Z5810 u107 107),Z1828,Z1828⟩,⟨Z2825,Z7009,Z2825,Z2825⟩⟩,⟨⟨Z270,(R (R (R Z4154 u20 20) u84 84) u107 107),Z270,Z270⟩,⟨(R u56 Z1191 56),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),Z6370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3118,Z7143,Z3118,Z3118⟩⟩,⟨⟨Z444,(R Z4570 u106 106),Z444,Z444⟩,⟨Z1476,(R (R Z5330 u90 90) u106 106),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6738 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3417,Z7270,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z665 46),(R Z4838 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1663 1),(R Z5598 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6861,Z2620,Z2620⟩,⟨Z3620,(R Z7522 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3988 u76 76) u90 90),(R Z7744 u28 28),(R u1 Z44 1)⟩,⟨Z1023,(R Z5034 u109 109),Z1023,Z1023⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7049,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4188 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2154 46),Z6486,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7170,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4734 u76 76),Z499,Z499⟩,⟨(R u126 Z1546 126),(R (R Z5381 u90 90) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6759 u104 104),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3471,(R (R Z7302 u80 80) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4870 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5671 u106 106),Z1724,Z1724⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,⟨Z3689,(R Z7547 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1919 u109 109),Z6066,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2963 121),(R Z7075 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4280 u90 90) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R (R Z5185 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2248,(R Z6582 u104 104),Z2248,Z2248⟩,⟨(R Z3315 u120 120),Z7206,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z548,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z548,Z548⟩,⟨Z1582,Z5438,Z1582,Z1582⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3528,(R (R Z7444 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z777,(R (R Z4908 u20 20) u84 84),Z777,Z777⟩,⟨Z1761,(R Z5726 u109 109),Z1761,Z1761⟩,⟨(R u56 Z2672 56),Z6920,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3753,(R Z7596 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7696 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4947 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5778 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2764 117),(R Z6982 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4130 u20 20) u84 84),(R Z7844 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z6214 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7124,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4474 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5268 u106 106) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6710,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3373,(R (R Z7252 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z631,(R Z4800 u76 76),Z631,Z631⟩,⟨Z1634,(R Z5522 u106 106),Z1634,Z1634⟩,⟨Z2596,(R Z6840 u28 28),Z2596,Z2596⟩,⟨Z3594,(R Z7483 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7727,(R u65 Z32 65)⟩,⟨Z932,(R Z5004 u109 109),Z932,Z932⟩,⟨Z1833,(R Z5821 u109 109),Z1833,Z1833⟩,⟨(R Z2851 u53 53),(R Z7017 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z288,(R (R Z4162 u20 20) u84 84),Z288,Z288⟩,⟨Z1222,(R (R Z5136 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u56 Z2042 56),Z6394,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3123,Z7150,Z3123,Z3123⟩⟩,⟨⟨Z459,(R Z4598 u107 107),Z459,Z459⟩,⟨Z1487,(R (R Z5353 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨Z3427,(R Z7278 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z4847 u76 76),Z695,Z695⟩,⟨(R u1 Z1675 1),(R (R Z5609 u106 106) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,Z6866,Z2633,Z2633⟩,⟨Z3637,(R Z7527 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4007 u76 76),(R (R Z7749 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1865 u104 104),Z5986,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7058 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4215 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨Z3255,Z7179,Z3255,Z3255⟩⟩,⟨⟨Z514,(R (R Z4741 u76 76) u106 106),Z514,Z514⟩,⟨Z1555,(R (R Z5391 u90 90) u109 109),Z1555,Z1555⟩,⟨Z2454,Z6768,Z2454,Z2454⟩,⟨Z3491,Z7349,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4876 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5679 u107 107),Z1735,Z1735⟩,⟨Z2657,Z6894,Z2657,Z2657⟩,⟨Z3696,Z7564,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R Z7777 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1105,Z1105⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨Z3018,(R Z7080 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4315,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z5208,Z1376,Z1376⟩,⟨Z2252,Z6614,Z2252,Z2252⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z555,(R (R (R Z4763 u20 20) u76 76) u84 84),Z555,Z555⟩,⟨Z1589,(R (R Z5464 u106 106) u107 107),Z1589,Z1589⟩,⟨(R u121 Z2541 121),Z6809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R (R Z7449 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R (R Z4912 u20 20) u84 84) u107 107),Z783,Z783⟩,⟨Z1765,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1765,Z1765⟩,⟨(R u56 Z2683 56),Z6925,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3763,Z7601,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7701,(R u65 Z20 65)⟩,⟨Z884,Z4955,Z884,Z884⟩,⟨Z1820,(R (R Z5794 u107 107) u109 109),Z1820,Z1820⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6994 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4135 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6306 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4515 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5272 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6722,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3382,(R Z7256 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),(R Z4813 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1643,Z5541,Z1643,Z1643⟩,⟨Z2605,(R Z6845 u28 28),Z2605,Z2605⟩,⟨Z3610,Z7492,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3939 u107 107),(R (R Z7736 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5016 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,(R Z5837 u109 109),Z1837,Z1837⟩,⟨Z2868,Z7031,Z2868,Z2868⟩⟩,⟨⟨Z292,(R (R Z4171 u20 20) u84 84),Z292,Z292⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5143 u20 20) u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2052,(R Z6410 u28 28),Z2052,Z2052⟩,⟨(R u126 Z3204 126),Z7155,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4627 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),(R Z5371 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,Z6746,Z2418,Z2418⟩,⟨Z3437,Z7287,Z3437,Z3437⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5653 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6878,Z2642,Z2642⟩,⟨Z3645,Z7531,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4018 u76 76) u109 109),(R Z7757 u28 28),(R u65 Z68 65)⟩,⟨(R Z1070 u87 87),(R (R Z5067 u20 20) u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1870 u104 104),Z6006,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7063 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1355,Z1355⟩,⟨Z2210,Z6530,Z2210,Z2210⟩,⟨(R Z3260 u125 125),(R (R Z7192 u28 28) u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z519,(R Z4746 u76 76),Z519,Z519⟩,⟨Z1560,(R Z5410 u90 90),Z1560,Z1560⟩,⟨(R u46 Z2469 46),(R Z6785 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3501,Z7375,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z4888 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5700,Z1741,Z1741⟩,⟨Z2662,Z6898,Z2662,Z2662⟩,⟨Z3718,(R Z7588 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4084 u106 106),(R Z7789 u104 104),(R Z162 u20 20)⟩,⟨Z1113,(R (R Z5088 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u46 Z1942 46),Z6118,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3022 57),(R Z7090 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4339 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5214 u109 109),Z1381,Z1381⟩,⟨Z2256,Z6638,Z2256,Z2256⟩,⟨Z3333,(R Z7238 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z564,(R (R Z4775 u76 76) u107 107),Z564,Z564⟩,⟨Z1598,(R Z5468 u106 106),Z1598,Z1598⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7459 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4916 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z5759 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2706,(R (R Z6936 u28 28) u80 80),Z2706,Z2706⟩,⟨Z3783,(R Z7613 u104 104),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33245 ok33245)
