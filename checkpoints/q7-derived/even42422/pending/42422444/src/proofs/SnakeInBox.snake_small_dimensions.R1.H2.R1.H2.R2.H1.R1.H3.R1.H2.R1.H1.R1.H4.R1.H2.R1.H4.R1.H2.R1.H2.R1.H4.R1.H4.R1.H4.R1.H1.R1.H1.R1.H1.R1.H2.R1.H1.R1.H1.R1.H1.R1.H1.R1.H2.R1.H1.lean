import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40991 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 936849888569327652) (lf 155653)) (node (lf 1351717) (lf 1884262) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1130534359360454692) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787996326) (lf 693631313126834188) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 253969) (lf 102264782405656) (lf 8560145030894435418160) (lf 253969)) (node (lf 103915460059301) (lf 136352864600136) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 1130511271360757822) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267))) (node (node (lf 702645114753925252) (lf 7379562406379015110684) (lf 1071971067906162768) (lf 702645114753925252)) (node (lf 136902151184537) (lf 1130507969201946632) (lf 136902151184537) (lf 136902151184537)) (node (lf 16510599378) (lf 5682272789415183171592) (lf 16510599378) (lf 16510599378)) (node (lf 3195139) (lf 693636810684973078) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069845) (lf 8486457131592242069548) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033730115) (lf 1103478675795738646) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051105) (lf 7674638242969750470664) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457325) (lf 1044919782925336602) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 7010555472807673069606) (lf 2483101701)) (node (lf 6912532515) (lf 9150503897146556252218) (lf 6912532515) (lf 6912532515)) (node (lf 127556839309448) (lf 137999850078246) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835899593) (lf 7453223273088327909388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 8043645190834743672856) (lf 107764488273988) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 136353133035596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1130534361507938372) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007253) (lf 738671707447132180) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 8486421093999130017820) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 1103463281961631756) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987481672) (lf 7231817306008113594376) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178765) (lf 792716003695263766) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 112162668904506) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1130500273828397082) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 882780298453483528) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 101166881308704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 882796792335859750) (lf 13221666949)) (node (lf 7046733833) (lf 112163071557696) (lf 7046733833) (lf 7046733833)) (node (lf 119860459299010) (lf 1130534359763107882) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630362445313294378) (lf 792710506137124876) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 1204243) (lf 119856968712216) (lf 1044957171689521246) (lf 1204243)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1103509466014089296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 7010528441314304147476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165338640532) (lf 9150593952646429409308) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 1130514566540247052) (lf 4362592303) (lf 4362592303)) (node (lf 122610245066955) (lf 6125057697579801018376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 747682203089240090) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 112163608428616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 16443179040) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568224772871192612) (lf 8560226073697495678984) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 936856480001851424) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887652997286160605188) (lf 85772107743256) (lf 8560081977201117233194) (lf 9887652997286160605188)) (node (lf 102266125508770) (lf 8265060189303468556360) (lf 102266125508770) (lf 102266125508770)) (node (lf 130306155323595) (lf 1130531061630828592) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927727) (lf 76971720097804) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 112160655638556) (lf 999906875724726340) (lf 1220629)) (node (lf 864788446912544912) (lf 1103464381204840456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076869) (lf 630578720528236552) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007229) (lf 855765298966937620) (lf 2007229) (lf 2007229))) (node (node (lf 102815008792731) (lf 8043618180232095678508) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 137998641971220) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241820701) (lf 7231871349203642138632) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 765696604954247194) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 125358553464916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229558448218178) (lf 1103478676735262756) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 61029942616135) (lf 666609715362562060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 8560036937906308562980) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 855774095059959844) (lf 548899)) (node (lf 303109) (lf 7527136375461634375738) (lf 303109) (lf 303109)) (node (lf 57730333810761) (lf 134702523793446) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 747674506507845644) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 119856968712216) (lf 8560172052492199690288) (lf 647199)) (node (lf 103915728511141) (lf 116561923440716) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 134702925807678) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 882786895388737556) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513944) (lf 137997836664840) (lf 16644513944) (lf 16644513944)) (node (lf 16510599318) (lf 6272568599774962565128) (lf 16510599318) (lf 16510599318)) (node (lf 3260675) (lf 6272631657866327261206) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875818004) (lf 8486484153190006341676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 137998776188950) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 882806691161735176) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391797) (lf 882795691481792544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 855785095410728998) (lf 4630618117)) (node (lf 126455515504802) (lf 8265123232001670463546) (lf 126455515504802) (lf 126455515504802)) (node (lf 50032947060803) (lf 1130534359494672422) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093896) (lf 828753600296828940) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473609) (lf 8265042148516679974936) (lf 12348751942) (lf 3288473609)) (node (lf 4228259887) (lf 9150566961834990714964) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 16845045830) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 8191093040436098662420) (lf 974951) (lf 974951))) (node (node (lf 48929945346057) (lf 8265096193911231774748) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224218816401005428890) (lf 137998104789004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987383320) (lf 693629115311538184) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 101165136805910) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 137999044624410) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 8191237149027105013768) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 96762929217568) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899020805) (lf 3441021) (lf 1044926379994955814) (lf 4899020805)) (node (lf 1400875) (lf 8486457142587358347328) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 1103489672657010736) (lf 51132727140427) (lf 51132727140427)) (node (lf 892973) (lf 101164465717260) (lf 892973) (lf 892973))) (node (node (lf 3422773267) (lf 9150593950447406153752) (lf 882809986475393086) (lf 3422773267)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 138004682096728) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180968632) (lf 7231916391796985692180) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 1130534357749841932) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126021967331868874) (lf 7010501413119470108680) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 84667093221402) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293663) (lf 125357748158536) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 16844898336) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 8781650052977196253192) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 114354578571296) (lf 3244363) (lf 3244363)))) (node (node (node (lf 86321394720901) (lf 8264843990133075312664) (lf 8781505956480817807402) (lf 86321394720901)) (node (lf 26941055131661) (lf 8265096218100487585864) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 138001461477438) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040706222) (lf 828744804740546580) (lf 16040706222) (lf 16040706222))) (node (node (lf 1946361877) (lf 125354795368476) (lf 1071967769371164742) (lf 1946361877)) (node (lf 105564995944592) (lf 134699301470216) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544200349672429731908) (lf 666607513789169672) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986733119) (lf 7674728321559367811092) (lf 7986733119) (lf 7986733119))) (node (node (lf 120409073885339) (lf 9150449846254446313516) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 137998642118676) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034719) (lf 8560036922513145774088) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277089) (lf 101165405093914) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 123159932829786) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1103486373316771876) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 7453250307880231714852) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 90165859631140) (lf 1597573)) (node (lf 125905692565637) (lf 8486367067296275890234) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485861384) (lf 1130511269750145062) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274569) (lf 882782497342226444) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433745) (lf 7379535382582227583000) (lf 936845485422542896) (lf 1433745)) (node (lf 130304007577741) (lf 119860458373196) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1130534361105285182) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 999880487445200916) (lf 2056403) (lf 2056403))) (node (node (lf 1252017190694215698) (lf 9150449837458353291292) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 34638576115739) (lf 1130517864806744072) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 675614715594063880) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 738672808166719510) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 123156845821996) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 137998776336406) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600452128) (lf 1044936277747367944) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 1044925280483049504) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 936849888703545382) (lf 9463472261)) (node (lf 3288653861) (lf 123157785346106) (lf 3288653861) (lf 3288653861)) (node (lf 6107521091) (lf 1130507971483648042) (lf 6107521091) (lf 6107521091)) (node (lf 7449976875) (lf 7010528436916257636364) (lf 7449976875) (lf 7449976875))) (node (node (lf 5436219409) (lf 8412634115505134338072) (lf 111063023157322) (lf 5436219409)) (node (lf 7449468971) (lf 8486529211176512684116) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 138004682096710) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 7010510426915794632724) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 8265123215508996046876) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 1130494775330652172) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 747672307484590088) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 882787995034877974) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 112163071557696) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 1130531060154433562) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 999873890375745544) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 12348604448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 8560226090190170095654) (lf 110511187435657)) (node (lf 3959808043) (lf 119859653066816) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710733) (lf 1103492971191943216) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 7674701295563557027852) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 94568469331996) (lf 936853182003937342) (lf 12013707411)) (node (lf 35737416622125) (lf 136354475212896) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1130534363923857512) (lf 14295916739) (lf 14295916739)) (node (lf 25502253148) (lf 8560081965106489327636) (lf 25502253148) (lf 25502253148))) (node (node (lf 50029725442067) (lf 112161729380396) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935583406) (lf 1103473178103300116) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510321755) (lf 7674584199774221926408) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 6272631660065350516762) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 119860458373196) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 16845045792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 666609712812425228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 114355115524128) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112710479093893) (lf 9150287705672744402968) (lf 882806693846089776) (lf 112710479093893)) (node (lf 59926672416781) (lf 9150566955237920948296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697860) (lf 138002266783818) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974931) (lf 6125012668180596998164) (lf 974931) (lf 974931))) (node (node (lf 5704425477) (lf 7084387479601361141788) (lf 1071971067906097222) (lf 5704425477)) (node (lf 417811) (lf 1103473177297993736) (lf 417811) (lf 417811)) (node (lf 12544200349672429617172) (lf 828743704423596040) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 210014640521278) (lf 81369766608916) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 981886983952629915) (lf 7822338316140471222316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 869299194305118384) (lf 1130534358286712852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195727) (lf 765686708141637640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 855768597501820954) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 134701180829732) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643239) (lf 675616914617319436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 7010555471708161441828) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106663500726404) (lf 3408231) (lf 1071946878650351652) (lf 106663500726404)) (node (lf 125355399856260) (lf 8486403096093294919738) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035209) (lf 1130514568285077542) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032777) (lf 1044912086343483404) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695919) (lf 8412553050711841521688) (lf 936853188446388286) (lf 1695919)) (node (lf 8707709976289488486564) (lf 9150593979034708475980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 138001863344196) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 109961632350236) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 1103509461182251016) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 6051225685288554807304) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 765694405930991638) (lf 3211529) (lf 3211529))) (node (node (lf 103364630364300) (lf 126455380754476) (lf 103364630364300) (lf 103364630364300)) (node (lf 46734412128323) (lf 137999044313114) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101313232) (lf 7453340364479616499720) (lf 15101313232) (lf 15101313232)) (node (lf 3506491) (lf 936839987327189024) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 1071957877524906022) (lf 10000375941)) (node (lf 7046832167) (lf 136351925076026) (lf 7046832167) (lf 7046832167)) (node (lf 981897982156300482) (lf 1130517867088445482) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449698347) (lf 828759097855049740) (lf 7449698347) (lf 7449698347))) (node (node (lf 11879456905) (lf 8412670144302153367576) (lf 1044949475108126800) (lf 11879456905)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 1130534361910591562) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307046488) (lf 747678907909849108) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 101715094462613) (lf 9150566931048665137180) (lf 101715094462613) (lf 101715094462613)) (node (lf 864795044787617948) (lf 138001058463756) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765570287955625001034) (lf 74771488571400) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178773) (lf 82469278236694) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 137999849668640) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 909801897425715208) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 130854232637472) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109961364447364) (lf 3473791) (lf 828759099868315690) (lf 109961364447364)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947084) (lf 134701986283568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7674728317161321299980) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 94568469331996) (lf 7674755369545411149892) (lf 14161207443)) (node (lf 4362477585) (lf 1103458883646619656) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 6051162634893771505672) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 1044936278552674324) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845128286226) (lf 125355869110316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015844126878) (lf 1130500273425743892) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321749) (lf 6272640657369000624136) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 738675007189975066) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 1671244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167501956) (lf 1103473179177041956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003056068993060733092) (lf 6493920523659648335884) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 6494001601647080685604) (lf 3260753) (lf 3260753)))) (node (node (node (lf 918820095555379332) (lf 8264916047727113371672) (lf 999900284157935664) (lf 918820095555379332)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 16845832280) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 693635711173345300) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 8043618171436002656284) (lf 1044946171204403274) (lf 86321931657349)) (node (lf 20669939748) (lf 1130500272620437512) (lf 20669939748) (lf 20669939748)) (node (lf 1098995421161226388) (lf 7674512142180183867400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 8191291198819703324692) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 9150503889449974857772) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 1130493676490096662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070927) (lf 7010555456314998652936) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 1044919782925189146) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1130517866685792292) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996386) (lf 6125012663782550487052) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 101166076330020) (lf 548869)) (node (lf 3020202019) (lf 136354877866086) (lf 3020202019) (lf 3020202019)) (node (lf 57730333745221) (lf 1130496976098770982) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 7674539165976971395084) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 105563317338136) (lf 882802288686039088) (lf 385041)) (node (lf 95119232770189) (lf 8043735291414593568844) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 138001460543550) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 747678904554356756) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 7527136358968959959068) (lf 8560289163674697580624) (lf 7822122132367603810436)) (node (lf 12886417560) (lf 1103489669972656136) (lf 12886417560) (lf 12886417560)) (node (lf 14899888278) (lf 675614713043927048) (lf 14899888278) (lf 14899888278)) (node (lf 3219847) (lf 693636811892932630) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1130500273559961622) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 792708307113869320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 747687700647411744) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 792724798580326438) (lf 4630585349)) (node (lf 1324114368627269666) (lf 8043735281518988918842) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 127557309112456) (lf 1130525563401519142) (lf 127557309112456) (lf 127557309112456)) (node (lf 1117020816129425608) (lf 738667310608580620) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473613) (lf 105563317338136) (lf 1044942878038360132) (lf 3288473613)) (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 138002265882694) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7453223277486374420500) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 112160655638556) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 1130484879725854732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691792317210304249880) (lf 693629114103578632) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 8560081966206000955414) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 138001058578458) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 882802288551657504) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 909818389160575014) (lf 13221798021)) (node (lf 7046832137) (lf 8043735284817523802176) (lf 7046832137) (lf 7046832137)) (node (lf 119860593516738) (lf 134702523875376) (lf 119860593516738) (lf 119860593516738)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 9150566928849641881624) (lf 1071984267011932264) (lf 1543675923)) (node (lf 12819226795) (lf 9150612001129799385178) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 1130534362313244752) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 765693306419363860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828746454143238280) (lf 125354795368476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 1130517865075179532) (lf 4362592287) (lf 4362592287)) (node (lf 122610245066907) (lf 6272631650169745866760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 101165404782618) (lf 3211543) (lf 3211543))) (node (node (lf 18144022470681) (lf 116561655005256) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111478853765) (lf 16845832224) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134568226422339960868) (lf 999873890375893000) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457353) (lf 107758045659168) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797112474236461060) (lf 6862891440528599253016) (lf 936849888971980842) (lf 9887797112474236461060)) (node (lf 102266259726498) (lf 112163608428616) (lf 102266259726498) (lf 102266259726498)) (node (lf 114912724082829) (lf 1103512762401538096) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 936825694213242892) (lf 16040902862) (lf 16040902862))) (node (node (lf 15944596496403) (lf 116558702215196) (lf 1044942872669519940) (lf 15944596496403)) (node (lf 105564995961004) (lf 1130485978969063432) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133264076821) (lf 8559919828922833928200) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941693) (lf 8191210134026410508308) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 1130514567077117972) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241755165) (lf 747672309632122888) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 792718201510559770) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972785569808) (lf 126458065109076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1468229558850879559) (lf 1130500274499485732) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 828755800930730020) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1161964990027153412) (lf 3490145) (lf 882795691616272420) (lf 1161964990027153412)) (node (lf 827429) (lf 7822284280641524072506) (lf 827429) (lf 827429)) (node (lf 48933703852041) (lf 138001058676774) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274597) (lf 792710503452639244) (lf 7047274597) (lf 7047274597))) (node (node (lf 647215) (lf 123155503644696) (lf 96762929397808) (lf 647215)) (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 138001460691006) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 81368558338068) (lf 2023635) (lf 2023635))) (node (node (lf 954848893111279748) (lf 8412580074508629049372) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 136352328261784) (lf 1103492968507588616) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104726) (lf 6493929528659879837704) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 119858310889516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 1130514567211335702) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 101164197134344) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 90164651393056) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 882806693175001126) (lf 2483200005)) (node (lf 15436406946) (lf 8486484160886587736122) (lf 15436406946) (lf 15436406946)) (node (lf 5167996995) (lf 1103478677137915946) (lf 5167996995) (lf 5167996995)) (node (lf 136355080077512) (lf 747674509863337996) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957257) (lf 8412616101106624823320) (lf 127555697705030) (lf 5435957257)) (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 138003608223814) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 8781388850795878055956) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 8412670146501176623132) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 1103472078054785036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297449857048) (lf 8559982879317617229832) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326221) (lf 1044936278686892054) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 1130514567479771162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 8560172030501967134728) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 1044931877552914464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 8560199068592405823526) (lf 4899151881)) (node (lf 25841543503907) (lf 116561118134336) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535388921869) (lf 1130511270421233712) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1044936278015803404) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570256915) (lf 125354526933016) (lf 936853181466984510) (lf 5570256915)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1130531064717836382) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 792714902975676436) (lf 2056411) (lf 2056411))) (node (node (lf 32437673631771) (lf 102266124582956) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405487) (lf 1130488178797658132) (lf 106115691405487) (lf 106115691405487)) (node (lf 1126021967331868826) (lf 7231862342004387381256) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 936833390257373210) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 1638472) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 138002265882656) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 8781695088973470040072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 5906153504) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95118293082253) (lf 8412417942723020161048) (lf 936842186887659562) (lf 95118293082253)) (node (lf 24741897609229) (lf 116561655005256) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 134703329247300) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 675621312663830548) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704458261) (lf 126454307012636) (lf 114355115524166) (lf 5704458261)) (node (lf 1466419) (lf 137997836353544) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 6051198663690790535176) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7449862207) (lf 882786896731209748) (lf 7449862207) (lf 7449862207))) (node (node (lf 120409073868947) (lf 8043681230626878980140) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 1130525562193559572) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338127) (lf 8781397851398063046664) (lf 6510338127) (lf 6510338127)) (node (lf 3293473) (lf 936849887898239002) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1130507971080994852) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798918) (lf 8559955859918876213260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 765702102512386084) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1044925280483328036) (lf 1335443)) (node (lf 94569074278532) (lf 105565599039546) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 134701315047462) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 76970511826956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 7527109335172172431384) (lf 1044931877553242160) (lf 1695889)) (node (lf 103915460010125) (lf 9150566957436944203852) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 138001863196740) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 1071938082556870676) (lf 2056371) (lf 2056371))) (node (node (lf 152834129723415) (lf 7527172387765978988572) (lf 152834129723415) (lf 152834129723415)) (node (lf 34638576050203) (lf 134699301928968) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 675614716802023432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 9150593961442522431532) (lf 103914386137229) (lf 103914386137229)) (node (lf 1017928978064244931) (lf 1130525562327777302) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 12986944727638820388896) (lf 1071957875511640072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 792724797103849504) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 101166210547750) (lf 10000343173)) (node (lf 2617548809) (lf 9150593969139103825978) (lf 2617548809) (lf 2617548809)) (node (lf 12175256455500821782594) (lf 1130511270018580522) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7315677227) (lf 765688907164893196) (lf 7315677227) (lf 7315677227))) (node (node (lf 9731940489) (lf 8486421091800106762264) (lf 1071967774337515594) (lf 9731940489)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 1130517869235929162) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264484952) (lf 7231871355800711905300) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10330573015638421454868) (lf 8412697168098940895260) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953559213) (lf 1130496974353940492) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 792708304429383688) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 1130534358689366042) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 1044909887320539144) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 114361557975072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 83572548509828) (lf 3383707) (lf 8781587019075087368230) (lf 83572548509828)) (node (lf 10994520702001000833058) (lf 9150566950839874437184) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 855760900920426508) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 936856480001867844) (lf 14161191059)) (node (lf 4362477615) (lf 126459138850916) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 8781442893991406600212) (lf 2105595) (lf 2105595))) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583390) (lf 1130494775867523092) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241869909) (lf 738665111585325064) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 6493992588950267789338) (lf 3162395) (lf 3162395))) (node (node (lf 35736342700049) (lf 123158993305676) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412634141899923931268) (lf 138003608223776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 6051198665889813790732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 1044949469739221024) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112711552835717) (lf 7084324427007554584600) (lf 101166881488944) (lf 112711552835717)) (node (lf 59926403915789) (lf 8412724213885960978504) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 134704134553680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 828747003763834900) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 7379535384781250838556) (lf 122052099637318) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1130494775062216712) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 7010429355525432049672) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014103650366) (lf 7674755343157132083220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 981886983818403986) (lf 8265060173910305767468) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445602264933595545776) (lf 1130488178931875862) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195679) (lf 765686709349597192) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 7674728324857902694426) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 137999715713060) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 7674521151578461880332) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 792723699068698660) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 828755801064947750) (lf 1089541)) (node (lf 1026915284114751620) (lf 109963645616186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309112516) (lf 1103496269055787046) (lf 127557309112516) (lf 127557309112516)) (node (lf 136904835916005) (lf 828752500785184780) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113261375897744) (lf 8486340027006813945880) (lf 104465953390654) (lf 113261375897744)) (node (lf 8707655931444491223180) (lf 125358016593996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1130525565414785092) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 828752501322055700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871620378770) (lf 8043699236229295472668) (lf 86871620378770) (lf 86871620378770)) (node (lf 105015911276715) (lf 1130531058946473992) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287234073) (lf 6493947543058389352456) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 7231916392896497319958) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 136350985551916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042021443) (lf 1130493676758532122) (lf 55531042021443) (lf 55531042021443)) (node (lf 17181712606) (lf 7674701293364533772296) (lf 17181712606) (lf 17181712606)) (node (lf 3522875) (lf 91265370996768) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 855775194571587622) (lf 11074117765)) (node (lf 7046750217) (lf 8043681241621995257920) (lf 7046750217) (lf 7046750217)) (node (lf 981897982156300482) (lf 138000118513706) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 6644391979) (lf 7010555458514021908492) (lf 6644391979) (lf 6644391979))) (node (node (lf 14026940553) (lf 116558433779736) (lf 1071971072872398928) (lf 14026940553)) (node (lf 11879702695) (lf 8412724223781565628506) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 134704133767248) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 8191102047635353419796) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101715094462601) (lf 8412724189696705167388) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 1130507969470382092) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 936823494652723208) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195157) (lf 936831191771381782) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 138000118136864) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134568226422340206660) (lf 8560199052099731406856) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227975) (lf 104458302767136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109961364504713) (lf 3506559) (lf 7010555475006696325162) (lf 109961364504713)) (node (lf 837765199746654370) (lf 126456722931776) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 100344827939107644646129676) (lf 138000521166896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909415) (lf 882782498684698636) (lf 909415) (lf 909415))) (node (node (lf 12013756563) (lf 102265050841116) (lf 8560199085085080240196) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 1130480481410842632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 7231979442191768993812) (lf 2105581) (lf 2105581))) (node (node (lf 10404368998033204142098) (lf 1409068) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581121) (lf 134702523645972) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 6494001586253917896712) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 828753601236353050) (lf 3326235) (lf 3326235))) (node (node (lf 87046200935750735069642768) (lf 136353133035596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630151028807) (lf 1130494776941264932) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 828743704692031500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673)))) (node (node (node (lf 918828891648401540) (lf 8412490000317058220056) (lf 1044936280431722544) (lf 918828891648401540)) (node (lf 103915728511147) (lf 9150611991234194735176) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 134705745166440) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 7674539170375017906196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525703317) (lf 8264979100320919928860) (lf 8781695125257353756746) (lf 117108525703317)) (node (lf 20669939732) (lf 134702523547656) (lf 20669939732) (lf 20669939732)) (node (lf 134154714382484) (lf 666607517547266056) (lf 134154714382484) (lf 134154714382484)) (node (lf 141303889002688) (lf 8560226080294565445652) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 1103473178237517846) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967070879) (lf 7231916385199915925512) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 909811793030365210) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 126459138850916) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 134701180977188) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 828747003226963980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162463) (lf 855785095276511268) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 999900283352629284) (lf 286739)) (node (lf 368677) (lf 2031736) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 1103478676869480486) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 693631314334793740) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 109961363914776) (lf 7674728336952530599984) (lf 647185)) (node (lf 130303739125925) (lf 8265096220299510841420) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 101165002129428) (lf 2007219) (lf 2007219))) (node (node (lf 954848893111279762) (lf 7822284264148849655836) (lf 8781695128555888640080) (lf 954848893111279762)) (node (lf 16644571321) (lf 1130511267736879112) (lf 16644571321) (lf 16644571321)) (node (lf 135254830104726) (lf 6051207670890045292552) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 101165136347158) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 9150539918246993887276) (lf 51129505521685) (lf 51129505521685)) (node (lf 5570617411) (lf 134702523662358) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018337) (lf 8560081958509419560968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 792723697592205344) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 792724799788285990) (lf 1409392645)) (node (lf 127005338427555) (lf 8265096210403906191418) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 1103509463195516966) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 8560027917512914272268) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 7527172385566955733016) (lf 1071964475802632260) (lf 5435957261)) (node (lf 3288719403) (lf 8412697198885266473044) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 138002668585030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 7674584206371291693076) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 9150503880653881835548) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 1130485979237498892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449987481624) (lf 7453178234893030866952) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 1130507970409906202) (lf 46734412128261) (lf 46734412128261)) (node (lf 827491) (lf 7674728314962298044424) (lf 827491) (lf 827491)) (node (lf 3408193) (lf 96761721258016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3391869) (lf 936839987327451174) (lf 1122313)) (node (lf 1333122667527847972) (lf 8265096213702441074752) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1679437) (lf 138001058758704) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 882806691430170636) (lf 893029) (lf 893029))) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 882809985267433534) (lf 1812111379)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 134705073340504) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315284664) (lf 8781415872393642328084) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165338640520) (lf 9150611967044938924060) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 1130525561656688652) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 6493992579054663139336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 855768595756744730) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 119860189937736) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 138001460477984) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132963) (lf 1044909887320686600) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162443) (lf 999906875724562464) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9887797121270329483268) (lf 7526974227183351070744) (lf 101166478983210) (lf 9887797121270329483268)) (node (lf 1417261) (lf 9150503904843137646664) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1130534360165761072) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902830) (lf 675621310113693716) (lf 16040902830) (lf 16040902830))) (node (node (lf 1946329107) (lf 119857237147676) (lf 8560289157077627813956) (lf 1946329107)) (node (lf 97318457409680) (lf 1103466580228128776) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 5534689829625983565832) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058959936815292) (lf 882786895523250196) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 102814874558611) (lf 8412580083304722071596) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 1130517865612050452) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 792718202718519322) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1736788) (lf 1335331) (lf 1335331)) (node (lf 1468229558850871362) (lf 134702523777060) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 65427989127207) (lf 7674512144379207122956) (lf 65427989127207) (lf 65427989127207)) (node (lf 3490133) (lf 7010528450110397169700) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453367401470543560740) (lf 1204357)) (node (lf 6778363941) (lf 8043645209526441345082) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 1130507971215212582) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 101164465258508) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1216014783430770704) (lf 125354526933016) (lf 1044931877553094704) (lf 1216014783430770704)) (node (lf 130304007577765) (lf 8265123241897275113548) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1130525565012131902) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 936830091722489876) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 8486367050803601473564) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 1130514566271811592) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 828744803935240200) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 828752501456273430) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 9150566939844758159404) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 1130517865746268182) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 936849886690279432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 936838887815544864) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 101166210400294) (lf 4630683653)) (node (lf 15436464295) (lf 119859250413626) (lf 15436464295) (lf 15436464295)) (node (lf 6107537483) (lf 1130500274902138922) (lf 6107537483) (lf 6107537483)) (node (lf 7449976931) (lf 8560036924712169029644) (lf 7449976931) (lf 7449976931))) (node (node (lf 3288604689) (lf 109961363914776) (lf 130854232637510) (lf 3288604689)) (node (lf 3154468903) (lf 8486511196778003169364) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 134705744511046) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 6494001592850987663380) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233365) (lf 116558702215196) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559227) (lf 1130493675819008012) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 8781343808202534502408) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 855766398478565398) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1523770) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 1130517866014703642) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 936823494653034504) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 104465953177632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277828) (lf 3506557) (lf 8781559997477323096102) (lf 9740205143287027277828)) (node (lf 3020251171) (lf 8265123235300205346880) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 134701986136112) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1071957875780075532) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 126454038577176) (lf 104459510792254) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 126458870415456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 1130534363252768862) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 7674638249566820237332) (lf 2056379) (lf 2056379))) (node (node (lf 50029859676187) (lf 105564659515436) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405471) (lf 137998641659924) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126021967331803290) (lf 738665110377365512) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408153) (lf 84668301180954) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 136352864600136) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 138002668584992) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 5534689831825006821388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391821) (lf 127550328717344) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112710479126669) (lf 8486204919017992585240) (lf 1044928579018358826) (lf 112710479126669)) (node (lf 26941055082509) (lf 9150539933640156676168) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 16443179078) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 675621313871790100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1946329093) (lf 1277980) (lf 999913472794427462) (lf 1946329093)) (node (lf 483379) (lf 1103472077786349576) (lf 483379) (lf 483379)) (node (lf 12544182333624451366932) (lf 6124985639985762959368) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 210014640652382) (lf 8560172037099036901396) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 837756402579759250) (lf 109962706092076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557171377) (lf 1103509461987557396) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913153249393756454942) (lf 6494019600652427411464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 101165405241370) (lf 3326241) (lf 3326241))) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 1103489671851704356) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 8560054952304818077732) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 936838888352776228) (lf 1597587)) (node (lf 125355869642914) (lf 9150449853951027707962) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455598217) (lf 137999849930790) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032805) (lf 936825693675978764) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433759) (lf 7822257240352062128152) (lf 8781695110963702595632) (lf 1433759)) (node (lf 130303739076749) (lf 8412724216084984234060) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1130517868833275972) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 6125057704176870785044) (lf 1859795) (lf 1859795))) (node (node (lf 152834129715218) (lf 8043681221830785957916) (lf 152834129715218) (lf 152834129715218)) (node (lf 1414164371814629418) (lf 137997836812296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972287513) (lf 8559964864919107715080) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 7010510428015306260502) (lf 3383707) (lf 3383707))) (node (node (lf 86321998758028) (lf 125355869110316) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1103509462121775126) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 7231979435594699227144) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 101166210138144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 999900283486847014) (lf 11074084997)) (node (lf 7046750245) (lf 125356808634426) (lf 7046750245) (lf 7046750245)) (node (lf 120410416455883) (lf 138000118366250) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315480619) (lf 765688908372852748) (lf 7315480619) (lf 7315480619))) (node (node (lf 11879456909) (lf 112160387203096) (lf 114361558040656) (lf 11879456909)) (node (lf 7449468967) (lf 9150611997831264501844) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 138002265997386) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161192) (lf 747678906701889556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10330573015638421438472) (lf 8486484144393913319452) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559197) (lf 1103478675124649996) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 101164196823048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 8560172038198548529174) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 134701180551200) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1071931485487415304) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 12348751904) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900803498022609028) (lf 3408255) (lf 1044926379995103270) (lf 900803498022609028)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162573) (lf 1103496269726875696) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 882782497476739084) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 8043555121041219354652) (lf 107758045675588) (lf 10403111059)) (node (lf 4362477613) (lf 136354743648356) (lf 4362477613) (lf 4362477613)) (node (lf 1794259) (lf 5682227753418909384712) (lf 1794259) (lf 1794259)) (node (lf 2056429) (lf 936849887495585812) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 1130496974890811412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241869901) (lf 8560027915313891016712) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 7231862351899992031258) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 125358016593996) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 134705744511008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229124) (lf 6124985642184786214924) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211601) (lf 127550328864800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112711552966797) (lf 7822194189957278826520) (lf 936849889374634032) (lf 112711552966797)) (node (lf 11068532859376786292772) (lf 123158724870216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027697804) (lf 138002669437008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 7010456383720266088468) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 7527109337371195686940) (lf 127550328864838) (lf 117108257235091)) (node (lf 12550824083) (lf 1130496974085505032) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497220) (lf 7231790284410349322248) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018081) (lf 909808494495481876) (lf 17249018081) (lf 17249018081))) (node (node (lf 981886983952621714) (lf 8412634126500250615852) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231151800) (lf 137998775877654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321423) (lf 8560054936911655288840) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 8560172040397571784730) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1130514568150859812) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 675616915825278988) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 7453277329477995986980) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 872488965) (lf 3391851) (lf 8560054953404329705510) (lf 872488965)) (node (lf 125355869642884) (lf 8486421110491804434490) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362699776136) (lf 1130517866820010022) (lf 114362699776136) (lf 114362699776136)) (node (lf 128108608659657) (lf 7010501415318493364236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 102264782405656) (lf 107764488126532) (lf 1187857)) (node (lf 8707709976289488486540) (lf 9150611993433217990732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065200842) (lf 1103509465208782916) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2040053) (lf 7010501419716539875348) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 8265060165114212745244) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1103512759717183496) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 828747002958528520) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 792716002487304214) (lf 3260681) (lf 3260681))) (node (node (lf 103364630315148) (lf 105565599039546) (lf 103364630315148) (lf 103364630315148)) (node (lf 46734412161093) (lf 1130494776270176282) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 855758701897170952) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244351) (lf 1044926379994693664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 8560145025396877279270) (lf 13221601413)) (node (lf 3288637449) (lf 109964048269376) (lf 3288637449) (lf 3288637449)) (node (lf 113263389532354) (lf 1130525563669954602) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630363545496207434) (lf 792710504929165324) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 14027202705) (lf 9150539907251877609496) (lf 127555697705048) (lf 14027202705)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 138002668650576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956299961) (lf 8560036929110215540756) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101715094446217) (lf 8486511165991677591580) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244527) (lf 1130511268005314572) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765570287955624935450) (lf 74772696530952) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227925) (lf 1044917583902081046) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 1572928) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 134701985955872) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134568226422340206628) (lf 936823495189987336) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260743) (lf 104459510726688) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155085) (lf 3539327) (lf 792726997603581994) (lf 1155085)) (node (lf 95669055742114) (lf 136352327729216) (lf 95669055742114) (lf 95669055742114)) (node (lf 100344827939109294114897932) (lf 1130525564072607792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909391) (lf 8560172032700990390284) (lf 909391) (lf 909391))) (node (node (lf 14161240211) (lf 105563585773596) (lf 936856480538820676) (lf 14161240211)) (node (lf 106114751783085) (lf 1103463281693196296) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 6272523563778688778248) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 855765297758978068) (lf 2105533) (lf 2105533))) (node (node (lf 10404369013426501156891) (lf 136350985551916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738356162593) (lf 138001058529300) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 828753600028393480) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 747682205236772890) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820312) (lf 119860995244116) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1468216364308684866) (lf 1103475378200330276) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375445) (lf 747687702794911780) (lf 3375445) (lf 3375445)))) (node (node (node (lf 918828892453732493) (lf 94568200896536) (lf 1071957878195994672) (lf 918828892453732493)) (node (lf 97318390292621) (lf 126457259802696) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 134706147819630) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 693635712381304852) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 102265050841116) (lf 999913472794493008) (lf 117108257235077)) (node (lf 169328146415636) (lf 138001058430984) (lf 169328146415636) (lf 169328146415636)) (node (lf 14967005335) (lf 8191020976244990836744) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 999880487445659668) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 8265096202707324796972) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 792708305905909768) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 936833390794637338) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 1867876) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1130525563267301412) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984270166999206) (lf 7010456379322219577356) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211615) (lf 882806693040783396) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 548883) (lf 3408225) (lf 1044936279626416164) (lf 548883)) (node (lf 6778363941) (lf 7379562422871689527354) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 1130500274633703462) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 738667307118886924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 112160387203096) (lf 882802289893998640) (lf 385055)) (node (lf 103915460059277) (lf 8412670172889455689804) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 855765297221861396) (lf 2056439) (lf 2056439))) (node (node (lf 954846693886673028) (lf 8043645193033766928412) (lf 1071984262045827160) (lf 954846693886673028)) (node (lf 136352328261784) (lf 134699301781512) (lf 136352328261784) (lf 136352328261784)) (node (lf 16510501014) (lf 6124994647185017716744) (lf 16510501014) (lf 16510501014)) (node (lf 3252619) (lf 82469277925398) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 8412697176895033917484) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644392003) (lf 1130507970141470742) (lf 6644392003) (lf 6644392003)) (node (lf 53332689952801) (lf 855785093397463048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 101166075904032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 8560081975002093977638) (lf 2483134469)) (node (lf 11678310562) (lf 116560715481146) (lf 11678310562) (lf 11678310562)) (node (lf 5302231115) (lf 1130531060959739942) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 6494001588452941152268) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731785) (lf 8043681219631762702360) (lf 114361557975110) (lf 2214731785)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 16442392646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 738671708655091732) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 8043735265026314502172) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150619963546) (lf 1130488178260787212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601361141784) (lf 7674539163777948139528) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260685) (lf 936849887629803542) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1130511268944838682) (lf 55531042021381) (lf 55531042021381)) (node (lf 843875) (lf 882780299661443080) (lf 843875) (lf 843875)) (node (lf 3440961) (lf 936845484885409824) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1677795333) (lf 3416479) (lf 91265371258918) (lf 1677795333)) (node (lf 1333122667527831560) (lf 8412670166292385923136) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921925) (lf 1130507971886301232) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 936849886958714892) (lf 893005) (lf 893005))) (node (node (lf 1812127763) (lf 123155503644696) (lf 7674728344649111994430) (lf 1812127763)) (node (lf 12819226791) (lf 9150621008329054142554) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 134705744511064) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933496) (lf 828759098391920660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165338624136) (lf 126454307012636) (lf 101165338624136) (lf 101165338624136)) (node (lf 4228341791) (lf 1103509461450686476) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 828752500516749320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 882790193923620890) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749209) (lf 123158724870216) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 138001863180320) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 8560289124092278980616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 1044942872669356064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9887797121271134814221) (lf 8043483061248158040088) (lf 855777393594843178) (lf 9887797121271134814221)) (node (lf 26941055131685) (lf 8043735289215570313288) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 134702926594110) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 6051207677487115059220) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704425491) (lf 123155772080156) (lf 1044946171204288582) (lf 5704425491)) (node (lf 105564995960976) (lf 1130488177992351752) (lf 105564995960976) (lf 105564995960976)) (node (lf 51132995510293) (lf 5682263782215928414216) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986864191) (lf 7453367392674450538516) (lf 7986864191) (lf 7986864191))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 134700107235348) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338139) (lf 747672310840082440) (lf 6510338139) (lf 6510338139)) (node (lf 3244321) (lf 8560081968405024210970) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 138001058660388) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 666609716570521612) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 765702101304426532) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 8560172045895129923620) (lf 1335429)) (node (lf 125905692565667) (lf 8265006138411358617658) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 1103489671985922086) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032807) (lf 855760899175350284) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 1245208) (lf 909823887658270768) (lf 1302673)) (node (lf 103915728511117) (lf 8412697194487219961932) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1130531062570352702) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 81369766297620) (lf 2056419) (lf 2056419))) (node (node (lf 1252017190694215698) (lf 105563585773596) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1531963) (lf 1103496267042521096) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 7010438362724686807048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 738672806958759958) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 8412724198492798189612) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161633475) (lf 134700241453078) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 101164197281800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506485) (lf 90165859352608) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 909828290939273254) (lf 4630814725)) (node (lf 126455515504802) (lf 9150566947541339553850) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107553867) (lf 138001058709546) (lf 6107553867) (lf 6107553867)) (node (lf 7449976907) (lf 828755799320117260) (lf 7449976907) (lf 7449976907))) (node (node (lf 5436088337) (lf 9150485864056349065240) (lf 936859785516154954) (lf 5436088337)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 138004279394374) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 828753600833699860) (lf 2023655) (lf 2023655))) (node (node (lf 48929945329673) (lf 9150539909450900865052) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 1103473177566429196) (lf 12685107373) (lf 12685107373)) (node (lf 52233044189211) (lf 738665108095631368) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 8560145016600784257046) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1130525562596212762) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 74772696842248) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 107764488110112) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370117) (lf 3539325) (lf 936839987864404006) (lf 110511187370117)) (node (lf 3959791659) (lf 8412697187890150195264) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 138000521019440) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 855760899712466956) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 136349643374616) (lf 909831584239665214) (lf 10403094675)) (node (lf 1450033) (lf 9150621011627589025888) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1103512766159634536) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 792714904183635988) (lf 893021) (lf 893021))) (node (node (lf 32437539397651) (lf 109962706092076) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299262110) (lf 1103472078591655956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1126020317460381850) (lf 7453223270889304653832) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 6125057707475405668378) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732817) (lf 116561923440716) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670172896167502018) (lf 16442392608) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132901) (lf 5682263784414951669772) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457357) (lf 111056580591648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552868493) (lf 85772107743256) (lf 855785096081817648) (lf 112711552868493)) (node (lf 59926672416805) (lf 119860189937736) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 16845832262) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 6051225691885624573972) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 136349911810076) (lf 1044949469739221062) (lf 5704491029)) (node (lf 417827) (lf 1130493675550572552) (lf 417827) (lf 417827)) (node (lf 12544200348022960848916) (lf 6493920521460625080328) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 210014640652350) (lf 936830091722801172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 981871590655615122) (lf 9150485875051465343020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695665) (lf 1130531059751780372) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 828755799051681800) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 1044936278955327514) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1785946) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1130511269615927332) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 6493929530858903093260) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342681) (lf 828759099465662500) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1044925280483475492) (lf 1597603)) (node (lf 1026915284114751620) (lf 8043681238323460374586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1103492970520854566) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 76971719786508) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695903) (lf 8043618169236979400728) (lf 909831590682116158) (lf 1695903)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 134703328460868) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 6272631656766815633428) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 8265042150715703230492) (lf 10268893331) (lf 10268893331)) (node (lf 1414164371814629402) (lf 1130525561388253192) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865689) (lf 693629111553441800) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 747680007421476886) (lf 3178761) (lf 3178761))) (node (node (lf 103364630364308) (lf 9150611975841031946284) (lf 103364630364308) (lf 103364630364308)) (node (lf 42336097181763) (lf 1130534358420930582) (lf 42336097181763) (lf 42336097181763)) (node (lf 140752589668560) (lf 855758700689211400) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 91264163037216) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1044936279760633894) (lf 13221568645)) (node (lf 3288653833) (lf 126456320278586) (lf 3288653833) (lf 3288653833)) (node (lf 120410282221763) (lf 1130514568553513002) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449894987) (lf 8560054939110678544396) (lf 7449894987) (lf 7449894987))) (node (node (lf 14026940557) (lf 8043735262827291246616) (lf 999913478834339920) (lf 14026940557)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1130525565817438282) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 7674593213570546450452) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84122774184073) (lf 119857237147676) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1130500272888872972) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 882780298318970888) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 936831191234428950) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 137999715434528) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971941) (lf 7674755336560062316552) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 127555697704992) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109960827576452) (lf 3441023) (lf 8781695105466144456742) (lf 109960827576452)) (node (lf 102815948431523) (lf 9150593972437638709312) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 1130517867491098672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307430383788) (lf 7453367388276404027404) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 1044942872669372484) (lf 12013723795)) (node (lf 35737416605713) (lf 136354877866086) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 630578716770140168) (lf 1728707) (lf 1728707)) (node (lf 2056381) (lf 101165002588180) (lf 2056381) (lf 2056381))) (node (node (lf 50031738707987) (lf 123156845821996) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935485086) (lf 1103478675661520916) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869853) (lf 8781388844198808289288) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 738675005982015514) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 126457528238156) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 138004682096672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 6272559594774731063308) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 1071984262045827104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 774704907479523460) (lf 8043555118842196099096) (lf 101166881636400) (lf 774704907479523460)) (node (lf 11068532857727317475340) (lf 8486529204579442917448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 16443179096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 7231817312605183361044) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 7822257242551085383708) (lf 8560226109981379395658) (lf 117108525670547)) (node (lf 102266595197074) (lf 1103478674856214536) (lf 102266595197074) (lf 102266595197074)) (node (lf 134154714497172) (lf 666607516339306504) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249018049) (lf 936830092259754004) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 1103472078725873686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 828759097586614280) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 84668301492250) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 1835104) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1103496268921569316) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288167) (lf 6051225687487578062860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 792723700276658212) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1409359877) (lf 3441003) (lf 828759099599880230) (lf 1409359877)) (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 134701315194918) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 738667309400621068) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 7822284261949826400280) (lf 936856486981271620) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 126457528238156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1130531062973005892) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 7231862348601457147924) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 8412634117704157593628) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 1130534357481406472) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 7010456377123196321800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1130496975293464602) (lf 55530505183301) (lf 55530505183301)) (node (lf 17181712592) (lf 8560145008904202862600) (lf 17181712592) (lf 17181712592)) (node (lf 3277119) (lf 93464394285088) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 882796791127900198) (lf 11074183301)) (node (lf 7046832165) (lf 8043699256020504772672) (lf 7046832165) (lf 7046832165)) (node (lf 119860593524939) (lf 1130531061228175402) (lf 119860593524939) (lf 119860593524939)) (node (lf 1630363545496207402) (lf 7674638245168773726220) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 936845489248239752) (lf 8412697165899917639704) (lf 130854232637528) (lf 936845489248239752)) (node (lf 16040468655) (lf 9150593986731289870426) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 1130525566220091472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 6494019607249497178132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122707067016) (lf 123155772080156) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592315) (lf 137998105100300) (lf 4362592315) (lf 4362592315)) (node (lf 12765561280206010400794) (lf 1044909887320227848) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326229) (lf 738675003700281370) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 138000520839200) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134550210374361710628) (lf 8191291192222633558024) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 107756837699616) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217805837) (lf 6346382606463792283672) (lf 792726998811541546) (lf 42334217805837)) (node (lf 102266259734699) (lf 7822338331533634011208) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 1103509463866605616) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 936825693676290060) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 8191291225207982391364) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1130484879457419272) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 6493884492663606050824) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 7453340371076686266388) (lf 2007277) (lf 2007277))) (node (node (lf 10404369013426501148690) (lf 7084387488397454164012) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 175926223028272) (lf 1130507970007253012) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 7010510420318724866056) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 747682206444732442) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919820304) (lf 123159530176596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106405347394) (lf 1130496975964553252) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 747687704002871332) (lf 3391829) (lf 3391829)))) (node (node (node (lf 918828892453707908) (lf 9150359763266782461976) (lf 855780692129726512) (lf 918828892453707908)) (node (lf 130304007577771) (lf 9150620998433449492552) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 138004682702958) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 8781343814799604269076) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 9150422815860589019164) (lf 1044949469739286608) (lf 117108525670533)) (node (lf 20669825044) (lf 1103486371437723656) (lf 20669825044) (lf 20669825044)) (node (lf 16577716375) (lf 8559955857719852957704) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 8412670155297269645356) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1130496975025029142) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7453277314084833198088) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8560226083593100328986) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 1103509463061299236) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013067185963174) (lf 7231817308207136849932) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244383) (lf 101166076182564) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p40991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa648df86cb001e004c00b91fb2486023c04b819f037e01dc221819702ee1c0c0dd91f08e07004c8fd800f0562490438192450c72314a3acc8230eb1491611e863918e247dc586470397c62e6c5db8bfd17ea031c0568702a4870b1c8fe5241858e1b341ac923f802e1b2c04b81bb088618e45c551f1a3e22dfa5f7cbef15de0fbc5f951f1977630b45cf8c3d186e02b415580c70e07123c38151d58d9a48fa8dfc6d70daa1b348ea91bf245a0b1c8f88299247f07d4131523d8bbe0f9291dd2230ec548e6366836906a148b68df8c01245a474c3488687185208cc58f8c7f246f00c402992358276141a909c2c306b147c636691f106a146fe91691d323aa0a0c145803b1882319415291bf033e06fc0dd81b7199a2e5c5d98bd723b602b404691cf185208dc58f8053023a484a918c2c706b146fe8df817724162ecc91691d50516319401d91d3239e30a411b8b1f18fe014c09e8bd702f22dc2904c1a9021d46fe8df8bd6a3cb187410c51bfa46a2c7c918811d245a47541458c65015a4794366835124120d6c09d81d9172e1d8c8df86ff0e82044291ad22d23aa47f41638c29051648ce11b8c64a46348b401d91d300a548b65a491d524562f5c05082bd0dae1b549168c41053e48c491981bf037606dc6668b97176648dc08e8125023e48d291bd1db23ca484c04682ad044e30a2919d1d524560af43669232a46b2dc458f803f22fd48c68ea922b057a1b349189233a3e20d52918cb4923aa2f5c00991fb176605ec9168c410dae1b5414f81ed18520ab400b80a123ca1b2c04b81bf0376110c6668b971972476c06387038a6a1c0a917c8410ea948b65a491d524562f5c05091e5057a099436686cb04f2098c6008013002e009c8fd8bb302f6018439086ff0ea648b41aa8097037e06ec2218ccd172e32e4063853502b548b68ea91f124571b5c36a86cd053a0a841619226a4530a84913c1ef04c5489622286cb08ce118c6588ca1198611fc1bf83e92442333424b857d0afe4542911c83f0f6d488623f81ad243f0234398921d8e0e1eec1ee521b8eaa4866420872e8e07056c3aa8703242f1cbc04652158ec6076a909c0c7240548460ec920f811a48368f08762a4171b343658170a4131b5c36986cd06a20d6415e837aa40f031c902c08d24071cc4900c70723ff1d1408851fd8d9a0d628fdc1b7236d47e6066811aa3ef04f402951f58e8e208c3b851f38eca4766420873aa3ab4754366835923b20b1c15e8c2918ca08c410a8c00a3e30da463f421d8d9a08728f7c463087d46fe06080c7237d47b63858772a3d706fc28551e990aa2076423881ca3cf1b3436591e2843b0b0c12f4215842a003c10e51e5833e1b3436581a103462ecc5cb91e381aa05d28f0c83f0e59477e0bb817902f62dc45a491dd807201da8edc48b196147668e991d7058e0af46148c65046e2c7c63f91c700a604ec1a951d78d9a0d648eac1bf0376452e348914aa3a71b348e8c08f01220d628e7c2c7239b07b411351cb858e47260f68228a38f1b54347867f006a00dc2ed51c58022470e00b8212a38300dc8a151bfa36e2eca8dec6a923771bbc8dcc8510e2a210e42186d0a36f1b343658174a23b1a9488e43538d221a1c283435186a602541a851b58d420eec27a519ba3361e4a8d9c6a10d8946c60fb81f90d3546be19a918ca35b1a7430f86c28e2713ac3f286b70e2620ea8d5c06d08f146a60a98188a34f1a9437851a190661e2642387888b231b442c891a1108946968b38018a34707541b051a1908e201a8cfc1d106c11e2e35084cd01f613da388c78b06c21c443d3519d90a2466e4298786a3330bec8b4c6d122d21e2a415c82b0cf51f8641b87e08e9f1c4c3a751978fba1fc642987f0a32b1b34192832705e609728c9c75f232320dc3c5518f802600542d9518d80da06628c5c2c304b54626160825c901319441e38470898b20d441b8808897712ec04984c4a30f003400a83d0a30b07c40f79176a3070c948bb81ef23030b0c12e428183de0a0412d517f8172014a8bec0d1020145ee8bd8dbd07e636ba8bdd1711b820fdc6d651798202004c10c43298d9a0cbc19451778d9a0ca28bac08f012615f2363c6ad0d8d45ce19986e4a2e310241f88db2a2df1ef48b6c8230e8d45ae368881122d320dc424516783e207cc34d5165962e458e24b8442a2c31ab4361515da2ba457e2d285c0a2bb19544ca515b8936026a364c6f70d91285635586c6895311f425447fb907e1fea4b4c969065e28528acc41900ad455e24984c2a2ab02e402b5153882e015a8a8c3dd094a1edc8a7c83f0fa5453615f866aa2971a1c28245098a121a2c28151498da6167a2cac5950dc9451e24984c3011e15f28a2cb0d0a6a2c5a89fc389227d450e05d841500ad450605d841500a944fe22f8491087544f6368835f108a211c3d2513b8caa1a443419139866e1b9289bc3350dc944d62aa842d0c8e44ce29c86d10fe244c64298842a25f07d412d512d8d6a16f4895c833101f211c407512984ea1b443c088251095449e32a86e4a24b1554216853ea247154429d5121896212e404d511f8d4a17fc30186050cb2447635a911b8dde20c488cc85310a1445e06e816ea22b1a5434585ff0bf2444e1648226a223186428c86b8a21f13442698018a21b1adc885c67305f144260fa82c1045d) (q (ReplayFast.packedGroup 6 0x10bc0465371855e0a9462352d3803a007c59892d316a548f615b8c40845f48f4117536f83724c0a9b6c09523994dae1f783dea6d3177c11453678b0e12aa9b2c097012a17d43365363891e476a9b0c6cb0d9a0cfc4d2535f97764ce45db5301811e0254053809f176e4c04594520d811a48340f0535d811e0254173535b890e02329acc0c703520c4c9abc159265e489e9278756a433002c04692190e011dfe401877e97c71b345f1922718594d569aa8bb2a67307bc99c5355862631029a9c44318a51ece41787b2a6a307bc14e534f819a4aca9a6c7a10f814d2e15180b5268e300c1578c0d26930da417353478d9a09f412f534588f64a546149343857e19a293bd27701194d0601d8283267f07bc109521b811a486c0ac514f811a12ac8a7872ca517067c905928aa67b30b41898c46a6774c2c1b153398d9a09e41305337807e4ada99ac31302b14cce04f8061009a4cc638d8724a65f031c087532d8626094a995c2bd06a94bde97b808ca65346dc067819ca64f0b541b15325867e0d7a991c2b904c54c863669308a63f21543cac8470f294c7605381a303b24c6e0879319a49e1d9a98bc0b526014c563ed93138f421caa394c77f10061ca2988cb9b261f02d414582e0a61b0aec173527d816a0a2c93e530b906a1e9a984c1f50582098a983c3ef174d4c168f38352a607479c8a5530185160b9297fc2bb044d4bf635a92fb8da220cc42388448eeb20943ba52f58d0e1a4428051e1811a47840264b91a5ea2e4297cd20f03bd4bde4118732a5eb4bd45ba813115c54bd6094812715d52e465c88bd1024a2c52979c08f24a94bc615f92ce8e27132428b85530e254bbe15d91cca5db13142c752eb84622faa974c6a50d694b9e2cf857ca5cb1c1c60347f3908e1fca41ac83710691cd639a808ca5c72e948f38b868fbf211c3ef52e185da0bea96fc26318614b762ef8662a5b70bb417c52d9990a122464852d78d9a098412f8013012a46da8f3c1b523cd4b4e36586cd25a54b5636586cd003a007c59d8b5f25a7033c0c88172a5a30b2c967c4950cd121464298851234d1cee39d88410e314b365cf8639175545168a28ae6a597126c334421f843e0b3c92952c9892a026a963d2b106b14b162458c14a5871b34960c1bb06b14afe0db8358a57b08f45ed52bb816649d295cc2cb0cd14ad606791fa843f087c16792b50e0d4ade0f68212969b023c8ee4b4b969a2d2c5918179164d2d2e0c1817b16952d365a68b9902fe2ca210fc21f256b0b2c8eb52b38376046a958c0970cd14abe23d8668843f46fc10f868f0d0e196c3018998a3370bb48cd528ba5162dcc0d08b74a55b067c5dd81a103462e7c8f38b7ea497492c955c7330ee2023432f8222a54f0b3c95352a98c722f2a944c08d24321de23bbc83f0eed4846908928916654a9e34391bf0e0e1bfc3488506a54b02cc02952a3891a120c23d928f24dd4a86365843f251e111494fc01d00c54a760f585e904454a6e417876ea5332dfc5aa8af525270484087528d846208dc577521184da09a45ef46ff8d9a06ec1a891d306b20d6c04c86ff015a028c9468b2900622dae09d805296d31d9c38dc82f0e351bfe8f386ff16d604ec5b44b6ba3ce046c006805316d308dc57346ff96d2046c00680cd00a6484437f876316d64a4c11b8adea5274a4c095812d16294a4e11b8aeb02f207625b4c11d027604e490886ff0ec62da45b5c23715d52da636581d903c205e42bf8b690afa16145b5521185561cb4046848d046e2c22383d1bf05561c0c366929525261c1c0dd91e7173a0d441ac8bb906b6026416181a118064a6408d811d02722d4c0bc9210a5331b2c00a8443252d1c1e381929316fa1c1c0d18bb8a52702b45dc47078e062df48df92950556023439887070e8a2ee4949812718414a4e9498110a52f18e460c5295891a3052949c0c1018e4a4a8cdc2f923360c5a3c9c8530f2532be2f185e9195d4a4e8fd8b9ca523025c1ac528f8d9610fc59f846319494a3605680a915d54a2e0d181a917314a261338b2ca50f30642f48ca28e4721043915285973a17a45d451318cf61b448988826a50746e43785281a372469a38ac71510a21bc293fc0b724fb00ec03b527b90821de293cc1a102f6023403192778e5a20fc3905275806201da939c6d724e2015409b8196a4e31b5c01880330335498e2489262a4df12242468ca28e1f1f04046870f0e6d49b6398808ca4d702341ef873124d320bc3dd5267989e49962f49260a4c71b2c8f7526187060f9292fc5e907bd49760098262a4b70b0c131523f891a313a381d1bf0e0648fa92cc03522b1495e05884830f0949560198052a48b124404d523fa456087416386d70d9a1b2c8e98359044e025c0cf81bf036e003c00b81ed0332110c91f9245177e2e8459b8be3185a3174629817b0a6a09ac46a5245a4aa18e41558bf517962eac65b80ad091e4914903811f16c5495636b81990d962ccc5ef8b9f177630dc61e826d02f614d446a523f8376087491f8b7e8e070b1c8e68702a4a71b5c36986cd06f60d42928d24d0119493e417874494b7196c52d524d8e8a20bc398524ba2da043a924c08d0e621c1c3a281148f0b023439a82db0e171c2c3c2524783da00ec1095241907e1d028f8c08d23c3478438b47038e06475616382268e071b5c36a82c723aa) (ReplayFast.packedGroup 6 0xdf41c1935297bf025c04a85df0bc22f7a929d36f02ae2e8419e9321185a0c4c0cf86d70daa4d946328bbf0dd631740de8b83024a4c3c0bb817902f62d6459b936d05322d320abc097012a19a40ab4b3d8e1e0f8a0abc15717ae0cf40ab870326421d040cf8bbb0c721e740468731105e1eec59e522186fa0e2498383dc967b1e7404b86cb0cb62f2c2218bc906fa0e241ef83ef178d055e36986d7067a025c04a86690e060ddc990936f0d961b3459e82d514a2284c1278c41173e30c4375815702a630f40de8b7f024a4c7259ec33d2642025c04a86690e061d0436986d706ee4dbc0cf8b3d0d9a1e14509865d26aa324259ec35d067a08f459e51dba4de32c42428cb897df32340de8b8697cf1cb4046495f86ba0c4c4af4b3da6da2faa3a0d371055230c219ec097012a19a419e43498626161c507433d869206ec19e848f891e0ad415b8c0c891f30a41598c90867b1d041a481bb067a0254366848f18522f5c6488ccd167a310413181ef0466300259ed36f1766067c8ed808d0e5e21043bc8755012e023c365831303d6094c13291df02b2057400380010a6a32e421f8443196211141c4927919422d241f792632442330a247c741067a123c6118b3d091a32aa59ecb3d187a067c04b86cb011a1cc441787bb0c7232dc2218cab06fa0e242f4936b19352cf604a86cd04c607bc1198bfc891f0d240dd848f167a2f9c3758c0c97cf025411b823317c52cf6247936f167a2de65ce82371741123e247874126de067c04b86cb16f22e745f392cd011a110c398928517520df41c4882f174e1eec9b54be7a6de2df699c823317352de61a481bb16f21bac5e24b79891e1d040cf808d167a1cb441f8721069206ec37580950d9a30c412f934704ca4d1459d4b738dd630c259ec48f0e82067c0468731105e1eec396883f0e420d240dd80970d962dcc21f8443088a0df45bc8389093e498c5be8be7167a2cfc0bd92a097cf3044598802302f6018a59ec5e907be01241f7927916792df65dc8bc9178e17a49b54b79812e1b2c1a481bb091e067c0468b7308860df4398882f0f762de45dc8bcd17920fd492f4b7986921b2c04b81bb091e067c0468b73087e1114396883f0fa61bac6438c830b0e0fd42524b738dd61dc631c8c848e83025405380a9013e02ac5eb8bbf16522f349a3926325522eea1a4d14b067b0cf40de937d172e196c0de833d16fa08dc5c1937d26de2dcc0df8b8704662de499c8b7f06261b3451b868f0d0e180a19ec33d0e821dc41a48be68f3b12345e4476f84ca097a1a4d36f173208cc11b82b3033e025c04a8bbf26024d7c0f5831306921e743cf882f10461dbc955822326222f5a5f3c33d178a0cf43a0808f012a08dc5e19349177d20a642388290cf51dc61ad8741067a1dc25d1c1eb06262ce613282528ee3023c04a823705ce2efa3a0c33d17711c1e36589b4867b0cf43a087710e0e48e460547078e820cf43b88097012a301c92986690e0d1dc69b782370ee22e845d1836926e91dc60cf8237024a029c063932f263a1d1c0bb817b10464dd4399877104662fbc1b48b3924fa2f9a3a0c33d024a029c9b7819f26ee08dc9bc8ba5188e031c997931d0e8205dc0bd883f253e2cec38b804d24fa00845f55379a6ee1a1c19e936f012e025434793790cd22ecc942860314014de60cf812505661b2c063932f263a1d14417879d0692054c4f75377a6de0cf4092819f012a2e7460680c7265e4ddc98e8745166205dc0bc882f16a61e745a6937918060abc9bfc31306914df604b937b812a19a29bcd34705064af46035377a6de2e7419e8125014e067c04a86cd02f6076498787690626208c601872704be09949a5c01d00c14c3e0639356a5bf025436681e503d64b7a94fc3e7261e321c94f8c81080a322a987c40b19154a7e9b78ba5018e0494053819f012e023c0888741107e1c843b1930f03b615fc25e844508d64a7c59d530f811e05e40bd8b5f167600e42358078a58b48043ab433d86b60494053936f033e023c04a833d26ea2e7499787410e8e20fc41187210e664b14046937717b6008411e8c0718160b849a58265261e2cc29bbd36f173a0d6c053808f012a0b4c603927d05c22cc41329345803a4c3a962d2c5184606fc606835d268a301a9bad36f011e025411b937505ce2e829bac19f046e0494053932f0e8e208c399877126ba08cc5f753118bbe19b2987c17b00c1470e620933918012fbe0cf8097012a2f8c0f582ad011a088c91f85df17bf19b4632433d86b60cf436b936f033204940cf91c3265e08cc11b8745105e1d5c0638177012a2fbc0ad81590a6a2f7c5f18c5d049206fc99e4bdf812a4d1c9878bfd17be06fc9ac8beaa3874dbc04a82370466470a5f7c125033e2fbc64ac8230e8e044a5f7c125014e1c7464a8beea3874c445d04c958e661b5c9b78199014e067c04b80950d961b3401191c3087e498c23380751926325412f847f18660ab404651c3804202545fa823723852fbe36b936f0332065c04a8045009a08dc1198bef17ea470e9878c5297df00e404b86cb087e110c2338bef00ea470a19ec6d726de06640bb8125014e067c04b86cb173a031c99787410e8e1d1441f8823105e1c5c399875702b2056c19e8c19087e498c2338c15183a30441fa93738046013219ec19f0a6a308c0df8c0d067a))) (q (ReplayFast.packedGroup 6 0x44c296ed287146d0b3697a82cd25ba32e49e1c49b27794b7660882af03560234398882f0f761cbc420875524a64f5c16493c2859b4f4c9e68c11055e06ac0468731105e1eec39788410eaa092419d92f524a64f4496293cf059a4b741f253d798220abc0d5808d0e6220bc3dd872f10821d5497a925327a24f3a9e9d2f527a6332c65c53d398220abc0d5808d0e6220bc3dd872f10821d5497a925327a24f3c15f93c2a79f4b141ee83e507f2177c3368cc8a58b124c24d8cc2982306ac97a86cb0d9a4b1424b8443002e30449e3932126ea098c15c93b3091a48ca9e3c6cb092e110c1c481570afa10fc19d81490dae1b4c61a8c33091a11fc1f78c411872498c9bb84b31666066415f8bbb06ee05ec616835d12013046365849708860e241be801706761b349e3932126ea098c24782b9011a1cc441787bb24664ecc1ee83e507de17a460853c78d96125c221837d186a4f4c3dd882f0e620234151937724794b1697a92c523b64f1c15b81ab011a1cc441787bb279e4c8461b8c3527ab4c841c193d387ba0fe461d53d187ea0f729e7d3c7056e06ac9e48b2d27660adc0d593afa75e4f3660c823718a54ebe0468731105e1eec1c193ab275e0f729e5c6cd04c607bc95e53af87f230829d5c383011a1cc441787bb275d2cb604686cd05724ce49a3825f04c609940f28b2d2756328a9d6c0bd0b3d4eae39788410e021cb441f872117e62cfc01093ac965b023439788410e021cb441f8721165a00841198c1916620e0c9d54b2d8e5e2104380872d107e1c845fa8b2d070600749d5d3ab00c14f2615b81ab011a1cc441787bb186e300c9328c34a78f4bd49628cb923b63104990833b091e06ac0468731105e1eec65893c587064f0e1ee93c187f233229dfcc41264230a411991c2a58b126c96293bd859219a2962cccb276e4b149dd8ca3186a11f49b68ca4a777121423f8c3726da32ca9dbc2a90566301a962cccb03560234398882f0f764b149d9cc15263b08dc62752c589364da41c183e507ba177c1fc866d058a30ea665c49b2685326e06392488013326c0d583130011326e04f80ab2589002666682b1276632ac246808d0e6220bc3dd93b7263a317432d808d0e6220bc3dd872f10821de41ef8243047a00241bf8ccb17fa094c64d81ed0ba2010c1328216a63b4ecc6668cab091a0ac4046872d107e1cc441787bb276e1f4c0ab82bb273632fc9dd931d271d4eee365837d2773110422284a6a76f3334655848d18464ed62f483e2a7671b2c65583ef07ea326c89f8cbea68f0ae49a353b1905e1eec93253af8bd20f929d6d39700c210a49d5c15100154e9613493a4a7530234396883f0fa61cc441787bb274f1b2c1fa84a7088a0f741be8440a74b4d7c9cb53a3a7362f32972d2e518154e86641835506d231ba9cfc389273b02d423c539b89224e6605e809a992346fc6485233a46630a29cbc01d00c94e5604982e6a7271c6c3bd539188fa0e0c9c7c3f507bd4e360ab91fca717177c33253898fa6129a9c3cb41053a4e16134895ea7070fd41f15381800e0f729bcc2cb06b14dde24c8668a6eb1b341628263002e1b2c24c8442a6df0a8c334536d892a4dae1628668a6d31b3461b9321058a098c60c81ef26cb08cc5fa52c5968a498c65f529f9692498c661433d987a2ccc61c853524c630da0abc157014e027c59480ab179a498c5e5833d26422eec9be8c818c722f5a0abd36f1902055c5d441c18626057a0abc1c1258a4df4640809702ae2ce66588bc923b6120c0bd928e82af4a7c19e8c81038206fc9b28157033e023439788410ef22ce291cd239185d2ce6641831316714cd65eb8c9123be0c4c132815f000a094a39bc73701194b160de81bf19020cf4990819f17922e2499a80c7024a4b129b2d365055e320a9b2d32118694cd65c48c351906031c99a52a9905e1c125a6d23d25512ce60bb8bc902f205ec5b08b3f24fa2d3459c8bf2a53f0cf49908c811869070694f815726de070491c8c8118dd4a7e64081bb26fa32ac641914f8dd632c2640d29f26fa0cf4990914f037e32028a7d14f22954aa661882b11921453e94f937d067a4c840dd8c81986232443b8833d2642453c0cf929f26fa324461882b1011a025c04a86cb08864aa41c48c80a6bf111421f5353807a01da59cc1e916714d260928110a61f07a41358252a6030334084529f867a4c848a7819f26fa48f40468731105e1d1494f930118814a7e9be929f261e0cf4990914f033e48f4046872f10821de4189935304a609949a45353867a02540f28226a693055c9a2c08f012a0b9298ec5df04594c3e19e932126de4c1e9668bb2a6030cf49908bbb26de2e7c0cf86eb187a06f45bf8125265d48f6157923ca53f025c3658443002e4a7a954c731105e1eec1be801707de4da41ef529f867a49be04a8226a29f4df419e932126de067c246848b08fe476c5d98c41237e33346619263192206f45a4831317ae2e5c0bd8125261d31862c3914e97bf1c6c3eb4157867a4dbc0cf8097012a055c5d08bdf188e06ec0df8703177e2e0c62e866d26ca049406385df18c2313c1fd848b022245bc1f14bdf82ae025c04a8bdf247e19a463248f382f623ca5efc15717be313a929c313000e10c40af4bdf867a4c840ab8c2d055e067c0468731105e1eec04b86cb24a631841fd8bdf07be) (q (ReplayFast.packedGroup 6 0x6ac1fa847f02a21b2c1ee83e306fa000c0038441009a057c0ad8445062612949df81cd0bd22ee23e0c499035602641fa847f0d9a1bfc04682af05664da46018383268e097c1ee8b3104ca1f042259313272d1bfe3978731108220bc3aa87bb07ba0b360d58151000e0e0c0af831326d105460ab92f502a20b3404e80a7015202ac5e28bbf057a2f3421cc49301350b3697a82cd281a322c16392cb0e050b3621c82cd191650343438691182a2f24627850703421bfc637540d9916502e0ab86cd28130af41ac42cd859a054464892b91915501e95c8c90a6df1b2c8a4857c991710e40a88c8288730b340a8843926de4ef46488703091a311c6458bc505560fe40d08131280b02343968731107e20bc38b87bb280701349fdc00307b94dbe21c82cd02a24dbc648848d27ee48e43dd882f0e6202340d08bbf046e2ee29e6c5e9146d4dbe166815128060b3421c93fb26de4f3424292f50d96055c2be815102921b5c36a866905960b146438c47190a30c4931843f16760a740cc8bc5096605ec13488d2a79b0b340a893cd28070fe495c8c8aa79b10e41669403011a1cc441787bb07ba0df41c193fd2799500e0a881a10cd20b2c5e253fb8d964bd40ab82cd0afa15fc0a8847f07ea4fec9de8c9109561f5c41787bb2803196c1f153fb87ea10e436592f502ae0b342be857f02a24ffc648865b27f54ffe33482cb27f330349d6c237188d10e636592f502ae0b342be93ad08714f9636681a106b22f129d6c1570da64eb49f353a3816a4f9a9ccc5df27f110e6166815102ae4d0c648848d08724e649fb87bb105e1cc404681a127ca2f2c5e282bd27454f960a882cd26863244246815708724e649fb87bb105e1cc4046814d03421edc41f8721084a4f94912801d085a018a9fbc48d27ee0df41c193fd250e32d41f153fd8d96110a9ccc2a3056a4e6460e53f7891a0f741f283f90bd2308221cc151059a4d0c648848d0d964bd40ab857d0afe0fd49fb843927fe17a49fe82b1011a06845dc53ff859a4bd436581570afa15fc0a8934319220fd49fd53fd8d961b3494385e90886300c00b9322a7f712349fcd3a107c510e624686cb0e5a1cc441f882f0fa61eec25283dd07c611141be8439250d4fde1fa8151059a4d0c648848d0d964bd40ab857d0afe0e0c1ee93a18f6e20fc3e984aa859b054497a849b059a320c9d093f5989e1c0c9f4c23718294e860ab80990d9a05449d082cd82a24bd424d8493059a321c9f48c570e064fce11b8c1ca7d3055c04c86cd02a24bd424982cd190e0d541b48c74859b054497a849b1922125c16693e927e61c0c3b853f3a5ea126c9f4815119220b3424b863927994fc604693ef8e6220bc3dd93ed87ea4fae1c183dca7d3054497a82cd092e02640ab86cd27d232141aa836918e14fa697a849b02a24f4631c8c90859b4bd424d8151059a4f44990870318614f4697a849b059a0544648849708f61a3c3438603275e055432d8a378d9a28da9d7d3af24730aac15a8c06985f30b4596c23718050b360a882cd264248e461842cd82a24bd424d8c91092e124c23d868f0d0e180c16692dd185e2cb49a38c03056a4994956870e965b2cb40d08b28985f1b5402e844b08ea30ba96ec6cd25b930be366865b14390b360a8847b0132055c366815502a64f441668b2d268e30c41aa8369185d2cb60a892f50936324424b847b16662cb459853d182a24bd424d8c91092e11ec61b8c19165b0ad459642cd803a0e0c22580630e4a20bc3dd93d082a3054405382cd17914a7e2498ca4859b0544053809f01562ca40548bbf244a0c4c04e8157008a1b2c34786870d9a0b349f3934327ca4a7c3019263087e307423385e91932107450c53e78576026a166d2f5092e0b329f2d34327c732045e5531d996618e4661522597764d1c5944c1196864d1c61c48f398824d1c5a442cd82a202ac04f80a925ea124c9628cb318ae2d0c9a386391871054697a8c1106260b3424b815111e648949de865d19614a3e24193bd1961489697a8497182a48949a1931ca44b125c0a486d70d9a32c4241928f00ba2ce40cc88fc91e7054497a82cd092e304418982af091a11fc47993bd19431b2c24b84430712055c2be843f06261b349a18ca10966326450d4ca1983a08dc62b48f38d964bd424b84430712055c2be843f02921b5c3668ca1244a4a7c66183ef09662f5c0cc88f282a31b2c97a8157059a125c2be857f08860e241be843f088a304415781ab011a1cb4398883f105e1c843e987bb27c6324c0118151182a4a84627939d251e09a4032539d88021292950c6cb08860e2421f86d505764e6c9ce809a82a30b3436592f5092e110c1c481570afa10fc222837d18220abc0d5808d0e5a20fc3e98731105e1eec9f18c9300461cbc42087010e4215fc0f5800b02a24a84654840b09494f8e1ee8c9987f20fbc64c42cd859a4f84651842f05994f86242847f23b632cc96782bf05924f329efc23718314f665b481e0859b304416693d927bb18e465153d9859a4bd48998cb1277a4f629edc2bb0cd14f6697a8c1519624c7415f93d8993706ac64d53d9a26619a46585133893632c2166cc11055e06ac0468731105e1eec397884106264bd42b282cd0c7232d41c283dc996b0fe465a43858eaa001c1c281590aae18c489953d78126026417253d38dce) (ReplayFast.packedGroup 6 0xb323e0c009188e30b49ba87c08dff002465a93210dfe1c0c3e481ab1952324461884970ee11f260048cb526421bfc3818b4d07ea0234398882f0f761f248fe8313280232428fec1510d961b3451647c998623104375865b187a4e4424b8c368dff02640ab86cd093647f404c81570d9a0d6424c80090f924dc40468731105e1eec1fa86ff27d632123e4c499196a4c841fa87c8996b05443478687196a180c94f92dd83563244950c6cb0cb62b1294fc09902ae1b341ac8009196a48e494f8249011a1a1c347860302a24a84989823718463034614849706264fbc96e53138d0e1a3c30186cb0d9a301c99e8c650bd228aa950c009254208dc60686eb18514a8662386eb18c948e6247923924594a7e00480990d9a32d46178263002e02343968731107e20bc3e987bb253e4ebc9e28cb8a53f0fd436593b8996b02640ab86cd093632d48fec359195132d68fe8cb48f6f1c5c41f87b707b947f60ab809923f932d624c800927f21f061fa8009276e1f023e4c009185a30c415487c18dfe0232004c1570f820aec004847b0f9232d43349363229f2ce46554cb58f9211ec15d848519264e6c9a191da99274a8465947c988f611fc23e92a1194500263e082bb02ae324c3e082bb02ae1b341ac80090f921f0415d81c10cd2453a0e0d29f0382320c3758caa838332c424a8ca480131f0415d81570d9a0d643e487c105764c840ab93a10cd22d340468731105e1eec9ea93c1038200249509313196a0e0c31c93cea7831f0415d87c9274219a40ab86eb013602f466153a18f921f0499093c127b62d3404693a1190e124c64653a18f924f6c3e09321274200242498497258a18e465953db8936125465f53d59862321c648939b0ee14f062b292f48f931f0415d81570f92324e0d593e48f931f243e08157057647f23e4c7c90f82324c9de914fa642055c65892a127ba30d2649c7c90f824c840ab83f519262d3404681c11862324431c92a119090706398882f0f761cbc42087550f8205440ab92a107ba4c4c00381c08013333461e80090c7232da649d3db0f8109462b2825118c11f263e082bb02ae1b341ac87c919061f0499087c902a21b2c3668ba3986a0c4c51647c997461f040a883f5229e06ac6548c91092e32141c1941319261f228a7c7c126422e8c5a6914ea7434c8461e849726271cc441787bb26424f5461b514f87ea1f040468731192720bc3dd82bb045a177c1f14ba38f824c840a8849b093232a46498c83186a32ac6518313055e023431a863b0dd21cbc42087550f8e05740af9253174610ca654c1ab035a3232128c49f0da6161c2ce82509927126424d87c1264232a4649808d178a0abc5dd4ca9893e1f0499081510da61674649808d04a2161c64682af1879094636586cd145209441a28c3099271f0415d938b059b1cc441787bb0e5e21043aa9391271e0b3464247c182ae1b34a0487c097e7161c55e4a1782ae0af4366835506d22f0a3e0ca1702a21f049a18c8319223034365868f0d0e50423e0c7c1142e321c60681510d961a3c34384951906180c9d08c90942f1f045f9847b229e4d0c50b8b398d9611ec0ab857d02a2052436b91db194a10fc931913f096606646498b391952101448a4a178d9611ec0ab857d02a20524366848d23b6330c21f939b227e12cc15c8c9926aa285a8a7d31326c63334246914ea62711ec9a14bf383561f0497a94152686123c0468731105e1eec98993f7182a4bd43e094150356055c9a1848f011a1cc441787bb26264fdc396883f0ec61b2c2be857f179232a409881db046605dc0bd8bf324fa2cfa989ccb127824c4aa0ac1510d961a3c343849309364b1494f8c1d2823180c9d053ed817a4f229d0c5e915894cd699a815c9747158c06580c922611f069f68ba3181a1f040ab86cb282215f49a1857f19060fd49d09364a823054424d84971906324464285e907064e44a09940f8f72503642087c697472e8c9f6c47b08fe120c9a18cb097471f0424f81570d961b4c5d192e6a7930ae404d536587ea4c4a5d1c1ab0f82126c24b848f011a1cc441787bb174630549f68c18974706ac046872f10821f1c3bc872d107e1c8424b809902a21b349b283f52266328c5d184330c72000ca0753658356023439788410f8e1de43aa849b092e05449b28ca317465034219536583560234398882f0f761cbc420875502a24d9418993bfa702057a9b2c1ab011a1cc441787bb277e4f242f4933927224d923e0c7c1190650443e09343229d50463e09411190511262249130a82718e42198c3108964d1c59d54118f820544a08914fa29e32aaa08c1ab08f60264366849919463054159808d0e5a1cbc41f88410e421d543bc87c7174610cc0019253281f30d49a3825f167e09940324ba38566024c22284470896324c59f9347007a30d45d1807aa81b06ac9298c3504664ce45f947c188fe0fd43e09343091e503c64681ad2819503e3e09343091e0fd423f81ab281b0234398882f0f764c4a9b4cc03268e2cc2989c3dd07c60df41c193fd250e32e23e0c3f508fe1f046468c0d035a4c4c648848f0bd22cf2989c09908fe054424c8c8507064c4c9c59390a6271ee43dd8841105e1f1c3988433011a112c1568c8b96764d1c61847c188fe127c0d587c1091e12740468731105e1eec39788410eaa1cb441f87d30e2e)))) (q (q (ReplayFast.packedGroup 6 0x2e5c65ad29316e12cee055847b0132054465c8c1916762e2c5b181eb0242492a5f1cc410bd2300a5edc6eb18812e26055847b00122ecc15b8b8926424b3424b863527512e260048bb3173a2f6c966849717112f6e0048b7c971300245d986eb175d057600481570dae1b2c36682bf25e232640ae8ba5190e482c0ba80cf17c600249718ba50d961b340ab8175019e2d7c09092d508f612646428c8307062f6a0aec2bf0cd24bc400486870d22126c5c4815d187f30fc5d64b898012126c31a847b25e2326415f81570d961b345a18ba9055e2d868f38175011a2e2406080cf0e622d84417812123fd0576004849b09321a1c348815d175630fe8f3850a82bb30fc9908009093618d423d92f119320afc0ab86cb0d9a05748f381750026030406782290bbe4e440a887bd055e208c5bf8b550e8e4a4a0aecc3f2642002424d863508f64bc464c82bf173e0abc0ae4c3f8012126c31a849908f64bc464c81570d961b3465a8c1917560acc61f4cb58012126c31a847b057e055c36586cd196a05d40098263229e0abc8fec2b31805453e1c183f525e2326490f4cb58012126c31a847b25e2326415f8b9d05660572650d20b02ea033c5f1cbe30135326605380ab17992d969498b64992705d400992fe987f479c0ba8b8b182303049244be3816a06725edc3f517471edc0264b93a4461c5a3e4c00902ae1b2c3668ba50f9230c25a1c00902ae1b2c3668ba90f9230d259dc00902ae1b2c3668bab186e1f2692e81748c6b06bc0d98b9323ce2eba0aed38b02a31c3c9c8400982ae0544004809d015202ac0ae87c918ae18d450bc2cb25911f260ae8009014e285a3b8c771192105765a1815702a20024054809f015605743e48ba3167632449318770974747f45a1c0090152029c5df8009013e029c91247c98d961a3c34386cd18ae321c6618c1106261bac65f86390cb632cc51584971926180a0aec15d092a4d0c00487c78152029c5df415d801202ac054809d02ae315c15f80cb8136032624d92f48013002406580c902ba46fc38182cd046e4a520aec0c9019611ec95c40c9819600240a886d70d961b4c366815d0f8e0b3406483130cba0ddc5eb844986ba2832064c0cb0f8e4d8c0648c91089232323e3c0cb0f8e0b2495747c78f8e1f2464147c796861f1c0ae80cb08f605440a481570dae1b2c242848b17463234642857d178a498c89f843f0966066459d8c9902f624525d1c0cb09161214064800902a20c4c5d18ca127c12e8e12486d70d961b543668cb724c60a745a2826912c12d0e0ae80c9190e3294065847b277a0324242848b1966328465f47c780121f1c6234707a6c21c1a0aec0cb019200240ae9363059a2624246914e96730d74383498998824c8411b8c288893123459c42cda47e31920aec0cb02ba30c461a848b27764f1c61e415d88f64daa065c009059a05742248703019511260ae82cb271905764c4815d019218ec166800908924c843a0808d0e5a20fc39086cb1686321c6488639190a498c24893a516752d0e8fe8988965b196c1f2498988924c8461887c980121f1e0a886ff8dae1b4c9b083770e0d0576064863b059a002422493210e82023439788410ef21d5416486ff02ba321c24a866d0bea090c647415d859203240a8831302be057400280c502ee094c132826904ce4b3c5b28b4317f24ef401f809300ed1bfe16493211872125433685f5048630fa374d2971851112622486e91829112622482cd0dfe1f24343868f0c0600240a886cb0d9a28ac32d92328f8302dc03b46ff889218ec247808d0e6220bc3dd82cd0dd230a460193f701324f2a374c23705991126224863b835606845e244498c7611240049371059a0544046872f10821d543bc8237181a0c4c0af815d000a05dc129826504d2099c598927f17b518ee166844926da2cb2224c2cd01924fca166c0c90012054462b82cd089218d66278703180e319436b86cb0d1e1a1c36a86cd0bd2180c51582330c6a092431c824f18a62624931829c8c6b30b41618be288930b3419d80c90012315c32c8495280d0b360048c4f0012311c0d5844918ca0adc0468731105e1eec064863526420b3231acc6518ae32d424993f6889300246278009188e06ac0648c5726da0b3661687c107f2316a064c009019211ec23f928f189e11fc9f440cb846e4b92064c2cd001203249fa82cd02a21b2c366922d26422e8c64140c982ae1b349bc82cd0012054437f922d26424ef43a0849b093232a46518cab190630d404683130e5e210431a863b0dd21d543e3925302be10cc06580c9089148b6166800927651bfe0048c4e859b00240a8868f0d0e0b3437f8703245a180c95046ff859a1bfc1fa815102ae1b2c94f81ab195232442be92a10afe4e6294fc2cd253e4c845a686ff07ea1b2c046872d107e1f4c96e8c91186218e4253935f19094b76166929f26422d34046872d107e1f4c37f83f502ae4b748fec31323f94b763658c4109561bac2bf857d18794a7e16686ff02a21a3c343848f0c064a7c96e808ca53f1cc441787bb26c932d66238c650dd63172166c6ff2572002437f93bd059a06ac9ff42cd87ea0b343e091fd0f930c4c11b8c0c8f8300249b8808d0e6220bc3dd872f10821d541248151267a4efa166c0090f820b349db82a718190b363e086ff011a2cb49ba82c52622) (q (ReplayFast.packedGroup 6 0x1b346148cb1199233441fb85e71456286421684b314390e1631c86870d1e180c05c86d31962333429a8b55169a07062ce849d1985057606587c7131211ec049815d0d961a3c34386cd03821594249860316c2321460c8ca30e8e32e418985e9011a28ac3978731108220bc1c287bb07be0f9c6388b638276016a5b0c7c7019626240e0849302ba4f4423d809306264c745b0863917ae02bc046872f10821d543bc933496c30c4c31c847b012630a45eb81eb015e023439788410eaa1de41298265085a477c0ac8001018a49e45b88b49007204dc952449d8d961b3418986eb1452161c5eb41c181261a3c3438603093a127c5a681c1190a32dc5afc6eb197107060e08b598c7233320e0c6870d1e180c29a81c127a22d5636586cd06261bac5158c290bce33425a6c4190c4e471c02b498980122c34450c639163d1f1e06493428e8f32cc0578bca8e8b002457580af16210d1e5b98c40819730dc0658c410912002457a80b902ba1b5c3658bbb068e1d1404680a1015e2ccc61c80310e8e2dcc61e857d096601e40cb8773826e014a3a3c03122a91d1662084890e6220bc3dd8c3507062f8c1f24347977630dc620848902ba0d1c04680af1872124c5b98c3c868f31042448731105e1eec5b98c3d186a124c1c18be318720f7c1f88c3a81970afc0048af50172032a0aec15d055e0ab4606415da3fa30c20abc53502a3161c2b64009801205440ab924282a305440ab86cb0d9a05740ba8015088602641a341518012055c366923102a200241a382c305962d0c8df8c2f0c724f7a1a3c6cd02ae0d64004415d8ee60546a0580098012055c36586cd02a205745d292e323ce05d43e38013002a03040678347190a110c2208c83013211ec24c8491092e11141318b4d191a06c43a2808c868f00240ae8ba50d961b340ab817500260d1c6069321186218e48898c908dd31214641434782a24eb40aec151001205743a393210e82200c1a381a506a6479c5cc43478d9600240ab86870d9a1a441a386e917510d1e36581570d0e1b343488989068e22823a2c72d0e6220fc41787d30e8a2d545b28b8c96ab0fd425348a1801222824c4c00923ce22865d08bb301521234046872d0e6220fc41787d30f76228491093fc914300245d9848d174202a424893a71759200e24c93bc8e8f05440ae86cb02ae1a1c36686910ee61ba68f3834782ea005422184970a1505760ae86e926422d848f391ff02ba1ba49908b610d961b340ab8175019e03040a887c723ce48f41a3874719622e2c5b1812124061974046474782ba1ba49908b610d961b340ab8175019e03040a887c723ce2d0c91e80450dae1b4c59d8747011a12242178b7102420ddc5eb813f06ba22823a3d32116a91ba61a386e923ce200c0a883470e8e4f7c627474782ba123c0a883470dd21d1c1248b59059a12244c44b59a5ae099436586cd02ae05d406780c1241605dc3e391e7011a1cb4398883f105e1c843a28b59046e4b4c0308b3105064af25accb8325262d623a3c74719610d1e0ae8151068e4c845b091e70f8e47fc91e8b5e96f30d740ec4b5f96c21b2c366815702ea033c06091e723b62d7c0468b558e6220bc3a28b3b16aa18e465a4b55a5262d5259dcb3b172d2d7e5c5914f16c52d0e6298c2d0c7231921a3c15102ba123c98286870d1e180c8ed800917662eac5ce85e916860d1c51b4b4380122e8405493aa900706bc0d28b748f9302dc0ce415da60a05749de81510ee700245bc4741a6e21d04616415d82a2126c9818009093618d424a8c9908f62e845d58bad17520aa49f841518012055c36586cd02ba05445d292e3192205d496a8015019e2d7c0908773056218e46428443190611ec24884971932321c64683f5036247823b9c1510f920ae4618415182ba055c36586d502a21dcc99082bb17122df45b0849f087e110c9cf93e68ee7054400481570d961b343b9880308862ea400a817490071dcc0ae848f02a2055c3748b89057232c49ee91e7186e2dfc0d787478d961b340ab8175019e03048f384890c722d545bf8121021e1d1c4118733011a029c5dd477382ba123c0a8800902ae1b2c3668b430886005c00a837d236e2ecc5ce9285091a0f943df88030ee64c8c004929d173d2d0e0ae86870d222d0c8f3850697131b5c36586cd19412d86004930682a305445b0809902ba4c845be86cb0d9a055c6494b7d8012055c5d68bb327364b325b0c15116c2026400481570d961b3424992c5092e2eb465981750c72004c1318c3896c31a1c0a880990012055c3488b61273630fa5b0c0090c6a0574247809902ae1b2c3668b4323ce05d400980c1019e098c5c480a727c62f6c61e4b4380122ecc5ce8b7d259905460ab86cb0d9a05445a18c930dd12d0e0048151168618d40ae848f16c12d0e04c9133092e4f745a14b61815611ec0ab86cb0d9a2d84374514f824248125c4c47b17120234398882f0e8a453c31c8b8b25262d8a5c4c47b008a023492692988dd300245d44151813205740ab86cb0d9a2e248f381750026033c131923d0dd208a42ef9225092e47fc1fa80ab08f605445c58b63003e04848f0522582ba4c0c5c446e98d9a0264365815702ea004c13180cf0182479c98184970dd247fe0d78b9717162cee31c8b7e8dd348f4055847b16762f8c0468731105e1d1437485e9229f) (ReplayFast.packedGroup 6 0x32e9be80c9019630dc1898009161a314c36b86cb0da60ddc5e5835d067a02cc0188779093615f42cf80570e8f1a3c34384190e8d1de636586cd141a1b4c65b85670b36283a19ecc3718a61b5c36a86cd270d032e065849501924edc0d580090dae1b2c36986cd06ee0cf45798c03180e2ee405d831306ba02b4506842d085e14d4504808d18461cb42be883f0afe12cc3b181df03c205e40bd811d16a62cc401c8054867b1b4c36b80c906ee032c24a93b70d960cf42be857f11d602dc3cf831312c228640188707143a2f44217877905b21b342168a0908d612cc5e38a0707d62f223bcc1eb062606ac0468c9b0e5e1cc45ba8841105e1d543bc87bb127a2f2250ec6cd06ba10b450484b300ad286600486cb0d9a2bac58a835d141a10b4504846b09662c1450383eb1611258606480cb067a4edc36986d706ee1254365857d0afe23ac3cf8313016e002457c8bbf18b600c4383842f12c228640e981cf188a4d644508b8294331b342168a0908d612cc6258a0707d6313a4b0c00915f207ac18981ab011a326c39787311706210441787550ef21eec627893da4a6094c1ee826507ce49cc93a479f8d9612542be857f0da61b5c1bb93b70d9a30b45dd8c3b06ba02b4383879f085a282423584b3186a30cc1f58a068f3f06ac0a9879f03bd23ae0d586d70daa0a740cc893d062607ac4b088eb14322ca413480a304a610bc9444a1994320c4c47586d703321b54366835d015a257c4788269242210b42178b4b006a282464d8477164a04dc8a04a1980121b34575938515b5258618986cd177e2cdc0bd88da927b06ac3658c2d16662eec0bd80a306ba24d60ef89070f3f1da421792f68dff1ccc046433d8da61b5c0648377276e06ac3b8833d126a1bfc29a8bd306ba02b4217808d0e66208c3cf937e926b3174479c5350e0d0cf602e86d30dae0ddc24f8c2d17760cf459c48a182764a923b8c6d70daa1b3414e81990ee20c4c45088eb0a6a2f4c9c28b4491d71b2c3668a0d12c20d741348b2891431b2c3668bbf166e31740bd853511f11dc63658c2d16662eec61e817b06ba14d4483444980121b2c3668af515f22bac8a2831308911d1e2ff866281971b2c36980cb25e9127624e8c57179a32fc056935a893b11f404680b1015e2efa1c2c6d30b3a1b2c6168bbb187a30e41a3c35d0a6a161c52640cb89364b9a064c6cd019202540cf80cb174a2eac5ce82b326fa4c1c5d99339268e097c131848917362c9c132800f004e0d1c1a980a117310d1e0048ae7089a112c5d391431759070629a86eb0381032e06480972686476c0658c85181a324464192df070617a41a38b87018e18e46188c8b26722fac013893c868f303404b93431922320c2f486870d1e180c36b86cb021a2fbc5e285350c7230c4645934702f6066449a40cb8d0e032404b93430d1e180c1a380cb0192025c9a186870d1e180c04786d7070a12749a3819900121dc43a38c1515e617845a68c268e8f1dc43a38b4d195d1dc636586cd135627b40a988ea8e8f00245848adb15d617a40bd88ea870b1a1c347860300121b5c36586cd163e30a46588b4d19a2179c4d589ed26aa054c9a3819911d5032e34380c9012e4d0c347860301960d1e65c92871401032e06480972686123c0cf80cb068e4d1c1c2849d8c721272373c0090dce2bd21c2d1db172e330c5eb80c7015e49221a3c6870d1e180c8ed86d508ea0d1c36a847514550d1e3668cc316921d1c22583131341032e06480972686123c8ed80950dae1b4c36681bd14320e141a3933904c61dc41ba87070a6a2ff465f8bd3268e032c5a24347868e30f23a3ccc311e6470c5eb80cb8896029401392788193032c15c80090e8e2b9c05c809b01922ecc5ce8bab174a4d1c34786870daa180c5d485e9143a11d43758493175d1d1e06582490e8e322c99c8beb004e303406492d91922321436682b904c6079464183830bd222845c380c7127b002c38088410f724982450cc0d0192324464185e90d0e1a3c30180091602032c1248c8b190a1b3415c826300264d1c36b86d525ea10e408d8475190e04dc225819b169624823b8c0b90ee11d1e0d580c9091e032c15c934723b61d1c49e843911422e2c6598b41014a326a450c6d5268e11d415c86cd04be099413186870d1e180c0f28249114228ae32d8a1d8d9627b421689d691432e5c66188f3238632c406388a0927b06ac34386910e8e142a188c31127a51d1e34380c90d1e180c8ed86cd01960ae4131801304be09949a3933904921b5c36a92f5087211d43a380b90ee2026c08d81370aea066c5a58c7f127a4da46108c1d1772162c48e844b18e124f66378bc318ea31e42f4858b127910e605e84389433002458f86eb162d032606580c9057219a2450c383004e112c05280650f8f002c95487248e8f00243a38b0c8ee3003c5b5474780122bcc5888aef15b60acc013844b014a0d4e93b80648197032c1a99307035618d664293d118610d4e1a98ba5199618d21a9cccb1951032e06583528dcf0024450449d98821b2c34786870d9a30d43018be3135627b40aec3110a6e14c437386370c5e44c2065c0cb0f8e4c1c0ae849c8383333436981c0893b26243b886870d1e180c189849d1832328c9e68cb8893b0c4c343868f0c0602e436586d3070a15f42cf8b4d0c721a1c34786030d96))) (q (ReplayFast.packedGroup 6 0x2c023b8c00916351dbe32886e48eab04c40ed4753818a05e40ac4747904a1e02399c65505311cc601888a08e5f1be419991268e5b06ac374931903b11c1e048866a8dd306ac997437985520b6a1b8c3790dba0dc2373c08d057a475a31ac7a10f9514de01a917e870b00cc3b94347907e1d4a19ec0a304da009c030410f8186047c0874261853e08be05a82e68197002457e408da60a0232064c20b22590236064932101962eac9838ba9090a0e0c1309321174a2e640d28ba9173e0abc5d080ad011a1cc441787bb05920cf40f6822e867b2e841648b9b0cca08fc2fa8bb0838307b4889415d8576055e2fa86648197032499082610196321461893d105924b3c3748bc50342311c05693210e82023439988231002321c9de849b02ae3232065c6d30dae09841bb80c926421b340658c53179630dc1ae872c8197032413086d30dae0ddc1a380cb02ba0704189833d070a0d1c189833d01764c8436b867f0d1e1a1c36a8691254a450c02b84190baa112414c9275032e127609b8506889307b410c43858dae4c8436a829d017619fc347914300ae10642ea83850c721b5c36a829d0d9a31945eb921112bd0e160f6821683834c843a08c41264230d424481ab185a2eec056808d0e6220bc3dd83831659057606482610da61b5c1bb83472642032c0ae8313067a07041c286cb0da6023c04992e6870b4c8436986d706ee0574343869100a6141c09d863918fd057636586cd185a31045dd835d14a2057450941c1870a07041898c5d17a60d743bc40cb81920b2496780ca867b1b2c36a86cd006600c49388037169611dc47c842d11e9094608c85068197032416482610da61b5c1bb834703564c843a093bd0126025c24d8771070a0cf4018849d0e5e1cc4420882f0eaa1eec9298665264206ac2ef80cb07ce015a065c0cb07be32ac6528bc90a6a02c41284347a64211249e186e684c309840048b0d068e0322188c1bd0a0d0986064826106220d1e05c82bb26421b5c34386d30daa1a4417382e506ea4bbc91b829e8623002458f800926420d1a130d2f501920aec96540cb890a11f465240c9819603245d28ba10dae1b4c1bb8b9906ba26f20a8c0372281032e06580c9190a054418886351922002458085370c7209846184635988e303411c8c8e8a6f311c6068c910d9a14dc31a826303de4baa31ac09501324dba188cc8500122c046468535062218d41308c910d1e1a1c2fd92a084c302ec36b86d50d9a106492c8057001e00c415082608a6f18e46184311991a2f1436586d3190e16745f94151988e30340048b0102a20c443838009160202ec29b466d858a19b2383c49b0e8d18de01a80568a6f0024580823100ae00d45f5431189364dec9b74151991a14d40a8936d1862002458080bb188e1b5c36586d50d9a28b4127898b053208e492c8c8e82a32f140d08c47015a0a9c6468487011a1ccc41188010a6a054464340cb819603249db81ab0dae1b4c36683770c6e02541888c5319722f2c1ae80ad133a0c4c32e8c370ede1e12188c637012a1b4c36b80c906ee032c36692f5037a1e7412f879f05060c445dc8bbf04622eda188c53706ba0c4449a8c288a6f1b3463283110a630cfc4d643118e0e14c429b86cd06211e7636986d706ee4edc5a1879d19022eea3cec707015a10bc64d8b3a8ef31b2c3668a0d0a6a2d6231bc6d30192032c9db81ab00121b2c31b8b0d1832314c65c8bcb06ba02b43bc8b5f196e1e7402e8a090afa167c4b0876910461ccc951808c8f3b314c5e580ad0d962d043cf817b013215f432e857f25f11de66298bcb06ba1b4c36b83770d9a30dc396c313142518de36986d701920ddc065877911d623cc3ce872d1786002457580310d0e1a444508506862318dc317831113391cb69db835d0e5a30a434786870c06296a396c0ad06ba06ac36586d3127a1224046872d107e1d8c5038a090afa25842cf4a098d9a0264249825f04ca0a0c92b823117f1281e0d580ad09120234398882f0f7600249328b08927b02b41ae81ab00121b2c3698b1f127a15f42cf89610ed2208c399808d090a32c24b0c57f016600c40ef81e102ee047403c84b300a924f6366809904be0a0c49ac23118011e769db81ab0dae1b2c0cc879f013215f42bf893517722f5c3ce8b2901460234398882f0f7649945e4493583560d74056893d166205ec49a493d835624d40bd8b490912023439893b1167d24d6365893491e71b4c36b80c906ee032c4b0893d11e6308a4b0c6d30dae0ddc4798bd2927b1b4c36b8377127a06ac05693b709120234398882f0f761b4c36b837711e612249328caa927b333429a8b3891d74edc6038bbf059a319447586870d22141c0048af90062228462248eb83562cdc050808d0e6220bc3dd92668f3f1b5c36a86cd2452097a3bcc6d30dae03241bb80cb0d1e1a1c5a186030ef20c4c366863917ae0d74509477998822eec1ae8a5a868f18e457a40cb81961b34162826303de03241a38c1918a608c45fa43478192032c16292b10daa1b5c16286cd04be098c0f782a100120d1c24d809b01661de457c43478da61b5c1bb86cb067a1de4059809b092a16743cf8c1d17720d1c611479f8da61b5c1bb87070a6a08c45fe477980124a34579433d80121b2c36986cd15f22efc62e80b30a6a026c24a859d18ae161c526833f1451) (q (ReplayFast.packedGroup 6 0xc7c0b652258d521bba232c4650dc9488615c82e4a42b07bc12d52118c2629f2905c60d0c0e29e2428c8511061482689586b496cb010c5b252038896111c6ef51ff870612141fc8ba2a3fb379c0948dcc801718d400551f78dea1ab418186c4a3c3007422580628e5309a439451df807e041a394c0610e52094a8edc1a9018e05628ebc80b10912c6e0168b1aa38f0b0c04d51c389ca148a39dc40509ca1cec02651b3863a0d428c1c0c3018e373a39dc73b01e545fe06d8174a2fb010c2e88218a2f706a49ab51798bb61944329807ea2e312342f083dea2cb068c9288112a2c30c7c8c5515d8c7e456e19d824906450ba605a807a85c70ba404882e2a2b346443d3515580ea06728a9c37b1712167a8a7c5a30b79451637b86e48217033c0b641058216003408251438c42208a8a0c4f50d2a1752899c4cf236944c61618356a24f133c27a4cd18b3e166c1bd8b8906e90f6617e86770b810f3e1e7801107b1333605b807a999700f42338cc987120f42661c7e5109132fe2b385510b1d32e626784f6996f133c27c4cb5878213ea659c82d103619021c5c6950bae1754021838b07a132c626684f6995f0f1c2ed4caba3224b82654c5650a95329619d832499471d844244ca182d2152a64dc5ad003114f62b3853c99331fd4649c7e109d5323e35286b6990f321c17d4c8d81fe13e2645c5ad0b560062643c6730d6d32160b48c8389aa152a640c32f0dc931762a98c5c98ff03ec27b418d81de06323fbc81b10591f3e3e787f698f307bc12e4c71a5f61ada0c5c1d1031531be41a86b698cb16943204c5d899214fa62dc2c3063e4afa629c4890f893116006821296d707645b58060988300f403c4c3f807e086261ec7230f71211e423916f022930ee92087209873060c0304c378d3e086261ac02307de0f7c619cb93009930c6618908b080a420a618c3ef07f2421a617c03100f130b615f84950ccd30a62bc8c2789aa1522611c1b501aa05b2610c65508ed30762a191169833024c0488668982b0184606cb6b03b5300e05c8c01806e454a5fec1b50272046a5fcc4d50ade15225fac14702352fce052802908a601925f7c099097d2fae05e82e497cf16cc34d4be3857a0d5a5edc28f0dc92f5e04a811a97a70af41b48bc697a3133427a429b85220a6a5e6d27d0516065c19a82e89797132429c4bc983760d5a5e3c0bd05cd2f1624087c49787023c1a74bbb8376026a5dcc36d0dc92ede0268bb3a662018a5d8c03f175f03345d6c13902012eae0de811a975304ec959800d00a52bae2458aea974f490490a4ba583760af41b4834e973f00cc8fb4b9d827614da5cdc2bf05c12e663bd924f0dd12e5e05e84be971b0c4c0d5815897170d3404d4b89857a06fc21c4b87837e2d625bfc1db0ed21c225bec4cd23692dd62c584a496e70dfc1ee4a178376285a5b8c1db00c62dae391876496cb0e341ea4b618abe1b425afc49b163d2d66165915a96ab1cf43924b53a3b203ca5a6c2ed06292d2e2298062969302ec8ac4b458e2e2d0e9208ae296830f4c59fc01704312cee2c581da9673459c10c4b3782222cce8b6870896630a5414986e4965b005c1e94b298b0a4c6c0ed4b278f8a4852592c7c527112c7e165866a963713940794b17a30a084a58ac17702112c461bf83de853711b403d429785361b8c14b4b0d8fa61292584d16b0b812c1606381a10e421c9c1a3876902b20764187835b069d2c0605b846b00f52bf636887ab06c10e361c6838b0d352be6165835695eb2124405858c95e704945714aef818e0452575c1ad240d2b9e15a92aa90a7028493c484f8c864572426c0ab2739212e2409366908f121c93046c78d3a1b1a422c60522f5210601f9178907f1b348c1410f8346043a41bc1a3269120be23f938e9057102c8b848258d964592411c69d22c1208641b882a902320dc408480d908e21123e6c8470f991d76423875c8e0b20bc38247eb905e1faa39ec82f0e791f1641f8be68dfb20fc37e47ad907e1f123d5c7ad0f551e6e3d6879a8f231eb43c847838f5a1e0a3a8c7ad0ea1202e406880a8ff320343fc47e5901a1f923e8c80d0fa11d8640687609037209441047cf904a1f3a3e1c8250f85204e41288128e1b214c386480590a6206a3d0c7a110091fbe3d087ee8fb71e843ed47b58f421ed23f6c8230fd91da641187688e03210438047b190821ec2368c84f0da1212642686d0908b2114368482d90961b42413c8490da119ee416867a8e1b209c33d400b8e1a002a384c70900151c16382800a8e031c0400546fd8dfa002a571c0c724111d4e0d0875295bf02cc018805295b71aac8d64a5b8d5a46ca50ac69d142928b601f917c8d931a743644a2b8086454a2ebc69f0bad0c9636683248d871a7436144f78d4213da2a5c6cb0a951536365854c8a9f1b2c2a745498d9615222eac69f0ba9177634f85dc8bb31a7c2ec45db8d3e176a27dc6a109f513d635084f489f31a8427c46c58d3a1b12195c6cd06550c9e366832686471b3419146e7884a1b9a50ec139269d286601a9154941f02ec92c4a0980122c7a503c009162d25860048b1492bf0024588493d80122c3249ac009161123ce0048b0491d7002457c48a180122bd2400c00915e51f2e0048aee8f770024575479d80122b8a3c2c00915bd1e060048ada8ef3002457347738012) (ReplayFast.packedGroup 6 0x4adaa28c37f07c1513e05b807ca89b12643365425837e15f299ec1eb2679494e01f8108a1ff0e8c8af4e698c8e191454d4d35a84a494c7a64d0d9cd2343473481271a69211687f8844a78302e4173520ba2ee09e441f482ba1fe37044158dc4a1ff43fc9e04a7794f6482c53b454381ba150a5acc0b316b1512e205858b095551260188419266930be0598c2ea88f00cc06681370205511613c85d1042f07bc10b5443899e152aa20c1b9021550fe052848306a546a62ab91a8a87b1a6c1c685b18b620062a1dc381088e10caa1cc35906ae0cb48bb518983ea4622a08c0dd0a8e05d29cdd39b046e5042579c1a9024a2e9c5795437892e15142be543581aa4aca46bc2050416235a332c6af0bf1198e33180990cc950ce1fe84530052029423f837f26ca1ee493487b10fae0ea428884a4a86306b43879364a85f0dfc23f8bf3243a1c92a16c037082e01522ddc64b0b754c7635385a3263a1ad2a0bc183282d50ae2a984c909d12dc60128b70a853038465854278a8a05baa10c1a328414afe0d192bea47f094c3bf923e96d702845b55425830605e470254238dea167aa10c0ad2409507e0618110a83b06c4088541b88be44fc65c83d0a83332c41e8541784da0182a0ac331032d504e1558c52a82308cc7f9540b97f205baa01c1832805501e0f58700a807028403154018e7a1d5a5b8c18316e14ffe226806296ab00940508b54a7f31a5427c53f78d5e17fa9fac6af0a154fce1368064a7e320e435c53ef8ada1e843a54bb986de2ee29f4c79105fd4f9635a91a105f54f8e1fb84031b414f8637c859aa1af4f8486a840f21ad4f86202840721e9438e1f783fb07f2438a87fc3f907ea0fec87f53df8c9a083417f93dda55e170a9edc85125d14f562b7913ea7a736cc1f58daaa7a30db45e353cf8ade05ba9e6c127034607829e5c26904da350a9e3c26b1ad91b9e373893ca53b154c94e53c58ce60bea9e0d3c10816103487a53c1a1d6103c87753bf8b4a19142de53bd8b52175a9ddc6950d12141a6c2cd851ad14ee631586290b52176a9dbc20105fd3d262e88c3e8c031e2417f45fd8c021a242fe4e1387de427a5aac18316a938067008f4902fe384a700c18302f238029d9c1251cd94ec635286eca2cb0acc8b253af8caa01d423c53ad878e18aa9d5c33f234d4ea61c18432a40f06a490352c59066345e3c482f899cf082c96d4cd7a58a1ae266accd519d2334c0bd8ce699ab335466b817f1a2d33560c1817919a92d560318b5501e54e9e9cf8d8aa70b0cc49c253a5804601341d587b10e314e861fa84011dc933de67b83e919e94e7e1fa8401213930f661e8062a73b03ac2784c3586fe30d29cdcfdd047a408a9ccc2310466360a9c7d2af05f14e362668506a71713542834f059b1e049c6864e699e0a04940958e689e0b3a140908f04a7130d7c9c3c7ab10b936161188d84a2ab0cdc8aa538582d2065a9bfc78905f54dee69882391a654de611d82431f254dd619683769da33b44677823b1d594dc694792e0a6df08dc1198feea0e708dc839536d80a6003c11353698e3a1ef41fa9402a6cf0cbc192536586fe0fac1ee536389ea041a9b0c031016601529afcfab046e3e72383c0930e0d4d6e2339359871210ea2a1c54302e94d5e8d88226a6ab0cc437253498a6a057a394c2a50e512bbe0d48aeea68f135c1c8869aa687003c080533d855a088a99cc04108460f4a21ac43518514cd60598056a65f0f3401f85daa64344842cb492b905a206c31e486ba64221ac075892aa64303a407788b8a63b20cc40785baa6371b3419686e4a2e71be48b9531380660162276c6270d850f661d083d909da19d433c85c1255e0bea1ecc7e30fce204c3c883d8a62316942dd52958ce219cc94a53078dc61b6c1bb5305a37e0b2c33253038d4a1aca97cc6e30332065c01c807aa5ab16a496a4cc98bae17540218cc8a5ef15442b38538a5eb0cdc32a807505390ece1d983c500314bae6ae902b25cf0fbc81652e5a03640bc31c9038a5c71bdc41152df8b5217fa96ec0e105f94b66413919105f14b5e28c855d18e14b5630e85d49c5f09b471752d3870648628ebd1d70b1d4b36259859e8cf719ec965c7e509d139ce7428e7302f6376a962c8330f124b8295fd31b03c14af617d8791107a1ada958c6530d3e1b92957c8130f194aae3578506a5533a040bd8dd29c7709ac1338e3aa2d345a496d52a590661e2496d4e1d9c3a09a47f852a38b4a16f2950c65304314a7e288929d899213aa94cc0e103354a5e0808cb0a52b13ac949c2fb251f1e443f3528d899e153a2f7c5ef0d353d1618092669d0f20b440985ba9c1f206c31f47f78fee18fa6fecdfd24ae3a1c0bf8e0e9bfb37f47a2528994320dea943c3f91ed14a161769198a4ff159c29d527989aa153a93bc01d009a4cc49cb5275866a0662939c33506e949c63718198a4cf1ab43625265830605e47014c939926209a930ccc309d14976724817b1f69496635686f70d8937f673a81831bf9495e0bc817b1bb9494e0bf8e16a4a300f403d42738f12203413982fea37b192432d91bca49b1b64369924b83f607f434d52438d3607f48bb523f854a1cd291ecccd066e01e291bc0bd098148ce0f386fca463122493250e18252044a7e2d0e10b06162c7e250e1a1c2161c7e1522d816a09f403d5229836e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae2accc0fb09f5565e957914ea91b1574a4655958ab61544547559380ae051254cd5930aaa154454c5593957e156c54951e98ace556229fc8430a7e5642567d1e9159d56468f48ac6a5db0754976558f809604d28c0d17723020c92ac6c9f32b1715444f5558989461632ac3d031046e363255dca950aaa2aeaac2c9070aa22422ac1c33b064d4bb697686b6ab03464440882fd2ade1702abfc4f5072a4822abec04107a555ee309912caaf331c4a4bc8270ce6525aabbc257053d55d61ca80e12ae754ec8af55718d5e50f2aa4c6452a9155be1ca80e109f155b6ab689250ab62502ab6c5630aba2a6249dc93b0ab6157448f556b81c232e28d3c55b0aba240a49dca950ac624ea652d1a702923292ab4c2d5227947a632d953523d24892a51d4a304b9559e196809b04ba0d341915565aaca15442ab8928aacb2a8c2ae8926a41319149049310aac754d48f49558a5974c449658814aabb1584aae5561a2d64c42a51c5ad2945557e3c8910aaabb154c2ac8930a6ab1b349aa555b8c92212242dc85b2ab3196c35486ecaaaf132493055558a1e4beaaa9c5530abe1564546555181d6533a22dc17f08b53aae74a8eab0bd23a82aa7c149064d553628789f2aa970834a8955498c922592aa3c67d0d0217e2aa2c2eb22ed438e05c90e298cb09246325293a52613c2aa1c67905f954de41391912a6d550600792feaa7f1564473553d8a26533a64dc5dd0bae0f2c64d553ba55e0bfa3a8c697107d139e35b8833101e1e248af84e705fd04ce3f38751026526064b8953b130101fe01d807eaa77191ca9c53e9a7d21b42a9cc82d103654d2a9bc20d05fd54ce3229532aa6b169c32d863caa6719243238974aa63017c42487d108b554be287952d81de533aa95c03b00f12bf60e88afcaa53205440b87910fca548417e55278a1e239aa92c50f299d548e2488596a99f4a54a6755218cf213baa8fc6470c8a2a72749c20105f139fe73f8e9302f637b2a8ec20b229d546e248843caa33192c98e4cb38c8e32caa8bc65b2449545620d80370845544e2d2864522d616f2495c5a50c8a24aaa88c6af0d35543e1c780dd0031543622f849109ea1344267844299031b3464054dd8122024ca6e550ba5c226a2a84d4bb0d6d541e88784f509ee0e2407b8018aa0b110c248847894e722ac539851f118922ae28c851d1155540e04b8356991b19c43784c6f879232323cbc7970d4a31baa80c333228953fe40f8811262153f60678100a7734ee42ee54fb812e046aa7cc095012e5372a7bc0e125c153d600a8011020d53ce1de93aea9e312d404d54ef8d3a1bd4372533ba6761ada389c0eb0e2531963228c64a9db127c9d754eb8d5e1402a74c6af0c0553362d386a710525332a73c4ef29cb1f9440a54e3a5c246868d092e8a9c3126416294dc8723110c1c883890ba9537e0fe81ef0bad5376131801708855266a4c8856a9b7143ca6cc51314e9535e34a86890a0153568ce86eea9a70ef496a54d1836a03540b754cf8d6e520e41987890fbe520a962d2c50d71533641986b4a78b2034413883323224f1435a54c58c3616a4a6254cb83a2063a8cbd19709dd532666184eea98f1ab428054c58d5617e2a61c65b14f953061808374a97f196c56654bd8cb62ada659c5a7196552ee3008832a973132497b54b780320bd4422c4d90d3520ae422882aa96b132462e919709d152ce19d93daa96302c459254af8b4a032630a80c8a95b004410c54ab8cfa1b92a54c2df0541529e9e48376a28b1a748a254a590a21adaa51c1ef0bb552861df8478a93f1e4417d549d8796526e10885daa93320d49745497a3220beaa4ac3cb08f1524e406883325d1524619f919aa91f1ab434d528f89e24a3c17f548d83a20622a45c6030c4952260678108a90f074452e548583de0862a25c64528953bf67478ef70b0e3bf2a41c4eb0cf20beaa25c5a519654bee3528c709f8b4bec35c4e91a896160c2c58fc509ca3a42a25d44b21be16147e0544b89ca3be42c28e8c982b028460a5431837a2fd2594c1a716512f3605a8bcc909f194442754178156512a579c0a715e54de62459430a63b181c98e5369815a505a5b8c0a116e14d7e05593688e53028c3944e3ba6f24d7a70ece3b1c391d560538754908f06c442350ff8c8a43fa9f9c02727e5438e15d936ca1af438c86b529f8aa64a7a9a4c1ad26914ed624693b4a423181c9084b4b814a2d2a8bdc0c722f530e60128c388a7b154429e532d855e4cb2425c0af10954cce00e9332a90307dc115544580865112a1dc47d287550de0dc9436a8ff06e4a135403804a500a8afc64522bd51f60df8af8a47b02dc91e4bfd81aa2ff214dc0b705352ea605c8ba8a72f027c9cb482580122092a3dc6cb0d9a05cc00a8171012e110c0db808c8a8706e42a154798dea499a99ac031266951de1809258983b06e460e512f858244baa39d46b28e601eaa3ac43f087a133c1c484f8a8e7003c008825d013210f2a38c1690a9951be2a5946d8d3245daa35c0910126097400b843ca8d3126c162809aa8cf519c6a782371fe9519e11882331afd51961068276a8c7038417f546182d2510a29fc7f10a7d517e30d86c2a8bb182c103864d229d516e15d822ca8b3004c0068218a8af004c366832b064646c419884d502dd51560f6822aa8a71a5c2ff52b7806a) (q (ReplayFast.packedGroup 6 0x18f621a8a5f0c7a229454195c513d2299c287946d24c20e5463886a30d4e27b42d4861d0bb217fc95b8420a8db19c46384a67914a2a9a37ec5172aa118f621a8a5f292a18f428784c9114a2a0c1f395a11092209caab87e50ff2464441a84eb01c2039c07886fd14ce44360a4941494cf132489249518b52176237ec3950a1e0cc42da89510dfa0524556910d14ce1ae237ec50f18ba0e041d587af0dfa080c886463d92e613244528a830662212442187f9100a2a5c216912502922ab4a36866f0d4e18f44fa86590c3a1992a36c8490ff213248928149226a15942168843066251b48de89f4a8db169c659870d049255128decaad0c3a1abc2ff8501231251b28aed1bd0cb6169c8ae5495a9464ddc4529495085a0cc429e54a3914a2a229bbc8a5155d2a0eaa98a8294bf10d452f4a67840256a252fc8a50662297caa98a672946571c4f888490ff24ddc4ed54a3ab425552533c331114a297c4b989f929b2554c42487e513a6271c4f4839d2855297e54189df292a297c5338aa90d4a14646384a5fa92a297caea8a8aa92b191c3248970a6ef10b4a5c527f8992448a88fd4a304ba2a8e007801707a12a0e551855b0aa22a0a551ca850aaa2a8a55fcaad107e175a52fd2fb0a32297caea8a6694ff1b443c882f90ce631c253ac4c924fd25ce323864912e522be1988aad0ca217542eb83b7230a576a306c649130513a635389e2886b0cc42748aad0ca210d41de85db162e01c401f819a886b57bc27491af06622ab432888a50c1a135421a854f098622bc58b85db19960662457c65100e25252306c65109d20cc455688a50a7e2c5c2ed85d7072a0edc31486af032e038445784c70c1a57249bb8ab88c1b194419884e9155a14fc58b85db076e175c3068628915f1a7c36695b92bbd183629f95eb06761abc1988aad2bae45dc8c4911e89d319440b4853f159e13a42ea85d706623a448e793f706760ef41ca88a50c1a572455c8abf13f222bc26494db0a1a29fc8de896e8c1b1944af781690a7e2b3c27485d50bae0cc474891cf27ee56c41b5833b077a0e5430686a514ea143c2ac86b710661f7ca1595cb18e129d6a64861914e9532633194bf2185183645293f70d4a1834a648857106a578c35b54c9a97a1bba29fc651002201c41e5950489d314fc56794c9077a18143148169076e1abc0b295df098e0ef41ca88a509d2572455c8d0d29b72afc93044e9876e1abc0b295df077a229427494db2bc62aba274c4c7072a05a427489e4a993194419885db1d234cfc10982f3064534364fc850d139922be4c691bd158d14fe29f83b72bde0ef431486af02ca577cad8836b0c0a229474884c7072a05940b0816906625644ae48abf2b6622bc0ce80e1299122be0c89335028e046c68688aeab6757249305591a9b613a635c88330fbe13a42ac855315794dde55f94c89d2322944f2453f8a7e2b3e2d685ab2bb514feaf7834b02c205a432885db0426473c00b950500da064404d937729d2181431484ad0ca211c429f9437084a0cec0b481492b663a44add8acf0d4a1ad441987f318ba27a229fd437084a0cec0b481492b6656f4ae48abf2b22132429f55bd8d7220cc3f98c5d13dd4dde32895bd26ee11c2af7c6fb2b612ab634b85ad23011836306865b15592afe2ac8553157d57b636695d70d3557ae198832505e6576aaf4c1072829579e33986eeabcb0b541af460d955a29a4306911cabc714644e148c9a9b2277a457c8c9115e143445e54b58aa652d2af0d5d7064509660ff82590135577e34f943cabbb575c19255db8662575c00c95d982ca4602aebc2f305ea0062ae9cf8f06ba3fdaa7dc331064e51cc0cc450b887e53ec28555d18aa22b22a82d50508ed4bde23b80b709854af615c825ca28f03cc8f981da95eb210c3f89124914b2294267946102d2153c24b8a7189ea0f1c461c3890879229e35292bc914b4bdc45391470aca0cc45e883c12ba627dcad088a515322a84aea95d114e22bd446155d5885a14f2452c3c111492bd628d8af4aba70f341dc84cd0d5a13dc07b80192b9f1a7c36682f30b5a1a6a8a3c80916fa451a453cbd1078e229cad0c6470c9225da453cbd113ee229cae795a0aba3128c53755a1ab422b22ae7c3310a7a10b41e395a11541230e3c588c2914f2f441e083c713ee22964528a91114e156c97d48a78a3a14643c588a6ab9b169c32d915d244922962a883310a7a10b497d851d0a321e2c45255cb8c92262aae4c6491335571e323864912f1553e124954eab8b191c54855c38c92256aae0c2eb05f14e269c486eeab7f081417c47518baa1d442ee55bd892a198ca6984c2ab7719244c855b985ea1a6a97bc33125ee125ca1b857d2b6f02540df9194ab674bdc64295b3130556d616485feab674bdc55786490662109429e8aa6a9a71944a6955b18d3e19449aa52f7a5ee256a29ec5510a794bde4fb94610c920cc421295b113de14f642187f1105a206c2b3853d25ee052433a86710c824a0cac1c2492b0556c62a889eeaa6f27a42aa89d2a533158407795368e8f209c41691910e8e0bf413b805d253156be0708196ab5b1e941b155ab83a2328c0c755a98c0a1762a1ec6cd00320bcca1e55a784da0bfaad2c3c709e9568e1c48440ab431334a63559f878e2f4268bd2e9225a20cc33b8d16ab3b19cc9c7559ba976) (ReplayFast.packedGroup 6 0x93413b94770dee1a744b38b250f8e33242b447c78dee1a74126931b0f8e195a2b4c8270fc227ac5598569119510c613b8b250862299c4aac20b231910c632294770dee10c441387e112aa27942b4888e92ab2774749820d12a93a4e8c882ff01d62222592c27728ee1ab434e833102d2321426a857b1d220bd408d853c92cf190c9aa48af8292065a3e3c69d0d5a2df42668bd118de1b0c65883b50c4e03dca1e453d8d5a141a13bc24d04ee54cc198853d2baa276229ece9313dd10c63568bd10d860e5430295608687159c2a8832322ee0cec0a492830ce2448a16bc20d231909de12689fd049a0cc489286ad088a3a4c4f783430f1622bc3c589e512b616942a8833102ee556c368882d0a7a45743fc8783102610c431c8a75029208343a3915f04ea09dc17882ef074e0b5c3e38062915f15444b38a4b041a552c2d2915d0da220b429e86050c721e0c40984250d8609dc8af86db00ba0e5423b43439d26093489289ef232a159c2a88343115e21f40ea851123ad22be26e85a50aa2093489283312ab614f48ae87f90c7229d40a488af05d61d1a1a1c5670aa20d0c43e898303aa2df48eb851b12d90d0e2b3855106621114416853d102610bc1a18bd1072a08348af4343901a1e9445d91a303aa0d041a191d70b220d8c28d82d7164946562a888a312ce0834416882710261f848af839517a215a4525518d97a255d4658515d8ace1544406884310aa1fc440286f314ea18fc19d954ea24b19243228994a2370e542e04747841a1d1a40fc81f10b3169431f481f903e206c8c888592bce0bea889d4972505266632d89989d270cc40b48e93190a13542bd85790a9e43fe21e8011140602447a2c07b03313a4e0b4869d06621ab426a854f086e3a448ca95d69d231b3492191809c1f03e4038819a94cf15645334cc98ab215445524c65841a2be69c792a2959f20b42d28e0e958b456417d4abf8272065a457c331115e4602256c4ad29e12ab610692d895070e545e84a7d82d24a3222bc58308ad278e21683a3285652d43f18149103631948bb49d7a2d643fa4c0c197033225ee01c810692e3446c35b48a589ae0e4a42dc497087d1b26248843e8a9b47643dc438b8fe214ea126c24d07161534971458d86021b222a6c24d07161bdcad889f7114a188430d858d190a159442d855b2b42203442a89e312e21534251955914f925c637b850d0a223d14456485bab422a2454f95590ab246e22c6c8a50dee56c454186210c360cc4ad0880d10aa216c4b8858d2baa29ba2c6c50d0b1925c6aea8aa68b1b128c3688791101a201c2c68971073a555c930898b0cf256fa4b8c567154d216e54891e9153d10d62518a6a879700f40cd438b849a2294198843510b605a464295b7079644c434691130715216e21a89f7049a229442d8971150616a435589ef2b4221243fc8331130205244bd485b93ee216cad088a51506203442a833113ae27ba4f6c3b30ba9275e29e8567085a55644eb485b886a27dc452853f0796052442d8abf158a0edc55689dd2bae210c40288490ff20cc48de915d13d92b162a8880d109221543fc85510ace29d44f1d55913c52afe29f8651159e1752556c8a50ab22a9a4c0c53d14ea10b44e7497b8da21e441989113157e175c1758e9292e3093435585a90662194429f83cb0bae17540b083b72bb63a440f68af90bf510d6198918d086a05a46428aad2b6e44c434c854f092e10f40088389162e33242ed4435849a463430d862113ee2294541843505d6568436887912b7e256a21ac33112e2052421a9131011e4be24b8d5a110921fe45629125130225c4216897aa31b0934198869f0ca256c435d918d02d22ab48ca8b170bb60edc26a95eca32b01c40cc5131a2ee44c4192518d849a194430d89f7114a0cc429f918d0292465434b82f30426176c1db95d6a31b14fc12695b10d82188432888a506622ab458b85db076e57acaeb833122ee4604161801317924634ac995e8a32b465442dc6cf0c1a572c3248a750ace26643fc885aa32b46542ac88490ff22b1656291bd8ab229d44c54ac58ab2210c40288490ff2457453a8ac4a32b299c4c19125908620148ae8ab694cf154455348af801e004caf443a585ae0b4437f438b955a0e941c5475194ce2aba1e5c65106621d441e588aea23f1ab4a2f51138db61b0a886c1ed0bfd332619895b725f20244501424d849a2812659c80d10aa1bb2533c55f152d1536406880702d20cc42c68565033251bca39854c94070d5c8ca4973892e10f221ad177064a0b0c88f424d866209340b48435114a32142b2897319660cec53395a114064a02659c33102d20c9434c94fb0a9d25ce9bb8a970abe25cc0b4833125020cec19282eb2b5e4662533c50f0ab256bca674a5f8aca51c2501c55b15110e2e664838b0a9d276e2d486648c7b210c88c93b08ad303ac94f43a5957e1d4417982f50765093621a8a5f0c7a09345644399a2261992126d5c7114a2a0c19888490fa21fe453384c9221a27e44ed9125085a44d40a485650b06115c22c84e5237a25741d2842d2b8e209c8c8824d14060bc4659826b05f9093626495c710921fe41988177061e276c8928399085a44d40a485650ad246f40ac8a030eae32cc1268704a21b299c4528a832b8e21243f284c909d603843fc8ad1221a29d2533c8a51571))) (q (ReplayFast.packedGroup 6 0xc1c1ca95712ae6198c1068999217d2636198816928c218fc89849878d3213d463783b52bad25e612683310d9a53bc32b86f503fa25ae5e884690b3d190621286409163024404783569157081c4bc46098932026a2bcc60915ad13862a9855f13a107f60fe9125115615e427086a5116113861068a7f0d4a13822bcc24d154e260c35292fb0b4a083470786b70aaa18143098833151229ac40784b30af21702458c98b0aa631c2455c4330499216e55387e38aaa2a221a1c395263909de1d1827683fb07f43f186450d0a0cc4366885b0cae1b94455834315722b24aab83a3154122ae12686f90d320cc40b48ca10a9e15cc2b890fe90b7093421986450d0a0cc43668ab91592154c264955710920e541d087e50ff213ac0708197033a052429d8c5d0aca109442d86db08e212cc540485b8dca11b42ce443185ea1a6419881690a9e10c44c047e3849a0cc436694ef0c861bd434686c305d618141c5c20b15f107f612681fd071610cc1a187e3049a10cca99833110b6278c550485b931a48fc54947e383fa0e2c55c44338ade32121c5c24d06621b3432b94ee83fb0e2c21981fd049a2ae442d84b315922a041d0820b0fc5216e126881b8df2167a3f1ca67285510ce4cd8ab90c8a09342198553099249841ca83a11502552c30284b3083510ce2198ac88af30e5420d438b92ce0cc412686cd29de1bd41c594770af2166c2cf81610aea12dc236819d020e003cab3834b0ddf529c191438b8dde10cc12686f50d5a1b0c30286cd06624494a3c94ef09ce166c2cf85650c7e12dc230846d08d244c40ce814901c22ff428384c70fc60e2c2a9898a87174b2c27583a10fba0e2c4b547e381c218143f1855305c60c0c3138b9f023a177c40d82d514a1206e6c19087211e3ea484580a7090a30d23f1c4eb0fc6204c10692a28ddf0b8c10a89831496083416a8ff68c7f0cc40b095b68b234e1c37745698d5615a22bcc24d0dea0cc436694ef033211b42cf45698dea46b2273c6f525990d0e1a185530aaa2a2a1a1caa90abe2a4a13bc3a114c909d625b84af0135093613a8277049a2b2a13bc275049a15a413b86990686156c273851d0af21e2c27a88ab077622c22bcc55b0ab21a646648a87117205a4218854e89cf0d0c13b856904ea0934273958d05d61a641988169190a153c2bc863f01c2229a273c3430ab209d41268ab2868709dc34c856904ea0934501878b09ce22ac65884f501fe0ec4aeb427784ee09d412681fd2b1609341a1856904ea1e2c65284e7849a15a4352912518e10d0e13b8275049a0d0c0fe8cc8868709dc0fe856904ea093419884e70a1e2a944bf85670c92203441688432926215440d87f10c0a57349d88343156219648c485fc89cf27ac2b386a5066227842648aac84ef15a413a824d09ce09dc2c8878b2b1a216a2c8ccc90b21139e13a824d130e15447a284e713d53d1613a824d086633224c3c56904ea09341988a0309ce1e2c7a295490c92261c43d86a50ace14749764f45a5f6147445588bf16fa5754458485b90b64bec652c51d1119280e2b48275049a16462c8885b8c9225622c8d2fb0a1e27822b4c24d237a09d613a89f68a17216c28542758f0609d213bca030ad109d665282750b220bac34c827713361694322820d2b0257444134ca584ea16441798699066251840b4854f0af218fc07f950694070cc417a82f30d3251840b4854f0af6505450180ff0122006421b8f448c7f13e40cd846728e91646652912d223616942c881fd049a44944ab84cd0c7d2bd62aa8af4a25b16444ab8ca5099a446c2d2864509ce164431fc20d0c7e4654309912d235f56742de5195aa6e2df44e351818d5e1a6c2d8c5af0b61446e2c8827715a13a4e322820d1d23209c8c888111d2532963c18274958f0ed427c40c98b4a1a940644aad8d6e297e41988310fe64464652853a903f1a94a524805a32a16f22c8c5910f071a9432294ae8e8f1564aaa4433866205a42198c848cbb4e3c8af44e78662139a31fc20d0c7e209a2c8c275099a16442a88645104e082c31fc81123220bfc17c80e10cee446c27c459184ee16440fe8ac88b2309dc2c8816913e1164613a84cd0d4209dc3228331064a45dc89894151d220cec12495b701c21abca308ac70cb6207a273d46102d210ce2bd913083fb0cc40fe4275a3d209dc568827704ea266a0fec16922ee20fc8c09189066205a48bb81fd002e0c941a68c8509aa15e42a78259235e10f213ac4e704ea0bac2ac8645155909d6273874704ee19142ac833102ee0c3c42192430fe209d4124834313e109d61068559105a204c8af83a707360e8442188050fe21b443c887830b4a512c31f946504ea197405180630e421cac1a387ad0fb610cc253856714ea16443a982fe8e8f0cc40b4917704920c9419d85590c8a20343a3944b10aa19cc2128a5f0de1490e2ac923f841a275a2b4c16906621a6417a8ca10a9e15e42bd8a03012215a44c051e9849a46f613b8ad4a3734c5425251a38fe249fa8cac81327e12166a7f8858a2bb147445d512b83d6448e152923e89cf09dc55c44e189ce138427195729d27457c27282fe9c1f1acc89592a2964b0e2c3c34a6387460e845314a67a9ca457a13bc27713ed259e19880132bb11f1e038819c8ad310c421e80111e8910c60b48331086e383caeb42778862) (q (ReplayFast.packedGroup 6 0x3140d0815a976f10142268bb6a93b16140d38754a9330354a3f473b803e1ceaa4bc1b1022952561bf83eb09ca0ea261dd4031876043aa3bc0b70922118c03c801108755196a3287a4a8eb04947885473834a515aa38c14928bd229e17688a6a33b4674970546f86620c92a32c79528bf0bb418b5457814e0764a25cb69009945ae8b585baa82b35742f48d8aa7fb047418453f38ca64fe42ed53f18782449a9eec6f729814da60129368a6bf11fc9af53b380ea30829d8d55d2ac94e3e32a949ca62319149884caf8ca232ba5acc1bf16b14e1e05193f2a6ef1bd42cd4c39814230e291fc653247d3a4e3668e92a403048c900537385e6515a668c6f919a14dbe2009372974704949af83f522da20dc0038001174509ce9b7827184e209ccad6536f901a209c3d291912b4e0d8a994c2df05ba026a981c555104d4be60198054a5db03bc97052d980820f428c9d19325c12b165628d9e8b1f07442ae858ea597191c550485190a24c0a962c06b29514b0601b8058a56f34a47ac82331ebd270e86b8da713863712951c2ed067e1c4206fc68b0d1a037a94fc0b300f54a362d583b90ba949fe9178718a4870cd40ce4aa5899213ba440c33f110123264648aa488831104046523f8b5a083c2eb51fb833a066406791dea3ef136c00c51e98d1e17520b2c01902ca577280bd0171b8a08cc82a5065867e535496d505b8ade320a82cc8eb043a1e027fac2ed09cd3fa62b7859a9fcb0ee426884f8969b09245a648458d5e21127f1c6dd033938867108ff504d23fa2717d0591c5e3f8a718d06520ee09a47244e1d9c3a416c718826d1fc946f60ba8198a35b06fc1924feb9fd6417c720826b1fed3fae7f5826704da38d27f5ce2304d23faa4a5c33f1295139e19f831682cf059c27351978dca4ca40cc51958572096a10fd0031c9209b483b421d843a087c13488a0969700a45a5512da582051288dc1b501aa046a87fc1b702e931160098c44a16306640ce8e93019e4ad4020808d21030e2400c503d888216ac1c485da9e8b3d1474793b319f53d160908d1302563c1a090c11f024234f2749c01700261b2c0ba91fb012e26fe9fe808c9193232428c89be8e231c4417c48299b1e41dc11b90328a671e544148533062d383e16382289b3f0cfc1b049c387da36ba26dc4db02ce270c4e6c9730a9d270e2a581670031058e0b1854a937f270c4e3850f139925ae4b589be9aef0cfc4cf4d0d803e01324f1c9e31a8e4dbc7ed4cc9840a4b6a652c1bf0a112f0e0488bc2994341dc801826720c92ff61f9840d1b152c0601e8b0093c72ff44f14c85892612f2638d0811b3e08dc81e49718d4a25c2632c55b18c931be84c858b1f593196251859298bb40cc80182331b1d2ff611e82311ab92e2e6c8907b046e40da558d10f003203dc27b4aad85da4b12554c07508e92a9668689e6950f143c4d14a6fa0ee0d747da49e3a03e4dbc6bb497985ee0e324b6c041020d25ae19f89ae81a30344069869a895f12bc80f823b1aed24ae17689a691574a9497446ef819e066231fc69b01ae141a218c4a30861142e035819889cf136c2a544af8472090c6ae4431873a143486e438ba9324ec216bc5770b3108361a58b8a83fb083489281fd049a1be42cd863f0b3e12bc25b833105ae184c13a834b0dde0bac1c542d7849a1be42cd863f0b3e12cc25784b706620b5c37782eb0c2a31944b642d7869609d20fec24d03fa083437c859b0866167c892863f0aca12cc25784b712d60cc416b84310d0a2ae49aa8ac908da13242a98199033a2a040a480e10742465c29d4431849a10cc198850b1572052456484c90aa62a0429d83a10fea2044105915e85af093437c859b0c7e167c25984af096e25ac19894770d5a1b0c302827506960ddc9e4832305d62794632896d0a2a21f2106c24d09ce08344bc82d70d4a24ac21842d785ae0832218c4cd2afd08364ad84e703fa44942188a87041a144c4f18a6e841b1694352820d2af6270a218c24d06621b340b48199086211b423188ab28e21a0c2ca4a87849a12cc21889e513c627ba533c9e50a2e223a4f1c5531d25139e2738a0488630cc40b489e3086244c24f1c24d066256dc2cc44e789ce299c12644e793c64494273498b8aca166a273c24d0dea10cc35686c309ce18144a9898b0aa6253c1d0956093c709344f18a678f1647da4bcd13312f1278e89281fd13ca093437a86ad0d86181410692a3102e1e4417f84e309ca5582285c325238e45da0fec24d06621b340fe86a10a161be437289e30cad280e9ee82f893c707f4285896b8d9a093435083310df225ac372450b83fa142c34c868d05ea13dc07d898d8a0e2eac280498788465454029450b8a1607f4126898d13c6261c4bc86a50d6e20cc4078a0309f60e548af820d12b5280e35880e101f60c1c4c3880f0f12280c1ca83b122be110410690b1131610b44bb4a03a14216e417f49e383fa142c89286b91066203c5419310930f184c4e54979877612cc8da84d10b3e1b6c23891630b31259e1068d169257184c4b6464184921902455c1690a9d142e4bc81fd0d4209344b38cb1099a1e2c21980e101fe03dc27a830712561a34179850b043642c480188ab085a2b22495c3950d9a2b24ab988ab041a55c42168555133224aa4b3c6a10d9a261c4b38cb1099a1e2c07080ff09ea) (ReplayFast.packedGroup 6 0xafc21c4d5786e20dd4199832d017a0cd40de84930d4213fc4bc93e70032459c79784bf088a0f1c03188d7003a355a797c4dd07ce0f04abf852311ae354a1b3c6f90b3e3c542cd81bd019a13cc020805d0d423d2419a8333065a0d9c08084ff1e5e44b416582c712f200648b38f5d003a4e6cabf806107f23faa7aecf571aaf355c6a74f57804e0cf49e380609aaf35046ab92311a993d2637c859f0b360dec15e84389e2b1b2c36b913f011a2874373837a9e031be42cd811d019a2eaa232c4651dff125c2a293589a2f068c0929456845307d42fa822886f30de4658463d8a5a05ba1bcc3792aba05dc0bd8bad0c7a0f9c40d86f906b61a842cd8493037e347c68b832d26360d2c1bd8d1d019e4f3a696c05d07ce306469285cd0ba634b477f840f211a08f48094effa1ea090c8454d2d87f20fec87c906d0c72441a692c04107a6195c00b8c3f052d347650e8469014215fc7808d23034607843b18f1508d2124c68d88c30cd23494a098d2c85b709a415282da9a2f1be431e955d02ee05ec1bc859b28823bfc1b28d171a393cbe925918a9a2f05ec9438d169dff1be42cd81770d42206c31e955d02f62eb41bc8eff0dc93c5602083e71e2a3e041fc85cd257e0f4c00b8f489e2b3d8c78a8237239e3d7277fc469037e124c1f38359012212fa691d57b1a5204947814d1f86ce25ba1bcc63d07ce206c0bd81772aba1be41bc837506e20cb4658859b09265104a3c8d1f1f023da268fc0bd275a12fa1bcc6f906f2166a680c2a9241914962f8869a86f332c437c86a1103618f41f3955d02ee05ec5d684931a220ddc196944102ee1be4350881b0c7a0f9caae817b175a124c688837700820ccc1ad857f1eae3de41dc83790a4a3cbc19986e3003216b42eb93371a463d8c11b8f5c8a4b15fc1ad955d02ee05ec31e881b0d421be41f38bad092634441bb83331eae3de41bc8041175e3ddc292811d024e04c408080cd1a01149637c83770666061c0bd80a106b615fc292876703c24f340d28efe8a4b18142bf84dd0fd61494ad0949286f301040508f810ba23cbc080811d02723c040d181e10ed61c2c95f83f91a36346468f826d06f14afe6948f65047a3d627bcc04107ce0f4c00b80152ace04041808f150c563e027abc0410c7a0f9caae817702f60d6c1e38f5702020c043158f811a463de42078f769f033e041fc83f71a553e0669483fb1f013d5e2bf8f2f818203347808f2f024a049c6944f2f81424afc7804f159a463d5c11e8f629e03340478183f91e0134461b6896e975b51ec3bc496f8dca11a45cb463dab021b8c37c8cb1008205ec050955d06b615fc26e944b175a18f41bb837b143a25bc6808f032afe3346ace871c92df1be4ac086e30c7a0dec65883770b3606fc19d8041103611a43218565030e05dc02e80cf021648a4080834b060244844b7865316820a5a4b7d28112dd18f62bf835b014255746588041175a512c40d958108d21b8c32186f90b36124c0c3817b02ee02f425f83b1082618f4abf871d0ed207840cf81a51a22033c9f3810119a204e41b48f2f04763c52688c35b0ed207840d28d1106d25642688d5a71ed933461ba8145057a2eea31ec63d1a4634440678101027233425d6c177023a53f4ac9463d8df2166c24980bd0afe137431e82bd06d234740678bbb028a040231ec35b06ea2eb431e9441175e340231ec63d037257725d6cd1f1a1e03545d6463d834a07843b387690fd618f415184388c7b159437f8485091a563431e852aab1b34a468994991b71512e65881772aba0d6c2bf84dd2896033c37c859b28fe06e4a05544b83460434020817b0142564cac6944aab031be4658859b008205dcaae835b0afe1a8498d94412b265602ad3c4dd2b3b1fb4291559382f605dc08e8101019a55eca2555818df20284aae817b1962166c0bb86a1263651043bc86e500820d6c2bf84dd2b0255fc38e87690fda07840d281a32b26148c68bc1771a2d564e1b29591975e3bfaac0c6f9014255740bd8cb10b3605dc350931b28821de4372835b0afe13746949581034a56360f087670fd6148aac5c383090a0f7aac0cd1f06ca3472abfc01d009955ee09881271a01512e0508d291e0600740d1812528960782532c08f012e12fa461c491118525be4b7805f14c955d610a8ceaaae74b844b15571837205b2ab3c04300320ee410d55658306251a4bcc017002a25e2aaec6f92ab747042cf472b8f6a1caaaabc0350432084c32985d4922b245c2b38914aaab02ec20c84c3266a12ec2488476967702bc59d55538b52186c2eb42c183ea0b0411352f3819a4bcc08d554f8122014a5ebd4a9045a03645eb530d81724c32aa5c033020d552615f939522992dd61f88b74aa8b0e244b95523859208b28d7c5712a46152268bc18302f63b5ca208f6c8cdf345c33791aeaa6f03bc2b094ce8437010c10d55078dea208a8ebc55d23ad25f608b850690f3125c21d487592fa21e42878874932726144c9851110fd25f628e851712f91ff62b6815b245e1ff2a7fd10f09e953ee26c8506a9e3155c40654db8ac6524aa6cc793062d53568b18500a9931bd4361521b8002486aa60c5e90bc642aaa5cc65505c552d61c0802f0e1152be0c8816ea95346c4115527f803e03140bc80a702b649fc02654a789164d92a52c47f26c94fae24293eaa947)))) (q (q (ReplayFast.packedGroup 6 0x284aae8cb106ce08741bc808717221a8437c83350dca166c02e927508ca011c12780270b3e11a4213849306b615fc1bb8d110782104c1ed865704ca0184393876903be06940d18d0e87b7049421540478df20cd42e9804706ee0a3410a40478ba6109c37c859f01420d6c2bf8369239e0d941ed8285008e077c0d1858d026208dc78b458d88d2017468382391a2a104c6924047850a09941b280a10eca1c8c0238061054a0a9c00e8d5887b7174c16dc4690cad011e3b287230ec60d942e9846901420174132828500c2011c69284131eba049c68382391a29021eaae8cb106ce08745c8811d06f20d6c2bf86a105b609948b98653010e210412740878142009c03087210e4e1ddc3b481df033e021c0d281a10346348c067810b061e4c3c1ed81311e320c7c79643db9a1e48a468442dbaaba0d9c10e82db07b6093a213cf050262049479442db85b608741b386f90b36167c1bc955d0afe0d6c0138205084d10ae09882411e79109e050806117121c9c3b481df034a068c68781311e590b6e16d821d06ce1be42cf83792aba0d9421383db049e09b4469823d047e104c68a43db9962087408e804107b5109e050955d19620d9c10e811d00820de41ad857f0346077c3b28723067a093c1edcc4502010b6eaae8cb106ce087437c859f0b360de42bf86a107b6109c16d436586ca04c40928f2086cb0d94685442787ce2e4408e8493008202841ad896f1a22347c19681012882004c0608d230342077c3b2922f02b2012c8ca8d6f0626361a1edc0a12aba32c41b3821d023a1be42cd859f00820de41ad857f227e14b42a28d230342077c0808765018248bc0ad42db87b60f9c37c859b0b3e02841ad857f05b61b8c2348377168206fc127833d0e4e1da40ef81a11a46033ca05424f849e04c4a3a42db823a0104050835b263651040808d230342077c3b28723067a0b6a1edcf63024a0d960938d8285b7012c622824f9aa6049c682421d86ce0de4050955d00ba0d6c2bf81e30ece1d9492787231e4616347b38d1d1a36093c04688eb24560872127cd491a3a1a848b986f9014255741bc8cb106ce0d6c2bf81e30ece493c3b287231e4616347a98f670b3e166c24987630e364c6ca208b971a36093c04882a305b60d94030801d1e02068468c436580ba3fac1b28d4507f23fca1b2c26927960fe47f342db9e1e0852127cd491a3a1a8437c86e522e60284aae837919620d9c1ad857f03c61d9c92787650e463c8c2c68f531ece167c2cd84930ec61c6c98d9441172e346c279854f0ed61c2c02e836507b6093c99b82da849f0284127806700c2235400e842d1a9d093e02e8e21049e018c00e93cb1a89093e934842d11f2093c215842707ca3f9a1b2c041037e0d940a288670202217c62282751c4210b443243db8bbe1c8c050835b045a0f6c16dc2150ba21cb416d8d7f046e35cc6b883f71ae935fe7a48d588e5b1cb4811902707f6356a1edc72301423c2c6bf8269054a019c46a83db085a519a6bfcf5115c63c226a4cd1d0d4245cc37c86e5014255741bc8cb106ce0d6c2bf81e30ece493c3b287230b1a3d9c2cd871b2636510468d80411afe0d946a443db81423d3c7ee81a107b53c3e1e384be87b70f6c3e24f01803a1f146a684851a9d35fe0a283710202004c8c54d2d8026040268dc6f90b3e02f4350859b092612fc22280630002346c5dc814510dd346e94581110f392e5e98d802700c611145cb802700c2099419e8f631a5a3d5c68d8d7f1afa44bc06383832466356a696c26b04ca080402e8f01225e3fac1fc905c9a3b3d9c7a9858d1e460d6c2bf83790142078c3b28723245e0d9c37c8cb10b3e166c249955d0d421b54371846912de0dec1bb8f69061e0d2c25f8b411e1e0cf47b191db1a3a0c7c6968f569ec73c8468583f91e393c3e2348041061e48bc7b18c5b1a3a476c7888d0507f23c3a5a0c0410ba62d027b1c05d052e3de41e985cd1ec623627bcc05d052e0ee432b4f698df2166c37186a10b3e124c36a896f1ed20dda7b1c05d1fd63d8c7bc4f6988d2124c7b484be9ef335541fc90129ed302440df83589ecf1be4658859b01ee017493a86a10b3e16342498335037246dc4b79197260e11a40208f670ca612fc1e98091002e3da414b831f04c53da600b92a09ecf1be4658859b01ee017493a86a10b3e16342498335037246dc4b7919708d213cc32b85cd0df20cd41bd8c7f2a0e0c227b1c3f7081e4f2c6be49378aaa24da7a9c3790b1a32c445680fb12311636791835b0afe0de405081e30ece1fac38d83670df232c42cf955d00ba13741f383c1082655fc7a98f6301f616344a1861512913d8e26e857f06b6078c3b387eb07ce3d4c3b186f90b36167c43792750372232c89082a31eba18542954f5d9a2636bc6dc81a3090a1f127a9c5231b893c8e37c859b27aa167a78ad167187d1cb60508f15047631c4791872d1ecd3d2600e824300c209a480e4d49814244bc99f8f491e1635246a08fdf1fba0fe4abf4d49846e3524682872d1a313c2e7858ff10e5a3d4a7a4c0a1067a3c0478acd791a361cb46854f01aafe08cc9cd83f920490d9e37c8cb10b36167c1bc80a12aba0d6c2bf8f0103c61d9c3b292690e361fac3918f1527aa0d9a78ac0cd1aaf04e45d543678df2167c78a859b037a033427980410afe0d9c1b88d571e5f) (q (ReplayFast.packedGroup 6 0x56142ae8557149939c61978e711d17095caf04e71803205acaee4e218ca60f34a4d4d0b853e334605a807897d316b41078cae976b0f1c9d7950d27652dde190869a8b230cfc2c88d9e968f0cfc59fd4651b3d2afe36c859e931f2c644c78cc094eb09f495d4a5f89322c7a4c7c3f51959219e05580a918a920460218b3f07a91f3e62d829c8f93082c102898e89bf2d1c26f87cf0f921a740708147060a0d6c07880ef027e047434f86e10db21a84408837714ea297c4648b7713e60f9c4334a5f8db21b8434e830506ee046408b869f0d021a142cf859b017a15d42b7843926524f249f382bf29d20c8c52f8175157e235a53ac69f0dc21a742bf850d0a1e2ddc4ff8867833a082c433828b0429219e5768bb528e62fa2408c0e10d3a03bc27184e50d3e0cec433857f0a1e2ddc4ff8d0b041605248cd89af270a27c453a87f5232220442df8bd58cee0be2433c0e1028e03bc34e8305027e0da408c835b01e204744fb8867115e2f5458c8cad014e0fe45fbc04d16d2078a433c6d90b36167c2498e711d16219c1638b959632309411b8c5e96ef549c4774b478f921a8434f89e104161a744f392e91066203c9df4b2b8d3e1a743124a5f8d3e1a7499482150c4a2ffa456ccd10099219e34f86810dc21b6434e862510ce0ddc9f382bf29d1219e34f86810cfa1a747a782c729151f3e26f87c90cfa1a0c5a384df0f9e139433e8683115e105c91a8c6a8fdf493c077876716751f3e26f867d0d0622b443387ef0f9e137c3e4858b117e04ec63d8c73083222be34f869d0c551fbe26f811d0f9222bc52f8bff17ca04ec5bb80c3021e1d0c3a591d90fde2e5499a8b2b004a060c0794b9587ce1064291858b17ed297e26f87c90cfa1a0c52f8b47a46a31ea52fcb47141e297a5a3c69f006a08640f782150dc21b7c99a8a190539297e26f811d07ce105c45f813b18d631cc636858b08fe148c9b288c1a4461fa245fc67d0d06141a457c67d0d0622b691a8bc090cf1f2436c857f0b3e219c4568bd5141e2ed2456c0bb09be04744568637266a015c5f28b2b003604ec05081831a3e2dda433c6d90b3e15fc26f87c90d3e1a740158867115a4cd4315811d18f62d1c09d80a10306347c5ca48ad89be04743e483e70832148c63d87e9027649040878b9490cf1a7c34e8bd5083218aa26fc69d09be04b41848bc08f9f1a7c350820b1555137e26f869d119d137e35088bb0a2622b428788c701de138c26f88af0f921a143708f510aca15bc3e788671c424ba452f88628f9f13947a8856f0aca138c26f88af01c21b8436c92cd0b3e067468588c1116a127c02e81490c9611743e7853a915f1f24070869f0dc21a8443588b909be138c28788c525d220cc3f98f510aca15bc45f88af0a753d4633e86830a012e4e5c993ea9e031b64780809a9e9f1b645c382cb26413d2639194029e8f1fbc3b64f438afe130279ed2230f5d3c8e23383d69d0710842118e831e3311ac6204c3d814a4fac2258c3c9e2f06bca0f4e878b463a1a787c0ab26dd3c2e36c8f098aee166a782c6452ac13c062ba93209d171b642cd859f0aee448273bc0eb125d36162878517118d251633e86830a02124c21147c99cee1a744a286150f9203ac46747c98c2a185c6c287c90c0a1a7c340867d0d3a1a0c1bc84230a0e14042fc85ff00a2046424d8e898592026a3e4c6051cee1854070869f0d0219f4370869d0d060de407785070a0217e42ff89490232124c16487c90135361634e8a80928b39dc34f869d128a144c56a49459cee1814070869f0d0219f4370869d0d06361453d80ef128a141c28081bd1d1617e42ff849b0592026c0ce8e83816e02cc2114d859cee143c34f8a790d0619f42808507037a181434f86811d063a24249809b1b0a3a2e34f869d06f13a2625c8aca9d071a7c36c859f159539de34f86a115661a743508615157139c636c84b90b3d38b601694949c43082c4554dff819e51fa2a0c56123310e3e1c78541088537ee2a794410a9137e612b83289b0b56d42fc4b2d801e2cb26bfc2c726ad35d632985d69ae306e48d64d559ade36146aa4d6f9ade08dc1198ff89adf3f8411e902685df0bbc17d41df8b0e077a6acc0a91a9f0a9437f4d49802e003c19895e09a4b07b461f49678d4a19344b34d238d961b9268fc0c30346451a68ec031253d346e01d8ccc9a3326fc1c4808c9a2b133465884f500822eba688c6a524113426658804109e9119624d92b887b734241ed84649a1f19442ee4d0b8dc2065a684c18308c934160c181791bf11cde0d280af0e6d2e5e162826296832d04803907b046240da5a0cb41047e08d480f4b419fde08e47ed496f8ac22032469c8d32096439c2f490fa91a7234c82185e12099234e2f385e321d12196432817f02f23842432cdff03063d1a385c70b1bc116362c68dd48ed7379c73e817b1d1d1cb673b817b1d111c2e745817b1cf11636738817b1d05119670681791bf510ae2b7843e87b705fc7a1437987b60de2213c20b040a25621edc60f0c2a2b4a1bccad50c162b5a1b3c61715a9087611b8e2c810f008402640478df20d6c2bf86a100ba0284aae8379196213cc2cf859b06ce087408e8b91084e021c19a92750dca1194023824f07b60da41b2833d04621c9c11e823f0ed2077c0d18d151a0e104c2e68627058e4d5c355830887b7) (ReplayFast.packedGroup 6 0x1d8ca3ad4650f892b9ea29819f022607e46ea819f012e02543a4916d23da08cc11b8dd31bb22fac13c8dd11bae029c0f5933d15ce177c8a68deca6fb09e45f551fd837647f29b6d24b04c535fe22f84be83f3023c04a81f91b9a4db46bf8227001e46568ca8052a6db023c04a811d28a64db466941f9811e0254113800f03f20474029945319a507e69be8de1012a089c007808f1afe015c1608dd703f208b40cf8ded091a0ac433283e71ba210646f280af0e1d51ce0938de6a8cf1bac6f44d7f99a6023c04a822703da374c11e8dd905ce334c6ed823d1bb20da46bf8dd0994b06ec6525465891637829bcc08f012a0474a298cd300a6003c9bc9457844e37529bccde728a6334c6e881271b9a06d46e7811d011e014c01a8dd305664de411a8deaa6f304c4669811d285a377c02d84191bc237940579378a8a7379c0988dd0a4df12346f04d7fa4de37ac66980a71bba067c04a91cd058208b46e98dd70bea37846f6848d262a1c6c6bf8086a4df49bc669544b99a64734a0cc23d1ba5504e13c82e4a4df49bc12081ed1ba54f3e15293cf1bb1502e1608dd6a7f343ec3ed874aa7db4bbc6e9529b88fe1f5c9349364800b06bc9369249253600141114b3d8bbe0f9c59e8de0a7ab02f49e58de4a79f02f46f293cb1bc2374405c8cd3017a379404e8ba2a79711fc6f053c7823a049408d8dcc98c312046305213837e484a9d6c037283132568e08ddf1bc20f9464a87bca6f702e404d533782ee05b2990c1a505521f1298ac2af24d94c3e15382ad1bb24fb46eb5307a57202bc0a787d721f6379a114c2a3054a0a9c1558dd71baa08a46f652a9a4da49a495c93eaa00f0f7c2f38dea82bb07d40f6832f053e19540fb8329052e089400b8013033a05bc0ae8de5017a546c614809a82bb07d419781ed053e194c32a82651bae177c18781e5093e11fc0ae8ded05624aa41f383e9165a377a0aec1f503da0a5c6e9815d1bd6401c1208cd2a00f07d40f682971bca11fc1328dd1015e4c1c199819d200e4c361b48ddaa553094c918877aa00f07d46eb81f703ca004c6ee832325520abc0b69217200e373a983c1f503da4c3414b52f99ba608fc6ec52d38832016a95fc0b109554ae61f88de6a55306946e852a1891a0f8a94fd54100ad0e3e24b838ea51702b46e85287847208c411b8deb1ba6334c9438a0f1bc94a1e2f4848d0162379c6e890fb07e249de91887d69187117c461523586620672919cc331bb548c693483e2a44f334c6bfc3f91bcd30ce6e881a1034e06946e78de91bba13f427f8b23164230cc6bf8dd4a35b0c3c1294c339bc2446c09d8cd31bce0fe408e8c3308ca37b2619d1ad276a000c61951ad891a17a415a8b2316420f7c11b823324d24d346ec8dd30e3e476c93691ad023a30d40268dd11bbe006c0d081a7034a373c6f48ddd01aa13fc27e836922ce46cc1c68018a3b7029c6e851ada23646a66e781a11ba12ea65d48deb046a374c5ce8dda97532ea46f0519b8172350e8ca805a9753300c6ef80b9056a17a4246837f1ba2376c5d4813b1bba016c1f3841907be350c6f251958276376a1f2c5e906fe12341f24aef85162c022f9caef244e476a2f7c5f30bdd462eaf291592b7d39ce7398da707ea4372739c3e907de36f2732c5170a3a2aaa1edc3db1ce526ee4dc833f135125364dd833f1355252e4a5894c936f25ac4db833f150e35124dbc9b30a1e26da094c129025e04c47324883865e220a4c9c50f01de242243ac8751325451e9018ee89de7451c779844d1bc9451e22984471bc544e68b694b4a25b0dfc8b85107870a351e6a38c7688931a7c22450fb88fe162c1f884aaa1f32fec26f8b4ea1eb030c9025007a4f64cb27f8c1a302253c8e02183d69da3027c93b4ebd80720422713c03d0d3e1a847134e3b80820422713c3891e45356e055840b09562f7c0264d4789be2d6a671cb1319bf137c56e4cdba62a129a387d2050e1e4e025c5cb8b200e40dc1198d9097172e2c11d82351a8d2e2e7ed82411ab9220e19481b70645087610e888319be08e466d48838476090c713421d9c86087467144af895e2e2a440c8811105355671d937b1a7d32662648c990a71351619f89a699ff3b446a28cff046e3af206dc0db02d935167f8823919d935066aa8d5b1c1235046aa8d5b1c123512874c0bb25f1356e6aa823f048208d46ad4d4184723502873c0b920f700dc02b506d8172016a10dc3d5002e086a826c00f002e0f52825c0ef2a42466257ac64715e9410e0e891a8a04f1334a884d3584024fa22a0c0ef0a811dae69a876aa03b0f048a0501387822f427f8c23b04863ab27f0c26b04d23a627ecc65522712bf62ae8afc958b0bb45624f3fa55239ba703ce071e7e05fc7404e098476090c1208fd89c031214969414fa4d24faa0a5c14b029e48626dac5e71b6933760bf8e088e1738043854cd999ba3f8466c826719bd3f86134826b1a893f7634694529f0305ec0ed4d6da4d20f7a6a1d34d0e6d337666e8d4304da35b264dc65119353de6a5d92e89ed319442ea4f67878e4fe46574f638c8e158c4064f5da622482440b8673293d3d5e14f93c905413d4e7a988fb0ab223da7a9c55d0ac228927a7c54f2ae21522522ca450aba2412511ca230aae154c47b4a2391f215845114a299e9e28a42ae88f89e9f155c2a888fa949b))) (q (ReplayFast.packedGroup 6 0x374400280dd1bd20b8406c8dcd011603040d185ee800b057c6ea8de101b237340458115063237b42f480051bba0af49438dd8822b057c6ea8de101b2373406080812516376415f82b9022a37b46eb87490bd23fc218cc0d91b9a022c06082cb1bba06bc924415f9ba20c640af808b0576376494580d91b9a0b1c6ee81af24da493c060800d240a20dc08e8cd3167a0162292c6391bc50b860fc809d0446026c2498de481bb0b846ea80d90aca037c6e780dd00264fd411542e18bee37646f086351bda17a417080d91b9a06c404580c10a4a4922170c0d91b9a030415c8dd705c2525a31ac5f71bb20afc91380d91b9a06c40458c108bef03646e681b1011603049458dd10bdf51cc90240df81b2052406f94fa8a4b378406c8dcd018207e404e82230136379424984911bd2211c6f142e1a3ea4cf20afc0130455036617080d91bda0b246ea800d01220afc6ec8237232a334a06cc15f05c203646ec82bb1baa17bc045926f242e2ea48ed415f81aa373c17080d91bb20af46ee82b91bae0c4c2f7809901820054917815f0c72519206cc6351baa2e94669801301ae03645918b21048637ac11585f70a492e961708091001a465231ad2871bc117be06a91a887cb14b422142e19bc207e4170809b07ca377418c8dd50bde37b49438dd91bb60da445845ef8632375417094531bd6036406b8b23164217bc33542e187ca377418c8dd501aa373c06b808b012611ec80386351bc20b846f68a17093612649198de485c34a1c6ec8ddb174a0da419482e0a46737a46f181ad2551401e1f28ddd0632375411192271bca37b48038de0a3b7476c6695007a50e37645e9cbd31bb518d6919847b01260f946ee83191baa03546e7808b0dfe1d6431a8ded1bc24a1c6ec930d05cd18d60608013093612646f48de30c6a4d221f2c0d51b9e035c060801306760f949e58759280e126c24c8de91bc64d241899006a80f0f9418c8dd501b2035c5918b21280e17bca298deaa8cb14b42218de2a8a707e411c823b1bb24dec66954078cd60f929e5c3e5244e03546e781ab01161bfc9e583e501aa373c0d5808b0632375491386ff03f211ec04d94651bd2379421c80bb1bb24c3e11b8cd2a44f07e404e8223013612546f243e583f237b41f2809d0446026c6f2849328cd401e3ad8dd687cb37b406a8dcf03560c646ea808b24de49b493481171bc20f949da8ddf07ce4b04913475b84c64d9c12e4635861e098a045c08b05460c66009822683cf4d9c8c4832a81170a8c6ea82b51bda19a46ea82b31bba0a8c0fc8359056a37b424c8de31bc20e0c24d8de9261e37941568dd7054e37641598ddd0116030400a800d061e575c18f83191b9e14d49a487570eb649a431a943b1bbe482c6e981e70e0a00846698c032572401a987c2b51bda07e424a930ea7f3160c2408d5a98c3069c6304b9d973a01329bec483056e49b299bc7170f8a376c92fcddd035e30cc6e647778e2e488c38c83e717a6104c6ee8de11bbe379c159837f26fa375c0f5940701821ddc15f8ded17d7123492f4777a6fa375c5e98ddd0e3a1da438b877703f22f1c5f5835b04ca3744129932d026206941878dcf266e07629bec2b926f9466e296856c992b106405e805b03f24b246f693f91baa374408e8b631bd2069c8cd8c94a7f302f420c929ea5930afc96453dd846208e46e98a0f1bd54f461bf848d07d6177c1ef934d0e3e008c9bccdd123fb029c098804c96c7379c5b191fd1bb237ac05d8637047e374a8fec493017607e46f593e723fa37525b1c0bb092637440fc8b631bb2026c9f38b89057e37546ee8ded034a2ea464acc951b992d8e8e08a0f0176124c6f081f91bbe0dfc1f5809b1bb608a46e880ad1ba62d8c6e681a3243e12346f682c904623752903c1f905460aac9bd8dd8a3fb08d411c8dd3143237627f8d1ed26792e762058de695cf1f6c4254223815e37420fccde103f2088a454c3e916e5088e1118de515ce37346e881bd1bd2161c6f38599173a0fc408c88a883f3088c6f2847f15ce37340cf81f91baa374405781bb1bba0acc9369269012e02541f383e3276a177c3358dec973b2b9c6e681bd1bd206ec9bc8ddc95cf379c6e882231bca02bc9fc8ff0844707e46ea808f15ce334c6e882231bd647f46ec82351bb6374c31b8b9d1bce481c6e687bd22da3fc60938ff0a40f088c6f58ae719a607e46ea83e7082a37846ef85e728a147f61118deb03f2460e11c8dd484472b9c6698dd103f237545918b211a86376415380ad0445350e20c8097011e02541728bc709861cbc532422395ce334c20c808f04461ba608e805a8447088c6f494651a85088e11181bd1b99088e0dc8dcf037e377437491f503f237545738cd3141e374c0f38419011e025411182310bbe376c02d8dd927a22f1c9ee86289a872b9c6698419033e1bfc8b68d43230637326a1c08f1a85460e6e881f91baa47f48c181b722ca37728fec19f02212b9e6f08ae71bba06dc6e78dd1014e06fc6f481bb1b9a47f40fc8dd5012a122c11b92071bb20ab46eb823326fa374a573c1f91baa067c04a82b315ce37340de8de91ba2029ca29947b1bb25254a3a8763291551d60cf9474a92b0d6c5e3547ba8a62b9c6e68dd1014e06f46f4819f06ba51eca45c1e10b0a379aa3dcae71b9a374405381bd1bd207e46ea82b3033e) (q (ReplayFast.packedGroup 6 0x191456745bb874616ea5e9c337032d2f1695785be9753135c2834ba58dba3c225cec015002204025b1c0eb01d224b259ec0eb01d2249a591c49123dd08a61148e431c4a099c71b4ac1896611e2548ca910c962b02590c6f924e52aa673984011b5d29de19a832d02d9211e32a84be8eff11948df4777817a455a3a4c64f2a611cd61dd84fa8e5f194c2ed46e98caa093231ac7c108ed17be35086e48a4b1954554447b890206cc3e2446188ce568a18cc0cf295d0b860568748854f0cd41bb4229845241841358ff8845309b41348fec83f3118c66680112a35055e0578bc481b329dc9088a80811702d413e922080fb118c03e400582ae37540028dcd01b2022c9e7940a82af376c002822901b20acc6ee82a71bb20da406fc13f0605036606f8de1045211fc246848b1bca37b406c8de881bf037c0ab8dd5000a3734045809d0452334c8e78dd3047a376405e8de51ba22e8c6f04157800a3734045809d0452334c11b8dd9017a37946e8812503461f1438b8157000248120abc08b013a08a45ce8cd281bf00146e6808b013a08a46698ddd035e055c6ec80bd1bca374409280de82af08a4669823d046e055c6e981ed1ba9057e048822682af022c048822919a608dca2b40df8f8a481438b8001173900161148cd31ba200140988de6800b00140af8dd4800b37840ab92230116037c6e880bd1bca02741148cd3000a0fd423f93b527d60f8c6f68de30bbe51346eb82ad280a069c61982e082bf055c911808b01be02f46f2822919a6516c2ef8de127aa4e0a0abcde7011608a466980df02be375438b80bd1bca102c0ab93ec82bf1c5c04580df1ba202f46f2809d0452334c11d82331bd6374c6ed8de7081604c49b78ddf288a375c1568de108fe30cca0240df9bb2057c6ec808b0122037a0aec49108f5022e045815d02bf3754114930e82bb022c1148cd302ba090c6f5415d9bc208a4669815d01165154a0c415d82ba0b246f6808b044a08a4669823d1ba645f46ef93d11bcd057604580df8452512a045cdd90bde0c646f58b23164237840ae81f9011637b406f8635097e057c15c8dd70dd2118429246358826377c1bf822919a6104c6ef80231bce0f9c24683df269a1c7c9bc4223897e1cbc26140df863237ac0fc815d1bc208a466982231bc611ec6ef83ef1bc20c646f5815d03f2088c6f1847b1bbe0dfc0458ded091a17bc1148cd307be49a45e982e71bba374415c80a701bd11ee2098d7e84470c640fc808b1bda0b9c15c86391bad07e66f08de508fe08a466983f5044605742f7847b03f2375c1738ddb057a377492f9231262907e60fc93c888f705740fc93e71baa378423d8ded057e026a23dc47f0452334c1fa82230bde00140fc82b50466374c6ed83691ba237740d28b111bae4cdc98a926907be000c9e3804c84ff0b04977829e82bb378404c82e508f602641148cd3000a07e413287770dc60b9c13f828d1bae374c0f482331baa376c1b48dd1033a377405381a5055e1cd4a2d92ff0efe057499686348eef026417386e996462c845dc8dda8bdf17bc6ea85df1bc217a43318dec8bdf177ca2d43198452334c11d824127da3752114c6e90bbe1ddc1148b3d1bb108a63bb83191bda08a46f581f90bde379424a809b0592460a2f7c7770dd2177c6f083191bda08a46f581f908fe0fcc5b182c9013612642f78de30fae0e0c6b647778dd208a46f580b91bb202ec6f28de107e611fc2ef877724ee4afa374c2291bd61ba46ea88470122024ca2948479bc208a46f586e91baa179c18c8ded1ba207e45b188471bb12d8e6ea8229047237aa59ecde1063237b41148deb1ba207e4423c0dd057e211c1738de50136378c1ad822308fe0fcc24d83831bd20f7c0d385870f7a49a43b487d703c2129408e92030f7f00dc02945af806a4cfa18cc2291bd60c642f08de086330c646f28de1091a08a46f591c11bbe0fb41bf83df0f7e47b42d78dd5017608a46f5933d047208d46eb8dd91ba62c4615c94128b5f16bc374c2291bd6516ca2a92f88b5f08a432c80050bfa1ba401a81ed003216bc33246e98cb208a42fe82c10dd11d26155926c8dd308a46f583191bca02ec0fc8dd725f24f9c24885248633379c6f082291bd60fcc111848d1ba249dc87d42299bc21ba46ec8229063237941118dd10e9237346f3870f88fe068c09383f10e1d1ba658886e91bd92c4618c8de51ba207e44238de1260e378a374cc031bbe378418c8de51bce0ff424182231ba21d246e681a3260e0dfc90f85091bc6125c90343198e9202ec20c86e90631211e24c82bf26f51dde6e8858b1bcd1d266ed800503f204ec08d463582da373a2fbc47f07d22c422f7cdd108fe126c6f492b90b0e4afa170d4311bd1055e010937881bf375c0d29314811737ac17080bb19a6037c6ec808b0122055a170c0df05c2376218ccb630a110b8624a81f91d12375411b93dd19a5037e6f5849516462c8405e82bf185a037c25f815f9bb6045605e8bc71772195417240df8bea375464a8cd307ce104c6f38ddf0046376c6e880a723fa1ddc1198dd281bb02f496440d983f23cbc6698dd9046e3754669944b0592022e11b8dd4800b07e400a80d91b9a378406f8dcf000a11ec246848b090a11fc6f68de91bc637942a2843b286e374413a84b31bce0b2415f81271baa37645b1930e800b) (ReplayFast.packedGroup 6 0x2bf447746f189e21a8c47d8333065e0cdc9648807108623bc3788a11114d1bc63a388f7120a1bc438a48438aba210c3c98941114e4a0c2b28c8302922914a2f92fb0a1e282a4a0c55d15fa229e4b589b725f5201e197892b066e4b244ef854111cd13c626a923311f60ccc19783372592099427888a71472201c4fc8589135d201e26a854b0aca23ec19b92c91282203440388ef0b1e27e24a0d27909aa229c1978337259223ec19982650a96159451984f519720384ab6846712821574477494192822b140be81871c0928e652b8969122224a62ae8909904e4644a7b8cb8914f0ccc197833711f628e2278c333066e4b243718929114e242441391910fc249247e291a70c0a292c48780ef09e2378c1ca82010b72177452c5249866624a445392490a1e292a453c929114e469e19783331425229eab5924912520ccc19b88a70a320bb4939855d234e2df44805273a5924662924c33314aa24a61978337249224a42ae86f111b524a692484d52466152c2b2833724e64eac19f82ed23ae207c42a885d0f121eac17d836101c2138c0bc8cb9125149ce1978a30a493135419792330a964b242b28531250148ce197833718464e2a8ebd3ab263e3fd28c6c33f10864a0c3c9867309cd28ce519896911fe07448eb4f538ab6158c49f4af981420192522c9af144b25aca2f48fb8d5a1b7447d86c29423242419f8f5291f70ccc19783372592284430d92330c0a27f45128a4511f62926176820b15f129162de820b0ab2463457c82ed11ed289652285bd041615848c68af905da2892522c55d0b79284636e92330d5a135494f85010a0e15946119279084a492448486d10f22558c5088a4925da2432484ca450ac21564484524991da27942b080ef233249240e8892aa4932b144d6451195a2144455c4a39929249cc52e8a3924922ae2985c0a306a549260778ac4a3270cdc924459183a216423cbc7971fe93a267448c8e9c6f464c71b4895a99e218e44a88f701d6218a44ac0ef01d22252983ca2701de23f297cc11727754b2619789ad066626f4197833725920cfc17684d511da07445a3836102921e943d1854b0f2a44642b283150c621bca964c9f7246715bc91952c58c8a27f295cc64514b14aa632288caa54b13546fd8cb09e4b047c792529f8d5a296c945cd150a0d0abe15982af20354a1e6208296a4ff351452a5277918e228c0e8886ea4e72b44a438948a4df1a34283519da33a4eaa92fc1791b3d207e19f881e948f242c0778a46a493250c559952d15a948ce6418c230a1132a60a48ca8a1f703d407e80189f0306847c04dd78342375a698c0231a611c3e057870ea04f02bc87d4c998aa63262704c6a1204d35be7048d6e89b7004c26d5231866a4b12858c6cd216107f62da81fc831b15840c6418b8aba062a913c4852751488605e8dec915311fc454521f81724a7a5cdc0bd173541669159058a423027cabf520782f2528a901c4cd1a11478e0da91e29e3302dc78c425985e60962900c3e9285d47d6061920082cb0cc40b24af98c8a2be28f9c1f526e5136e00684daa1631b5c85851ef8dba3fa2090c123024121663228858a3db1584a9751a5a7de507a2a4c4cd0f1615240b75163807e46927c0c0a11f0143a609e90e8a25b09a49a550d3807a0e2423383d29aff12446bf4e73836e471a6d6c54522c536961628c789653049c59443ed87da44b2554caa91ce60fe41f883eb1b492aa655490d3080a0ff46d650d3a1a6102c6d04aa9955243528edd3a7214d46a632884b3077a11c28cac419082e4eba8c1c2c70459355e6ab8a5aa2af09348a9c65526a941862da8624a00f1aaca6292df03824ef27fcc06b017d3fc607e83c309f13fb660e85069f2716a496f93c30bf12c8637c833522a62c827c2c3b109e93e0e2d48cae9e5f19546404e89a616367a554caa921d5390e30f8a149c6f03bc2b0818888ef196c56b44378ca210dc1db84769bdb12542614851834e0694428457ba7923ea20b1c57b02c537ae06b82f69bd315bc5fc88c30b3131be637909a9bcf141c066898c9bcb0b0411682c70645378e17682fc9bc33e5478981251ab9355e2668cb109ea01041e980150a02355c28345bd841616f238ac80d25024bec3d2858506c11c4635282ed25b6378438887870b0a1c52253c47f094d1cae01483a90e56018a2dec82d0da2204c3c88bd50b79160619f92fb191e207c41e85811bc9162617684f701c22b142c491988de30cfc3528de30de2207c42e85891bcb1eac6cf4de38aca16046418149168d37869528c8e94d7208c1824a6394c629ac1cf8a889bbf156cac44ba388fe2e8a6eec1a303b5376e0968b3a9bb304b458d4dd7825649fa6eac0e901d624122d9cb9d0b66463c9a14a0385da280a6e9c3bd1a1d374602e82691c5d373e00980171546326c1ea4dcd8df24c6a2d7c2790b5d021629187e90fd6488c3b383dd011202140ed4daf891616141ee88c10a4535b636e859a9a67121c2c2856c9a631014a4e8b6923f9334e0968b3b23e62c6a39dc0c50e752e660cc8039032d066e01f803b033507ae0f58b99265932562ba8508963f19b458f83229867033c0b74579807201e206cc0d90c3215e456a45738ae6058a5e2c20b178a0bfa616cc2d186634cc1198f92986708f41188d30985b3e1469782371f05304601a8058959f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac5d281710182038c1478e0505123d6401380bd023a15fc19986dd04ca0d447b8859b1e9a15d40d28c150ed604f49f392b681c700ac1978185066e2e940b880c11eca15fc19983511ee23db408e818506661b741328a6b01c634a409d8b49027a3c0c7a6801b006206bc702876b1829038e19983050dc21b5c36e86e3047a08dc7ac8f5f16624734164945503da024404c861f298a12fc10c801100865412060c6dd0b3603940608e490056038c06083370dba061c0a28147022e3af2060c0e50266030470b8293051e3e3c11e8fa8818315fc01585770aea03940998159023a0cbc19982650342029c0d480c11bea2b8c3a1924f24f61d9c0f081d31c8209ec1448e351c4607a4119932d1c56394c15d835483a70cbc199835d06a2394a060c02b02660114072857f0aee15d40ac81a9027e038c08e8185066e0cbc1999477050e0a4c1478ebd1e32030418381d306a23cb4867906720124324571838103d200845994307a0be3fdc84790871e4207a489c8ae283a7029c0d0835d03c208f43b38f11038b493c57141a982720014149828f1d4e08f47674159823a061419b832f0666031400f8351035205e405381590ece1d9438d922f009a1d4c0e18e53219a3c641f790c883870cfc46e41a99f963ef40d58e17066e51dc1438293051e3c6405b809b05463f3c7cf8f8f1f523f0c1c0848503d202a490c4159834205e405381da82670394015811d0afe05640e181a922da2b8c09941c38afe00ac0728159018a047419783330ece1d94927922f15c6070c0bc81c502760d446708d9d050e2e346b941c5866e1b7468981871be906a62bf802b01ca056408e81a90267070c0d0817903b602b4099813b1bea0a3c79041c39a7a04ec78341a98efa03840728577005604742bf83370dba04340d4813f0386061c0a4832f0666099470b876b03b602b4720827b1c6a4cb49958e52838706a40708149023a15fc0e18e170ed6076c0568e4104f60a2471a81e91c45070e070810d027e0cdc36e8187985e4b3499a4159823a06140ac8ae3249e45b43b38187038604f46708287052635cc0f48d528387001414382931d8607a47534187830e05640d480c7023a071409e8e8f038602b40ed41c5866e3384a3b82931e3236e46a994b51b4d070e0a483370ed651dc1498f191dea3a9ca5a8eea830f04cc09e8005051e3b3a099cce1051e360a072c0e3005604742bf8185066e0cbc199826501ca04cc0bd81a11f0230543b38025003a493c571815982b204e409e8d1282b339b409d8cfa826701742ba857702920474182950706a23ef40d581330ed63a3c0628025030e04ec69e8fcb013e4ccc03083ef0e421c8c7e18347227e05647e78485068a485a0c3c05d02921dac08e8f07027e2b8c8bd80bb141e1d0c1898f8f0e463e7c19e857a8267047409c813d1e0e34f4571874322da1c8c38e9397242211141f381331f860fbc7e54133a30e38ea072c11d01ca047419b8265022e3ed40bd81a1182a006c01281091dad038e0158337065e0ccc37086d70dba1334658859b17a203d40718d15026e13fc4bc90fb22c646c462e40e38dba166c658944101c604f47b68bd11962038c09e8f191c9232c409e811d0afe03967948ae3249e1d9c7c08fb481c7051436e84cd253e0c12015c57f030a0cdc19786dd04ca04cc015920319622f4408080e10182033406780e31e06167c319913f02a23c642b28f7b1a5238147a68125014e007441b818703461d0c92787230ece2be40f08451231a1b4444b879108520bbc38040e380560cdc09983330dba2f442cf8f19099a4a7c183925c805704cc0c28337065e1b7413281051ada15dc2ba8171005639f4778859f0ed63a3ca3b828705260a3c78c81a11dea3b0c7538ecf1dd612141c182a503d200bc056814b224500ae197833702e2218c0e981531eee0cbc19b886303a6054c0b8810506661b742cf876b28ee0a1c149828f016e026c1518f4d1ef63d947b08f59015a00ac0f480e50386038c70040e581de039444f81c51c01074e59e80ef116d071e1188f9a82670cbc1998351065e061419b8d6d0dba0ccc437857f0b3e04cc26684f5240632c40a880e10202033446d92e10f0e1e443c48793107a1e9464781c7253e24420e3c33f1fea367c6ce8af31e5904ce2bb81710aca0414099858911f223c451188f710c6071c0e984c909d63b8473e8c990fce0d047788791090a0bec177921b05e238022c4c1050de20cfc2c48ee10c0e04aca838d9d0be702ec96941339f7a3a3c099833f1ba904ce47c8a2311ee218c2f984c909d6043409946f1920e24146ea83168be7218c73685f31cf918ce266850282ab02b40aa4607927213c4497831711fd16262c48a23112a23da2c4c6a50d6e20cc3ca878905da0cfc9708797103e0c5459e852f0a6618cc97d458186c21e943d38789106a321a18bd3712539055618b831502aa07a45bf44f189e203a473b44f1917a03bc43841858dba3fa4199832f066e23ec96484d504ca13c435186af0de21c540c287470c0e236c2c485808c0f157496b8afd292625346bb8607202626ea3a3c18506660cbc19b92c90de2267449488dc830b0ccc197833725921bc452a88e7125635144d3890903024b84562878702fa53620c0c18503022d1a38ac9f912d61c5448889690aba0bb4a1491988e2b) (q (ReplayFast.packedGroup 6 0x2972147c6dd06660cdc1478333066e0cbc1498a13121e054c0d492ed0b0a468c3c3429386660cbc19b899d062e03bc46e428f8386292a0ebc6450b79072628d958e835706144f74189827e015c05c80bb2121060619b88ec81cb062407294e30c32062417680e5030a0cdc0d581810392075c46f901316fa0a3c2a8855b12350a3e5be919911c2192c47441d7a5c21e3c3b082ed0aba410c8cc89c520262df454841c981ca06ac0c0818500560cdc9d8952503124b843c78761125a410c5534181835603940158185066e0ccc52681812a4a28f452580e5031200ac0c28333066e2934176919916fa26e432589b0830300ac0c28333066e29340d5818901ca06048098a3c8303549452192e10f1e1f940c089b2835700ac4fb4189865e00ac518832f035606140728337005628a40e48a87066e0cbca6788f703a206220e4c1ab030a0cbc19b802b145203941999525141506ae199832f14260cbc19b88db030a0cbc19b802b145203940e881c9031306241b1933b0f4a19cc9bf4189831208fc3529508831307442c082a92af2099435c959b106620ec3ae880b0312063c2c785930356009c051848108aa0d4a0e4c32f066e146401581d1030a28a407281c9059e0d8c3d287a70f1220d417d82ff0ce60a3c40641c9865e0cdc28e851903ae074407281c9233e1e943d38789106a0bec17f867315fa0a3e35a85b7133e404ca8541d7899a13d41ca8cb1008222440808b7d2026033444988992a324aac44d41c9899a13d41ca8cb1030a0cbc19b802b1452039419981c9031e017414786af1aee404c0eb89bb263a26aa147c0f5065e1b8436b897922c643ec104d24b052d075e1978b7d202628d4197864b143d07263af8ca3232220d417d82ff133e19cc80986b50b6e542a0c0c50f253905c68e0955481cb038465883330302292c1998185066e06040778907099200ac4c981d7149a039417686e302e208040e486050d7220cc3ef942b072a1cbc2d494cd121907262ee93bd0bae0e5448685a10d4e19ea0b8c333030a0cdc0c080ef120e00ac4c981d70b6a293407286b125b61e3c3c887e5107a50ac35c86b7072a05c435381c91219075e0c080e500560cdc19981d709ba264c523861504162ab20c0c18101de075e0708cb113c9074e30e93bc839f400c83b82312065072637192d5232506060c080e1196203940c28337067e07242878711039e159c49341cf867e4eac9ed885d0f5608fc99241c980560cdc473418181ca0bb40158185066e060419f86a5103e323c4b88797106614bc406862d0a6506061768931067e3a2440f8c8f0ad61e5c0e481d7106620f4062815b0f2a1eac3ac83151a9e4c920b8c619066e24620a6c3050281052e2ba859a81cb0cbc19b80e119624c1a015c0e5066e0614015814b029a055619789ac829b0cfc6b68565029a467447789f10aae054c0b88ff4829b15fc0708cb102aa03bc0a689e702f2475a0aac2ed067e239447788e30d4a4eac28b84e30992039c078885510ae217441087890f2a1fcc3d582f90a72367c992838702a9053607789dd02a62d1a0a5c6dd131651e4356833702961334945414b81ca0cbc298832f01ca51e43568185066e05340a58105027206044d289a31446132488982090f0e1f7417f84ef04160e540e989a883034b843c391190fe21e4c3798ff513de054c147414da60e0bb40a688e313ba06040a984e702e31e643cd87f910ba323429d414d81de23b20a5c32f06660d440728185066e1b741328ee30aee05c473a814b134a236c4d18a23029a132488982090f0e1e8c177836106be073c92b859f28ee0a1c76f8ec1085e448a104d1190fe20824379414b830a0cdc0a588e525c21e1c88c87f10de60a3e47184c90aa6444c104c62f0a71052e197833306a2061419b8ee30aee05c473a80e50dba2b1497081cf24ae1e1c2cf9477050e0a4c78c91191dbe3b0474e8edb0de612241c082b1041207a40a54289824e339213dc647143d074e19b850727761364929872e838b0054008810882e702ec02940e586660cbc07281c50dba0cdc0c281c319620384132817305f61e1c3c88793107a074c144827b12210a268d082fa83a74ba44b441c585da26720b9c32f06662674199832f066e06140728cb101c21b740e181c505da4b843c3879303a605cc13dca5302a628920b9c33302e6185452c41738c0a05cc36e86d706660cdc07281c317a232c43719013247e175c1dc90fb051228b4608830d1c1208ac25741d3866e0ccc488919903a6242c80986191201074e309864b12022df448141738dba0ccc1978337030a03940e18cb101c205cc0e2c1c504f6074c14789070aaa240c5be959f1202184c485428f8aae158c51f8b7d2b3e28ec3098a4e84f723c42ab8a0c83a7538c0e2c9110aae294a0b9c1c501ca1a245e886dd06660cbc19b8185038632c490181d3231e05cc9c68d150b3e3c641bc86251c96243c7db817b1edd074e64580cd277507160728333065e32c42d480e114264ae494241c3899a4a7a072c0e51ad906a60a980ef1c6d061e91f89ec82b3054c0ac40e5830a0cbc19b833301c9056659292e08267082c50140e58aca284c46e89b50aae054c4d984c90a7603bc65587f481c707143b3402b8dba00ac2cf40c18386236a015c32f030a0cdc5d2817101823db41978185066e) (ReplayFast.packedGroup 6 0x176654085d9202628922ecca81144a29fc2ec894692e327dc28789e48bb325c4540805f144a181420d839514c2568442485d90fca08145474971944a238c5be845492a3038465b490d89062544825405f9502289402f83bd0c0a3da42d68dd30ca22a1c4868a81144a017c2598a7e8bb323b4ae189f713ca143c4b8405f9502289402f85d927e224ca50dc5511239176602f84599436294202fca8100be2a1cad08a250782181465a85d901c234d20e2c9db147a0b24967405f950e2a9cad088490fa2513cad0849f12b6279447689d91446017c0e284592a3610b45fc89ee954f27dc4f2952f11d92a5e4f9855d11d12a464ea856311d12a3e46c904b13052a1e540860514c2183a540c61513f929fea69894694f727cc4f0952f11d129e68f688ec8c1f183c5004a61a47e0e662d483991479295e0a380cd0289294e197913094a32a242b1892c93f713dc7c290fa8d4f1a9c4fd4a4f84a21a6408c8d710a1116362c68d0519ba3d02501ca0313c129364618420921b243410948c59cca2312523c6af139f13346f38cb08ea31d442ad8559139d291600a84d71319284619a8ca506ed0946357825091c728444ef855d11c5290e60e8508947f443488a4901865a24024b8c0ef104e25c48c89542947b1abc96f4a3b8ac203bc94949378612304406545ef8caa17ba499c933126e248a46ec6a111b928e65fe8d8d07f6429a51ad0fb196124ce2b1855713a1247e4998555123d28ce2ab8a8e90c7218c53f495184022542431c20110c625461ca8950945b04140024a2392b623b451189d8945311ac85889b6944b18644e54a2380be03bc0024a1b8ac2157c4914a1389aa4602508c5612a7d28361ce8a9a941710cc4f54a038aa627aa4fcc5b10bf527c61dc8ab093db0cdc95849e7876e3da24eec03b007e06724dbc6f9226d26d63299172935f36148ae8aae9227443c48949ab97f246bc21e45d98bb21a5427a41878ca6061a4a3c60f159a251c8f68ab69327024404c84c0921b00341e689930c0a4a3434f85d50d2a1a3c344890c92332464046499d878256624cdc09100f1050e0688142932718142ee85d7079a322a4c5c647085a54e24b8c0ef19252316462850f117125a61d88ab0929344248e482989283003403d492fa886125c494416389aa058a495c141028a03e402b4929899e37ea493c03d033924663739058922f342400c43c980560a7a1dac3c909ee13d41da90fa8793134488790fb079213ea489d0fb09ed244614c8489053924368b184f8921744842cf41598aae0562484d2db22b24c92483c0e1224a455473446fd8ab21bf246fc8df0ac62702482c4d72301240e067810292030834af048ff823e347a47dc33711f301d40cc48f78df20a9a478c56f27c123be2af949291c32c849f048dd899a460246dd10f09ed22f646f855d138d229e45385630aba2982453c9170ab6244a44fc09117dd093e1278d2e913705d493a489981c2455244bc39527bd22564bc83d2903f0cdc40f426184c20a62449c0b900a9055695781549123193494c487183960d8a0fecf2f03f91676532859c90c751b493048578caa5402421d4ed0b252086075953a903f195403a829e900f143c7e247f9a1ca436c29a8f748fe30f3499784f884ef29b413b8a7a8fcf0ed427a47df817a4f9a3eec37f07511e9e37c833506f51e961188af083c735946a882311b0107767568cef04663a62040c1e3010207721b2cc2d06ca04c4093824f0462341a3d1cd55030608723ccc47f07b91e5e296815a8f27168c5e2477f866e01d432a82a08efb0cdc32994ee8e8f192c2d1916a8e2b069c0ed4711847a359a1e5c04107951bce50d84a3143d1bc631083c10d861b6c8a046b78d9e4a3a33dc69f0d9a573ca5b46338d42034427991628c5f16b40f685d68c5b00cc02b46078c0e3cfa309c61302fe05ec7464613800a05e470a46079c0e060c0bc8df68b9731ec1b3c3670c2a186453c436786ce2a022dfc195049a05d22dbc2671c35168601582a0838300d40f681c102bd16261f485328b030cbc191457b85aa266a2b5d10f09f114ce1bf856a8383515429981c08ad7123493545338a66515229cd0fb09f10eb6272802d075914ce01a8532838307040f68035043216a4aab453383da4792297c655158113ae32389228383105c0e081ed28aa00d410c85cb0cc9139e01a821889c73f5c7e685e91f390a4e5e380990525134e37a8fe889931dfc04644c3a4a638ec2ed448980760862241c56101de4fa222bc6210d8d11567a989230aba2a5a217c4990879036e0db831d01b510a60478097098505562d1820b02a90e1e196832282bf057c02b43618d5a18921afc13703390d565b180ef10dd0d1624194b086833f84002431786a2575c898431586a24262186d16f15c50c1e171907485df0a949364293817a130a147c6db0b3d06ae913940f27d506a623a935308e106161058ce70c16565a0c0c4d30201055630585be82a7569434a8cae81cb44d421684568057039419b8181129200ac072818113f205540c080e5030a2b24147815303a203940c0832f066625ac59f41818dba0cbc19b828f03860a4c0d5818113ca07440d489ac852706140158337065e0a3c55e86dd038628c449f89df02a64bb43c387931fe90a3e015833314aa0a3c0c2833314a10a3e072828f0666))) (q (ReplayFast.packedGroup 6 0x7541a1820108b6239cacd855701c232dc4f4445b8aba154447289512b350d0e7b38caf01ea03f464541d5878e03ec1268f67196e08040ea855105b34b6c4d341d5a5b626920c7c3c710661e245f4818f21f603842d593b7195d06ce07686cf01ca03a402f81b305b207544ed8953159a19ba16cc1b301da1b3c074805f0d7220cc4ce878b13b6254c2d28acd100906ce07686cf01ca03a402f81b303aa03244ed41d58f16072c54b88e70aae0d0c4f441cb8a3215442ae878b11ca44cc45e41b38d9e07543c586b91066207440786cf11c6276c2d288050c824c42076c9f701da072c072805f0d6206ccae18fc525fa232428794d309d106ce076897101ca03b40d98a7913c906ce0d989e4839703b402f81cb03ae22120e5c0ed01ca017c35c8833101a19148928a7b13c206ce44c94ce81db0394acf80ec831f220c9f940ed81ca017c076818f13e62a0c782418f8a32524c3228b7d139103b607280e900be1ae4419883b0eba1e244058fc50c8a44944dc89f30f1632c41da84cd005623a4070950b0ae2072a072c0e9110e03944b8805f158a3f12072c05f01d220b43c580ed2b424bf47e28671278a038465c8cb509f60e5407289c10a32274a072c0e511ce255c4f4842d0e9103b602f80e9105a1e2c076818f0366274c28c8cb5138106ce65c864710924bf49e287d10ce232d427d839501ca239c4f4842d08b62bd2072c64710921f4428c80e51389063e070818b958a4f12076c26500be03a43c58fc50d72191c2758833107620f44d889d30eba202c3d581d10b1e467c1b185930aca12040d982a905b211ec390818f01da0d4c0c58149288632fc4e8418f8d7220cc3ae959b270e063a416c0e9105a221e3a8878b08a92216aa689e0905b39a402f8885105a16f453d482d9cd220b4409805f15921334ab793c4910b39a402f888512e23f12442c78b01d119d633a84ee910708442b54871a66a357230ec6b51066207440785a5241219049df43998c3a0e620fccbf90ade07e42cc4843ab424bf23a7c6b10c511c4e99a8c0305411bf6314923e8ae3163c654948c8a3f24a497e451d81f60cbc0e590fa8a070cbc0e542f3878e32da0e5c2f304ae45dc4418c32826b133c4e6944281d303a4533813501d2017c0e5959f110e191c28194db10c1140eacf8887099a32c480980e1110a4f1428c85551116140c44441cb826a017c44681c5899a32c40e584f4826b03a453381c501d2147c02f851d2b3e404c46f8135138114760e280e90a3e017c5e883950a3a34444e4451d97a20e545be86a50d6a482441988e91ec627520e2c0e914ce017c074851f0a3a07142b890131962567c4e080e10c8e538ca49899f0aaa10cc4e24571a026271a0e2c0e900be147c28e81c5196203842b88573a58a524a2b8cbd1072a3d744e48b7d29c627544d4855514150d0e65c9127039703841ca8f5c838b27cc3228a4717a20d0c4fa41358c8e524a074c88f01d2017c4de895b0d7220f43d588390eea0b549938205048e04acacd40e980be26f40e286b9107a1eac41d874f11da072c43880e92b3608f409a41d59f8a2dd454b41c580be07540e28af308661c4a0e2c5710d9e071437e89e48ae31ae44198a13101907565bf89bd03aa15c43238b8c8ae32dfc5c6844516fe017c4de86b9106a4c0c02f86b910661e24358830b13de133c26d8573023615c44d6835125c23a2419f8f248ae3133ca308a7d0ae229c20eac05f0d7220ec4058b830d9e191c4fb89d903aa0f1c4214b8380be1ae4419880d17062e365da89d89707156c4fb4b7f80be27f45bac5a50c8a082c4024b6383962b025a3c84523012cfe1608298967b0a7c99182a096674d84989819c964b03fc07b8c8a96434ebc840852495fb15747e249df97a20e549888de913bd267602f9125101a2a5c4b3899c95f326b4500833f2a2d2bce44789ad15e62792389c88f0d4a279438989ee8a07058c2b791f90a052bce0758cd6959b15643e44ac9a62227f21aac35516c622ea563c663217d254e4f0896712a52b1632389d88c8308041ca8640943701ac04d491b9436246a560c90f03aa24fa543c09f150d142e199850a957b027c8964a25815e28920efc0af03bd2aee0538ba2956f279c64d4a3d8c3a28f226dc01509b5279e2d589e6956313445634aad83422e840d191e717052a9e36694b6951f1ab46ab47498ac61d221a2c2ab06892a1e0148bb68ffb06b43fe4a818c36401a53fc2cf1ba129860078dce94a3069c699473b825e1cea519c0ad2641055e0d381568857125c2154a2588fe2dd20efc1a703bd190640f8641276524be008807300825412494d3112b2a2aea085c929087a025c085892e89e71a6c1c684f325b1288e02f92fc942727dc2ac89e493d71b2c50949df91d2155c4f549db93c215644f9499d91a215744ab496f93c225bc474490da486033c93a486391c2183e3c58308838b26bc445955113bd017e54081c513ee243451286050c1e534c4ec855b0c8e017c4ce89e512e2218a0e2ca810c0a071430749878db61b7414c41c5838a1abc7c98598923f1f44921805d08b924365408a250c1e18144ed81c51832261a174c28b05d1176648f85631465017e02f85d9144a24343028a81051e4072486c60f144a2a04a698459144a2a04a69860513ca23b44ec8647198624324a3c6f92599) (q (ReplayFast.packedGroup 6 0x249e10593be8193249c0248e690191249e0248a910d4a243673492fc91df316c93846158c2a2652453c9c52925226e494893088f70cdc23d484381f2249a41dc03913e905ae0b583428a73133429c4839a73627446a647f18d2a2c9427c47cda242206a3e1c5db082e175a3a8c109028d042e9528cb9224e0e2408546b3a07a02320e2c90d1135012602f8ac50d661ac402481c510c60392359c9d913ee0b0e2ad9492838b2b14161875103890b0e02480e500be1a7c359865305851acead0805f13ca23bc4ec445d9c4227c2161d17324621a3c161872e88231cbc59293f285871be44db93e11036556c24984bf08261dc20fcc6b110c503b6077929529061aca024c04900be11640fc4049a0260b0c50689d900be1fc432980e50d624ee41ca82c306b611544fb8ac5114e1ae441d880b10721f0c41987cd04ca03b42518ddf082211740d3804900962bf45b547f18586017cad08a0d08aa3f12161c05f05860f0427a91270d4a24cc34a872f10850b0e07286f90d3e28841998653256227a4348868f207a1fc439785d7011a26cc38991d305863104373879e9443017c35295a117a237a45104a3fa006363c11e907694730bb44d64a2f8ca60a82510c93325f928364fb85191395282e99a8c03052d0ad615a943e914f229c7e24a039ff640a4118906e93eb26cc2bc809104c527a637c8d2293c34af41b4832293571be44d549df9d6233cc1198e9c836306c48d249db84764092292cbc70a8e1492216ca21085a28ba4eacadf0a6e0a724e9c993178d27469cd8d63046235f22bdc57b14b924e654e842d158524968b38be680170e0c00592268ac7516c15342e980760ba22abc5571272155449245578ac6155c54949a781c20bca485c2dd12151d1e1d187468867192c4ec42f385e610ca0b6c09702d9254e3228ad484ef269c13b486592a62a82396c8650e5a00124e6c3411d2d272620b84f4938b27842af89d49387287c2af8a2690bb217491245bb8746539c2dd435798f206de1918357064606dc8bb49b18826167a472c8e50b3526864d0833f1361270685e8fb7024e3caa4dcc0992a05135e26b948e9367342c14c49a7934e26e455a49a393660cfc4d149b9873a0e8454e49a7873e0e8454549a58dea1b124cfd0d11b3a0fd4866499d8aba2a324b8d11b269e0c924b7c1311f6d255e23b93048a231444467495387462ae24a8ca0d156524c6555839d152924a61cf83a1150910fe36586d5011a346421f491d88ee430a3cec7bb0ef21b3447b88eb0c8e4a9a3bcc1a103461de48f3879c920b11ac21491bc91d3167c2cd80bd11cb124c25f48e3931a0054a6a48df91960e8445d48c983721422418c83119a922f629a8dba8b4b270c86b93e30b491e8e3d18cfe9133101466a488b908a241400c4887a7423ba41f78eee910b33dc67c48839de6451c773485b99d608c46764851802a0f52424cfc71b56049479a483dab46023491591d32a5520c630382330b19207640e8d5c905b358c1f58d608fa31f446b185e11ad5207681683f52061201697f91d506ed1c4638893991aa608dc7fb4711a04a1c447ef47d18bc636d23cac09f014e383210dc5d104351d76050920c8e933f6c714826b203519be3378d668ce30ab415a82b320d110fe23c843e8cdf41041f790468c8f0b2c9634641803e0074002461d814e07822d5d05906e5169686b93d28b2710141fc8c31047a402a10ec6950d1628fa023cd55008e08722b9c95f11e60fa449a456b947215aa2a7d1db0a9e384c6c645718176016a2b5cd9121720fd4855454fa73e0fa46c4452f81324a42274d0ad2072179c86144e188ee2b1a262c4cd19621ab46f3447b8d964ac2219c4331ecd116e2ad85550ac624c2219c3c70ca23f94a82803b0ad62fa403b8093016e110c4044343899e04d41c4854e85af155c2aa891c83971dfc40f82b926d9062e7fa925f25c103b628c8c65098a4442072c18b01da063c07280ed0316017c358830505c64ba441e87ab12b626f416b8a6f2bc903a632d8a0081cb039407480ed0396062c02f86b1060a01d41328177088a15fc08e82d71f6a392442880a1181a019a076c0ed03960394a6986a50966017c2cc85650d6a20c488c95591401072e0e580e501d2062c076805f036615bc5fc94d70b32166c35288c30db6176c2ea8201141e1ac418286b5028e20cc070860085af279428989ca8397072cae181c48397062c07680e500be072c16b818f91da27940c789ca85af07e4a6983bd09661a9429782d70d6a0174419883111da27944de875d223203bc0c693e515f205241758a5283f32b14a4941cb81da03940c581cb03aa455407089e52a7a272a0eac4b329e5072e56281c580be524a0c7c5132a6d062e07480ed01ca1e2c02f959f19622f440708de91266062a076c0ed0d9e0394074805f031e4ba4419880f0f2a0714501896f0866416c4d489bb28e107163c589de831f017c07280ed038a063c0e589e50ac223b20e5c05f0396254c2a989ef00be15bc8f781f90b32067425980e113960e847ae41cb8d9e1a9430e418f80be039407681c525d220cc40e818f0367138442d418f8d9e15bc5fc84d5084a54d4a758a0081db017c2b940e5836603b407280e9031e284c1e3878b0396449c473855713d1063e07680e50366284c02f86b910661e2407483c7031e) (ReplayFast.packedGroup 6 0x1e549d293331c89075608a86d304ea4bd440f8af3066e23e49ae821122aa033c1078b210fbe05846458c7101ba180c4f381d50efa18a213ac1610da6455419b88f9019e01d434f827518e20edc21b93b3268e0c84a7c917e84eb455419b88f9019e04543bf84ad0a7e322c39783b70032095c13a44ad8efe0ae419b88f902c21b4c08a869f02d214949b641618da6455419b88f9019e1a7c345868d0d124e3c0b08ab70e5e1aec1de91810c5109d69ae817482c312b48aa833711f2033c03a8c71076e10dc9d9816129f205d20b0d155066e23e40678c7113ce1aec03a8437095a04540b082750df512b6344938f0d1a455419b88f9019e045403a881f25ea083c638935d164210dc5e38ac702e910466c993331c99045620884ad0ba24ecc1078211066e455447c80cf2a1e4d8c2089155066e23e40678c71095a17449d78a0f2766124403a86530d3e045418086212a021bdc2a885aa822b01d42089155066e23e40678c71086e084410784ad0ba24ecc9d78a0f0922172434f86531116534c0ea84b50cc650dc48282dd265206d40a281150f7628244b08a070b0a52fa482d155066e23e497a8e7306e204e4284488ba7660cdc47c9155019e4ebc24886290aa24bd4482822329ba0c8444549058d9a53e48db455185be191c1114411895a1a7c03a83370ca6207c208915511f2033c4b685511916176c1de83b7216200644db885704ae07ec31489eb02ea2414a7c847492db455419b88f9019e01d4329896d138a29f40b48a8a895b279c19b8a8322aa033c47c40718caa12b40388b2095eb0bf4a94878f0b8219d63f286748c9f193c41349cd8c4a0de48614981814e2c9a493c0a717ed247e34f85db0daa1a6a40ac81501c2247a35bd45913ba249c4c0821887b303ac35b83d8924f249c10a499f90d61e0c2784727933e328c57a4451a09e424411b8dbc889f17d416491c8874b00c414d8595247a12cc99a424b8a8a21e2101c727089e114424380a118721bfc0ec820304960e94894434186822732655c00f1a5932a66548cab1a760fc469e4cab87ea0fe47e84ca99f9234e42058fca9947102c1fc90ca99371e0c4fe4c9993ba084a49ec20b1279265e9a28376927b08144cb46479396004464986cd002a005c49e86471932023249ec011192628244e586cd002e326c046893d24b618e44504c9b8022005400b8c99a10224d447983eb12c1324e366933500ae024c05d91d1087d323e47b916124e909d612a82570a7e09d45904c8d8da2557c97e4c8791d223da641c61b14292a5e8ad912894b32a5c52c418b8f561e443cd818a98e3084410780188657575c1954c6583e237aa561cac3186131866308c651b6608e46b14c65848608dc8244c61a11a35f411d9022986331c4618824304764082618cd790472357a299c2b10a6530362298bf987d22fe25fec69b0b9251625fcc7250f6649a41bf85f70756177c8304bef819a0e348b14be98db611e25dbc6050d8d1bbe377819c92cb082c1028964974b141c28484d522e92e8e37b82a697430a7c15082b927812e7620b92c096c741fc81d82371b392b0656081cd16c629525c6c6dd0db60b8c9ae93c9053d2e0e30d8d74914f2964453894292ff08144bf498b849a097a2aac555131505560aa8ce696ff1be43b7c69f0edd2dd627e84ff22cd0a5601d923d1a360a542ca4b25820a3a12586c0d123bd228e23e84471099129e1f484a690e74904911848b27025072144c023009a3c3c0538f988253228c586887282433d140948289024204b4681428982520a246744b0d85aa21f257ec98305aa292a57ccaf91e3a3c7c6f794331e352be60938af891470b544514af99f4e382c7d194331f490d961b2871095eb365c1f88d9a95e702649ca4ad18be6508a566c2391b052b26160945b052d21460068850958f0af42c04ac38f460302377c6ef2a952ad64bb84a313212ac61e38d0e9557126c3014a9da05a122c81a4a9785aa265254acbc725e918d631a84ba952729f453d84f495230cdc32a8075232d184e3098f4b0c26499473d4a8d8e5a1dac1f5870a9517194c59e4a8589ea0ee487d4a83a47e00641088ab694fb194c2d6820f0bb529ee34a8e21221d29e68b3845a92271b2c42b4411878e10423fbc913221e0ee427a45a78b4e1fda3f8c26b20b9171e2e387f093033a4c4c04a718ca2465a443c66308ee42521a0c005068209b475f4885910e2212537cb9d156113e636d86e306f50f2e07f83cb09f1156e568855b1541299e28a939c8e8f157c3a3499d8b462c222a8c33501f1116e92589b285af116c2a882d713391f7679e87dc94bb02ec23c4a5384ae35224b4c96929fd06068da81810e6928a688789fa944300dc1ea496d80ea0cdc8aa896d033101c603894a0941b0cdc8fd44b5896a46aa234c469145127d6407931093e31074315496d819e25b24e8c92922c52716a7a896d2a091f1e34394aa81f303e43e349318c56331a494c0172959249e59891fa92372874a1a81968b3b06e42ce47ad8f5a2c32453c1d115950ce60158338907720ec59e44ef874613ba3f3c0c901c9135e34e84d68aa3116c48d42d78aa20b5a268c4d10fcd0b0e0578c6084e31b3c13841f9833a033c87f40c980be01249748833101e03244938e6915960b0c54d40c9819207e49748833101e249c0248e69114d)))) (q (q (ReplayFast.packedGroup 6 0x38a47ca813101aa40c42c580b5203e1194144871d0e3e1da43ed8471011218741ad835d116240a2204c47d205d0e4e7ca85251aba0074819806f08ca0354818858b23fa04c438c871d0e3e1c8c3b487db1f023d6c204902b07261114225842e8727119406a9031013a023ca018063094a3abc23e8392881314946ae9033003a11948fe871f0fb61c6439180d52062162c037808f08a62d2c4519403081114fe817852d08fa1eb4a1d4525a05a02cc714903300de03548188525205614fc222844b2a8a40ba29fc0d5206211fc7ca903300de119451287d70faa49a4a06872327f60c7e0598e291f2a500c757809d011e018c18f817702f614b4299cc331eb514967ca80b31c52035481884532536289225ac4a70fae49a445444999eb610be77f902e863f0274047940300c6489c2044287a44622a2037c0d5206240d40378583206501be81a902d00de38a47ca80d520621194161828701aa40c424084650932357405c901f05520a94814901b08e21f5c3ea92690e460c7c9f5902e863f0354818809d012210bc9c38fdb03de31e45cb8265063e12b4033442f888a114c2178389205512660d380d520621204232809d012612643eb87ff094a11142258453205e40ac8cd935889330074232871b09310a1e81c8f9508ca0354818828710961f5c330846505df49a495042879f2a03548188465058501be816903500de40d481783831f2a069c05a901f01aa40c42408465013a0a1c80d921d05dd0a1e05a80b30122278c1418c7880df02d480f80d52062120423292bf1f2a035481887d70fa649a40ab80b5203e02cc6ae80d52062024c15582a52072406c037843d28d6005c1be8287172e20bc2ef8b1e80df02d480f82a520360aac81c80b300de36944f144ad82f63d6a24cd1fd2065123e0ab87d288e3119406a92bf2061119606a8437a062104681983f1205910267578393876e40ba188c183174e043a06ac09d017a02dc05d8e291aba007418880d5009a0cf441440d58176357406a833d20650d269148f5a867b0fe481640d581aa40e47ca833d034e069481a846520510cf638e87690e321c8c38b8347062202ec6ae8f95016e38a405e901f013a024419e8eaf03064da461c81d9157a3f6c132835d203648540f79029061e45843a98f5a867b40cc38c87230e2e488c06a90390176357405b8e29003a3e5405e901f013a023c1a4902d13962934209902b294e40d41db8061067a2af41328392876f05dc0bd8f5b019e509a1c9cfdb1b4a406a1a4d02f172640b21a2c58520690c4605d8d5d1f2a0b360989032856b0c7c80d40d5817a407c15580bb1aba02dc714801d1f2a02746048c0b205a123481983f923fa1c5c91187c5034e06840d190351eb63c4c4f180d5017650c406a84ff09fa0f741be916282573e546ae8de1025647e475742798fa6505a13acb6f16da1b920eaca7d247e188455141ad958249da0b0c68f271e194c0b089e70baa0ef40d6846b266a257c3b889cb081225820d6c6d7035a015c87380910f3e0a720d6c6cb0d1e1a1c3b8891908be110c49a895f09320fcc2fc94c3141105863668115088a194c1328161261206b410782790ba20a0c92d8b9708f2123c507893511e62eb4475878114121234014863b261506b636681612612045436b86cb0d261a3c3438691088a194c132891f077a0edc3898bad0f9620040ea82a10f021b9c013845f29c220944af8a09035a0ad20eac6cd2612200413e823111d50586347938f0dae1b2c08a865302c20a7c8bc873308c2300c37341618dae1a3c34381150ca617440b081d5053a308423c92f1092202f45078a09126a026c3ef8bad11420af440086030ee617a41898a3683ab01bc08a927d02c21b5c32981d506220ddc13a8345266a534c310839301ca11da13ac6d7022a49f4329816100de09940ea831106ee17442388275059a0e4c1a488ea87271b3499a94d30c420394331896b19210d265d688a10ee6257c3a2893510020c4c23f912a859b200c0e08a0884eb49f43a085d1059a09d40e088f3114215cc3a289350cb614ca166c65911d6313c62b8bbf18960b3462381c106fe0fa439b8c07269a2faa188c5d108e249f418891bf0e0648e41a48c4f18ae2efc5568c4b180e17a40578588869346fc36586050d1e1a1c348860304ea4ab43188345266a272431092cd276252f423b8807297d0d163bc87ba86230b2c30442758ba21a3c3438691088a19643018275266a27241f38621259a52f41a28477297e143c65e42758ae60d144af41d5a4c6283c0ea808c82c3194c2e886cb012e058400a89bf088611c450781d5a5a226244504161812a1744347938f022a1b5c343869118e2058493e827503aa0ddc96191ea84eb1a3c34892630725075693e8097011e0254366859f03aa09d45dd8311175a22844758773140e257c3dd835d06910c46047811900a509d68a581d58d0e1a4418841618ba21b5c08a84450ca60a7423c92f1141e28243c0893511e62eb4450848d00520ac442987ba822b1a7c19b8075022a455447c80cf02c2454c7ec847b14e243fc7498095012e10fc1318a9482c3455419b88f9019e045403a8177088a09942da816104ea207c97a8211041e31c46458b2126ba2bcc1be89e7076e1f7c06e8a0f0c062ed48ef80e5023a075414983e70c420c1456b8411282a) (q (ReplayFast.packedGroup 6 0x3c4c23f870f03460a8c08987630fa64f3495f835b2782407a089d22324820f74003811080df40c47ca80af02de40d4089902b008240cc15283e701aa357425682791c52123c9088499028a1c7c0de87db076e40bc23e806e84f302bc06a806723ba15e42228467205e11f425287d70e36021c7ed927d05064b9480f8b8704f240a2256cd5d20623e540b79035022640ac15283e702ee12642568e28893302bc06a801d24221c6438e87230ed2018c8f08f81088a1262256c1771aba40cc81880d503223d6c0d08b3b0ed24d7c816416fa06640c4152806702de05dc2568f13070a35747ca83e7293a2b9c3b644ad821a12b20b7cf950aca05bc28444ad8aca1422247c25b01aa240c256886882df40c48198583054a0f9c03383851aba212c0d380af01aa1f5c3ec848f0e361da490880870c3a38a41698fdb24fa407a089d03320620a941f380d500ce05bc81a858309023e540898f13070a35747878d310e3e05dc3ed85511099044e0d380af0902160c06a81131eb6031c5718b290e9605dc3ed85510949044e06a85250aa212943eb924f022514960bb81910a4a38a20b7cf95072a0a94033816f1e260e1420e416fa06240cc2c580af054a0f9c2b685510ae63d6c06781b928fe14fc0b74573a0620354186902c8adb068c818903301aa05dc59d87650e462d2c714819101c63d6a186c30d11511546033844508a615e47144511a62e2e2a152c511054a14de81590331aba14ce20289ca8a4f52247ad4511a05a40cc2888d5d0a4e111414490311f2a11fc1fc8a250fae49a438d83dd000647f2144c0d508d6117c7148289205d149e81683f904b6035403392d9071240bc14493eb1c521ef462081910ed23e540bb8f5b293a068481a8b3b190a40c2288c04100ce015a27fd23b27d51036a6186632071040e02080cf020624ac08341038082040c83d8144854b019c316425ba05a40cc152903107e2096c7ca858b138d096e12d83e720660a9481884dd01aa019c266902d081a31fc5e8942d09fd1036152825b205a2df41f390332062137406a80670af238a4206902b082e13fe6ae935f0fda148c232c58b1f2910be5718f12881b22a401484530fb9096e152825b0d8e133481b841b08460f0409b92ab06f1096e152842304b62f42161c06706910a96152806705860d2624884c085870b0c1f382a500ce40b481984dd205e0d2481a849309810d261c180d51b5e3e5218dc8c10a4d0b0e25d82a5a05a2f4481980d508d6117c714902f054a0b0c168c13702a10a9622f902f090a11ac7148f952066111426e80671e260b441fb9037054a0fe4a168d5c854b3e5478981a30142035403380f501f605145158c031fb6407c013938704da1c943908353249e28cc1528ae320520d2480d42d1870603546d793eb035640d43de852d092615f48b681b9059b2b8c7ad42c39aba0a261fc8287870612143db921081ab03547ca40d3820a040406984f484b7019c3df41df881a272a0bdc9af0a21055e0528cdb00c504ae14387ae81ab047403382cd1aba0354789811f24aa3aba06dc4530e5503561668d5d00ce40cc09683851d5d01be22584a480cf023c0338e29016604ac0338e29016602d480f8289206a3e5406a903108ca036c80d806f0506278a06dc2a5058501be0338e29016a407c14490351f2a069c06a90310b0e1204037809d012207ec12d831b20520d746804067851240d47ca81a701aa40c42c3848108ca027421784a50faa1f4c3ec87230ed2036c0ef81db00c60474013801d02ae3f6c6ae8537203e0b4403340db89fe3abc7ca80db011e05dc0bd8532885f03548188453085e40aa27fc0d520620a2481a8f950b0e1204232809d004a060c292902b085e46e4031442f81b603548188093088a112c9ac902e81b70a2403786990a5a036c2a5412b823a04aa06dc06f085e05dc06d84ff205110be7ca80d520620a2481a848100de02740478587034e10bc789856d0f421db40ed81272065149622991b9169513fe14490350dd6306481c442f81ae069c08d856d023a1e843b681da863f031c789428981aa40c4144902b085e0c7c6ae8f0f0e2e488c238c8a9205910be217831fa05a0a2481580b31c5200a406a903108a622a43dc940d0e460c7a217c11d00de378406b8baa851303548188289206610bc27f8d5d08e204c47ca44ff80de1a3434c85071f2a02cc714803700de1a3434c846501aa40c406b898d205a04dc7578183004a30f481783892bae4742238c42f00de119406a90311aba3e542c584711e26035ca18902d00824d7c3b487ed0a46137427f81a11eb60c748e844ff962a2cea238c0d520623e54238874b0fb6505a238cf95034601bc23280d52062027441b8ae300023d6c8d9835b072510be7ca9029206611c46ae80b9203e0d7415481a5085e38a406a9031011e162c3ae811d025a049c75791f91e2511c60d2842f1c5201bc23280d52062027400e90330b1604c48fe87170e3a49043e28769055e3e043aa90e11eb605dc7898321184510be06a9031016602d46ae901f1f2a09e481943938b1604c49ec91fc80df0354818806f051311fc816406fa06614946ae8f9502620354818858b1ab60a248158f950a4a357403780d520623024605801f00423abc7ed902d15763c4c27f84fd17dd09e65198278851340cc2928d5d0726) (ReplayFast.packedGroup 6 0x3d6a03dc08700de01ec81884b3008240cc81583eb00c60354a2381111aba40bc04f8485186a177c2064087810e40bc242806700c615e4714804120561134014837f20660fac037857f01aa2dcc3dc87bd0f621fb41d587830a51021e03380630af238a4037857f01aa04447898087153a3e540718dff1eb5038e0718f80822340cc020902b07d6018c06a94471aba484438b9223294e40d4a4c825a810f018c819804120560fac037857f01aa2dcc3de916d0fda2b8c2948f5b0fce033c929407ba066010481583eb00c601bc2bf847f0aa2029494d84a4808301ec818902d206647046ae83f900f640c48e08d5d00c63c64714804101aa484438b871d24821fb404384dd0212033406782cd1e25021e819806f0afe0354291407ba05a40cc03180d500ce11fc1f880870fae1f4c38d807b205e044471492111aba0e147898f950346044a088c4670af1021e8169033204e3e5203dd03307e2053a031c06f00c638a406a8087205601ec8188f9503223d6c0d0857f02ee02bc0ed876724d211c203dc0872056018c7148f9503223d6c0d0806f02ee15fc06a807b1aba008c05381db0ece1c6c973804c80f7018c7148193007201bc0338c09181640b403d84b308da01542ca81370a1101ee043902b06fe40cc0318e291f2a06447ad81a1032600e40bb806f00ce3024605807b02220a6c145922d0b2a3f6c80d9035005e07a4a5387b90e020e1418f41118afe03540338c091816407c05681db0ece49a4a539035052a124c25f84191681021e0318e291f2a06447ad81a102ee01bc088808702df47046ae4087a05a15fc06a80a703b61d9c3b4871b02de3f6c04383f9206505be580846b1812302c5778283052a407c80d8a9d1ab104460318e291f2a06447ad81a102ee01bc2bf80d5206202bc0ed876d0fb640b423f8111103a12aa088d031205a11fc7ca806f0afe03540bb80af00ce40cc1f8816e81f7111423384090949018e03781770afe044481580fb1aba3e540319031043a027c06a921109321c7481a87690e29018e0318f5b1f2a03ec6ae806f2066027c0bb857f01aa019c81683f924221c6438e87230ed2076ca4e81a5206a40a42498e731712406c55e901e80c73e5407d8d5d003a027c02e806f02ee15fc06a806702923e040cc87670eca1b7438d87232422018c1f3844511ca167a10ec40b206503ee7ca80fb206201bc1618067206605dc2bf80d5205a0fc423f816f82060e14789410383463774089876281f701bc088902b0586019c0bb857f01aa105416881511e2603ec7ca8ddd0ece493c08182cc82230b0c819806702223c4c10e816f04b73d6c037857f01aa1014908871d0ed23e047ca421d82223c4c0bb80671f2a40b41f5821d088a114c2269031205e0e146ae8d31206a1514364421d80520354033828902df0e146ae411180de23840bb816f0f7a0444816416f82ee01bc2bf80d50ed237747ca411186fe0fac014857f01aa52941f083dd27d640c42ef8089091a40bc81c8f95182a09945cd901f04d2513480d406f81aa019c15283e700de05bc8158111043a05dc12d844508c638a401482891aba0e148168f13068a018c3928721249e21cc5719035286e3d6a1a2c06f04b604442318e29058702847ca4289a422027c5d9425b80de0b0c088421d822201bc033821d08c615e210ec06f022205bc81582a507ce38a412d8d5d083240dc8168f95014208747ed85b906fe38a4014849100ce130422283ab0f5e1ecc911872522e20f8403290390bbe51343a4421d84b6357403382a500de0e1420c903700660444248816f1812302c26086c727763da41bc8fdd043a2d1a13cc48d26c9096e714825b019e3d6c15283e701aa484438b9241019a10ba12dc06f02221244152825b24a60f9c71480d524221c6439180671fb613042228ed1270e09943a4901f268a4f22088c111206506ae0668ebc8223019c08883851aba40bc15283e701aa40b413c902f054a01bc816848502de40ac0338111070a357401183e7035605dc0c88f951eb6029c8fe8d3103421c5c81a87c5092606f4143c2a3013506ae01c825b26020446817816f205601bc15283e702221064819902d1aba008c9f5934d0e3e47f47ca4111a0660444019803f17150446789902f02de40ac15283e701aa0a1c81693eb0f721ef4391916d15c63d6c088817703223e54714802901424ffa088c0d5054a0f9c81693eb0f7a45b45718f5b02de40ac7ca81a3022200040d58445089a30bc71441ab854a0f9c9f587bd0fda1ee43d8816f20560e0406a81ab075614b43c18c330a5206e41a242879e2640bc15283e704b603546ae828705121c5c9208ae30a4d0a266ae80d5242212bc5c5927d1c510a1e0b7902b00460a941f380d502ee2a1c71481911f2a3d6c5a291fc82df01bc15283e701aa10546ae902d02de3c4c144902f050e4fac71487bd1e3245b40c882cc85133574816903305120b0a0b7c06f00ce05bc22f834882df0a94037902d082a35741f380d5205e05bc1db819104f10ede06a83b682df40bc152806f205a10546ae83e701aa05bc1dbcf1904f30a1c714416f80ce0a940378f951eb60684816902f090a10546ae80a720660f9c06a817702de40d424981bd01360a8ca02416f89fe5272037d031206611948199031054a0f9c06a80671f2a02bc0378385205a))) (q (ReplayFast.packedGroup 6 0x69415b80631aba053c05780a1015a40c4714901f289240dc0ab87af24460fb48164157807a40bc1c080411d5e139401683ad075216e422282e91fb5053e01e902f034a0adc0318d5d0702010475784e5005a03549368c530f661d8c1d48445089a38a40188c2f02ee06ac80f922d029d018e20280a723e2018a0a7c639203504ae81a812b037e019c24991c7007a2e1c972412ba066010475780d52062162c0958d5d003e356a095d033206200f481780411d5e40b4095902b088e080c0ab412ba06640c40339035170e40e4208902d007a40bc1c1814f206e105c0954157888e38b20a7c14f22e104ae003812a829f49a43eb902682574cd4714400780823abc0c1800682230fa423f8085a83a1d2c9a68b72807b055c7148111006240cc0208eaf00ce40b401e8079088a118c2339031025640aa01ec15d206a40cc81680411d5e02147ad80c502ae38a406a8177010e00f4815411182ba40d40428f5b02ae38a4819842500ce35740a78167015240c480f849108c60ba481683f902c605dc7a1811082c7010475780d51e321f9c81584e50636529a0aec0411d5e02147ad815d02f23e520aec1571c52058c0ae807500823abc0d8903282bb055c714816308ce40ac033844508c640c40c9815d00ed064e0208eaf2066139401683fd01aa00c401d8d5d1fb63c3c38c87b104160eba0b1c0411d5e058c8158497010a3d6c0ab8e292066064c00880310876357429684051bae3e520c9c1632056055c714806700f205760bb8f9500823abc81980851eb6031406a8b1b0e7a0684669903102ba06f40f4416382ae00f4714412b825638b2042c193206a02140bb947f002a36b2042c1571c52064c81a8f950a8a125c9ad902b02c640c48198085088a36b41fe80411d5e1394016837d075240b4101c7b30fae2892042c1571c5240cc0b19031032640d47ca858b0a8a125c9ad902b07fa010475784e501aa21e41be80852059064e0b19031206603542c181931f2a069c05781db0eda1f6c101902b0506212a101c0af0b0603540d381db0eda1f6c1fe884a8363119c81584fb09ca24b20c9c1571c5210940b1903102ce40cc2c1848100823abc06a8177185e1114233902b005a13941fe8193094a1f5c3d987eb075e1e0c295419382c640c40578f9482cf3574055814e82c7055c714842508c6058c81a816702ee30bc6ae814f014e3e520b3c1571c52058c81a8463092240cc7ca843d0b0a010475780d506fa0e24815902d09ca0fac04241638a8a2c8a0abd03300823abc02e80251f2a02840c18157000e40d40b18f5b0a8a44fc81584e502ce3c4c47f857f286d059e2a282032931058e7ca8157206a01047578183000e40cc06281a103d206f40ae873d1bb208748158765227e48bc3cb415d8ece09e20abc42502ae0104757903301aa02840d381830b0a001c0ed825b0ece40ac93494a72059055e6ae809f029f40cc81780411d5e357400f80d5029e4fe4818414fa06635740338491029e13040208eaf003e0354222846308be38a481584050512060c7ca414fa06635740a784b308be14cc815414f9aba019c0ab815d095e2e2c174902d1c52064c0a78f5a82af15fc81980411d5e007c06a902b080a139445640db80823abc00f80d5092240bc8ff902c814b09947ed826d203e01743a482b900ce0b92003d031205a001c81980a50712055c7ca40a5a066001c81880411d5e009406a8067205e112c0528d5d01b60f9c83d40db80823abc0129031205e30f481640a588160a22003d0312056001c1fe9032800f40c481580d500823abc8198b4b0e4a1cf405284e51636001c06d415788fe0104757802507e2055c225902f088a029406a858b204e1f643b481db1f02069c7ad824b206900f60208cb100ce010414a803d08ce0e241eb88c3206240cc6209251054a40d42c1848108c240d432980411d5e0354296816302ce06c46388c8b1e261f0c5fa42a580ce119c9288389188201041258bd2852b32c4665428387ce0e240338283052a35fc8184295893e0f9c02093ad10390a0e1f3806708be41ec40e4203a46a478a079c1a300823abc06181830142009406a8067021e0c443a1924f22da15fc39191d90ece500c0798445089a13748158037082a0f44642837d206a080c384421d80823abc0bc80c501aa40cc10e8b1b1aba096c815427980823abc06281a10eae056c2968067248a0a0c81c9033227e40ac0208eaf018a035458d8739244609e4816428381aa0afc165901f035640a212dc389006e1054a0d421d80823abc0d08ddb2062029c39d902b227e40b429683f91bad07a60d080411d5e031478981e91aba029c8fa873b0eae40ac0ad852d227d07a602081411e263abc06280d502a240ac58d8b430e7106ae0568b78832715fc7ca848b00823abc06a8067034e02840c18b2703b60a8c3b39245249e06d4a0f8f12829f0104757857f02fe40cc088c0411d5e031424580d50ffa14b489f902b010f529c2a68b1a80f7010475780d5037a06e47898f951eb605e46ee406f9e1e2f7c4514041808240b2031c02323f90106031804117a1018e031807b1c5201bc0d58f1280df0434043806700c601ec71491dd0caa0104815806f01aa302460585090ade15dc01583190b2a3d6c186903080f7018c037857f01aa01ec78985090ade15dc6198f9501c6) (q (ReplayFast.packedGroup 6 0x125420d406380c6039456b406380c6001a041d051220a17a4877406fa0a6179c8784063a98213a201ec96b1f5900c641186c70d5a1bdc018806f29f500c641186db006218bc04281c107661082018d5070d5a1bc450986c710461b7436d86f7147a00c404180870a124eec28385650bae17540c384c70d3213541008415077a34747f18c1d0cc6568441f86d10f5600f40608063121e579489a88d4807b0d443b58dfd0b1a184c4a6927f007a162c27140878d8e208c36d80310276021401a8053011e046a042c5dd0bae0f146454083806604f4083403190461b4c36d86ad0de21b1ca83808329ae14242eb80310272477a018d5070d5a208c36d86d30062020e21083c5077a108c34f849309822e941d98c8b09fa459c2eb4031884610841de83c510461b7436d94d7298e14242eb81870d3213546668fe329a220fc41186f7084610841de83c5199a3f8ca8389d30d5a1bc401884232a0e10841de899310461bdc1e28ccd1fc6274c08c8359158501ee6b38acd1b8901be08b830280cf31c4126406389d645a447a403d929a49fc06085e50bc626b42c889bc80630d5467f4007800e3e5200fc3f9009a044c38b400781aa019c01881a7003e40c400380af0b0e38a4031902b00de1114620817703b600f43b3406f80de00f600f9031205a00f41f89032807b00f4817838324d2007c3cc903080df007c01890310b0e02bc01e902f0fae12a2031c063003e001c71480312062161c01e902f01aa01bc4384063a05a0f9c00f80071c5200c48188587015e069c01e902f01aa019c1c18063205640cc3cc87bd24d21da43eb80fb1675018e01e902f070600c400f90310b0e02bc243844722a1010623688471999007e819801f205600f481780411d5e139401880851eb6021c24381a70106018c6ae80a500f614b4a6891e309f6036c2019037066251240ce40db806240cc2c28a6928f223840728a6c810f00f4817801f205600c40208eaf09ca0e0406a83e71b5e40b203dd033010e1fa40208eaf0062007c81584e50b0a035403d8522810f00f481780310ff62942042c0c502f214d46ec9401240d020e041801f010a357429b80411d5e007c815802d006203541f3804d0e3a1fb48198585238502160428f130062159401e80411d5e021c0628f5b036a053c61391e2810f02147898067010e406c15782b101b5021e0428f1301ba407c00f902b0062010475780d5205a03cc043903281e701047578177030629d471440dd80ce0aa415580dba052285c81c4085807a40bc00f902b00823abc018810f01b635740798e29266a010475780c3007a40bc24380d507ce021481640dba2da1c7404180411d5e007c815802d01aa0114975804c803f00c40d380411d5e035406e80db1e26043c9278767003e0a8c0418102803f00c406d8f1300823abc061801f07ce00f48178487034e03549029421014e407c8738d5c81b703748e08d5d02563d6c0da80db2065053e03382a30136125481c82b705620ad481440db814e00f48178031090e069c06a80670b0a036c14389808257357405380411d5e037401e902f0062121c0d380d50a6a481c3ac83470dfe1d8c151810383b20d6c1698bc7203d007e81980dd0062069c0208eaf0b0a05bc00f91fd16d21d5206ec0411d5e05dc0c18f191c5100c601e902f0062121481640a580823abc81984e5007a40bc06a8f130282030c9b0815d1c5100c60188437206600c419e8d5d014a470481540a5a06600c403dc3eb205900c60529039025640a40d29033206a010475780670062357400f80a723fa064c38c871d05520abc3918769203e51a40a7807b037238a42c58f5b04fa40c40bc873b160240aa018c0a5207204ac8149033206a00f481780411d5e019c6048c0b0062055c15482af203e51a42d781b9037a3f6c7ad8141018a05e406e8d4302a240dc81585b9070237641d687b50e7d03760208eaf206a029481c8067025640a40188157055e51a40dc8f5b02f206f4789903301aa40c42c58103205900c681a849b2066010475780d51812302c05780a1015a40c4714901f00620374a24829b037206f481b8bcd028247041d28fdb0bba4d8481592370b721cd427288b882af40d40529039093604ac81481a52066010475780d500ce49b490b87c50f661c8c3b1814f1c5200c40ab817702f201e47ad84450372026c15f901f06ba07842c58057206210548168e2d2055055e0d292170e461f143b1814f1c5249b43d980d5164e06ac59d857f203e40c49109449082a40dc0ab902a829f06940208eaf01aa060c0038c3903560764132901f06b62e6a052c12b2052069481980411d5e0adc0a7902b02c638a401280a1000e02940c9816e814b40cc052833d1ab902960b18e29000e010475780a1025640a415b81a5206640b41fb9217206e1c8c50780a51871058e0a7902b206a019c6048c0b02c60f9c208903109262c0478c846b02cd058e0959029056e069481980411d5e058c6ae801f014e064e8f891fc82c7053c815812b20520adc819903500ce302460581632062124c5808f1908d610540b3c337108e165425e4163834a035403380af0b161cdc59387db01f705dc07d8c4082bb11345aa414f807a40bc819812b2052069415b80631aba0104757814f02ba38a4050844d1e92485a0aec3e72669053e819812b2052) (ReplayFast.packedGroup 6 0xaae92c86f70d5a1b0c1408301039a0aac2e88345188a26345d58c1d04f90d1637b86ad0d8617242e892590602291434e802b14fa084414e8377154e484a155c6f70d5a13b2140c5cf0c4d09f609089cb04fa21820d0c69d0d5a1bdc3619259060207343c282a7099a0a5426c800509fa046c9598095012e06841bb83331ada0a04214866b1552530c4a78ed304d23b12153cbfd13190a562e88b64823f41b4960936100b601646088571011e00344c6811b09aa445c08f89cb151a218208fc11f04623a0475381271ccd09f639688990ed50726020827d03910a0e20589ca84fb496418092c10d5a07346768eb91d6a093e1fc89ca8393496418081c90752272a0e6c349020907268369361262630442b88ead000a0f441368e9482673adc75c83fd1d65041e0e681c880d3157c105864b07462bd2020c069008103ae06b884480d31bdc35686c30c362b6c19a925906021a7403493e1103615d42bb80eb151e12fc35b80bd016e0a9c8cb83c70cad03ae9f0857724b20cd41808b331036272c37b86ad0d86181434e846915222f4410a810700960a0c07591f90496082c1274107919607f409940698dee1ab4361861b15b6181419a925906021a74034915704fa2f441ca8295020e232a14ac69d0d5a1b0c302827d1396012c075851b12aa2b2a13ed157139604cc025831901d72ccc1d980eb1fb208544ca82051aa504ce46588df020f4aa4099889c80d31bdc56d89cb0d5a1b0c30d925906022a3c25d83cf020e01a445a8431117501a656d84bb0d5a1b0c30d8a8f1396146c13e8ab3151210d4034427d9396146c1e784311536082c53183d8820f231c5658aaf11360c6410583d88083010450040eb96660ecc7ec82150416354a034c6ad0d86186c56d8445073e2a3c25d83cf21b9010614a85df24b20c0437b86ad0d86189c1a280eb040a01040838de700d1041e19a86f70ede1b2c1da4069a4b21ab4180806909b62632034c69d0bbe1ab413e94a90a0e4964180911b032a2b7c447806917464acc62281dd068e04b43884069a68a02d41de4041852a0d1407585df06ca496437b86ad0d86189c19a86910ede135426c86990d2a0c04262869d00824c4c58684f3020e25ec2ed800f24e205d412682ab191e3fac66c85931395010637b92590bbe0d941b786ad0d86189c19a86910ede135426c830100d201049f043eda306158a020c575008101a62df8adf0242223a020c335103653bc92184bf00d201021b2c6f706c90dbe26c925906021bdc08d8365a68a28421a2c5df0dee1ab4361862708f627b413ec691076903ae92c830110fa272c2ef80eb24b20c04262898281d7012c92c83010dee1ab43618627098a0cd428a80eb07661dbc1a293e1103615d4568827d11d2246c25f80b723f6460c1b2434589762ad41a24295a4b20c0414a92e30c4213144ad9259060208142ef89e5111e20841b743c7854223bc14b4295a4b20c041e386f71046450c2628605232a0a521e8ceb7000a3ad49008eb2852b0a544fe43c7a4b20c0437b869d25c6181435f8621098a27f414a8fd92276244c03a88e312310a564f2820b0b46223c21989d901d6453c9578294878b04c499943bda23647e408d894103290ede009800d231e2a9a1dad2590d0e0cd418088e3011a246c28343b396662582141c33524b20c0440d81970be60a0a1d7d45923bd0eb674f8ea707fa3a921d5d0eb220217a482743a98cde20b420283f9207d0e9621e8f4e873b2e1c1bb416b8c8e26fa089ca13224e0e542678cb90d961a8489983b10782042c3f3816b1276458c351811287030c244cf8ed883bb077442d823d046e3a521bec5b115550dbe4fe945d14010d262668de6823f2be47d48f21023e3b3a1a3cf8f1a5e04bc74043459b7a4c4c77b42fd8da22c243c88bd4852b0bf433c829485e725643c1895c82a7279c4944039985e00e4082818126c1034e1e382f302a600fc069410b899e46d408540d381a613ea19eccf51dd2102c77543278ac203bc191c20b05fe2f1433a878e863f44f48b486d1059e08043cd8b4d05310c6e0a980488633146c28a8aae83c31bd40f041ab834a06aa188d45515910b4e1e08a9285a3157c27742cd8d4245ca03ec0b700f90b2e2a98bca858716a45c142bf8aa62a9215bc36f12150ad63ce87a685631b2c41e42af89aa26aa155c36d13c10a9620b8712854704f4944429b882e282a14ac55f0b75086e021821a85130c044704287873a272a137c55d04da09bcad54283a236048213ec6f7190d09e6365864708810586369816084b730745bb424b91961454559421da6c2016c9608a5c84072abc50983a114cd07a6926829e83c31bdc93f41db90fe03ac4c241d9995e01220dfc9792af900c6310803083730b048e782988363047c18841a78d524e220d0c34d26e9037610580dc83271b94342832282f3134448b40ed8ac203b20b7c3b514dd01ce19782a1130e01cc12b801882cf13c4516416383322e64020c0b70081057668e86ee82af4d8437741518a8e445a0a7c69f136904ae196825506960c9a089c05f2411033e01c80cf03220402081cea91d7608cc67e40fb9b2608dc83e40f3a82a364a06ec20510f5036e4fe895b01b6259c02f80db85c615ec10a893d060a3fba06ace9b1d8e08f467840a58d3250e41ac824d222d021e0158a2e810b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c30d861f13964964180869d2236035c08287850206041c42b82150b3e166c5d5800d01d61f042f888cb1062012c46b8cea820f496418086f70d561b0c05380d70c36187c34e81050f0a272c0838bab28b2214407588850be21ddc0ee4107820a272ca7589f309b2046c2148ca91dfa16142c58ef88207186c30f89cb079e040c25d89510679040e355861b0c3e1a740818785175615d4155888528b212fc2f880bd03b9040e2cc8a6502361364a6340d79a2a4962053c6f70d561b0c30d925906020384658886a8117007c02080a724b20c0435586f70d86186c30f89cf04164964180810506aa022c53183cf19ea304474f408ba4b20c041aa810501ae022c36a821d0f09035e4e583a113c9022e92c83010c0a272c1aa808b020a082c06b892d0a2a0f6206bc60524b24f7c10586010e9a0c0434e810705fe1e343c788130fca213c1018ad122e655d2045c08b10dd029e37b86ab0d86187c92c83011396012c447408b9176237c2b0832280fb04140198180803f496418086ad139e007a03bc20b040a25d200fc10300ee1bdc8a18823008249641808105003e446c03e8adf173a106414080770dee208c03e841924b20c045ce8adf003e446c0208105020606f203ed2590602007c0208105020601dc37b91430d5a1a743c28bd700fa08540ee93450236004c00a84d901ae2f9a03ec69d24b20c04356801f02060104082878517ae047c37b8077228600ac053836900fa022c93e805d13be26b4970878f0ec227944fe88ed031a082c1898e9680fb26b492c8301020a001437b91430056029c1b482652236208c30283e725c21e343ba89fd041601f4320809f0256516408d8097033e4534090412b800a181c75383c51d01048610592e10f1a1dd4167824510260b7c1328b110ce228041058005229e192c47683530cbe39fa053c37702564aca03ecceb048e5164167827c803f496408f80410602041408186f700ee450c35683e70d620d6c0e68121113a007c132807d000a04840e485070a12223426384d50aca029c66a8860814f0bb4768933300d2056445b407da4b20c0408287850dee1a74598802b0f0a06841489500803f04841f3821501ba33ac7538e811cce029c0d18295003e3a942c585291e8e187200fc7c100fa3a8400d8ea3090a007a14ace8107ce190468b81c90c0d073692c80410602041408186f700ee208c8a186ad15be2e7420c8005039206f410a82a711ae3a7c7538ea11d4a39bc7339433061906f6002826505ca23b20d0c1dd221208ac11683110e66003c4cd412b8026516411581dc823f01040818077039a496418081050342496408f832d0dee450c41186ad06021a7452281c902560a541b4834d053e07741db8adf173a1064959898d037a0e3c2844295865a1ab492c83010d3a0a52172c70b0e5a480430941a1a4b2047c18081050dee450c41186ad042a06841b481dd15be2e7420c800505ca072415342e5842a235c4368ea71d423a7ca198ea4854f085438586070ed61cb4309943301b906f6002847311062484459870b0ed61cb4a1986128343496437b9143065a0c0408283e703420c941c3911b132e06f41bb41a1a4b20c0435681a0839b4964196804106021bdc03b91430d5a1a740e68295948a0edc4c6869909aa0c94a688a42839b010403b86f72286208c0819259060204140e6811f065a1ab434e8369069a0d2c14a829fa8b24acc366898d0a121a6426a8c1d230a50e48be8219050a00d420e84930b2a509214ac26503ba2b7c5ce84190cc629141e88eab076e08c410592b31d9e2be444641cda4b2047c37b914310461ab41808215039a0da40ee8adf173a10640e48281800a08542138ea71d4a181c74f8ea1286621820e6d259065a1ab418081a1064a072688d8fed0a1106f692c821506020d6c04593d705724f249bd809d017a048406e8ea71cce33ac7528e81034619041c941a18d320bd44c6411fa21252048c18386820701040814077808201dc081d25906020384658835480f3135488b40778d5a010492c830102064424a40822b23065154116945b001e004c65583870122025402c811b0a0e142426384d50aca01dc18883410242227442f815910ed01de03b807900561cca081c6f70d5a1b0c020925906021a740e481cd023e1e1408181a1050206f44c6850701ae0a9a0dec03b24b20c0435681cd0f0a1bdc361869d0d32133414a829f06661f040de429fa4b20c0435681cd0f0a451213ed2b306ed06f644289ca8343040c92c83010d5a073408f81dd06da0da40d0898d098e1a6426a81bd0a1204842b28c1d10c20c9444e8159111106f60ee925906da1e1437b86c30602046c04a80b50c4e4ac417241a1816a496418086ad039a1e1437b869d001a334403b865517b5040e35686f70d86189c92c83010d5a073408f8785034209f41b4836d0d3a0d1c32982df05ba0a7c1b2898d068a135426680970446040c41894d11191040e4308121037a040c2cc891511ce0c6477e4365802653ec06b911b0eb50d1e92c83010d5a073408f8785034209f437b86c30d3a4d141a282ab0b8a2ee21a2c98d0236135488b81211062218213ed25906021ab40e68a450dee1b0c34e86270ba21724155898d18e213549a2811b222e09f2155c4d90c7d068692c83010d5a073408f81dd0556142428086990341) (q (ReplayFast.packedGroup 6 0x18c1f3826501a205dc04682dd05be08b4184862506f2014c85e8d910a22392c4b79332811b03440898bd10782033c0468ad4819f04840898bd107860ec40318b7d00560d0c8fb80cf02020c2427c408d97a20f04353805f011a2df473483950d6a20cc407851e82034d4415040d197a2044c1e08b7d00c6048c56a408d96fa2f441e08e690242044c1e183b100c602343508cb1055e1be42cd8f090aea04ac08085b30bb2034499481030d46288c56b41038bb232acad18663005604cc31284230206234c61f87e7127104ce35495a30df2198c734841306ee383c4698a23127104ae090811310c50486090811300c60c2c5e88b7d09ba15fc1f380e509c211dc33185210fd2488c6f495a321664fac856412390821f9a01ec35100790486072812102262f441e0839516fa547c56b855b06f23a1a090cbd1078227f2089c0630989042e51c812080c72f445be878b099a044c09983c10fce048c00f951f0216155c1ca80631a2a04aa031cb7d0f1613347f8811302660f0403187e70246007c0858a290026155c0468145049207ec46e89ff08ee2b3a0a2c02b13661b6c1ba412ba5562b5c1bc812a8267048c00f878b16fa044c3f3806307620f041ca84cd1fe200acaee95e11ce2534412492ab15aa11dc1bc88588247018c1d884cd1fe200ac0a28e8b16fa1e2c08595a302261f9c03183c1072a13340aa92ab02b213340aa92ab0f16042c5be8123028a044c1e083951fe2023401586a1249626cc36d81c30fce04ca0aac78b02162df409182d72b460514009811300c60f041ca84cd1fe2023401586a102aa492c4d986430db632c468a80e114b61b443c8815d11ba0bac17d415d8fce0e54099c379026505563f386ad0d5e0552091c1450226018c3c5816702461abc0ae4123996204e43c58b7d0226133409b808d00561a8409191b10db626c45c541678f16044c03184cd2556141c0aecb7d0216568c3f383c1072a0566356815582aa2b5a0a2c3b11469044e03183b1078213347f8802b02265214af04113811a0f042668ff10d422ce435686a316fa1e2c08582010782044ca8f814482ab25ac18290971272055421641458d5e1ab456b878b16fa155c1e08395133a27fa089c78300be1764486409b8032575c6fc40638f162df46528063013614bc0ac409b80c632c407a8ca507620f042668ff10f1602345be802b21f6575c12b850311ba26cc36d809b1a2a04dc52d8145069613e408982df0c4a30a49229338828b22c45f1928682274ca427c409ba776460c0ff4063876213347f8808d0d42018c35792ab22ce045c00c4063996203d403183b10782023426686a106c2458a031ccb102261b1c65283b1078213347f8878b16fa00ac8e5821903de05140288c2f070a14244b98b5f01360af414e84f900c5026e1ac809b185214720a2c3c1099a03d4350808d13a21a340898423149a05141e084cd1fe208640f780f5194a0ec40468b7d00561a845ba8549062e50e49f0899282271e2c2668cb1176249bc1d883c1011a1a8426689250d5a1a8c8e78ca50f1600ac09e8bb108463a0c284849302ba2d7c5c481ef060a0a741b5864306f2059c7f4817302264bf20b9c477110e372c11b905682cf011c2be415d899a27ea0acd1d1281231048e38296811b2df401584cd0d9a1b5436584f717a2568c046852f23a605643c5815d0af232947ab415d8d96568c04686cd05623294a0441598d0e273a099ce6915ae2a64095ce8715a9048e41d800f08b504862ad9198820f189c36340eb8b4a272a052ca53049901f60218035083900e64a992cb022a5722019c039020601f401990e301d6070400f82c115be1ccc052810729a6048c3df8b9d0122023c0ce87cd133e0e0409083410c29048e0758adf21c60dc427c91d508f2003c0b9410795be4b042b88be906f5029627d83bb258100e60198107007200cc65c90e303820b0456f8297020603ac007822500a6016404787cd06e2029427b4107a1c607041608adf052e007c07580c9020601f40198107001e08940298059011e13e40ae87cd03a60482083c01f0382438c075803305822b7c14b80c9020e01f48ea83730df205ea090c99f02ce3b1c76b8e9b04da21d208fcb5b16ba1b92083ced71942076a03ec07d020708ac116800f2a9d01f6199832d225e0cd495d86e30066438c07581c106b601f4007801300a6016404781d314ee046c1ed88d720063fbc74d8e1b1e1a3e1c53f8123004a068c5b5407da1c603ac8ea8370807313ec01b88da8067438c075837100660cd40904033a1c603ac1b884f90372047c0e0810321c603ac0e0837b0df20dc4083811f0f0600e416380332a962314009825d194100ce0e0807d006625a40fa8b7d099a34744e4805f045101f69b0812a8073041401c807d063604ae539821e824332ac8ea411f803e2812083c01f12ba007c17981038636010203ec07d0fcd03ae00f830881af30345f940a783da1222045c8cd0c16232a02dc20d0649012e160945b053101060828adf0ddd007e00f86f70d561b0c30f804124b20c0404589cb014e012c83692c100b64c4c02c8c110ae2024400783ad044e04cc1188ecf1d920ff4766404b8d56035c9c680a70dee1aac361861b0c3e272c92c8301020a03ac025824b19f503ae92c83010dee1aac361861b1195035e05386f70d56) (ReplayFast.packedGroup 6 0x3741fc823b847a3132117caed17e20fe45fd422989be09d2111c0dd1656317c58c810d005f08f45ff402380462c0c0178aec843f2c6406e823d18bd0436111810c843b037411d823915ed0436086821d0c0a10820c8c5e715ad043610e8191021a10820dcc1ed0582064e4888214821b1a7c34e86830c4a064c08692aa83271a7c0c980dd0372349410f8b7b046e2e020dcc69d0d3e064c10a80dd0dc21b6436f822916ae0c141bb823703722d42114c1930d3e085406e86e10db21a7436f830506ee06e426f8c1f046e31620c8c21d07ce064c34f869d160e2c0c58c837f0c4a2c4c2ef819115c2337c10fc69f0d4204e41d741918d3e516410a80dd0dc21a8436f84df07c22b743de83af187e494c8b6811d02022b8c0c88ae4843b22bc4e582291632087c10e42298d3e1a741b34193832631ac111c04301ba1a7c37086a10dbe08544948c3707ae11ac080419381ba1a7c34e8c4315f6088c63d86250bbe31b463b8193046e001a112c717244651420c9c0dd188602a437086d90dbe113c0c98c7d023e12340978c34844703741218c42843f103c2028c9c843b325c2038cc68047008c0108bec832700fc22440af971e2f3c65d8c1f1912329c5b380af056611fc87a41258bfe0de206ec0dd0d3e049410a821d084e063610f8be481bb1a7c09282150d3a1a841848be5127a03743c1897f0a2e31da092c193043a1b8434e86a105be049409a83090082351a09ac683255604ec8834125831a04d40c982df05ba087434f869d0d421a0c09280971e02284ca758945087218144f88953072a55844ff4125826a064c16f82dd043a1b8436c869d0d064ca41288309119e2bec1ba8bc1177604945c2418d83260b7434f869d0c560d9c4e5821d0d0219f40c6413583260b7410e869f0d0219f434e805f026a272c315818d8bfe1994967921f131d04d60c9821d0dc21b6434e8683026a09441848ca506e904d60c982df0f060b7434f869d0d423c0409a8309118a31da09ac19305be088c06482dd1e021e0c02f869f0d420634160881f13e62acc28781348447064c10e868104022c4497794e90cb2088c340860527ed088e3c1869f0d0a4474455833b070e26a20c6c193043a1a0433e868304a2063210fc683255604e487c41938326087c36f86e1043a1a0434182bd045e09fca74947d29d5064e579821d0d3a0c1463386810dc219fc36c86df01ca25ac0c982c126d653a210fc69d060a1a7c10a842717c9087634f869d0c4a1a7c34e8379043a1a743318477199d087602f8663199e196c34f878315a5085e49e8b4e841b1934ab441678d9a059c126420982c21be423d89ed11ee0ba40c0418b831621720e2c5130389080e324896283f74b6c13d4155ab0e41d2041ce2f02aa16dc71c406f80de020a0fcca570ea105b619a81f924e905163e482d8826b250c0768ab2825704ac2b540ff899e471462280ff02da04d2085c7d1021501be03785e30bc2411203dc14500f5076e0d282a9241e06aa0e6d28d21f616b42ea86330bad05860b0814e83972f0c21f41c9866a26dc0cb8e931931071628c8aae8387427c2e89000837f1bcc51840698746082c32580690cee19e42e094e505a1012ea2a804a837b29ec54284f68343007c312418da6522aaca7541818ca605843594173a7ee4be42d8408785fe1b3c3c68813010d0596052816482cf0cc4a77415d84d209b47f3415982b209ac1368c2a82b32f741348be082ab38bc53f826b1fdd05160a28237048641520a2c9db212504ae855812b017642e485e813387e2272a095d0ab20f6428c85e812387d6272a090c3e91395044e08084e6821735a46d985e91b95040e142821681ff471462283a481ef14544e540d18df249d42ce81c4819f01d492140878c16547202dc65323d2053a02ac727139500f626684f700b600ac031878b010e13341e5805501a2033c18580e5119e0d444b5909b1b0e04c401e40cf80b6133427a802b00c61e2c04383cb00aa03fc07b80d10d42142c06784d112f20ee435789cb0c4620ac53282230976046c64a40cf80b6133427a80ff01ee038406880630d42033c8b181cb037e053c02480390215033e35784cd0056021c1e580f7003213d403180d111f61bf4596405b899a03dc068802b010e0f2c3c580630206142c04d84cd09ea1e2c1e5805501ee0ee44c6868d0d5e25c402d86230a12124c067410380562634346946f194a44c202ac0550166066207fc78b099a1a1c6f340d18f161312043c78b099a446c29e8cb1032203dc07f878b00c61334350860f010e1abc2d880d11126032c704811305ee07c492581cb0792194c44a8bd081a300ac65881910c1e03fc07b80870b620344072810302421b344b58c68824332c407f80f70b621abc0c884cd0d42382408982f703e20822089c0ff0d5e1e2c52295d682074ad41a8831d1c1103461b884f90f9d021e5e88cb1032203fc3c5911b00c61a84858808701a2188c4e58893005614244158777017a124c423859481a31e2c88d806327761bf422e40879962183c0c8878b2236018c01580d12776021c107845c81a3198c88d862301b22704068837101ca2472068cc5b053a13e407288ce819f20ac4e5408d805617bc03192b1151d018e0318a47022602343c18bd10782018c23b866306122732046ccb10242044c5e883c30782))) (q (ReplayFast.packedGroup 6 0x3cba020c211041e194c16682d30fee24da019c05f196a038418d82011ef1008e45f805d00461b640208419006604ec2cf80a68067008c3408065008219f434e869f01ba1b7c312860303821b8456f82a10066036a020c0a300ca008c34f86e10db21a7435086df01520104aa38379045102a603280230d3e1a0433e869d027631ec2fc837880bb1a7c34e88af06ce017401180a921d2028c37086d90dbe08a2054c0651396028c34f869d115e551c06c8cad07e23302051c06501ba008c34f86810cfa1b8434e86df0146189430181c117f60b04102820b05322652051c69d198e1a7c1bc806501ba316466380230d0219f42fd81c1047e2fea032c0230dbe1b8403280a90d3e085401a8c370d06037408087310cfa141401180650dbe1b84054869f042a00d461b81ef13aa04f408280a2815302a426f80ab01ae02a407080a300ca008c06e869f0dc21a7436f8bfb198e106420b8cbb194e325c49e82a1053202cc56f8731058a2f3c08e8b8f0346030c0888cc5170e02bc2fa89488157035c06e869f0dc21a7436f8605021a2fec0558b3f1279043626f80a88157307c66386810cfa1a7465385ff032102a601186e10d4202ac02086df01ba1b8405482a101ae1a7c34e8216815302ac56f80228147008c03280a901ae019401180dd0d3e1b8434e86a10dbe30449b08157054213c40518216820b008c02880650276037437086d90d3a0e740a640d79ea2159432c80cd80be0e2a055c065004602a609d88be8147008c350813d0209019603280a3014e02a4011805118f61a7c34e813506f102a663b869d0d4205ea053c0230cfa1a8434180a70a0e351c066954a814f008c20b8c6b18ee1064639867d0dc21b6435086df0d062f042c58aaf09ca127408f40a380ca008c0518c6d18e6272c05383e918d5029e011869f0d421b7c01b83cf07aa0e2499a8474814702ec6f64065957e008c34f86810cfa1a7402e841918f6049402e82c91e16448202ec69f0d3a18ac34e869f0b9500be1fe89ca8047028c02e85df005e008c06e869f0dc21a7436f8065042a0a7405380a9161e2bc410e8b190c5602ac1ca841c81570f9c34f89290d422c0c7138f23160e2c4c58584452b1649a43eb8a2515d102a636f80dd0dc21a7c10a8911001e0a7449494590d3a1a844338243046e306c612862b015204741d78b51025e307a054c3e70bbe02a46078f0f0e2e488c2fb8c1281531a7c3508e271e46304c60b8075272204249a680ab16a1029e05186df01ba1b8434f802f00ca0854488800f053a24a4a2c805d0bbe008c34e86a118aa2bdc6028c4310ce087462f862b07ce02a46248c4d1c4e3c8c62c8c5100ea029c9c88109269a2d5c055c71f1a1902a62ef80dd0d3a313423f93fd1869029e06e869f0d42047409783af16ad028e01180dd0d3e028c10a81ef2682099461b8043007e029c62a8af7166a31245ab845308023b440978c58814f028c0f78c370086006c34f821504ca4d0401780230d3a029c121823718362cbc6078c2517e6114c5fc8c12814f008c051934103de30dc021801b0d3e0854132802f0d3a2c3c5788ad9160608745f9845316322fe458340a3805e019603280a315da08dc5ec40a3847a1e92032c0dd15ee028c5f0405d805e037434f869d0c4a0de45ca402f81ba1a7c34e805d0c4a0de48848b1918be00bc06e869f0dc21b7c0f6819280bb1a7c032821500ba109c576405d80ca017434f82150d3a08f45f2818d06110196054802301ba1a7c370869d0dbe029c58c862b00ca1072053c05d0152008c05385f5131e272c20f810d005d029e011869f0d0219f434e85f90c56107406e86e10dbe01960868b3e80bb02a401180dd0dc21b7c62f8c55189a029c59f80dd0046177c0548af718be31342fa8c6318aa017459a80a717c21a7c34e80db127a032422280651892389c62891890c7230aa032c0ab0bee49a43eb84a680bb037462f8c550156029c5f0802107ea1a7c370869d0dbe017415080db127a0324222806505820562032c06505de1c92053c0dd0d3e1a740868449014e0854624801b166a099406b40a981ba1a7c37086df03720374054821f15ed043602184488153090c06e869f0dc21b7c11f81b915d9008e054810d00460374121821f84822f82054c02301ba2bdc086823f15d9008e0868023045e2fea051c2331809008e086821f0146088c112841300460f9c11d871701520f9c8fe80dd047a2ef211dc413244608ec1f38bf128a22fb211dd22307ce037411e8c4d28a23122112c0dd0449088e051810d01ba088c112c02f18bd088e2ef8b2a8147028c34e869f163218943418ce32556287457d421f821a1a7c34e862b16322ffc1228cc68147088c2ef810d01460f9c10f8aed17fe2fc4209802317da0894054c0dd17c202a434e804d023a0c245f2421f81460f9c11185df01ba087c57b8b1915fe2c1c2098b0306fe08c457885f5163a12341ef926901ba2bdc12382e115d1087e06e823b01460924209821e8493088c051822f01ba1084124823d1891092601083e70bbe03741bf823d046630142fa8c63091a0f7c9a6871f23fa2ef2117c0dd162608f462c40a3821a1a7c34e89cb045e24c44e580dd0d3e1a841228af715fe2c1c15483eb16060f3c22f846b088a2c2c56c8485004e028c1368353048f069457442459396) (q (ReplayFast.packedGroup 6 0xe04986cd0395000607280230002017c97488330f12326c01980032926080c664800929c6036407788d880070004011805f25d220cc3c48c9b0042000c4f780270ac200e4ab989a7130500e61028cc905fe269c51340038d9e017c97488330f12154ca78800280431b3c02f8c9b0092116407f80208067008c00086a51936017c366832d16fe568497e8459002300cc00840239936194c072814d193603940b080490402194c19981910002017c97488330f1207ec010c049040224cc646400391fa00244964001800600040724003800605dc64d802713de567c01091a929a612cc21280390aca1662010cc9b022a194402f92e910661e2407280cf029a008c1008a3925b9000e001803d008a0042001c05f1936012410088ab25d220d40108003143e270c3278962808b326c02f804904024ba44198789007a518c65a403d80be326c02482012b4206cc646403980be4ba441987f3019a0b2ca5e402799361b2c32880e502f623b2010c01127e2326a001c1690005002696d82010635000e198819b162d000637c80010006194c0a7811508f6053401080d126c2002400f8003029e194c08a8049004200040a686f908f603449b08209066a233c065891b1721008637c800308f604540a78653003e00840e9804912ae0602010c00305a6053c0008a0d15be002614582b48007000c00f800106121e9a001c00311c24f842bb82b68007007c00083351666000c18487a701960a440864003807a007c0558001066a1be40dc80c9079e066459988cf06ce18ac13b911b10910006144878b0002000c0558009193609da004c00300021e2c05583cf0df20a2408e857f04ca0cd40bb835b06ce18ac7e38c9f010204343b287230012490c72e80a100c2009c00e900f054636aa004cc9f266a036c1488dab201e08f4844400380021be4329814f022a11ec0a680d1041201ac29784bf2291000637c8289103612c49f080010c0a017c0018653029e11ec1c8923f09920e6423b40038512206c4a3878b0002017c0018039093e2ae456a8aa10abe082c034881522bd000e302839500b6000a000c81b128e1be419a8001072a0024329814f08f61f1c348868f0d261b2448f88a512fa31c2004c00127c2159440d8947096212e43c58289000603244948009296626fa004c33513ba1be408680db02060a3448088f711e205b2001c86515a9000637c894727c2206c1f3878b023a15fc132833502ee0d6c11780810ece1d94934922f021601140049333124e04340a7801b00060004010808913620f5c00b8929100a38941488d6e81130f9c08e835b045206842ef80892016036c72a4089ab160f7c044815b201a036c72b415b8d92546c29685451252056c7aa410b82ee04742bf835b045e02043b3926927c2238440d84b9128e0f9c37c810b04460894114814f0342177c6d0958b0856368a085c3e70df2470446189b11b6636ecac585df07da198c085422f91c2206c25c86f90afe05dc1ad822f046647044d88d3e8467089469b422f8df2251c1f3878b023a099419a817700124ccc086814f045e384406d82911f1208f47d1422f82ee09941f3811d2666210c4d883d71c3224a41488f91047a3eaa114c2651f8e36ac99989271cba008406d900e844b04745cf804f02762d247768f351f8e043c98c8080844723cc64f804f1691087e10f82732b55087e367827129961d7c3b091910f520bfc1378362843b134c4f7421781de260a108c8d105aa243a107cd210a6a368a0fecaa9083a272a0e4c7010f71008e01181c883b3008c53c41c58046096a0dec02317b506e601186b68327008c5ba4191804627a20c7c0231249063601184f282f7008c4db4159804607f20abc02322ad05360118dcc8297008c553414380463c5209ac0231fb104be01194a88257008ca1e412580464d5208fc0231901044601191f2821b008c8b94105804646c2076c02326ad0376011924a81b7008c59840d780460e32069c02322cd01fe01186e4808f008c34d4041a70a27ba008c0cf0022304402080cf002200d464d81bd0425010602080cf002200d406b820119361ac44e58013002e083c30c8c9300ae024c05d8047099e036c658813d0255011e221880905ae56846464041819e004401a80570176206c07240118022035c0678c9b008231145e883cd252d010635880110612039403f80d7019e326c4e580410976011c2e8854e808f12ec02f89cb1b2242e4205804680ff004406b80d31935004664d959f019e326c4e58bd10ba2004425d882a808f033c100805f0d7220cc3c4910b08aa2b1497e401181ca326c0678bd10ba2004406b86b100821be440d807f029612fc3fb80bd03da011a06dc023042618a40f891808023326c0078011079a14e206bc03d0046036cad08c9b019e017c07282010d4a1ad441988350f124b6c4d689d9049a37342e9930301ad036eacf8c9a81af449c4f740cf9936012406780d703b2171c55840d799360124067811500be272c06b8a13038a570c7e240d98c1a203206bc02301ca012432889b70d221a1c3478693123e11a440d40cf993601240c78f830e9e2ac2057c0ed11d902ae01186f90666195402e80cf1fb201d447d89e9125e3a4c10c8b3c8153008c34d91672bae0bdc6328142814f0cfc18f40a3840a0b5454b913c80cb0e844e5405d8046) (ReplayFast.packedGroup 6 0x186c826404d9dee3ba40918eee807f3bbc0858ef6806300c4000403b80021814a64402da02a08f48484029aa0e0002011d423000100360069001041600040bb801d0c42187c0148023217500a6000801f02ee007430f800d2002552483a82312a46001a00ec6c70001003600081771c8600040068177003a42e43109459042a099401490b7214e01f428494c7091608640da80ab03ca07bc0f680cd20c6001c1878179055a094c3bd926902d2058c1c185e9215e297c85d4029800205dca3c86ad0c420034a1b90af042a0994006817718ea429c03e8485070608640b481e503de07b406987b920c6001c2a1927b055a46b200ecbb700010036000800d0d8d006e015804a801b0004006900102ee188472186632176082c011400d800205dc310892928b2085400d809b003207940f781ed20c6007400f800102ee1884a2c8929003600640f6800703de418c0f28215013609940068f6b00a2105c84f90a706fe00ec01487050ef64cb418a40299ed605dc006805100760ab41328127005200b47238ed5051604dc83a8f271f6602b40f58aeb2842426485b848d16b242ea01dc0c7018a3c9c1c28ed4803b007c13281771ed6049c6c6958720ea4d74145932b1c8e426404f801d265a4e4c026401b82ee003485a8f6b009e010c01d803f1b1a427c72380631daa027c39d400d800205dc093817f02620994197800d0c42014c1059001230a086401a801b007600fc6c68e4700c6027c03093310099014e09388ca801b0034029808b217205fc19783292212001c11c823520ea482c800408ba172049c0bb86970252061c04540538002390c0bb400d800205dc721801f002608ac0bf82f5001a049c0949367065222c412a82e700a605520bfc01f024e220418a41778002007c0bf86ab19061b1436d86dd03024cd40088ba10002007c0bf8c8303021aac36286db0dba00448009335134a42d417187c902ee034401989828023004410a4181a16a363412790a682ff42d4853824f1b1a4cd485a810b049e3634091909f1c8e41ec85c909f180641d438386272176070c2e8826d0462001c884829b133104c60948127824e04c46c641279f66047485a8127025a3c9c9798ed482633ecc09890b48253007c094830682f3005c0b5d5d704ae16020aec1331071053e10e80008233007c1aa8118828708144ad412b80ca0c8a089d479000102362b285670119007e00f800081cb00e44c840dba5ee12ea034c0690226039409580db02f2349a095d0d90a6a3dca072c1df01ca083a089c11303be03946d441139b7e036c86f406982ba1fe40898068823306b45924107820e04646cb853321990466091814f1b39041e8648d95049e431207ec079226103d687690fd049e36fa076cd8f2142053c85440cb8066284a050c91103da261a046c0af019501ae3d1870b19aa086c0a7872c80d33dfc881853521ed018e7238f6b02fe3b52019c00119621ab41a480630302007c03580330dea02842cd805d011a15d41a8816a806701ac01580f501fa133463f806303021ab408394eb25562ebc08c92670db61b4c0a180ed17a200cc034908121a607a2019c5b100561ab42668c2300be04ac01989b2820f03f42668c7f00c606043568507175e041a0bccdb70a6a36fa09ed0d107562532076c09901da0df2022cfeb19b2093c022406b899a1ab4035813d28f101ae0c080e1099a109c0bc806b031e1ab409e418f8302085400f86c71fde181452c889717a105e600f82e280d71ab4266849d0302085407a80630d5a13343e5806b031e0644076810502f2227a0c8c6ad099a04f44f1406b830208540358711185a162c4c8406b8f9603f42668c7f00c61ab4097810521f601ac5d78fff026628fa0c7c4cd0d5a04f480040638d5a063c266806314b604f609c850680c72f44369806303021ab410a801f05c6133409e8e430d8e04bc20b89e2827b1b4c03181810d5a063c10a801f05c613343608139027a4aac0978d40831f1ab41a44181898a1ab40c0911f0c361b6c36981cd196106062668c7f2b3e1ab45e88cb11a120ee407a8507175e499c36d86d30dba060400f8bd1099a31fc6588d090d5a141c5d792670d8e1b4c09785d1026e0b8c4f1418183b200620bdc65b0d52169cac191ba82bb371c45e8d2a821b05747e48fd3021a34ea0aec17b029a057469f417b9a72077c7e641779c8e41d4136900082eb28040b7c60b13f9040e0818a0082db0524065404d87ce01320b4c3e707b9058e1f383e282c30e5c4e5415d87e6272a0adc4a11395053e1f789ca829b0fd44e541138802272a086c3fb1395042e1fb89ca820718444e540ff8c2e272a072c3ff1395036e20389ca81b3103c4e540d18a1a272a067c52d0af9033629681748197152c4f740c98a8e27ba057c16913dd02ae26a89ee81431bd454740898dc6058a040c0a1036101ae3578ba880d349e42be405f8d9a071202dc29103790116022805b1c66099c71e405b82ba1fc2024c92928b2063c06982f6808b3f9c70f82691fe500f699a835f166500e625189ca8067005c0b7402783a2087a000c0011409008e32d8ad2804302b40ed4011a66a2864089400985aa26f2000cc9b002200045098c9b0042008c08a804904022b1400440238002279402f80af0a1e27da010c00100be4ba44198a132b862032004c05f1919)))) (q (q (ReplayFast.packedGroup 6 0x17c938819d029202bc07081790cf608b40cb84c704a214ec3fa87e10e2220e411a8123057d017e034800f0026322c03685db003e002400581fd00d6091c25d859b0dc6011c0078017037a5784aee81f500be061c4f1406d8012002c03481fd00d6173c092806d037a005c007800903de004c047832b0c7a053a036c09300d207f400585cf01b605e4049801707ca003c00481ef2b9e03240de832a80d729f400780131916024c04786db0dba063c0bf85db01b64614ae7824d02a101a600780130016011c0048017154617442e68069096e01ac0c88073049a04240fc835501a901ae048801f008e002c2e881b50026003c0048aa300d212dc0ab8109001617446458047002e575c049801f0122051c09f81872b9e08b427e81ff01b219b461687111072093c0688585297a3722034c00b0ba2011c00f8091045a04f2031c1f90231011e0058009017a02d40fe8033209a17442e680ad065e55da022c2830266362a005c0eb001600cc551400b809a004c005800f001248fc0488ab7002e575c36e822e801705740754009802e024c00491d1137e007c075808f0122004c007803302f200a45d28a61209a06840c981ed03e207cc0f780d318e219a436e80ab019a0634084800b016e02b4618806b0181002e056810d01ea01bc2c3820f186100260238093002e002c0fe85cd0012003c009808f012204a44df803302f22e94551811b008a088c0f04045822a01b405680be8017011c004801f012602440078013191608b400b808f025226fc05e80b7006605e45d2811b00161b740c881f90332033405580a913c5002e02380090976194400b8093011e024409489bf0016088c03f400b8026023c0498017003e05e40238009174a046c0d88139006612ec22280b7017a02441168129137e07940ca8135019a02ac4c580d30a0250dc0228e1d16c620e40ee8983049e039c078800b1b310026019818f0b3e023c0488129017a12dc0ea8aa3020e07340e98209050e00241254047803e189a022c20f039a0344388401f803e07dc009800f0b62024c048866929d1007e0ed801f0caa01a4093821503b6007c32a8091008e097c03481c3037a049c009800f0b6207fc02280bf08de07f2022c091016e0b6c02281d3020d011e0ed801f037a1b8c36a8013001e16c40bb808f002e575caee804700f212dc0314079811e0a3c031c6e900f1007e0de81db00d2049c00b800f003e05ac32b401f80d2049c00b800f07a605dc0ed86db0116024c0fe84bb0b36007c2a180890026003c27e806301bd007e0348127002e003c1e981fd016e02f40de810703b61b540bb810501ba034c27a801f052e092c616825b06ba07420f1c21513c5076e034812702ba07f405e80b703b600ac08041db83fa02dc05e81e300d2049c04881bd020e094c0ed81d3040e011410a825b90721c4412781231a95011616091cd0089094e0de86990026003c2d88093011e024400b8c1929d20b040db832b1a921b740a88c1d0b36036a128c24b0e22048c2998d7c849735ec841824f210d078e00b800f002616c40bb8093037a26fc02395d701a603740828069024e00cc82681fd020e02f405b85a110721c440e9824f19b107860fc819100fd065e2a987e280d305dc0d086db0da61b74034810501ba034c0488211015a3502034c1770026003c2d8806903ea17fa034c1770026003c2d885ff0126023c0bb81a1031e02ac06780330dba1b6c0cb81e10122005c007862f239a413410883e50c6a01a20f0c08f00f1065e0bb8013001e16c40c681a1031e1b7436d808f015603340cb80bd016e04041264197811e004c06681770342063c36e86db02ee024c04780910026003c334824d13f2286c13f8ff8831b1a640d086dd0da6065c0cc80b700da06340fe41d983c203440e641b5845a027c4f140f581ea06d46d881331b8506d6141814d21e50576019904c827b078c0ae871081b32abc47380ef03b901be03781b5036e04f40ec824b01b2366a125d0ef0493093c6e041e388a220e412781e2848f1944313401f839a01940ed4009803e002207ec01f01f9084600f8260827b007c09e4003803e000a0b3c01f042100060b38000848b2b6c00041e183c2000206fc01f01bd090e00f8be284830b0c00041d583aa000211fc01f171908ee00f8a588473007c4534237803e2bca11ac01f15f908ce00f935c845f007c1ab422999060002112c01f0525088e00f8338843f007c4e9421d803e26e2107c01f24fd06de00f81b68413007c4d0420389ae00020fdc01f158107ae22b80008183007c06041e9950200020efc01f14d5076e00f89ba83b3007c4a641d3803e252a0e8c01f12c9073600f89a28397554c00041c5a99200020e1c01f297106f600f88b0837315a400041b5803e2f220d9d377000106c69338000835b285400041a18d8600020c8c6c10001063e37a8000830f1afc00041818d7a00020bfc6bb000105e6356800082ef1aac0004163803e292a0afc01f1481055600f890e826f007c1a84131803e0b9a094c01f069d049e30d8000818f187c00040c5803e26f2056c01f05c5027e00f830281371884000408b8d8a000203ec01f14a9018e0198108809b208c000403f806600fc77d8ef71dde093c67c804d18063b340298eb700c208c475240618ba22042029c0011802024401b815f045a) (q (ReplayFast.packedGroup 6 0x11c112800d002608dc0114047803a18140898033142607ac02380538b7a27f2023c1eb2589001e00380fb01e617a4839403f8cb62a7a016d0c10136085411d820b2009009606381ac804702e450c9335047d008685f802f2149007e1438039155d006e580800c802f005c6c585332139005e091824f1b11004e0228d8f029a42a2004c017015a004c001800f00ae002403d8c610266042c1244017801248fa009c003001e015c0fe8aa30ca218bc004c1270006005c009800f0012413455186510036575c00f95b1009a1744010805d015a165c0d4802328fe460c0f34021803e003c004904d1546194400d8003002e00840b580ad002656c4aeb80571916175c011822d03ce025431e80630352061c06495ce8047000c007805702790086009800f003600248268aa3003e56c4084800300ae322c10e918300c6077c2e880df0376096200fc017001e006caeb80030012413455186510dba063c00f8de5043a005c00795d70026322c0bc8ca52b9e096403380fc803f000c0078057002e1b740c795e1014a537c0c880628037000c0078057026e01540e6802100124134001800f00ae2a8c328801b247e18bc056807a8037000c0078009209a015c09b80551546174400f945b0ca20734011802128b60b040128d531ae6360c133801b03a500960a6908b047a4042011c021005a36f2010c0d10046083a00fd04d0ba2000c0078057154619440108191003e257c012401f826e000c007904d00ae2a8c3288395007e007c001800f00ae004c64581cd027a04c415c80ad03fe04541758a3b018100fe0998935004b04f409882b9015a016c1e44021801a011462e401f9b3a053486640098006003c002c05703f9000e00f8033001202e405d8017000a000c7e88fc91f4e048c7e08a210ba2014c7c682311f31000e00480bb0066011c0358005007e0084012800f00b20474048808f0166000c03c830f013a0794036818300be43440c48f3b0e5241ac0f78c5b202a3df4582936880bf008400480bb0066011c0358005007e060c012800f003e016408e8091011e02cc00180790172017c03781a30186043c040874301a22d4a02fc183001a064400b800f2bae004c5108aa30ba2014c64584452b6207fc61d825702ce3c7a010c009017600140598e15008e0c3c019806b007e004c0478017001e575c0118e630122000c03c8df3021e1d0c91787531c06007c72f81231cb228842e88053191607fc0398c5b1ca10016048808f001202cc05d8003008e00cc03580790046008402f800500d204cc2c5812d1be22abc0d187ef021d01e600b800f2bae004c08d81790276022c36e8fe301fa03740db406b8026002405d800f004604240de80a48043017c00980090176011c00b800f2bae008c019802100d2162c55780f7026600bc00f80b300f2288455185d11916111402c8053028207fc0c895b100d639ac0c188e680d7068c0718c3b00d6316c73c40799e623b940d1808080bf008400480bb00f206f402f4079804201a4009808f001202ec0238017001e575c011801f006602cc05c809d012602445108aa30ba2322c093844500b2014c08e81ff0cce095c1268109011201fc730807920210226767907f1c823c840c1940318b62c147b2407f80fe388c1188e2a80ff01e480c8fdf1d4e17a4ab2407984da08c446c82171d7101a600f8033001202e400b80691f963ea40908fc31442174402981c71f1d01a600b802f02663efc7d28a210ba23e2c02982311f2d0086004801f006602e40108069005e04cc7df805300f101a600f8033001202cc05c809d002e3f2c7d48f071c2e048423f82a9035e3f0c3e28a21154617443908445270e3e3a010c0130066003c0048047067602ec01180a50212007c05980b900fe02e40598089024202ec04e81fb00d2014c01040899cc23bc4845818306ba055203fc02f0266162c19d8013001e2abc07b80a502122abc0d2807f01123b2c1ae807c8113069404080ef1e2e38f498c81aa80ff3cc46f88e6b154611145b8402180fe39b46fa8f3900423c8203fc07f204a3ae47158021208d01fe0d282b300fe39847788c3b02b643d203fc47f22c901e601781331f7e3e947cb806104623e2a039c009016602e405d806d1cc638fc1ae816301a201f2036c009017600fc0078059023a00940c181a5001202e405d81e500da1114551806f1e2e030c59b924f02c21d9c0d5908480df3cec79b81231e6501b60d28c3b16e23cec78f80d106ba058a035c06b00da01bc7dd81331f7901be61d8b710b163cb2036cee102663b72035ce4f0266394a034d0dd1dd643548438fc31cb6008623f81830041017e02f90cd21a20484864405f80be432c09190c6808f00240078059008e04ec00f81870176008c5d2405f805e04cc86240478362007c0198009016602e405d80170db61b740c781910202284c0068047045228845f495330da21e440a2803902be25dc104820d1535011e00480bb003e06440068033031e284c05c86dd01661b6c080808f012204a4313822d008e01840e781d91405011e00780131916063c36d85db17d208040df95a122d1007e00e8009001e016409d804d031e06045d2400b927e00e449140098066002c00f8627008e002c0048017003e0244009800f191601a40fe8a7d016e01ac03685db0dc6091c25d859b0aca) (ReplayFast.packedGroup 5 0x405a012c03313ca3e447ea820b01a200c44fe4005801624a432a915500ea03e461f8165000a0402011c65303d1008601880d0803f14c4062401d805227da00dc0ff0255006632d800b0032280406289fd135a05dc10582ed29224a8c9628a490cba45a401d839502fa284cacc88ec8033196c32c8017940227f4105801701fe544c9df88170f220bfc07080090aa6158402088ec802f05dc4fe80c703421b6c00b80070066256c00089e5112223b200bc0c70bf90056322818480270b544ad40038276000a008c1910005003e32589d6801b15940d9400b813e000a003c6dd0db60b0405082bb25de0842002c2330485000e0d886db0dba000c00282c1000e012c11480a1046e4e8c13f400780060b0400e8113006602b40038009001a0344007800b01062642005d3350016011400d400f8382086c00b400d800602b4160895b1c62491c650400980662792003c1b10da6000c0bc8025025e02ac08980050456460c08881eb0066284c00e9125104e46440a28567045a026406780ad0c0a00b483c4005811e0254001801d022600cc11682270452031c007904d08520012001c00d0012025c04a8003004a19ac1198007140100360048097012a000c012866b03d608cc0cf801d0c0a044c0198a130832105c0068ca513ee014c7348c6f002211142c5801e80233e847d78fb11f7202c4454926926f9002600480030066044c0d886dd0022013c028801d0832003420b81eb002618145098179002a27940298e69088a27dc00f8019070a53ec084401fa0ee428485480b1096900662c58faf09ca3a1200ac0330226002400e800303d6181450980531cd24654892401195be1bbc08c4009800607ac00e8605022600cc50980530006004c4f1800903621b6c36e81eb004a1b4c08981790066005400c801102310066a2c807525ea040410c80710086066c12a93b32822012200ac1eb1cd100460f594590066494c0a34009800607ac00981e28007000c004800b802e03b2004c003002606c436e86d30db60074089817900664cd40b8800d17d200242d08101053a004431b80350b920244131814b002a080c190819909860f6c005400983621b6c00e811302e200cc00c8215006a002410940198066044c0d886db003a05c400680190072039400f807d05aa41c200cc11303621b6c00e8171001a4cd45f480190452073c03b802f1ff9006608981b10db600740b8800d266a2fa4331803f0041000e0d886dd0da61b6c0898033003a05e40308023266a05c483d92c1054a00dc0068003174a00f408b9081003211d406b800b05d62794ad0854080470074019801300c2278a009c1b10226))) (q (ReplayFast.packedGroup 4 0xc1008005001e2762002c001005615642bf8003000e16d4100864522d2120c4d6800511d9000601980c513ca256c00088ed01de1584013801c8003000c10a800b0ca20804062895b05aa242400089ac801700cc0018201018a256c16a8909135a2794ad089d909062d842af88ed0f220cc417c82eb0145001e01980030402001c06289e513fa27642af802314021aa432d9065135a0cbc562855502f6120c05788ec800f031400389fd0006054c4768c710016007401980030402279407782ff0f1e202c010858e801700cc001820113ca23b407782ff0f1e1d842b281b313ee159ca4684d902d9001e08a89fc800700cc01485b50016000c07f8017048a06e45098025000e0314106895a802f16d40ba400b818a00a42da92c50066000c00580290b6a05d407f82450dba082c0bb81c5003e05bc00b89e514260bf474883952ba6106c0428a4f0fbe0092014c00313fa00a40188102805327f49de86db009900960058173009e1084a8a8d41077e087a001c0290066000c50989f7018a00944fe802d049a256c51c801f231500b60628653048235d419b8115140203a434a8ac50d52029c659808d135900960198a1303ad000e4fb803313ca002c509804d0db6009400181d70471000e02686d302f2072c2eb80310d2a4eec068812f0006) (q (ReplayFast.packedGroup 3 0x9e4958400f800e194c08f400d80160014329800d0cb6007c0c589ac801b001c08f400b801a002c476400d8066256c10289e501de0bfc3c391190ac20314354865b004e1bb400689f68017031400981430cb603140d380050012003c005895a801f001c2af89d92b6214c2005c0070a6256c419889d92b42193c05191912b8100164fe8033000a2792003c0110001001600280ef11da182c0008011002a1d1c4d6815913b10016003860b041618042d1879300360bfc1cd83a70f0e1aa400282f109961c32003c20b010d001642a88190cb61bb42f585ed091608840e481688007031c000c03313ca00742ac8001000e) (ReplayFast.packedGroup 2 0x100060012000c0070002049c002c0051401001e4fe8009000e0004302806513ea2154105800b0d9e032c2e181b3102e15943c882f90ce60064376400b8002181400d89070b79001e4fe80010c0a0024032832711d90016062800b001a0014003803111da0cdc08a800f026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40991 : (runProg 6 (evenMask 217) (s40991,get4 s40991 0) p40991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u53 := (R (R (R (R (R Z5503 u27 27) u56 56) u91 91) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40991 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z7526 u28 28),(R u1 Z5 1)⟩,⟨Z864,(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),Z864,Z864⟩,⟨Z1831,Z6400,Z1831,Z1831⟩,⟨(R Z2664 u99 99),(R Z6925 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4799 u27 27) u91 91),Z7703,(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5705 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z6572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7068 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4979,(R Z7845 u108 108),(R Z487 u90 90)⟩,⟨Z1439,Z5996,Z1439,Z1439⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6748,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3319,(R Z7181 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z659,Z5272,Z659,Z659⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2458,Z6834,Z2458,Z2458⟩,⟨Z3531,(R Z7393 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,Z7579,(R u1 Z38 1)⟩,⟨(R u20 Z921 20),Z5540,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6436 u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2706,Z6953,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z336 7),Z4830,(R (R Z7744 u28 28) u108 108),(R u7 Z336 7)⟩,⟨Z1128,(R (R Z5750 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2031,Z6628,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7088 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z5007,Z548,Z548⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨(R Z2263 u43 43),Z6771,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3372,(R Z7244 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5420 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z6252,Z1726,Z1726⟩,⟨Z2507,(R Z6856 u99 99),Z2507,Z2507⟩,⟨Z3613,(R (R Z7434 u28 28) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7608 u108 108),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R (R Z5605 u56 56) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6492,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z6988 u108 108),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨Z387,(R (R Z4880 u56 56) u120 120),(R Z7766 u28 28),Z387⟩,⟨(R u71 Z1167 71),(R (R Z5825 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z6682,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,Z7109,Z3115,Z3115⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5040,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u63 Z1562 63),Z6080,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2332,Z6793,Z2332,Z2332⟩,⟨Z3422,(R Z7294 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5443 u27 27) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1752,(R (R Z6310 u28 28) u80 80),Z1752,Z1752⟩,⟨(R Z2585 u58 58),Z6876,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,(R Z7463 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4736 u27 27) u91 91),Z7641,(R Z268 u5 5)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5656,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1953,Z6528,Z1953,Z1953⟩,⟨(R u63 Z2843 63),(R (R Z7018 u99 99) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z440,(R (R Z4955 u27 27) u91 91),(R Z7812 u108 108),Z440⟩,⟨(R Z1229 u84 84),Z5962,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2147,(R Z6727 u108 108),Z2147,Z2147⟩,⟨(R u126 Z3206 126),(R Z7141 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z628,Z5227,Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6144 u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2367 62),Z6810,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R Z7339 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z783,(R (R Z5467 u27 27) u91 91),Z783,Z783⟩,⟨(R (R Z1789 u3 3) u43 43),Z6358,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2619,(R Z6894 u99 99),Z2619,Z2619⟩,⟨Z3710,Z7499,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z7535 u108 108),(R u1 Z17 1)⟩,⟨(R u26 (R u20 Z878 20) 26),Z5510,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1835,(R Z6410 u28 28),Z1835,Z1835⟩,⟨Z2669,(R Z6933 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4805 u27 27) u91 91),Z7710,(R u7 Z315 7)⟩,⟨Z1113,(R (R Z5714 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R Z6586 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7074 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4984,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6004 u99 99),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6752,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3323,Z7203,Z3323,Z3323⟩⟩,⟨⟨(R Z675 u30 30),Z5287,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),(R Z6208 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,(R Z6840 u28 28),Z2467,Z2467⟩,⟨Z3564,(R Z7403 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7588 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5559,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1876,Z6448,Z1876,Z1876⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4842,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5766,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R (R Z6640 u99 99) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7092,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z555,Z5014,Z555,Z555⟩,⟨Z1498,(R Z6044 u80 80),Z1498,Z1498⟩,⟨(R Z2267 u43 43),(R Z6775 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3378,(R (R Z7253 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5425 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z6268 u99 99),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6860,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z7440 u80 80) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3876,(R Z7616 u99 99),(R u20 Z157 20)⟩,⟨Z1023,Z5612,Z1023,Z1023⟩,⟨Z1926,Z6502,Z1926,Z1926⟩,⟨(R u62 (R u53 Z2781 53) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4887,(R Z7772 u108 108),(R u1 Z404 1)⟩,⟨(R u71 Z1174 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6700 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u108 108),Z7120,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z599,(R (R Z5054 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1574 u27 27),Z6100,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2342 u110 110),Z6797,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R (R Z7300 u80 80) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z768,(R (R Z5448 u27 27) u91 91),Z768,Z768⟩,⟨Z1756,(R (R Z6324 u80 80) u99 99),Z1756,Z1756⟩,⟨Z2590,Z6882,Z2590,Z2590⟩,⟨Z3665,(R (R Z7469 u80 80) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z284,Z4744,Z7659,Z284⟩,⟨Z1079,Z5665,Z1079,Z1079⟩,⟨Z1962,(R Z6536 u28 28),Z1962,Z1962⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7043 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4960 u27 27) u91 91),(R Z7822 u99 99),(R u26 Z452 26)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5970 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2157 u58 58),(R Z6733 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3230 63),Z7147,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z635,Z5245,Z635,Z635⟩,⟨Z1637,(R Z6156 u108 108),Z1637,Z1637⟩,⟨Z2405,Z6816,Z2405,Z2405⟩,⟨Z3472,(R (R Z7355 u28 28) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5481 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6366,Z1819,Z1819⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,⟨Z3725,Z7506,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R (R Z7548 u99 99) u108 108),(R u65 Z23 65)⟩,⟨Z909,Z5516,Z909,Z909⟩,⟨Z1844,Z6420,Z1844,Z1844⟩,⟨(R u20 Z2676 20),(R Z6938 u80 80),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4814,(R Z7723 u108 108),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5729 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z6600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z7079 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4989,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1459,Z6012,Z1459,Z1459⟩,⟨Z2255,(R Z6757 u99 99),Z2255,Z2255⟩,⟨Z3333,(R Z7211 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z683,(R (R Z5295 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z6220 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2478 u64 64),(R Z6846 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,(R Z7409 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7592 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z5569 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u53 Z1888 53),Z6460,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2723 53),Z6973,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u7 Z344 7),Z4853,(R (R Z7755 u28 28) u108 108),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5774,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z6652 u99 99),Z2061,Z2061⟩,⟨Z3071,Z7098,Z3071,Z3071⟩⟩,⟨⟨Z564,Z5029,Z564,Z564⟩,⟨(R u126 Z1536 126),Z6052,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2304,(R Z6780 u80 80),Z2304,Z2304⟩,⟨Z3385,(R Z7265 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5432 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z6288,Z1740,Z1740⟩,⟨(R u121 Z2548 121),(R Z6866 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z185,Z3880,Z7625,Z185⟩,⟨(R u53 Z1038 53),(R (R Z5629 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1934,Z6510,Z1934,Z1934⟩,⟨(R u126 Z2815 126),Z7004,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4922 u27 27) u91 91),(R Z7787 u108 108),(R u65 Z421 65)⟩,⟨Z1184,(R (R Z5850 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z6712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7126,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z606,(R (R Z5211 u27 27) u91 91),Z606,Z606⟩,⟨(R (R Z1601 u91 91) u127 127),Z6118,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2351 62),Z6801,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7308,Z3439,Z3439⟩⟩,⟨⟨Z774,(R (R Z5456 u27 27) u91 91),Z774,Z774⟩,⟨Z1760,(R (R Z6336 u80 80) u108 108),Z1760,Z1760⟩,⟨Z2602,(R Z6886 u80 80),Z2602,Z2602⟩,⟨Z3677,(R (R Z7479 u80 80) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z291,Z4749,(R Z7689 u28 28),Z291⟩,⟨Z1092,Z5685,Z1092,Z1092⟩,⟨(R Z1971 u110 110),(R Z6548 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2940 57),Z7055,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4966,(R Z7826 u99 99),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5978,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2162 u58 58),(R Z6738 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7154 u99 99) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u69 69),Z5258,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1653 u80 80),Z6168,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2429,(R Z6822 u99 99),Z2429,Z2429⟩,⟨Z3503,(R Z7366 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5486 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z6374 u99 99),Z1823,Z1823⟩,⟨Z2643,(R Z6910 u99 99),Z2643,Z2643⟩,⟨Z3733,Z7513,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3786,(R Z7563 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z914 u84 84) u90 90),Z5527,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,Z6428,Z1863,Z1863⟩,⟨(R u20 Z2686 20),(R Z6944 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4820,(R Z7736 u28 28),(R u71 Z332 71)⟩,⟨Z1124,Z5736,Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R Z6616 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4999 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1475,Z6022,Z1475,Z1475⟩,⟨Z2259,Z6765,Z2259,Z2259⟩,⟨Z3352,(R Z7234 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5304 u56 56) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1717,(R Z6236 u80 80),Z1717,Z1717⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6850,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3595,(R Z7418 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R (R Z5584 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1918 u117 117),Z6476,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u53 Z2735 53),(R Z6982 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u71 Z366 71),Z4862,(R Z7761 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6672,Z2074,Z2074⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7103 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z5034,Z575,Z575⟩,⟨(R Z1547 u90 90),(R Z6064 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2316 u61 61),(R (R Z6786 u80 80) u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3412,(R (R Z7274 u99 99) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5437 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z6300 u80 80),Z1746,Z1746⟩,⟨Z2576,(R Z6870 u108 108),Z2576,Z2576⟩,⟨Z3644,(R (R Z7452 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3884,(R Z7633 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨Z1060,(R (R Z5640 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1948,(R Z6518 u108 108),Z1948,Z1948⟩,⟨Z2825,Z7011,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4934 u56 56) u120 120),Z7803,(R u65 Z428 65)⟩,⟨(R u20 Z1199 20),Z5954,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6717,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7135 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5216 u27 27) u91 91),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6128,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2360 62),Z6806,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7316 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z779,(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120),Z779,Z779⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨Z2610,Z6890,Z2610,Z2610⟩,⟨Z3692,Z7490,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4777,(R Z7694 u28 28),(R Z295 u69 69)⟩,⟨Z1103,(R (R Z5695 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z1976 u110 110),(R (R Z6556 u28 28) u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7061 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z477,Z4971,(R Z7838 u108 108),Z477⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5988,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6743,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3306 126),Z7164,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨(R Z1657 u80 80),Z6180,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2438 107),Z6830,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7381 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5492 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6384,Z1827,Z1827⟩,⟨(R Z2660 u99 99),Z6919,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7527 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R u26 Z869 26),(R (R Z5501 u27 27) u91 91),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1832,Z6404,Z1832,Z1832⟩,⟨(R Z2665 u99 99),Z6927,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4800 u27 27) u91 91),(R Z7705 u99 99),(R u7 Z305 7)⟩,⟨Z1108,Z5709,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z6576 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7069 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z488,Z4980,Z7846,Z488⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5998,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6749 u80 80),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3320,(R Z7184 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z663,(R (R Z5274 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6192,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z6835 u108 108),Z2459,Z2459⟩,⟨Z3534,(R Z7398 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7581 u99 99),(R u1 Z39 1)⟩,⟨(R (R Z943 u3 3) u27 27),Z5543,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6440,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2713 u120 120),(R Z6955 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4835 u56 56) u120 120),(R Z7746 u28 28),(R u7 Z337 7)⟩,⟨Z1129,Z5761,Z1129,Z1129⟩,⟨Z2041,(R Z6632 u99 99),Z2041,Z2041⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z5009 u56 56) u120 120),Z550,Z550⟩,⟨Z1495,Z6032,Z1495,Z1495⟩,⟨(R Z2264 u43 43),(R Z6772 u99 99),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5421 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z6256 u28 28),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7436 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7612 u99 99),(R u65 Z71 65)⟩,⟨(R u20 Z989 20),Z5609,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6494 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2772,Z6990,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),Z4881,(R Z7768 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5826,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),Z6688,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3118 u108 108),(R Z7114 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5044 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u63 Z1563 63),Z6084,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2334,Z6794,Z2334,Z2334⟩,⟨Z3424,(R (R Z7297 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z759,(R (R Z5444 u27 27) u91 91),Z759,Z759⟩,⟨Z1753,(R (R Z6312 u28 28) u80 80),Z1753,Z1753⟩,⟨(R Z2586 u58 58),(R Z6878 u108 108),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3656,(R (R Z7464 u80 80) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4737,(R Z7647 u28 28),(R Z269 u5 5)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5660 u56 56) u120 120),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1954,Z6530,Z1954,Z1954⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7027 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z441,(R (R Z4956 u27 27) u91 91),(R Z7813 u108 108),Z441⟩,⟨(R (R Z1230 u84 84) u120 120),Z5964,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2149,Z6729,Z2149,Z2149⟩,⟨(R u126 Z3208 126),Z7142,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R (R Z5232 u56 56) u120 120),Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6148,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2368 62),(R Z6811 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3469,(R Z7346 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z784,(R (R Z5468 u27 27) u91 91),Z784,Z784⟩,⟨(R (R Z1790 u3 3) u43 43),Z6360,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,⟨Z3712,(R Z7502 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3762,(R Z7539 u99 99),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5511,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1836,(R Z6412 u28 28),Z1836,Z1836⟩,⟨(R u20 Z2670 20),(R Z6935 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4806 u27 27) u91 91),(R (R Z7714 u99 99) u108 108),(R u7 Z316 7)⟩,⟨Z1114,Z5715,Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6588 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u90 90),Z4985,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6006,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6753,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5289 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R (R Z6841 u28 28) u99 99),Z2472,Z2472⟩,⟨Z3566,(R (R Z7404 u80 80) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R Z7589 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5561,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u53 Z1877 53),Z6450,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6967 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4843,(R (R Z7752 u28 28) u99 99),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),(R Z6644 u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),Z7094,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z5015,Z557,Z557⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨Z2268,Z6777,Z2268,Z2268⟩,⟨Z3380,(R Z7255 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5426 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z6861,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7442 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3877,Z7621,(R u20 Z161 20)⟩,⟨Z1024,(R (R Z5614 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1928,Z6504,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6999 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4891 u56 56) u120 120),(R Z7777 u99 99),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R (R Z5840 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6704,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7121 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z602,(R (R Z5208 u27 27) u91 91),Z602,Z602⟩,⟨Z1581,Z6108,Z1581,Z1581⟩,⟨(R Z2344 u110 110),Z6798,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,(R Z7302 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z770,(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120),Z770,Z770⟩,⟨Z1757,(R Z6328 u80 80),Z1757,Z1757⟩,⟨Z2596,Z6883,Z2596,Z2596⟩,⟨Z3670,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z287,Z4745,(R Z7678 u108 108),Z287⟩,⟨Z1082,(R (R Z5669 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1963,(R Z6538 u28 28),Z1963,Z1963⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7046 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4961 u27 27) u91 91),(R (R Z7823 u99 99) u108 108),(R u26 Z456 26)⟩,⟨Z1235,(R Z5972 u80 80),Z1235,Z1235⟩,⟨(R Z2159 u58 58),Z6734,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3231 63),(R Z7148 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z644,Z5250,Z644,Z644⟩,⟨Z1639,Z6160,Z1639,Z1639⟩,⟨(R u63 Z2409 63),Z6817,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3473,(R Z7357 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5482 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6368,Z1820,Z1820⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,⟨Z3727,(R Z7508 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7550 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5518 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R Z6422 u99 99),Z1856,Z1856⟩,⟨Z2680,(R (R Z6939 u80 80) u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4815,(R Z7728 u108 108),(R u71 Z322 71)⟩,⟨Z1119,Z5730,Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z6604 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z7081 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z4991,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨Z1461,(R Z6014 u108 108),Z1461,Z1461⟩,⟨Z2256,(R Z6760 u108 108),Z2256,Z2256⟩,⟨Z3337,(R Z7217 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z695,Z5296,Z695,Z695⟩,⟨(R Z1706 u99 99),Z6224,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2480 u64 64),(R Z6847 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R Z7412 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R (R Z7593 u28 28) u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z5570,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1893 u5 5),Z6464,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u53 Z2726 53),(R Z6975 u99 99),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u71 Z361 71),Z4854,(R Z7758 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,Z6656,Z2067,Z2067⟩,⟨(R (R Z3092 u58 58) u64 64),Z7099,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z5030,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1541 126),Z6056,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,(R Z6782 u80 80),Z2308,Z2308⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5433 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z6292,Z1741,Z1741⟩,⟨(R Z2556 u117 117),(R Z6867 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,(R (R Z7448 u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3881,Z7626,(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1044 u5 5),Z5630,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,⟨(R u126 Z2816 126),(R Z7005 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4925,(R Z7798 u99 99),(R u65 Z422 65)⟩,⟨(R u20 Z1187 20),(R (R Z5854 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),Z7127,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z609,(R (R Z5212 u27 27) u91 91),Z609,Z609⟩,⟨(R (R Z1602 u91 91) u127 127),Z6120,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2354 62),(R Z6802 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z7309,Z3441,Z3441⟩⟩,⟨⟨Z775,(R (R Z5457 u27 27) u91 91),Z775,Z775⟩,⟨Z1761,(R Z6340 u80 80),Z1761,Z1761⟩,⟨Z2605,Z6887,Z2605,Z2605⟩,⟨Z3689,(R Z7481 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z292,Z4771,(R (R Z7690 u28 28) u99 99),Z292⟩,⟨Z1095,Z5687,Z1095,Z1095⟩,⟨(R Z1972 u110 110),(R Z6550 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),(R Z7058 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,Z4967,(R (R Z7827 u99 99) u108 108),Z462⟩,⟨(R u121 Z1279 121),Z5980,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6739,Z2171,Z2171⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z5261,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1654,Z6172,Z1654,Z1654⟩,⟨Z2431,(R Z6825 u108 108),Z2431,Z2431⟩,⟨Z3505,Z7372,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5488 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z6376 u99 99),Z1824,Z1824⟩,⟨Z2644,Z6912,Z2644,Z2644⟩,⟨Z3735,(R Z7515 u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,(R Z7568 u28 28),Z35⟩,⟨(R Z915 u90 90),(R (R Z5529 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6430,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2694,(R Z6949 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4821,(R (R Z7737 u28 28) u108 108),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1125,(R (R Z5740 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z6620,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z7085 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5004,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1484,Z6024,Z1484,Z1484⟩,⟨Z2260,Z6768,Z2260,Z2260⟩,⟨Z3353,Z7240,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5310 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1720,Z6240,Z1720,Z1720⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6851,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3596,(R (R Z7419 u80 80) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7601 u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z980 20),Z5590,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1919 u69 69),(R Z6480 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u53 Z2738 53),Z6983,(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4865 u56 56) u120 120),(R Z7762 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),(R Z6674 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,Z7104,Z3102,Z3102⟩⟩,⟨⟨Z580,Z5036,Z580,Z580⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R Z2318 u61 61),(R Z6788 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3413,(R Z7283 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5438 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z6304 u80 80),Z1749,Z1749⟩,⟨(R Z2581 u58 58),Z6872,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3645,(R (R Z7454 u80 80) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3885,Z7634,(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1070 u69 69),(R (R Z5644 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1949,(R Z6520 u108 108),Z1949,Z1949⟩,⟨(R u63 (R u53 Z2836 53) 63),(R Z7012 u108 108),(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4952 u27 27) u91 91),Z7806,(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),Z5956,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z7137,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z621 u5 5),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1606,(R Z6130 u28 28),Z1606,Z1606⟩,⟨(R u62 Z2362 62),Z6807,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,(R Z7322 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z780,(R (R Z5462 u27 27) u91 91),Z780,Z780⟩,⟨Z1771,Z6352,Z1771,Z1771⟩,⟨Z2611,(R Z6891 u28 28),Z2611,Z2611⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4778,(R Z7695 u28 28),(R Z296 u69 69)⟩,⟨Z1104,Z5696,Z1104,Z1104⟩,⟨Z1977,(R Z6562 u28 28),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7063,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z479,Z4972,Z7842,Z479⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5990 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6744 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7165,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨(R Z1658 u80 80),Z6182,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2440 107),Z6831,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7384 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5494 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z6386 u108 108),Z1828,Z1828⟩,⟨Z2661,(R Z6922 u28 28),Z2661,Z2661⟩,⟨Z3750,(R Z7522 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z7528 u28 28),(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1833,Z6406,Z1833,Z1833⟩,⟨Z2666,(R Z6928 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4801 u27 27) u91 91),Z7707,(R u7 Z306 7)⟩,⟨Z1109,Z5710,Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u90 90),Z4981,Z7848,(R Z489 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6000,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6750,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,(R (R Z7192 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z665,Z5275,Z665,Z665⟩,⟨(R u1 Z1674 1),(R Z6194 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2461,Z6837,Z2461,Z2461⟩,⟨Z3550,(R Z7400 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7584 u108 108),(R u1 Z40 1)⟩,⟨Z956,Z5544,Z956,Z956⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),Z6957,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4838,(R Z7747 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5762,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z6636 u99 99),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7090,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨Z1496,Z6036,Z1496,Z1496⟩,⟨(R Z2265 u43 43),Z6773,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5423 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,Z6260,Z1730,Z1730⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6858,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3615,(R (R Z7437 u80 80) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7613 u99 99),Z141⟩,⟨(R (R u20 Z992 20) u28 28),Z5610,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1924,(R Z6496 u28 28),Z1924,Z1924⟩,⟨(R u62 (R u53 Z2777 53) 62),(R Z6993 u28 28),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4883,(R Z7769 u99 99),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),(R Z6690 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u108 108),Z7117,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5045,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u63 Z1568 63),Z6092,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2336,Z6795,Z2336,Z2336⟩,⟨Z3425,(R Z7298 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z761,(R (R Z5446 u27 27) u91 91),Z761,Z761⟩,⟨Z1754,(R Z6316 u80 80),Z1754,Z1754⟩,⟨Z2587,(R Z6879 u108 108),Z2587,Z2587⟩,⟨Z3661,(R Z7465 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4740,(R (R Z7648 u28 28) u108 108),(R Z270 u5 5)⟩,⟨Z1076,Z5661,Z1076,Z1076⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7038 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4958 u27 27) u91 91),Z7815,(R u26 Z446 26)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5966,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2151,Z6731,Z2151,Z2151⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7145 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z631,Z5241,Z631,Z631⟩,⟨Z1633,Z6152,Z1633,Z1633⟩,⟨Z2401,Z6813,Z2401,Z2401⟩,⟨Z3470,(R Z7349 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120),Z811,Z811⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6362 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2622,Z6896,Z2622,Z2622⟩,⟨Z3713,Z7503,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7540,(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z5513,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1837,Z6416,Z1837,Z1837⟩,⟨Z2674,(R (R Z6936 u28 28) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4807 u27 27) u91 91),(R Z7716 u99 99),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1115,Z5725,Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z6592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7077 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4986,Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),Z6008,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,(R Z6754 u28 28),Z2253,Z2253⟩,⟨Z3327,(R Z7205 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z677 u30 30),Z5290,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),Z6216,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),(R Z6843 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,(R Z7406 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R (R Z7590 u28 28) u99 99),(R u1 Z44 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5563 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u53 Z1879 53),Z6452,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2720 53),Z6969,(R u53 Z2720 53),(R u53 Z2720 53)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4846 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z6646 u99 99),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7096,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z559,(R (R Z5018 u56 56) u120 120),Z559,Z559⟩,⟨(R u126 Z1530 126),Z6048,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨Z3382,(R Z7261 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z6276,Z1736,Z1736⟩,⟨(R u121 Z2542 121),(R Z6864 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7444 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3878,Z7622,(R Z163 u3 3)⟩,⟨(R u53 Z1030 53),Z5625,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z6506 u99 99),Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R Z7000 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4895 u56 56) u120 120),(R (R Z7778 u99 99) u108 108),(R u65 Z415 65)⟩,⟨Z1177,(R (R Z5844 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6708,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7123,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z603,(R (R Z5209 u27 27) u91 91),Z603,Z603⟩,⟨Z1582,(R Z6112 u80 80),Z1582,Z1582⟩,⟨(R Z2345 u110 110),(R Z6799 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3433,(R (R Z7303 u80 80) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z771,(R (R Z5452 u27 27) u91 91),Z771,Z771⟩,⟨Z1758,(R Z6332 u80 80),Z1758,Z1758⟩,⟨Z2598,Z6884,Z2598,Z2598⟩,⟨Z3672,(R (R Z7472 u80 80) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z288,Z4746,(R Z7683 u108 108),Z288⟩,⟨Z1088,Z5670,Z1088,Z1088⟩,⟨Z1966,(R (R Z6542 u28 28) u99 99),Z1966,Z1966⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7049 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u26 Z457 26),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R Z7824 u99 99),(R u26 Z457 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5974,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2160 u58 58),Z6735,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7150,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5255 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1643,Z6162,Z1643,Z1643⟩,⟨(R Z2423 u43 43),Z6818,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,(R (R Z7358 u28 28) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5483 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6370,Z1821,Z1821⟩,⟨Z2635,Z6900,Z2635,Z2635⟩,⟨Z3729,Z7510,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7557 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5519,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1857,(R Z6424 u99 99),Z1857,Z1857⟩,⟨(R u20 Z2681 20),(R Z6941 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z330 71),Z4816,Z7732,(R u71 Z330 71)⟩,⟨Z1121,Z5732,Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6612,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z4994,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6016 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2257,Z6762,Z2257,Z2257⟩,⟨Z3341,Z7218,Z3341,Z3341⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5300 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨Z2488,Z6848,Z2488,Z2488⟩,⟨Z3591,(R (R Z7413 u28 28) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z7594 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R (R Z5574 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1899,(R Z6468 u99 99),Z1899,Z1899⟩,⟨(R u53 Z2729 53),(R Z6978 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4856 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5777,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R Z6660 u108 108),Z2069,Z2069⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7100 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z5031,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1542 126),Z6058,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,(R (R Z6783 u28 28) u80 80),Z2310,Z2310⟩,⟨Z3388,Z7270,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5435 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z6294 u80 80),Z1743,Z1743⟩,⟨Z2560,(R Z6868 u99 99),Z2560,Z2560⟩,⟨Z3641,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3882,(R Z7628 u108 108),(R Z189 u67 67)⟩,⟨Z1051,(R (R Z5635 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1940,Z6514,Z1940,Z1940⟩,⟨(R u126 Z2818 126),(R Z7009 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4929,(R (R Z7799 u99 99) u108 108),(R u65 Z424 65)⟩,⟨(R u20 Z1193 20),(R (R Z5860 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6715,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7132 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z615,(R (R Z5214 u27 27) u91 91),Z615,Z615⟩,⟨(R Z1603 u127 127),Z6124,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2356 62),Z6804,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z7312,Z3443,Z3443⟩⟩,⟨⟨Z777,(R (R Z5458 u27 27) u91 91),Z777,Z777⟩,⟨Z1762,(R Z6342 u80 80),Z1762,Z1762⟩,⟨Z2607,Z6888,Z2607,Z2607⟩,⟨Z3690,(R (R Z7484 u80 80) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z293,Z4774,(R Z7692 u28 28),Z293⟩,⟨(R Z1098 u30 30),(R (R Z5690 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1974 u110 110),(R Z6552 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),Z7059,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z470,Z4968,(R (R Z7828 u99 99) u108 108),Z470⟩,⟨(R u121 Z1280 121),Z5984,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6740,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3302 126),(R Z7159 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u69 69),Z5262,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1655 u80 80),(R Z6176 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2432 107),Z6827,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3512,Z7375,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5489 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6380,Z1825,Z1825⟩,⟨Z2646,(R Z6913 u108 108),Z2646,Z2646⟩,⟨Z3737,Z7516,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3803,Z7576,(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5537,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6432,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2695,Z6950,Z2695,Z2695⟩⟩,⟨⟨Z334,(R (R Z4823 u56 56) u120 120),(R (R Z7741 u28 28) u99 99),Z334⟩,⟨Z1126,Z5741,Z1126,Z1126⟩,⟨(R Z2024 u99 99),Z6622,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7086,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z5005,Z546,Z546⟩,⟨Z1485,Z6026,Z1485,Z1485⟩,⟨Z2261,(R Z6769 u28 28),Z2261,Z2261⟩,⟨Z3355,(R Z7241 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5418 u27 27) u91 91),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6852 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3609,(R Z7421 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7603,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R (R Z5595 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6484,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z6985 u99 99),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4866,(R (R Z7764 u28 28) u108 108),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R (R Z5820 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R Z6676 u108 108),Z2078,Z2078⟩,⟨Z3104,Z7105,Z3104,Z3104⟩⟩,⟨⟨Z586,Z5037,Z586,Z586⟩,⟨Z1555,Z6072,Z1555,Z1555⟩,⟨(R Z2319 u61 61),(R (R Z6789 u80 80) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3415,(R Z7288 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z6306 u80 80),Z1750,Z1750⟩,⟨(R Z2582 u58 58),(R Z6874 u108 108),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3647,(R (R Z7457 u80 80) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R Z7636 u99 99),Z247⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5650 u56 56) u120 120),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1950,Z6524,Z1950,Z1950⟩,⟨(R u63 (R u53 Z2839 53) 63),Z7014,(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4953 u27 27) u91 91),(R Z7808 u108 108),(R u65 Z431 65)⟩,⟨Z1210,Z5958,Z1210,Z1210⟩,⟨Z2136,Z6719,Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z7138 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5220 u27 27) u91 91),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1614,(R Z6132 u28 28),Z1614,Z1614⟩,⟨(R u62 Z2364 62),(R Z6808 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z7325 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z781,(R (R Z5465 u27 27) u91 91),Z781,Z781⟩,⟨(R (R Z1787 u3 3) u43 43),Z6354,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2612,Z6892,Z2612,Z2612⟩,⟨Z3707,(R Z7494 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4781 u56 56) u120 120),(R Z7696 u28 28),(R Z297 u69 69)⟩,⟨Z1105,(R (R Z5699 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6566 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7064 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R (R Z4976 u56 56) u120 120),(R Z7843 u108 108),Z481⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5992 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2228 107),Z6745,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R Z7167 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z656,Z5270,Z656,Z656⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R Z6832 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,(R Z7388 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6392,Z1829,Z1829⟩,⟨(R Z2662 u99 99),Z6923,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3752,(R Z7523 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7529 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),Z5509,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,Z6408,Z1834,Z1834⟩,⟨Z2668,(R Z6932 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4802 u27 27) u91 91),(R Z7708 u108 108),(R u7 Z314 7)⟩,⟨Z1110,Z5711,Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7073 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4983,(R Z7851 u108 108),(R Z490 u90 90)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z6002 u99 99),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6751,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3322,(R (R Z7198 u80 80) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z667,Z5286,Z667,Z667⟩,⟨(R u1 Z1678 1),Z6200,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2463,(R Z6839 u28 28),Z2463,Z2463⟩,⟨Z3563,(R (R Z7401 u28 28) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7586,(R u1 Z41 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5548 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u53 Z1874 53),Z6444,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6960,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4841,(R (R Z7749 u28 28) u99 99),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),(R (R Z6638 u99 99) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7091 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,Z5013,Z553,Z553⟩,⟨Z1497,Z6040,Z1497,Z1497⟩,⟨(R Z2266 u43 43),Z6774,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3376,(R Z7252 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5424 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z6264,Z1732,Z1732⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6859 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3616,(R Z7439 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3875,(R (R Z7614 u99 99) u108 108),(R u20 Z155 20)⟩,⟨(R (R u20 Z996 20) u28 28),Z5611,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,⟨(R u62 (R u53 Z2780 53) 62),(R Z6996 u28 28),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4886 u56 56) u120 120),Z7771,(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5830,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6694 u108 108),Z2083,Z2083⟩,⟨(R Z3121 u108 108),(R Z7118 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5048 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u63 Z1569 63),Z6094,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2339,(R Z6796 u28 28),Z2339,Z2339⟩,⟨Z3427,(R Z7299 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z764,(R (R Z5447 u27 27) u91 91),Z764,Z764⟩,⟨Z1755,(R Z6320 u80 80),Z1755,Z1755⟩,⟨Z2589,Z6881,Z2589,Z2589⟩,⟨Z3663,(R Z7466 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4743,(R Z7656 u108 108),(R Z271 u5 5)⟩,⟨Z1077,Z5664,Z1077,Z1077⟩,⟨Z1957,(R Z6534 u28 28),Z1957,Z1957⟩,⟨(R (R Z2874 u117 117) u120 120),Z7039,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4959 u27 27) u91 91),(R Z7821 u99 99),(R u26 Z450 26)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5968,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2154,Z6732,Z2154,Z2154⟩,⟨(R u63 Z3229 63),Z7146,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z632,(R (R Z5244 u56 56) u120 120),Z632,Z632⟩,⟨Z1634,(R Z6154 u108 108),Z1634,Z1634⟩,⟨(R u63 Z2404 63),(R Z6814 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3471,Z7351,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5471 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6364 u28 28),Z1818,Z1818⟩,⟨Z2623,(R Z6897 u108 108),Z2623,Z2623⟩,⟨Z3715,(R Z7505 u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z7544,(R u65 Z22 65)⟩,⟨Z897,Z5514,Z897,Z897⟩,⟨Z1838,Z6418,Z1838,Z1838⟩,⟨(R u20 Z2675 20),(R Z6937 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4810 u27 27) u56 56) u91 91) u120 120),(R Z7719 u108 108),(R u71 Z320 71)⟩,⟨Z1116,Z5726,Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z6596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4988 u56 56) u120 120),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨Z2254,Z6755,Z2254,Z2254⟩,⟨Z3328,(R Z7208 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R Z678 u30 30),Z5292,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1703 65),(R Z6218 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),(R (R Z6844 u28 28) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3569,(R (R Z7407 u80 80) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7591 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5564,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u53 Z1885 53),(R Z6456 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),(R Z6972 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u7 Z343 7),Z4847,(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6648 u99 99),Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z561,Z5019,Z561,Z561⟩,⟨(R u126 Z1535 126),Z6050,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2299,(R Z6779 u80 80),Z2299,Z2299⟩,⟨Z3384,Z7263,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5429 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,Z6284,Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R (R Z7445 u28 28) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z182,Z3879,(R Z7623 u108 108),Z182⟩,⟨(R u53 Z1032 53),Z5626,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R Z6508 u99 99),Z1933,Z1933⟩,⟨(R u62 Z2792 62),(R Z7002 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4901 u56 56) u120 120),(R Z7783 u108 108),(R u65 Z418 65)⟩,⟨Z1182,Z5845,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6710,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),(R Z7124 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z605,(R (R Z5210 u27 27) u91 91),Z605,Z605⟩,⟨(R Z1600 u91 91),Z6114,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2346 u110 110),Z6800,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3437,Z7307,Z3437,Z3437⟩⟩,⟨⟨Z772,(R (R Z5454 u27 27) u91 91),Z772,Z772⟩,⟨Z1759,(R (R Z6334 u80 80) u108 108),Z1759,Z1759⟩,⟨Z2599,Z6885,Z2599,Z2599⟩,⟨Z3675,(R (R Z7475 u80 80) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4748 u56 56) u120 120),(R Z7688 u28 28),Z289⟩,⟨Z1089,(R (R Z5684 u56 56) u120 120),Z1089,Z1089⟩,⟨Z1969,(R (R Z6544 u28 28) u99 99),Z1969,Z1969⟩,⟨(R u57 Z2939 57),Z7054,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4964 u27 27) u91 91),(R Z7825 u99 99),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5976,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2161 u58 58),Z6737,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7153 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z647 u69 69),Z5256,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1650,Z6164,Z1650,Z1650⟩,⟨(R u107 Z2428 107),(R Z6819 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R Z7360 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6372,Z1822,Z1822⟩,⟨Z2640,Z6906,Z2640,Z2640⟩,⟨Z3732,(R Z7512 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R Z7562 u108 108),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5524,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,Z6426,Z1860,Z1860⟩,⟨(R u20 Z2682 20),(R (R Z6942 u80 80) u108 108),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4818,(R Z7735 u28 28),(R u71 Z331 71)⟩,⟨Z1123,(R (R Z5735 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z6614 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7083,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4995,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6020,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2258,(R Z6764 u80 80),Z2258,Z2258⟩,⟨Z3351,(R Z7223 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5301,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1713,Z6232,Z1713,Z1713⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6849 u99 99),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3593,(R (R Z7416 u80 80) u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7595 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z976 20),(R (R Z5578 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1902,Z6472,Z1902,Z1902⟩,⟨(R u53 Z2731 53),Z6980,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u71 Z364 71),Z4860,(R Z7760 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6664,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7102,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z574,(R (R Z5033 u56 56) u120 120),Z574,Z574⟩,⟨(R u126 Z1546 126),Z6060,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2313,(R Z6785 u80 80),Z2313,Z2313⟩,⟨Z3390,(R Z7273 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5436 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z6296 u80 80),Z1744,Z1744⟩,⟨Z2573,Z6869,Z2573,Z2573⟩,⟨Z3642,(R (R Z7451 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3883,Z7632,(R (R Z190 u67 67) u84 84)⟩,⟨Z1054,Z5636,Z1054,Z1054⟩,⟨Z1945,Z6516,Z1945,Z1945⟩,⟨(R (R Z2821 u117 117) u120 120),Z7010,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R Z7801 u99 99),(R u65 Z427 65)⟩,⟨Z1196,(R (R Z5866 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6716 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3199 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z618,(R (R Z5215 u27 27) u91 91),Z618,Z618⟩,⟨(R (R Z1604 u91 91) u127 127),Z6126,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2358 62),Z6805,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,(R Z7313 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z778,(R (R Z5459 u27 27) u91 91),Z778,Z778⟩,⟨Z1763,(R Z6348 u80 80),Z1763,Z1763⟩,⟨Z2608,Z6889,Z2608,Z2608⟩,⟨Z3691,(R Z7488 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4776,(R (R Z7693 u28 28) u108 108),(R Z294 u69 69)⟩,⟨(R Z1101 u30 30),Z5693,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u110 110),(R (R Z6554 u28 28) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z7060,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4969,Z7835,Z473⟩,⟨(R (R Z1282 u90 90) u91 91),Z5986,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6741 u99 99),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R Z7163 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R (R Z5265 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1656 u80 80),Z6178,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2434 107),(R Z6829 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R (R Z7379 u99 99) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6382,Z1826,Z1826⟩,⟨Z2648,Z6918,Z2648,Z2648⟩,⟨Z3738,(R Z7518 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3805,(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5539 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1867 u99 99),(R Z6434 u108 108),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2700,(R Z6952 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),Z4828,(R Z7743 u28 28),(R u7 Z335 7)⟩,⟨Z1127,(R (R Z5744 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2030,Z6624,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7087,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,Z5006,Z547,Z547⟩,⟨Z1487,Z6028,Z1487,Z1487⟩,⟨Z2262,Z6770,Z2262,Z2262⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z5419 u27 27) u91 91),Z705,Z705⟩,⟨Z1724,Z6248,Z1724,Z1724⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6854,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3610,(R (R Z7430 u80 80) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7605 u99 99),(R u65 Z69 65)⟩,⟨(R u20 Z983 20),Z5600,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6488,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R u53 Z2741 53) u61 61),Z6987,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R Z386 u80 80),Z4877,(R (R Z7765 u28 28) u108 108),(R Z386 u80 80)⟩,⟨(R u71 Z1165 71),Z5821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z6680,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,Z7107,Z3106,Z3106⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5039 u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u63 Z1557 63),(R Z6076 u99 99),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2320 u61 61),(R Z6791 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3420,(R Z7293 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5441 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z6308 u80 80),Z1751,Z1751⟩,⟨(R Z2584 u58 58),Z6875,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,(R (R Z7461 u80 80) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z267,Z4734,(R Z7639 u108 108),Z267⟩,⟨(R (R Z1073 u69 69) u117 117),Z5653,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1951,Z6526,Z1951,Z1951⟩,⟨(R u63 Z2842 63),(R Z7017 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z436,(R (R Z4954 u27 27) u91 91),Z7809,Z436⟩,⟨Z1222,Z5960,Z1222,Z1222⟩,⟨Z2140,Z6720,Z2140,Z2140⟩,⟨(R u126 Z3204 126),Z7139,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u5 5),Z5222,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6136,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),Z6809,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,(R Z7328 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z782,(R (R Z5466 u27 27) u91 91),Z782,Z782⟩,⟨(R Z1788 u3 3),Z6356,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,⟨Z3708,(R Z7497 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4782,(R Z7701 u108 108),(R Z298 u69 69)⟩,⟨Z1106,Z5700,Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R Z6568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z7067,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4977,(R Z7844 u108 108),Z484⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5994,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),Z6746,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩,⟨⟨Z657,Z5271,Z657,Z657⟩,⟨(R u1 Z1663 1),Z6188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6833,Z2454,Z2454⟩,⟨Z3524,Z7390,Z3524,Z3524⟩⟩,⟨⟨Z859,(R (R Z5497 u27 27) u91 91),Z859,Z859⟩,⟨Z1830,Z6394,Z1830,Z1830⟩,⟨(R Z2663 u99 99),Z6924,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3753,(R (R Z7524 u28 28) u99 99),Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40991 ok40991)
