import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37632 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 112163071557696) (lf 6778363941) (lf 6778363941)) (node (lf 14027399305) (lf 1103509465208782916) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 828747003898052630) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891648401540) (lf 8412724187497681911832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 136353669906516) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 738665108095631368) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 936839987327189024) (lf 2023543) (lf 2023543))) (node (node (lf 702645114753925252) (lf 126454307012636) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136352328261784) (lf 1103478675661520916) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426767385) (lf 6493920523659648335884) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 119860189937736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 1103478676735262756) (lf 1663171) (lf 1663171)) (node (lf 17181712606) (lf 8781587004781436207116) (lf 17181712606) (lf 17181712606)) (node (lf 3522881) (lf 8781532989073698357310) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 15436464295) (lf 7822338331533634011208) (lf 15436464295) (lf 15436464295)) (node (lf 981897982156300482) (lf 134705744511064) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630362445313294378) (lf 101165136805910) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 113261375897744) (lf 109961632350236) (lf 113261375897744) (lf 113261375897744)) (node (lf 3154468903) (lf 1130484879457419272) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 7010510420318724866056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284664) (lf 107758045659168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 8412580083304722071596) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1130493676490096662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287955625000986) (lf 6051225687487578062860) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277079) (lf 7010555475006696325162) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1736788) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 1103478676869480486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568226422340206660) (lf 747678904554356756) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244369) (lf 8191291228506517274698) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 8412490000317058220056) (lf 13221666949) (lf 13221666949)) (node (lf 25841543503907) (lf 9150611991234194735176) (lf 25841543503907) (lf 25841543503907)) (node (lf 100344827939109294114897932) (lf 5682263782215928414216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 6125057707475405668378) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 7527136358968959959068) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 137997836812296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 855785093397463048) (lf 1744981) (lf 1744981)) (node (lf 1153058959936815292) (lf 7231889378995314442276) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 101715094446217) (lf 116559775957036) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 1130494776270176282) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321741) (lf 7010501415318493364236) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 1071957878195994672) (lf 3277089) (lf 3277089))) (node (node (lf 999903581552459926) (lf 2031736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840311429) (lf 1130525563669954602) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 828753600833699860) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391835))) (node (node (node (lf 1155085) (lf 8043645190834743672856) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 125358016593996) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 6493929528659879837704) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8560145018799807512602) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 8412634117704157593628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1130500272888872972) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 8560172030501967134728) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 1044936279626416164) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 16845832224) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 8560081960708442816524) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 1044942878038360132) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 9150539925943575281722) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 134703329247300) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 855765298966937620) (lf 16040911015) (lf 16040911015)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 8486457142587358347328) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 138002265997386) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 8559982887014198624278) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 136349643374616) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 125358956118106) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 855758700152094728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 101166881308704) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 109962706092076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 1103492969312894996) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900403601361141784) (lf 7453151215494289850380) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211535) (lf 1044936279760633894) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875817996) (lf 136352864600136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 1103486373316771876) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 8191291221909447508030) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 112163608428616) (lf 7046750245) (lf 7046750245)) (node (lf 119860593516738) (lf 1103512766159634536) (lf 119860593516738) (lf 119860593516738)) (node (lf 892973) (lf 8191210135125922136086) (lf 892973) (lf 892973))) (node (node (lf 3288473613) (lf 123155772080156) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1103472077786349576) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 8560036922513145774088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056379) (lf 1044949469739221024) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 8265042159511796252716) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 138001058545686) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 7231817308207136849932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 8560081977201117233194) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 126458467762266) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1130507971215212582) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422339960868) (lf 936830091722489876) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391829) (lf 1044957166320730200) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899020805) (lf 119856968712216) (lf 4899020805) (lf 4899020805)) (node (lf 3959808043) (lf 8043735291414593568844) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 6493920521460625080328) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 828753601236353050) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 1130534357481406472) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 101164197281800) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640652382) (lf 828759099465662500) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 101165338640520) (lf 9150566939844758159404) (lf 101165338640520) (lf 101165338640520)) (node (lf 105565935583390) (lf 1130507970409906202) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241755165) (lf 6272640659568023879692) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732817) (lf 8043645209526441345082) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412634141899923931268) (lf 1130507971886301232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 747678907909849108) (lf 61029942616103) (lf 61029942616103)) (lf 3162463))) (node (node (node (lf 9887797112474236461060) (lf 8265042148516679974936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 59926672416781) (lf 8265123246295321624660) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 8559964864919107715080) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8560226083593100328986) (lf 2023635) (lf 2023635))) (node (node (lf 5704458261) (lf 8265096193911231774748) (lf 5704458261) (lf 5704458261)) (node (lf 12550824099) (lf 1130517865075179532) (lf 12550824099) (lf 12550824099)) (node (lf 16577716375) (lf 936823495189987336) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 936838888352776228) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 1523770) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118384) (lf 138002265882656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 1071957875780075532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 1044946176573243466) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 16443179096) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 882786896731209748) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 8412697187890150195264) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302231115) (lf 134704133767248) (lf 5302231115) (lf 5302231115)) (node (lf 7449976875) (lf 6493992586751244533782) (lf 7449976875) (lf 7449976875))) (node (node (lf 647215) (lf 7822194192156302082076) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 136354072559706) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 6493992579054663139336) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264484952) (lf 114361557975072) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1252017190694215698) (lf 123156845821996) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 103916399648923) (lf 137998642118676) (lf 103916399648923) (lf 103916399648923)) (node (lf 52233044189259) (lf 8559955859918876213260) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 8560145025396877279270) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 125358016593996) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042021443) (lf 1103496268921569316) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 6125012668180596998164) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 909834882774548548) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 6862891440528599253016) (lf 9463472261) (lf 9463472261)) (node (lf 3288637449) (lf 8412670170690432434248) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 5682227753418909384712) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 738675003700281370) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 7084387479601361141788) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 1130496974085505032) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 765686709349597192) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 6494001601647080685604) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233365) (lf 8265060173910305767468) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 137998776336406) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 738667307118886924) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 8781505956480817807402) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 1103509463195516966) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681093) (lf 6272631656766815633428) (lf 130307497681093) (lf 130307497681093)) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 7379535382582227583000) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649251) (lf 9150539935839179931724) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323533) (lf 666607517547266056) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 6494019610548032061466) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 7527172387765978988572) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1103466580496564236) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544182333624451366932) (lf 7231979435594699227144) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249018081) (lf 792723700276658212) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 125355869110316) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1130525562596212762) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 747674509863337996) (lf 6510338127) (lf 6510338127)) (node (lf 3195179) (lf 936845485422542896) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293649) (lf 8043681238323460374586) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646787) (lf 134701986283568) (lf 1646787) (lf 1646787)) (node (lf 128108608643239) (lf 7674638249566820237332) (lf 128108608643239) (lf 128108608643239)) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 112160387203096) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8412724220483030745172) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 6272586614173472079880) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 855774093314916384) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 8265123215508996046876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 20669939732) (lf 1130485979774369812) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769429) (lf 8560289124092278980616) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707))) (node (node (lf 981886983818403986) (lf 119859653066816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620096901296) (lf 16845045792) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 53332287299617) (lf 855760900920426508) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 1044949475108126800) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1130514569895690302) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032807) (lf 936830092259754004) (lf 8121032807) (lf 8121032807)) (lf 3457387)))) (node (node (node (node (lf 106663500726404) (lf 3441021) (lf 106663500726404) (lf 106663500726404)) (node (lf 1324114368627269666) (lf 9150593972437638709312) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6107521091) (lf 1130531063778312272) (lf 6107521091) (lf 6107521091)) (node (lf 7449698347) (lf 765694405930991638) (lf 7449698347) (lf 7449698347))) (node (node (lf 1695889) (lf 94568469331996) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8560027915313891016712) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 909831583300042784) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10268893331) (lf 7084387488397454164012) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 1130534358286712852) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 6272568601973985820684) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326229) (lf 8560226090190170095654) (lf 3326229) (lf 3326229))) (node (node (lf 103364630364300) (lf 119860995244116) (lf 103364630364300) (lf 103364630364300)) (node (lf 55531042086981) (lf 1130525563267301412) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 7674539170375017906196) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 8560226106682844512324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 8412417942723020161048) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527847972) (lf 8412724213885960978504) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162573) (lf 7010393326728413020168) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 882790193923620890) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 8264979100320919928860) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1130507969201946632) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 7674638242969750470664) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 8560036937906308562980) (lf 2105533) (lf 2105533))) (node (node (lf 10330573015638421438472) (lf 8043735273822407524396) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4362592315) (lf 1130534358420930582) (lf 4362592315) (lf 4362592315)) (node (lf 6241869909) (lf 882782497342226444) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 1867876) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1130507971483648042) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474179749) (lf 7674584206371291693076) (lf 128108474179749) (lf 128108474179749)) (lf 3277145))) (node (node (node (lf 900803498022609028) (lf 8412553050711841521688) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102266125508770) (lf 9150566957436944203852) (lf 102266125508770) (lf 102266125508770)) (node (lf 1062963875027697804) (lf 675614713043927048) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1666396739890462770) (lf 936849887898239002) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 9150485866255372320796) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1103472078054785036) (lf 97318457409680) (lf 97318457409680)) (node (lf 134154714497220) (lf 7453367386077380771848) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162371) (lf 882806693040783396) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033204142098) (lf 105565599039546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 175926222913568) (lf 137999849668640) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 765688908372852748) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 909831590682116158) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 9150503897146556252218) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1695939) (lf 1130531061630828592) (lf 1695939) (lf 1695939)) (node (lf 15638257831) (lf 101165002588180) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 112711552835717) (lf 116558433779736) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 8486529211176512684116) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 7231817306008113594376) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1044925280483049504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321931657349) (lf 8412724189696705167388) (lf 86321931657349) (lf 86321931657349)) (node (lf 12886417560) (lf 1130493676355878932) (lf 12886417560) (lf 12886417560)) (node (lf 66526426865689) (lf 666609712812425228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 792724799788285990) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1572928) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 138004279394336) (lf 1614019) (lf 1614019)) (node (lf 12986944727638820388896) (lf 8560172032700990390284) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 1044957171689521246) (lf 3375425) (lf 3375425))) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1130531062570352702) (lf 14027399365) (lf 14027399365)) (node (lf 7047258185) (lf 1071938082557329428) (lf 7047258185) (lf 7047258185)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 827429) (lf 8043735284817523802176) (lf 827429) (lf 827429)) (node (lf 15638012041) (lf 1130531062973005892) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 7010456384819777716246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453732493) (lf 123155503644696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915728511117) (lf 8412724223781565628506) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 747672307484590088) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 91265370996768) (lf 991351) (lf 991351))) (node (node (lf 7822122132367603810436) (lf 136349911810076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261784) (lf 1130500273425743892) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449987481672) (lf 828743704692031500) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521685) (lf 123158724870216) (lf 51129505521685) (lf 51129505521685)) (node (lf 1728707) (lf 1130500274499485732) (lf 1728707) (lf 1728707)) (node (lf 140752589668560) (lf 1071933684510818316) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 7674755366246876266558) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504802) (lf 8043699260418551283784) (lf 126455515504802) (lf 126455515504802)) (node (lf 113263389532354) (lf 138004682096728) (lf 113263389532354) (lf 113263389532354)) (node (lf 1941613) (lf 7231979443291280621590) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 112160655638556) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1130485978969063432) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 7231871349203642138632) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933496) (lf 999906875724562464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143619768341) (lf 105564659515436) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224218816401005428890) (lf 1130494776001740822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287955624935450) (lf 6125012663782550487052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293463) (lf 7231916403891613597738) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 1130500274633703462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422340206628) (lf 101165002129428) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260753) (lf 8560226109981379395658) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 126457259802696) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 666607513789169672) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 6272631660065350516762) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 7822284264148849655836) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1130525561388253192) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 882806691161735176) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986864191) (lf 7674611236765148987428) (lf 7986864191) (lf 7986864191))) (node (node (lf 84122707067016) (lf 9150539918246993887276) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691405471) (lf 1130496975293464602) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321693) (lf 738667310608580620) (lf 6510321693) (lf 6510321693)) (node (lf 3326241) (lf 7453340386469849055280) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293663) (lf 7379562422871689527354) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 1130531061228175402) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 7010510426915794632724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 24740152582149) (lf 105563317338136) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 828744803935240200) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7674728324857902694426) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 112160655638556) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 138001058463756) (lf 483379) (lf 483379)) (node (lf 1728663) (lf 7674755336560062316552) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 855774095059959844) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 138001460477984) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926708908190) (lf 936849886958714892) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 1071964475802632260) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 8265123232001670463546) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 138002266783818) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 8781505944386189901844) (lf 16577781927) (lf 16577781927)) (lf 3506533)))) (node (node (node (node (lf 1161964990027153412) (lf 3506553) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 94569074278532) (lf 116561118134336) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 1130525565817438282) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080077512) (lf 101165136347158) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 9150612001129799385178) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 74772696530952) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040055) (lf 96762929217568) (lf 2040055) (lf 2040055))) (node (node (lf 954848893111279748) (lf 112161729380396) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 34638576050203) (lf 1130514567077117972) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987383320) (lf 7674512144379207122956) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 116561923440716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1130507971080994852) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 7674521155976508391444) (lf 827491) (lf 827491)) (node (lf 3342661) (lf 999903577189843006) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 3288653833) (lf 9150503904843137646664) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 882787996242837526) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 125354795368476) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1130493675550572552) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8781397851398063046664) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 127550328864800) (lf 893021) (lf 893021))) (node (node (lf 48930482233367) (lf 109962706092076) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107357) (lf 1130507970141470742) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 7674539165976971395084) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 1044936280029069354) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 1785946) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1130514568285077542) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132963) (lf 81369766297620) (lf 130307766132963) (lf 130307766132963)) (node (lf 3424597) (lf 1071984262045827160) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 123155503644696) (lf 4899086345) (lf 4899086345)) (node (lf 10994520702001000833058) (lf 8265096220299510841420) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 130305886871693) (lf 7010429355525432049672) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 7010510430214329516058) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 1103463281961631756) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995510293) (lf 999900281473581064) (lf 51132995510293) (lf 51132995510293)) (node (lf 210014640652350) (lf 7010555471708161441828) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 101165338624136) (lf 8412724198492798189612) (lf 101165338624136) (lf 101165338624136)) (node (lf 864796144299262110) (lf 1130511268944838682) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 6494001588452941152268) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 882802289893998640) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293661) (lf 8265006138411358617658) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1130511270421233712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427989127207) (lf 8560036929110215540756) (lf 65427989127207) (lf 65427989127207)) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 8412616101106624823320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 8412697198885266473044) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 693629111553441800) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1071941381092212762) (lf 2023603) (lf 2023603))) (node (node (lf 1946329093) (lf 8412670146501176623132) (lf 1946329093) (lf 1946329093)) (node (lf 12550824083) (lf 1130525561656688652) (lf 12550824083) (lf 12550824083)) (node (lf 2023575) (lf 8191291192222633558024) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 8191291207615796346916) (lf 3350935) (lf 3350935))) (node (node (lf 837756402579759250) (lf 136351925076026) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1153027620231151800) (lf 134704133701664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018337) (lf 7231979437793722482700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 1071967774337515594) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 9150593969139103825978) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 134705745166440) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 8560172037099036901396) (lf 57731273498697) (lf 57731273498697)) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 119859653066816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1103503968455868496) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315677227) (lf 738672808166719510) (lf 7315677227) (lf 7315677227))) (node (node (lf 1216014783430770704) (lf 8043555121041219354652) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 8707709974640019669132) (lf 125359358771296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 828752500516749320) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161192) (lf 12348751904) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 152833727062034) (lf 125355869110316) (lf 152833727062034) (lf 152833727062034)) (node (lf 103916399583387) (lf 1130525562193559572) (lf 103916399583387) (lf 103916399583387)) (node (lf 52233044189211) (lf 8781316788803793485836) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 7674728331454972461094) (lf 3178773) (lf 3178773))) (node (node (lf 103914386137229) (lf 126457528238156) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 1130517866685792292) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 828747003763834900) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 8560199085085080240196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 7822122132363240767512) (lf 10000343173) (lf 10000343173)) (node (lf 7046832165) (lf 116561655005256) (lf 7046832165) (lf 7046832165)) (node (lf 51132458688525) (lf 630578716770140168) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676909) (lf 747682203089240090) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 7527109337371195686940) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1103478674856214536) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 828759097586614280) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 828753601907441700) (lf 2056381) (lf 2056381))) (node (node (lf 48929945329673) (lf 8412634126500250615852) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044787617948) (lf 1130525562327777302) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1126020317460381850) (lf 747674506507845644) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 855785096081817648) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1835104) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 6493992585651732906004) (lf 125909316706469) (lf 125909316706469)) (lf 3178841))) (node (node (node (lf 110511187370117) (lf 7527109335172172431384) (lf 110511187370117) (lf 110511187370117)) (node (lf 837765199746654370) (lf 8265123241897275113548) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886822541) (lf 8559955857719852957704) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7010555466210603302938) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 8265042150715703230492) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1130488178260787212) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 7674701293364533772296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249018049) (lf 8560081973902582349860) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 9150611975841031946284) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 1130534358689366042) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 8560036924712169029644) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 8560226095687728234544) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 109963645616186) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1695945) (lf 138000521166896) (lf 1695945) (lf 1695945)) (node (lf 16040927463) (lf 792714904183635988) (lf 16040927463) (lf 16040927463)) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 8265096191712208519192) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 8486511196778003169364) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 6493947543058389352456) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 936838887815544864) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 8412697168098940895260) (lf 86321931657363) (lf 86321931657363)) (node (lf 169328146415636) (lf 1130488178797658132) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287332377) (lf 8781695088973470040072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1597507) (lf 134705073340448) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8560145011103226118156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244351) (lf 1071971072872398928) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 7822320312737077985344) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 1130517868430622782) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 8560226080294565445652) (lf 7047274569) (lf 7047274569)) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 11678310562) (lf 125357211287616) (lf 11678310562) (lf 11678310562)) (node (lf 12175256455500821782594) (lf 1130534362313244752) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 6644391979) (lf 792716003695263766) (lf 6644391979) (lf 6644391979))) (node (node (lf 1433759) (lf 9150359765465805717532) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 8781388844198808289288) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 936853181466918944) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671562903) (lf 8043618180232095678508) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 1130488178931875862) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 6493929530858903093260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1044926379995103270) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412128261) (lf 1103509463061299236) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 693635712381304852) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 999906875724726340) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (node (lf 1333122666856742920) (lf 123158724870216) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 100344827939109294114947140) (lf 630578720528236552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 936833390257373210) (lf 909415) (lf 909415))) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1130511267736879112) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 792708307113869320) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 8781397866791225835556) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 8265096202707324796972) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 134700509429786) (lf 4362592303) (lf 4362592303)) (node (lf 6241869901) (lf 936825693675978764) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 101166881636400) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1130514568553513002) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497435301) (lf 738671708655091732) (lf 130307497435301) (lf 130307497435301)) (lf 3293529))) (node (node (node (lf 109960827576452) (lf 8486340027006813945880) (lf 109960827576452) (lf 109960827576452)) (node (lf 102266259726498) (lf 8412724216084984234060) (lf 102266259726498) (lf 102266259726498)) (node (lf 1062962225558880396) (lf 6051207670890045292552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 101165405241370) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 7822338307344378200092) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 1130493675819008012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497172) (lf 7674728314962298044424) (lf 134154714497172) (lf 134154714497172)) (node (lf 3187075) (lf 936849888569327652) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426501156891) (lf 109963645616186) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691421881) (lf 138000118136864) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 8560054939110678544396) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 104465953390654) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 8043735281518988918842) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1892547) (lf 1130534360165761072) (lf 1892547) (lf 1892547)) (node (lf 16040911075) (lf 1044936278552674324) (lf 16040911075) (lf 16040911075)) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 9150539907251877609496) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 125358553464916) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 7674539163777948139528) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 792724797103849504) (lf 2040053) (lf 2040053))) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (node (lf 16644571321) (lf 1130494775867523092) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521691) (lf 136352327729216) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624713411) (lf 138004682096672) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 7674755338759085572108) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 1071984267011932264) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 9150485886046581620800) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1130534361105285182) (lf 15638012101) (lf 15638012101)) (node (lf 8121032777) (lf 6051225692985136201750) (lf 8121032777) (lf 8121032777)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 8265096213702441074752) (lf 6778363941) (lf 6778363941)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093924) (lf 693636811892932630) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828892453707908) (lf 125354526933016) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 123159932829786) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 792708304429383688) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 1044926379994693664) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848893111279762) (lf 102266124582956) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1531963) (lf 1130507970007253012) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 7010429357724455305228) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 101166210547750) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521677) (lf 125357748158536) (lf 51129505521677) (lf 51129505521677)) (node (lf 1859779) (lf 134702523777060) (lf 1859779) (lf 1859779)) (node (lf 17181712592) (lf 675621310113693716) (lf 17181712592) (lf 17181712592)) (node (lf 3178821) (lf 909831584239665214) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 8265060189303468556360) (lf 3288653861) (lf 3288653861)) (node (lf 119860593524939) (lf 1103509466953613406) (lf 119860593524939) (lf 119860593524939)) (node (lf 893029) (lf 7674701301061115166742) (lf 893029) (lf 893029))) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1130488177992351752) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7674593206973476683784) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410180968632) (lf 1044942872669356064) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13745439023113) (lf 9150449846254446313516) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1130496975025029142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765561280206010400794) (lf 828747003226963980) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326231) (lf 7674638261661448142890) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 134702523793446) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134550210374361710628) (lf 855765297221861396) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342673) (lf 1044949469739286608) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251171) (lf 9150620998433449492552) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323595) (lf 6051198663690790535176) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 6493992588950267789338) (lf 16040902830) (lf 16040902830))) (node (node (lf 936845489248239752) (lf 8043645193033766928412) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622125) (lf 1103509461182251016) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076869) (lf 909828288926007304) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986733119) (lf 765702102512386084) (lf 7986733119) (lf 7986733119))) (node (node (lf 101165338640532) (lf 8412697176895033917484) (lf 101165338640532) (lf 101165338640532)) (node (lf 864796144299262110) (lf 1130500273828397082) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820749) (lf 8560027917512914272268) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 8191210149419573297200) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 7527136375461634375738) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 1130534359763107882) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 7231871355800711905300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 7527172385566955733016) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 8560172040397571784730) (lf 2056439) (lf 2056439))) (node (node (lf 5704425491) (lf 9150503880653881835548) (lf 5704425491) (lf 5704425491)) (node (lf 417827) (lf 1130507969470382092) (lf 417827) (lf 417827)) (node (lf 2023647) (lf 909801897425715208) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 8191210142822503530532) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 125356808634426) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 134703328296992) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 101164465717260) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 936859785516154954) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 134704134553680) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 7453367392674450538516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 9150539929242110165056) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044949476249731208) (lf 1130531063375659082) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976931) (lf 82469277925398) (lf 7449976931) (lf 7449976931))) (node (node (lf 385055) (lf 7084324429206577840156) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 1044909887320227848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 1044931877552914464) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 1130517865612050452) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048137830297449857048) (lf 666609716570521612) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260687) (lf 7231979452087373643814) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875768844) (lf 119860458373196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 42336097181763) (lf 1103489671851704356) (lf 42336097181763) (lf 42336097181763)) (node (lf 843875) (lf 675621313871790100) (lf 843875) (lf 843875)) (node (lf 3457353) (lf 1044939574134636606) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 8043735289215570313288) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 5460866824533992112136) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 8560172038198548529174) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 1277980) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1103473177297993736) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 6494019600652427411464) (lf 6107603027) (lf 6107603027)) (node (lf 25502253148) (lf 130849266401312) (lf 25502253148) (lf 25502253148))) (node (node (lf 48929945346057) (lf 9150485875051465343020) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 1130511268676403222) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868874) (lf 693631314334793740) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162395) (lf 1071957877793341482) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 137999850078246) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 1071938082556870676) (lf 128108474425541) (lf 128108474425541)) (lf 3473749))) (node (node (node (lf 4899151881) (lf 125354526933016) (lf 4899151881) (lf 4899151881)) (node (lf 102816082665643) (lf 8412670172889455689804) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 7231790284410349322248) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 747682206444732442) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 4362477585) (lf 1130484879725854732) (lf 4362477585) (lf 4362477585)) (node (lf 12544200349672429731908) (lf 1044936277747367944) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 210014640521278) (lf 7231916400593078714404) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 1130514567479771162) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338139) (lf 828753600296828940) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 8560172052492199690288) (lf 3457321) (lf 3457321))) (node (node (lf 35736342700049) (lf 105565599039546) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172895966150788) (lf 1130514568956166192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012188368994) (lf 765693306419363860) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3277151))) (node (node (node (lf 9887797121271134814221) (lf 109961363914776) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11068532859376786292772) (lf 119860995244116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 6051225685288554807304) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 747687700647411744) (lf 2056419) (lf 2056419))) (node (node (lf 5704491029) (lf 116558702215196) (lf 5704491029) (lf 5704491029)) (node (lf 102266595197074) (lf 1103509461450686476) (lf 102266595197074) (lf 102266595197074)) (node (lf 135254830104726) (lf 8560226073697495678984) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 8560226089090658467876) (lf 3449251) (lf 3449251))) (node (node (lf 981871590655615122) (lf 112163071557696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1153027620231151792) (lf 138002668584992) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332689952801) (lf 7453340366678639755276) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 114361558040656) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 138004682702958) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274597) (lf 7674755343157132083220) (lf 7047274597) (lf 7047274597)) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 9150566950839874437184) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107537483) (lf 1130525566220091472) (lf 6107537483) (lf 6107537483)) (node (lf 7315480619) (lf 828753600967917590) (lf 7315480619) (lf 7315480619))) (node (node (lf 1302673) (lf 8264916049926136627228) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 126458870415456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 7674584199774221926408) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 127555697704992) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 152834129723415) (lf 1409068) (lf 152834129723415) (lf 152834129723415)) (node (lf 105015911276715) (lf 1103509461987557396) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 6051207673089068548108) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 882796792335859750) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 1671244) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505183301) (lf 134701180977188) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 936856480538820676) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 8043483061248158040088) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 9150539933640156676168) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710733) (lf 6124949611188743929864) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 101165404782618) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 7822257242551085383708) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1130500272620437512) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7010555456314998652936) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 7674593222366639472676) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233353) (lf 112161729380396) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1103509462121775126) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 101164465258508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 882806693846089776) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1130500274902138922) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132933) (lf 7010501419716539875348) (lf 130307766132933) (lf 130307766132933)) (lf 3211609))) (node (node (node (lf 110511187435657) (lf 7822257240352062128152) (lf 110511187435657) (lf 110511187435657)) (node (lf 95669055742114) (lf 8412697194487219961932) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062963875027697860) (lf 8781316786604770230280) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 792718202718519322) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 8412616103305648078876) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 134699569905676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200349672429617172) (lf 855758701897170952) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17248821441) (lf 8781442902787499622436) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 134701180551200) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 828755799320117260) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 1044931877553242160) (lf 3260715) (lf 3260715))) (node (node (lf 87046200935750735069642768) (lf 8043699252721969889338) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503843529) (lf 1130525564072607792) (lf 15503843529) (lf 15503843529)) (node (lf 131407277777063) (lf 8560081965106489327636) (lf 131407277777063) (lf 131407277777063)) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 8412670144302153367576) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 828747002958528520) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 90165859352608) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 119857237147676) (lf 117108257235091) (lf 117108257235091)) (node (lf 20669825044) (lf 137998641659924) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865737) (lf 5534689831825006821388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 828759099599880230) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 138003608223776) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 7674728317161321299980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 127555697705048) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 8043681241621995257920) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 138001460691006) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 8781587009179482718228) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 126455515504802) (lf 126456722931776) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416455883) (lf 134705073340504) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545496207434) (lf 855785094336987158) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 6494001586253917896712) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 104459510726688) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671546515) (lf 102266124582956) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 137998775877654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 675616915825278988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 8781695105466144456742) (lf 3211543) (lf 3211543))) (node (node (lf 103364630315148) (lf 125358553464916) (lf 103364630315148) (lf 103364630315148)) (node (lf 55531042021381) (lf 1130534359360454692) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971941) (lf 8781343814799604269076) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178833) (lf 1044942872669519940) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 9150287705672744402968) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527831560) (lf 8486529204579442917448) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 100344827939109294114947084) (lf 8559919828922833928200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 84668301180954) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 9150422815860589019164) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1130514566271811592) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8560081958509419560968) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 828755800930730020) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462613) (lf 8412670155297269645356) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592287) (lf 137999044313114) (lf 4362592287) (lf 4362592287)) (node (lf 6241869853) (lf 76971719786508) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 999900284157935664) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 1884262) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1130517867088445482) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 8781388850795878055956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342681))) (node (node (node (lf 109961364447364) (lf 102264782405656) (lf 109961364447364) (lf 109961364447364)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 6124994647185017716744) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 855768597501820954) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 8043699236229295472668) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 1130494775330652172) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098995421161226388) (lf 882780299661443080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 101166076330020) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148690) (lf 112162668904506) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691421873) (lf 138000520839200) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321375) (lf 7010555458514021908492) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 936856486981271620) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972785569808) (lf 8265096210403906191418) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1892559) (lf 134702926594110) (lf 1892559) (lf 1892559)) (node (lf 15504007335) (lf 7231979442191768993812) (lf 15504007335) (lf 15504007335)) (lf 3391845))) (node (node (node (lf 774704907479523460) (lf 8412697165899917639704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511141) (lf 9150611997831264501844) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958095) (lf 693629115311538184) (lf 1958095) (lf 1958095)) (node (lf 2007269) (lf 101166210138144) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 9150593952646429409308) (lf 117108257235077) (lf 117108257235077)) (node (lf 136352328261784) (lf 1103475377126588436) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287234073) (lf 6124985642184786214924) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 855785095410728998) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 112163608428616) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130494776941264932) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668560) (lf 909804096448970764) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 7674728344649111994430) (lf 3440961) (lf 3440961))) (node (node (lf 3020202019) (lf 8043699256020504772672) (lf 3020202019) (lf 3020202019)) (node (lf 13490495625) (lf 1130514570298343492) (lf 13490495625) (lf 13490495625)) (node (lf 136904835916005) (lf 6272586621870053474326) (lf 136904835916005) (lf 136904835916005)) (lf 3506547))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8412670166292385923136) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1130517869235929162) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 8191048005539336503318) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253969) (lf 126454038577176) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 9150593986731289870426) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 101164196823048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 93464394285088) (lf 974951) (lf 974951))) (node (node (lf 954846693886673028) (lf 105564659515436) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 1103489670777962516) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900407449987481624) (lf 7231790286609372577804) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875818004) (lf 1638472) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161633475) (lf 138001058660388) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 936853182003937342) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 8412634141893413404744) (lf 2617548809) (lf 2617548809)) (node (lf 119860459299010) (lf 1130534363252768862) (lf 119860459299010) (lf 119860459299010)) (node (lf 893005) (lf 855766398478565398) (lf 893005) (lf 893005))) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 137997836353544) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 747672310840082440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056411) (lf 111056580591648) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 7822320301741961707564) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 1130500273559961622) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 7010456379322219577356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 792726998811541546) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 138001058676774) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568224772871192612) (lf 882786895388737556) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375445) (lf 8560289163674697580624) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 112160387203096) (lf 1122313) (lf 1122313)) (node (lf 3959791659) (lf 136352864600136) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 6124985639985762959368) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040706222) (lf 738675007189975066) (lf 16040706222) (lf 16040706222))) (node (node (lf 1204243) (lf 8265006121918684200988) (lf 1204243) (lf 1204243)) (node (lf 4362477615) (lf 1130531058946473992) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076821) (lf 936849886690279432) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449862207) (lf 8560054952304818077732) (lf 7449862207) (lf 7449862207))) (node (node (lf 828746454143238280) (lf 119858310889516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935583406) (lf 138001058578458) (lf 105565935583406) (lf 105565935583406)) (node (lf 6241820701) (lf 8781388846397831544844) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 8560145030894435418160) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777241) (lf 7822284280641524072506) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 138001058758704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7674593213570546450452) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 9887652997286160605188) (lf 8043681219631762702360) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926672416805) (lf 136353133035596) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 675614716802023432) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 909811793030365210) (lf 2023651) (lf 2023651))) (node (node (lf 1946361877) (lf 8043735265026314502172) (lf 1946361877) (lf 1946361877)) (node (lf 417811) (lf 1130514566540247052) (lf 417811) (lf 417811)) (node (lf 1826967) (lf 8560199052099731406856) (lf 1826967) (lf 1826967)) (node (lf 3285391) (lf 8560172045895129923620) (lf 3285391) (lf 3285391))) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 138001863180320) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051105) (lf 1044936278015803404) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522869) (lf 111063023157322) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 9150566947541339553850) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 138002669437008) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 8265123235300205346880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1130534361910591562) (lf 1663051) (lf 1663051)) (node (lf 7449976907) (lf 6272631657866327261206) (lf 7449976907) (lf 7449976907))) (node (node (lf 647199) (lf 7379472334386467536924) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 9150621008329054142554) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 6125057697579801018376) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2039929) (lf 104465953177632) (lf 2039929) (lf 2039929))) (node (node (lf 1252017190694215698) (lf 119858310889516) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1414164371814629402) (lf 134700107235348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 855775194571587622) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 123158993305676) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128323) (lf 1130514568150859812) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 6051225691885624573972) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 7674755369545411149892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (node (lf 7046750217) (lf 8265096218100487585864) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921869) (lf 5534653800828964536328) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1044917583902081046) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1130494775062216712) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 828755799051681800) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 1044957166320730144) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 7822338316140471222316) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 1130514567211335702) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967331868826) (lf 8559982881516640485388) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195163) (lf 855777393594843178) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1130525563401519142) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 6125057704176870785044) (lf 128108474425509) (lf 128108474425509)) (lf 3490133))) (node (node (node (lf 9740205143287027277828) (lf 1245208) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 7674512142180183867400) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 8560036932408750424090) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1130485979237498892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731860) (lf 1071957875511640072) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 210014103650366) (lf 7674638258362913259556) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 50029725442067) (lf 9150593961442522431532) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 1130517866014703642) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034719) (lf 7010510422517748121612) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162411) (lf 909823887658270768) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 9150449853951027707962) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167501956) (lf 1130517867491098672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257891) (lf 7231916391796985692180) (lf 15638257891) (lf 15638257891)) (lf 3318163))) (node (node (node (lf 86321394720901) (lf 8412634115505134338072) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532857727317475340) (lf 9150566961834990714964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712335) (lf 6125012661583527231496) (lf 1712335) (lf 1712335)) (node (lf 2056403) (lf 792723697592205344) (lf 2056403) (lf 2056403))) (node (node (lf 5704425477) (lf 9150539909450900865052) (lf 5704425477) (lf 5704425477)) (node (lf 20669939748) (lf 1130534357749841932) (lf 20669939748) (lf 20669939748)) (node (lf 53332287332425) (lf 1044909887320686600) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 1044925280483475492) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952629915) (lf 116561118134336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1153027620231119024) (lf 16442392608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332555800609) (lf 7674701295563557027852) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506491) (lf 999913478834339920) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 1130511271360757822) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 909808494495481876) (lf 66527500755017) (lf 66527500755017)) (lf 3441003)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 123158187999296) (lf 6912598055) (lf 6912598055)) (node (lf 6107553867) (lf 1103509466014089296) (lf 6107553867) (lf 6107553867)) (node (lf 7449894987) (lf 6494019608349008805910) (lf 7449894987) (lf 7449894987))) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 738665111585325064) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307046488) (lf 882809985133166624) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 152834129715218) (lf 136350985551916) (lf 152834129715218) (lf 152834129715218)) (node (lf 105015911276699) (lf 1130531059751780372) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905995) (lf 6124994649384040972300) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 936839987864404006) (lf 3227925) (lf 3227925))) (node (node (lf 103364630364308) (lf 136353133035596) (lf 103364630364308) (lf 103364630364308)) (node (lf 55531042054213) (lf 137999715860516) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 7231817312605183361044) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 8191291225207982391364) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 8264843990133075312664) (lf 13221568645) (lf 13221568645)) (node (lf 7046832137) (lf 119860189937736) (lf 7046832137) (lf 7046832137)) (node (lf 44535388872717) (lf 6493884492663606050824) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307430383788) (lf 855768595756744730) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5436219409) (lf 8043618171436002656284) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 138001058430984) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 7231916385199915925512) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 747687704002871332) (lf 2105581) (lf 2105581))) (node (node (lf 10330573015638421454868) (lf 9150503889449974857772) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356244527) (lf 1130531059885998102) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321755) (lf 855760899175350284) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 909828291610361904) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 138001058709546) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 7231862348601457147924) (lf 130307766132901) (lf 130307766132901)) (lf 3227993))) (node (node (node (lf 83572548509828) (lf 8043618169236979400728) (lf 83572548509828) (lf 83572548509828)) (node (lf 102266259734699) (lf 119860458373196) (lf 102266259734699) (lf 102266259734699)) (node (lf 936861435992506508) (lf 5682272789415183171592) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 8560081968405024210970) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 109961632350236) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 137998104789004) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 8560145008904202862600) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303889002688) (lf 855785095276511268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10404224882845128286226) (lf 136350985551916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926223028256) (lf 137999715434528) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 7010528436916257636364) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 8781695110963702595632) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820312) (lf 112162668904506) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1892553) (lf 1103509463866605616) (lf 1892553) (lf 1892553)) (node (lf 16577798375) (lf 936849887495585812) (lf 16577798375) (lf 16577798375)) (lf 3490145))) (node (node (node (lf 112710479093893) (lf 8486457120597125791768) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 9150593983432754987092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7010456377123196321800) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 999889283538255904) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 9150566931048665137180) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184537) (lf 1103472078591655956) (lf 136902151184537) (lf 136902151184537)) (node (lf 48933972287513) (lf 5682263784414951669772) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 7010555472807673069606) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 134705744511008) (lf 6644392003) (lf 6644392003)) (node (lf 12986944728738600452128) (lf 882782498684698636) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 130854232637528) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 8265042170506912530496) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485861384) (lf 1130525565012131902) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032805) (lf 999880487445659668) (lf 8121032805) (lf 8121032805)) (lf 3359091)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 15436406946) (lf 136352327729216) (lf 15436406946) (lf 15436406946)) (node (lf 120410282221763) (lf 138003608223832) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545496207402) (lf 936849887629803542) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 1695919) (lf 105563585773596) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1130480481410842632) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 828753600028393480) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 999903577189629984) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86871620378770) (lf 8043645201829859950636) (lf 86871620378770) (lf 86871620378770)) (node (lf 9224227824150620029082) (lf 1103472078725873686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765570287955625001034) (lf 8559964867118130970636) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227927) (lf 828759099868315690) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1130496976098770982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 738671705165398036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 8560289157077627813956) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 7084324427007554584600) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 5534689829625983565832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909391) (lf 1071941381091754010) (lf 909391) (lf 909391))) (node (node (lf 11879456905) (lf 7379562406379015110684) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1130517864806744072) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 8781442887394336833544) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 7010528450110397169700) (lf 1941693) (lf 1941693))) (node (node (lf 101715094462601) (lf 8486457131592242069548) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732417495893935505438) (lf 1130493676758532122) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321749) (lf 828752500785184780) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 1044936280431722544) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 138000118513706) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229092) (lf 6494001592850987663380) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359067))) (node (node (node (lf 109961364504713) (lf 7822284261949826400280) (lf 109961364504713) (lf 109961364504713)) (node (lf 26941055131685) (lf 9150593979034708475980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 6272568599774962565128) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8191210137324945391642) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 1130496974353940492) (lf 105564995944592) (lf 105564995944592)) (node (lf 134154714382484) (lf 8191237149027105013768) (lf 134154714382484) (lf 134154714382484)) (node (lf 3219847) (lf 999900283352629284) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 16443179040) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 792710506137124876) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 107764488273988) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 126457663258818) (lf 138001461477438) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577847527) (lf 7674701299961603538964) (lf 16577847527) (lf 16577847527)) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 119856968712216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8559982879317617229832) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 855775192826560544) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513944) (lf 1130496974890811412) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769369) (lf 6272559594774731063308) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 882806693175001126) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069845) (lf 116561655005256) (lf 51129237069845) (lf 51129237069845)) (node (lf 15235326147) (lf 1130496975964553252) (lf 15235326147) (lf 15235326147)) (node (lf 15101313232) (lf 8781559983183671934988) (lf 15101313232) (lf 15101313232)) (node (lf 3506497) (lf 882809986475393086) (lf 3506497) (lf 3506497))) (node (node (lf 368677) (lf 8265060184905422045248) (lf 368677) (lf 368677)) (node (lf 15638077641) (lf 134703328460868) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 6493947550754970746902) (lf 128108608659657) (lf 128108608659657)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p37632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc5ed803b2112420c5d9822b15922fb402b814116f605dc58c50b58352043a83cd07916f5424e2ff8210a0f343ac56490e90242438c124827f17b602cc84986a9068e42d41a8813f03a62ce439d90790db61c6c08850eba1c6092485d82bb176609fc1158bdaa1d3438c01d90e7a112015a871caef0492437c5bd80a705621acc35890e3178a0a4c87390e9037e06ec0db8c2716722d4c87681210252048c87550eda0fe424c86780930542086c5d950e98492437c15886a921d143ae58c8ac9007e40ba873c24921be0ac435490e721d342ac1a550e795de09245bd8013216e2d4c0bc90e3178a1acc358829303ce2ecc1508017014e424c353809d037e06ec2148c271672303c83f80cd21af146c86b50e590221cba871caef0492437c5bd80a721260ac412e86a90d4e09c412d8b9d0026005c01390b716a605e403386fd0db61cb4871834b013a06fc0dd8429184e2ce460780cd0a360562871c2492156437a870c12103a5437e35986b10d520a4414a82b721b5437614a90db83d2096a86cc8110e11435e0ac86df8e5e1b7c86ac709012509261248beca1a71b6c868c73b03a9433e06690bea19b074c865c09321931b9c39d50c78d521a9c0b750b58d661abc3548347069e0ac41b842498d5242d41248bdb06be0d2c04a82d4849342a45e2824904be2e741308aef216a2dec85c8ac90166424c14c90bb037e06ec0db8c2716722d4c83f90c58252430e06690c1812642fe38590bd8dc61c7c08850bb8d520d3a85cc03b0d6602e4105807d00ae004c0a08197216f06dc83650b5849242a45e286b3012e026c15d82b117662f6c12f8261173a2bbc01d807d04562b2402b820b0282004c8368196a167033c08f50b18282015a857c7210fe61d1a856c71b101e1bca84ac73d084f204438a424984921aa41a7842705760ac45d98bdb044a08345ce42498d4e42548548bc5012a06fc0dd81b7184e2ce45a980cd049241aa855c35f17d942a63549096a14f02d460d50a5888e109283cc0c7019a41e2851c6e90e91428628d906aa13f00c402b509d904a1fb640b87eca13704f408f50998d521a9c3ca5097856e095a84ad09316f50836106800f0429424e0cf86a90d4e06840d18b5316721e5606b81728dcf203c383424996a62dec848907f0d661aa4353851b1236092444981590332065c39787330072020436f86e708561c243ca841b01260dd405a8c05089e306a848c17502ee05e458c8aef211f00e403e507f8d4e119c835d029181d109e8448335211a0aec1588bb317b608b41158c2b159241fc02d906b084d4236354834f037e06ec7f5508ba1022e727f5c66f1fd542263549087812a421604b834ea1070aec840c1e7043541fe358866d0cba00d401b85c2a0fb004400b820aa0f700dc7ee5079a0da2d4a83bc0b900b5109e213860312ad41d634390738d9641c641086f11027204c35644278d621abc353866d0cca19742de869f07660ea44a48937084e1054607506f8cde19741db84d8a0db1aa43538172a0d7179c7ddc6831f7541a6337866506930f7c23d84ec868f0d2404d8346a0cf19fc1d884d8a09f413c3b450658cfe1a820f9c1f103e619e2831c32f2081418633d86010d3d1bbe26787af0d2a1bbc405505f80e6117282ec151030d416e34186cca0ab200c3afc8170ebd15de356857720aa205282cc1ed0031415e0e78356a0ab205c3e9505383960d5a3b0c67f095e03ec26d46ed8ec20d5c376877ca0a32084827c8230eb94136178900f8d5a403c3b047fb8ff619623d5c8070f551ca637787288f4f1e9c3dfc8230f7d412e354831f06420ba412a50498e6e411e4038760a08b004c00a8598a08707dc15c8254a08301cc0cc503f856a09523eac631077a1152254c805100e1f5224fc49f013212a281ec67d09b140ee0068015078d40e66bb82651e9540de0f581e9204540d618f902303d240ce15b8254a063139c27080e0a05f02fc02b502d81a60402815c3811fd940a623a83810851409e5308a670bd22992812c10100260842191c6a906520c8a811c6a90645408604a80990ac5407e34586a2a03b0cb4360501b8d1a0f7a80cc7f30e41405e23a901587be404e2e785d70cf1404635687df201f201c40c41ed83d607b433c500d8d1a11d41ef500b9586402623b8428a00f1a2c34f5003a00640162c585a6a00718d44a8500192ae0ca44f84fff88fe02827fec6670ce613b2352c6d30d49273e34486a28f93203c3e44925924a0ca44e74ffb8816016a7fcc471094d3fde30586070d121a8435786789feb02fc02d4ff38812016a7f8c80f0f393fbe15986489fdb11d42104feb8cca13b27f4c6af0b0915ee2bd86c09fcf11c425380950ac53f9655e851b15853f8e276868d1fc13f5e1bd8fd69fc311bc1fc8fdf86f20f7a7eac46f1fa93f76060840700b53f6e237840107bd3f66060840700b13f5e221846d08413f5620084a69fa71ab41aa8815102e1dea7e8c3310d813f3e19786c09f9b14ec20a86270a3e1ab43df8fcb9046204a7e4c6930b463f1e40187dd902e1f727e2c26d0d5a1d5c3fa881a9f8718d43604fc18a7610542924fbf8a6e14827dec495093a02827ddc6931f731b2c4008fb7904620827dac0df02d93ece15e821a9f6317ec27d8696896b12cc25a80189f5f1a547d6c65105dd088e0f782b50445) (ReplayFast.packedGroup 6 0x413a448c215033e224457c906d00260034105914e95f344b458d81a11639224612490a9042a1d6c30c819f213222440d681a109ce2dd2448c6a722111d6e0cf8b5b0342068c5a1909916490856116822b044a092460c821522ba457a10ac225045a306416186db0242092489b829b2152050410a8b7f16422be40f280c90eb6436210ac225045a306416186db0242092489b829b21520854592910b021e1c843f9870d012611a48a54215806a0b0c36d865d0cde050426d9039044a08b460c8121049244dc14d86b30d4e1aa40f290b9042a082c0ce801302e243643f9872122562cdc5988af10b722cb42648acf03022242895c10f019a032457950d98e1a1d1c0498641043140e6112822d183208ac16186db0242092489b86b30d4e1aa458e8aa722922d5c0a08af50192043c38d90b90416203c56b819d00261bf4012817100ce05f459e4c19814644c405b80b316f22db48838b56972f18645b44adb812643643a8474f901e1d3a4f7d14d22562b7a36dd14322b609248b4913901660a7c04987070db61e74371824911261ac433686650cba27bc02b805d0172100c1fe90df0bca16f4854910d041a45341128ada93df1b8c44982490d6600340188033216e06745cb91670cda199420184010bca2d3c60c85c913dd2e5e01890df006e00d40598893049219b4332916707c2100c24684890bca15c4216910d20722e5a8b3d08900bd44e68ad82490dc60a7c35486a72052459c8b6805f00ba025404b8035069644e41a89104a2db1a9c8148403045a30328b5c0b900ad45a6232846922cf1a9c8148c070182100402f516588d211948998ae7180e458e2009161806241da8aec4692199456e12486e30456456c8ae8ab0a2bf092414f86a921d20b3a8aed1330c322af28adc6a9056e095c86f8277229d452e35390291775450e37182492296450a8acd02916d1455e00e8068a2ab1ffc3a25153964a2bfc5589151824a043a89cd139171d453e112822b15554536132826116fd452e14f86a92292015c04a8097017203041a590df15ae2db41a890a9220a09845ad5149806a451e1128b56a26f1aa40dd834721120d3c1a8809f226e02cc054913115ae00c48a2c13f00ad450639f86f78ffe1bda89bd099226e451409f9140a28b426408f800d00ae45061158aa4a26f450408f800d019e015c89b86db0e76450c8a2822b154145168a2812f02622b028a2c22b154e05dc0e95141824204fc09e91370db61cec8a0914384562a9a8a0c6a703a6076c0bb85651622158c2b58b12a26f0a7c383809308d208ac866c6a720522af2371c249053e224c354913f226e1b8c0dd909916820d1c1a78b5906a2027c15b81a1173e450408f8121027a2bec0bb90cca2831a9c00a842922811b8e449913716461b8c0d18b58a26f02cc5ac46e391262c8c124913f053e024c38586e30e3e2d6489b812b175944de89b8110a28318645d5513f8d4e11a489ed029175544de06380cd226d44ee05b8092a09f0bbc827830e8ed3208c3b4513984ba097c8548bbaa26f42dc5a05135813a0d3a899c6a7205144c605980af154d44be82a8692a25b068c0d48b3ca257097c56d46ff90221bfa7e5c6590d5a3f2c3fb5129a0e21b32893d07120b51bc637888210d9944962738aeaa24700ec03e512190221d4288fc1a102f2024c034911d8e0e203c37e511b806201f24f7c6a90d4e2a344f7815112014466359911700b204ec0cb51178d6600c4019819aa14b11b485246eb81261bac38851158e16024a852c6a72149444e009825aa2230adc12d510f8d4e11a48148bcca21b18ec4aa48878c76221a885c0c7019a42dc5a14bed80ae00cc57f489384922fb44495109a0522d32883c0351ff5441605b8465059d43f60198056a1ef11b40504893a1be42a415d86b30d521a9c844834f043602740cf81bf036e003c00b81e7033210a487b90fd16ba2d145708b83176a2f545e681790a36098c44950fda20a186414f8b8f16d22d3460580b308d643f486181231615441635981990d4e2b7c5bf8b4316b62eec5e0826502f2146c44950f7837642a487b8b2497db0aec8408beca2071acc35786a906e20d1a880d0f9012543ee3ff871e943b18ec50e50f98e3e1ffc385475ba032043a387c0930e161ba6371871f022d0b3e049870f059e1ba43ad50d7901e1c6a373c0930dce1bca5f6cbed21570aec10d4bed8d661ac415d8bed051a0924353800f0026005c85b90fb012a02740cf81bf00fa10a40cb8175215606ec86b50ab802642dc00782a521f242ac87e90ff8c322f32399c7f30e6543f6118861917c642c455e50ab97062cfc5ab8b99171e033405990aaa1f70aec85d50f985761aa41a790f7802e1a9c04e81bb085243d630c8b2ea1af2c945ad8bb516862f045dd80b3053e0334855c46b21ad2fb635490f484931acc35886a904922fb487182bb21560a3487ac1ef04b543ce1fc83c8a1e3078c2278447180a303c0178375001543be1a881d2a1db1aa41af8346a1c72fb45ce90e321122ecc1138229159230ac01890eb8806016a867c2b7069d42ae35490ab068d2fb68719089049209dc13f803b178a2f6c14c8bed033e06fc0dd81b7184e2ce45a98b7b20fe02cc0499083219e2eca874c351068d433e1158ac900ae0484867507985760d3a5f6d07902ea431c5a990e30492)) (q (ReplayFast.packedGroup 6 0x3348e687210e3e1fcc3ff870d0e62055c0ac913d033e146c5d781bf17520cdc20b80928487067c04d86a70d5206dc31e921f048647745d48b59245648b45cf916704b60974009817102ea2d5c1a98ba3242247ac3f98add0e06019a5abc129245647740e991b70e82476c3f98afb0e06456c0338adc8487027404d9201244e46fc0db819f04862ee45ad80ad21de2d5c04950efa37e027404d82ab23762f125abd21f237e2d6c09492388487487c0db9099033e1a9c35490ef048646cc0948b63241e2bd4151801d01a2024c0b8870702ea203c37e806704ba098c8e18b56848743bc90f81b7033e090c000915d021e0a8c8804243a1de487c0db819f01361a9c354824302e2004c063810f0e421fcc386809305460a9410e85e117f543be05290ee8487011c121921d036e090c91e819f2472024a91ec2a305322f22121c1b7033e027404d824321de48e4049923b85460a948dd8bfaa473487c0cf92370e15483e56b915b15e943be04e809b015a02c45b68ad7214a483c5b4424382ea46fc0cf8061014a48e412e824304c6024c383880f0e7643bc8e1c1e72386082a91cc0a5243e067c0338701246f1ffc38f8114a40346fc90f81b9036e067c04a809b0d4e1aa45fb8b75178202b409482a3246e024c383870b101e1ffc37e873b0e3e4804087835106a6031c00080c917aa05c458982d502ea456c12e806715d548de0dc86a7246b48c4919d029181548c604e809b08d246ec613522f8c32302a916c63d013a026c8998bab0c32191c5d9522b803a007c56e915b15f548a601183ed009d442e353910aa44f11ac323907ea44b0aac5e2520f8c32483a911c6a720522e3a910c09b2101422e04d908aa43f18f484c8b23237e2c948998b2f0c322ce4906c09d013646ea902c56d091918f60dc81b72132067c04e809b0c7a2c745958b33015a0a9c902920d01261c2c3ff8745044e2c848ea8b2503ca08642e3864b0d8e2ce2906d0990c7a08ac593463d808e483431e921d815a44c45ae463da41a06e40cf809d013608ac1138b5d170618f43f99210a43711ac83f520d8136025490682dca4331a9c354833912c14846390819f02520452906c227242606e404e809b06a2483490892191732191c3638b9ca43306e48ea8bc123aa027404d8647242f1b1c5e2521596b647545ab5213812a026c05680a516ae468c56b52118372067c04e809b0c7a1fcc390874124022dd4363920f8c8e2dea900c19f0d4e1aa40949200a41b06e40db819f013a026c35386a916c62e2c056812923aa2ee431e87f30e421d04900c10f03a6031c900520b8c3248268148bf0a193024c86481daa40f025404d82dca40b1a9c2339203a0522cba900c17502e147fe58291fd819204428fdc467012545b6233916ca1df067c04a809b0d661ac41498b5721de0b5231ec2a103ca1c343a380930432171c31e864b20fe309a8fcc0cd03520c2c8fbc157239a436e87d873097071aa45c190db176947d68fa8b52a3ab07a48ea51f586162f123c4c7ff0f1147ce0f48290a3e3033c59651ef852e02ec8f58b9f05462ea48f6c35f05b947ae354827504ad47a622f913f1766479e1598646a3cb447404951e3807609dc8f0c1e904153fc60498ff1090d477e049848d1fe33fc438351dd815a2d628edc0cb01922d0484c8b22a3b32ed41858bc8a3af469c1ac51d58d5209c412c51b3824a46ca8e9c66d0cca45ca8e8c0a500ce013c8e7c6f70e014736066810ea3970c2c12551c985620d2a8c7d18f0125471e83680d1033947161648358a3871acc35386a9001a00fc01d9192a3830ce41aa51bf8d5246928ded13316d146ee2f0864aa37320943b5c8170ed546de05681a3233546d687d873ea36704bc58e51b18176468a8d7c7a50eee1c128d6cb3f235702ec13f82d4a3530abc16e5123817609fc89151a7900a1df2375c6eb0f4946960f782b504b53fae84c8feaa34709fc16c51a1855e086a8cfc693233b1ab440188171029466e0e99199a17a1cfa8cbc7630e9b1fd43a65195801a00c48c9c19d02e1462e8c6918aa323432c0ec518f8fe61c328c6d18d163a04d4551518d825a04ac553518b96622dc40948ac0a3131acc357814106d5461e04a90fca2930acc8a446ef895a13e429c86eea30b0abc8405183895215d28c0c225171545fe3418692a2fb16142b1517b8d4e1aa40b9816f0d66004c00680d1041609fc0ce51798dc62e8a3e0c8170f8120164038804a2ef2d2484c8b2a8f53205c3d4517585c60bc28b9c5e522e311f4323516f85c60bba8b6d13317e145a65f8846917f5459e354825904ae004c04d906ca2bf03440b95099836a42628adc6a70d52456a8aec6a70d52007400f8ae5160a456e068818f02e1453615f914988e6191a410c8231042416a38ac71510221bd28a1cb430c322d327f2cfe5154944e623f8646842b08541619102a26f11cc050512d85320a6c5cf512b91220d3a885c467227944260db834ea1cf08c45be50b9857e191a81cc0d1216d085610a82c320721b8a827c095211d2bce8278af3159a05dc5694af3830205e4579504f95ea2cf40be8ad6842b085481cc2bf21192cb60dd811e912302743234215842a2244596819f0d4e426412490a90eb618648148c1996d2068c5974b2d833e2cb40068af9166f04fc08f4b2d95f204fc8734b1b85c6) (q (ReplayFast.packedGroup 6 0x470c048904f96fa2dea048c337237e2d1c048814f02a205d45ec819f02ee05e4874846922662cbc5858ae72246413c5c7825d03c6092c3a987ff0e3e484a874c41720d543163ff86e0968f452c2348bc495e307040df8337237e48345788b21a3da4872578c1c1037e48340cf86a701261c2438588110ffe1d4438f824320522bc45cb8b7a95e3053c0a88175037a2f6419b91bf033e05dc0bc921315e22b3c8918b2084870cdc8df819f01261c2c3ff871f1772480c5e241c184860cdc8df819f0d52487c91392230382483412482a501261c1c407873b168e431459990e916e9431619b91bf243e090c91181c1241a09241529227033e1a9c28d902916d243145974b4784860cdc8df921f2446070490682490d4e45640a8817504860cdc8df8bd9244e067c90f92230382483412482a501261c2440887510d4e146c8148b6902ee05e45858ae722462d1c827520da41a0cda913c09d01361a9c323921b2469488e19b91bf243e06ec35391c3244648968ac8c26a447488428d86c720d71a9c83552218d4e2fdc814851b17e1487e8a5851b178148765dc82a517f546b690991aca1d304a487481d29653484c5944b4784ba092c0f18b9d0c32488a590cb25159e2c8482781e3168d484e0948110a423025404d82d8a41f0cdc8df82432403450c5a94b4384860cdc8df8b43033e4802901c337237e2d6c1218b43033e1b1c5e09201837a2c948f7c129239947b61519224a3d3026c10d510b8252442a8eec56d23bd476e37b87a097b30cdc8df8bd9176a027404d86a720522f348dd91bd8c322f6a8dbc30b001210640ae4bd9813a026c3238bd916f60cdc5ec91bf16b618648de4bd98d5e1acc19b809d0136191c449836d237e090c35386a917b20b2450989cd048e2f145a18bb90d8e05540a88bc1037a2c9409491b697b30cdc8df809d0136191c4498b990d5e1acc1b68243033e2f6435482cf139a18fc8fa8bfa97b30d4c19b823117b146b65fb81bd165542863838092a0ff0d4c185891897b348845c54b99a47a0a745dc4337813a026c32383369707174c5ec433f8616278a19bc33703760cfc371c6e305520aac5d446e397660a9c5fd433f8dc60cdc0dd833f01361aa45c18bb316f62fec6138b99178a096c0f4822717392e661218b53033e41fc049870910221d4439780950d4e0c2c0f2824b04ba4244850815a97070cfc5c18b99175d46ae234923297332e645e086a722b318649194b9981361aa412d8b8783d2089c5cc4b83866e06ec8ac8b8717061b1c5d44b83813608ac1138b82a3372d041158b44a2b3090c35391591682476c121915da3aa089c59f5159866e06ec8ac86c716c5456623586e3033e024c5c38707101e1bf419b81bb0d8e026c3548bb904ae47ac12e91ab15c92e1e19b81bb0d4e40a4571c6c70ff318645f846e3813602b405780a501622dec5ae8ad716da47ac8528b9716b50cfe0de8337866e2c8c1158b272386089c59091d5164a1a9c59c861924050cde19b86e315c60cfc3fc4b7d8d4e11a48ac477384ba095a19fc243167a089c11582a7033e027404d8b5d242648540f2830b067e1dcc3ba87ff0fe61d1486c8219227a2dea3fcc33716c60cdc3718095013608ac5b091ed16b91f3e40b87f90cb11d263a487cf0e46045a571c3510dc60cdc5714b4784ba092a571c095013608ac16e8b5c8dc70cdc5ac463d8d4e25c219bc33716fa18f437190ed174d1b8e5be83370c7a027404d8ba32206191c371463d848608ac31e8b45168e0d7c8ae463d833e08ac09480ad019a47348db872102ea05e43f9915d0e1a1d1c113863d06be2b8c8918b8696fb0cdc09480ad0486067c8cd822b235a2d245e480cd239a46dc38d817502f2203c5be8ae50de6013c8918021171546b68cd822704560cdc121809d01361a9c8d68b45167e47543238b5323b740a48a151ad833e04a415386a7019a47348db871f0ffe1dcc19f81511355466e12183370252067c04d8b41175203348e6919b236e1c7c56e817502ee1ffc57d8773209e46b45cf82a323b30c2c19f51c3813a46ce04d8646a35b47ac13b90e71745466e1218b41066e04a4056819f01361aa40bc81d322161d0418587f3173e1c0c12b825d22af0074033510b819a47da877c17523352df61f090ef17e62df45f783eb17e943be1f88bf496fb090c5a480cd025202b40cf809d012a044438d880f0dfa1cec5be81d50aca1284215844f22ae2b925bec09502ee05e45828ae50072113c03f433786a204a40568243033e025404d833722ba2d048e6871b0e42203c3f986fd0e1a442c04991ad16fa00841188ba3174e0b548f7825d21de2b728d6c24316820d44056809501360b1c5d1912305aa2b7412e91ab803a43ba885d10b175e06fc5d4835323d22e8a8aec243012a026c115915d05ba2d128aec19f045604a405691cd0e421fcc3868747240e089c31e513d8b8e192a877c17900cd2d5e5e291d5173918f60cf809d01362e0c0f282a10126086488785c70c962f6a19bc351066e1acc12181990252067c5ab91cd044e08ac38f87ff0e6203340ba809b0c7a05640ab851b21de2e0c5ea823f037e4762877c09b23d646ac5cc8b7f037e47e45c54b578486026c1158227235a2d1231ec6b30486066404d822b044e44cc5c791ab17990cde1218175025202b40cf86a71682) (ReplayFast.packedGroup 6 0xc2c215842d085e056c6028aef220705d45c3c03d00fd2d1e3539029029e1aa45a38b5706160f4c4e84b47813e1b1c5c3924318152bc60a780050012013c0ae8159044e0c2c90a81c709190cfe24086af0b06053c35386a9184e2dec5ab856d067d053e048814f168e2bc405180ad015e02c45b18b5d05622db457cc47101412bc60a78af915e2440c15d91391125440e5788af9237e49cc5a386a7179240a49278b9922d249ea578caf901221aa4157834f24e62be41578647012248e45a3916915e12be6353814f012249cc2b18565029a011c354912d0c724a0494592712052139c57c9103231645e48f78b7d21d20334909871b068e203c1a8928d8e76076a8f7c0930e161ffc38f822b16ba47bc593528ba5024a2604892878d524a16158834ea50344b431c8b470d4e4a04941d02922d144b69398b4717f642e45a392730d4e479c5e49029082244b45f8841724f52bc6578927aa5031b8c93d527f8d4e49f67f48562a4f7053c5a384e716562fd406681a9025a430293cc0bb24dd49de3538428a4eb1e74246527388f6053a938c29f05522e8a5a3c14f168e02b405780a516ba49b423d913316d2479c121526f855e0282936cb5b23d62b5a935cae923d62ef25a3c6a720522d1a934c3e7090d48e6353842906f6109435882af246a48e40504b478356053c04886a7168e117c2b1856524d2139c5978c09019a04b4088871b101e1cec9358b6903b60d4c5e682af24a549ae22f8bab0c7e08ac60791e7179949a620b8b46a4bb45040ed4b47968e0a8c0d5814f01261c2c3ff871f24ba18642738b2f019a04440968c08a4bb2d1c15181ab01261c2c3ff871f029e11ec933924f24b9499e92f80cd022204b46115265855e191a92ec14f08f62d1c15181ab01261c2c3ff871f175a480c92f925d24c7190c1159261845e2e0a92ec2b324b9497e2738b38a40706ac901525d8122494a92bc099013e0b6292ac6c31f95494623f924ea48b11c423f8c1a968f1a9c814814f01224934928924508d22d1c8df913f045649545e65245a4a20aac0d5814f01261c2c3ff871f248a46fc5dfc4e7164a0334088812d177d4916928814f248a495c0a781ab0556024c38587ff0e3e49745d6c4e716460334088812d1759497615580930e161ffc38f84e70456496e5e98b2724b304b408a5257829e024492ac2ad24a71a9c357847b0ac602840618584a48b0aac0d584e7248949460a7924d181e105c5e291bf066a1b8c0d584e724062ce25abcbc5237e2ecc1138b56a49b11fc926924f857a191a926c47f243a1044925cb9f04562ed2924c29d054e2e8a923c47f0356139c2089245a4062c9290ec47f23cd480e066870e829f1a9c814921d029e02b45ba51eb855a47aa0a7d203243a309c605814f17ee490c04886a9219d053e901921d184e053c8df9242829f480c90e8c27029e490e30c8bc0829f48745d79203184e11a40d582ab0126053c1158bd4a483185c7e5414f8e12204436e8707101e1bf490e86a9055a47ac12b825b15d609740ef801d245a019c209814f001548fe8bc8ba6a4770dec91cc0bb08b948d6236922f818602825fdc24917f548763539029243948b600e806aa44f02b45b4522381320b7290ed2030a36488c90e8bf105760ac48dd5223a4060244354921d069e488290ec51b242f1b1c6075203a40645c415982bd17aa08ac5d74b878d5246fc5c35203a2e2146c35390292405483e05780a515c1480e15e82b323772f3487ac22b175543c63ce8488a1db2b9c148909184c241fa5dbc6b30d621aa412b825b014207a45db508b84be0852827c2bf069d2e1e12d8b87175d2f662e3864b88fa192a5dbc0bd05292ca623984118572191a19bcbc115be2ef428d90a51775024604880ad014a2b5c0588b6d214a2da419b91bf16b6470c121c61916f5024619b809d01361a9c04890292376483a048c091066e067c04e809b0d4e2ca40df81bd15e2470c208902904862edc39788110e12413c0494bb782b2056c066830b1655090e04d809d04860cda208d1c3165206f40df8091066e067c35386a9176e2f6481490e922d20334185815d0c7e1cc45bd906b0ffe05e423084110dc22bbc60d89d521e2422a5eccbb72386026c04e8337165206fc57881bd0122067c04a86a701261c24408872f0ea2424481490f5019a057418587f8976f470c04d809d066e2ca4121c1bf15e246fc5a3824296530cdc8df8b292386026c04e8af104920a945ec90ed176d2ca68e1833717b2489c04891bf033e024c90190ed03760924353921720522ca406690f496532d840cf80930e161ffc38f8b28a42f0cdc8df8bb6a4071c2440887510e5e067c353920302b6442c185920da4162fea901c19f012a1a9c8859091241646b6353902922b31b1c917509196f62fec848830b04ba0574003824aa2172ee45a1d21717811c46388809283832ccc28d8b2e82ab309c28d906a81230cdc0cf809d01361a9c0e081bf037a02445788155168640a48dd904fa2d20c2c874910b209d43a659c8469165d2d0e8df91bb168d2bc691d91bf177246ec8f64155812207040de8337033e027404d86a701261c24408872f205246ec578815502ae033487a8b3882ab0704578870b0ffe1c7c0df854b033e055418591ad16c52bc638587ff0e3e0cdc8df8b4316b502460e081bd15e2)))) (q (q (ReplayFast.packedGroup 6 0x2b45ad50e3800a2d048ae89d0829f1acc35386a9029d274600292008ff3438c4e8809f16ae46fc88e86a70d5202443fc511d800a02445a78b53246a450a4e8c00521c64474025809f16ae024435386a90dc6452c84c81730026031c068825b205243e423789d0a29711bc5a7511d813e001404886a70d5211c49228477169e301c0b986190026096c5de50e396ae001404886a70d5211ec025911d237e47b43fc90e2a23b001423d804b16ae1b8c058809f01221a9c35490e3213205cc00980c701a2096c81490f988be43e4049870b0ffe1c7c8898619165e454458551139672443e8a88b18a1f3117c023809321f2454a871c0b108be027c00286a70d522d4c8149143169a47548f58257167e2b4c12e8093004210bc88e806a983f06bc59c8b2f172f18645924b57856645c2572c2a7173d053e863817301a2053c05049d1815a02c45b647f982e6004c8d0414f81760672057c00501221a9c3548b491772444c0b9404b835e06cc599909916a100160488005014602bc058804b029e483c5e790a5244e1e445ab82488f230afc89b414f8096001405687908097001405780ad16ba024400280af014a02c460f90e30146012c237926e8097443c00280af014a02c460f90e300962b945fd90a50ff1012e8878005015a1a9c8148b97221e0c2c60f8bb3029e001405780a50162307c87186a70d52012c11789d107fe30aa887c005015e02b45ae8005014a02b493650e38d4e2f3c60d926b0c32443a60fcc1f08e6479c002904f815e02b45ae4c1f800a02c405780a301222f3c1598b2188fa0282002c0051642307c8278249112643fc115913e983f2c84002814f0d661a9c35786a921c6307c87f914b061618fc1b68b7b231b0d4c4e4514b9642307c35392828c7b486431e50e3964200140a786b30d4e1abc87190ff225a11a41b68b7d20522fc4897c3530c7944b65e291bf2355443e8148c06a1ff443c5ed50e39642438c8a58467249a2f02871c45f0821433e35986af177f48641b6863c975b10ac2514b5788de2eb45ab4bb78d0644ba5d6c2b7176d2d5e30c8bb4964300148278b2111262d5c115923e96af00148278b211126438c04886a916ae433c5da4b578d4e40a487f4b21a09e053c35386a9175a46fc590912d0356024c38587ff0e3e2d5c36389e522f20c2c5df4b57a09e2eb48df912d029a2d5a5d6cb2b231a2eb41158ba8975b413c37180930e161ffc38f918d236e1b1c1158bad175d46de827918d235708ac5d9512d8d4e44b25abd1f516ad4636002904f17922f6c0d582ab01261c2c3ff871f231a1b1c5ea518d89ce496a827c0910d52413c60fcc1f217711f49274b2b835606a45f784e71655307e23e8005183e498c5d44c1fa176463423e86470572307a8c6c00508fa493c9318ba2a1770c2c5ab4c1f84562e7a5abc14f0d4e1aa44f2433f8d4e18ec5464005800a46fc157833f08be191c90d918c867f001415780910d520d3c19f8005055e46fc0488b570c8e42ec60f91aaa17748bc5f94b5788f611f485d8b570d8e45e285dc47d08de306a60fc6c70142030c60d433f867e001404882af21750cfe60f8005067e493c8d5c2af237e4636048925322f31a9c9128bc0867f00148df86a722f244b42a586c7067d45e660f92650009307e00282af01221aa41a78c1ea2d346d40ed4c1f983e11ec5f74c1f800a46fc23e86a7183e44b69068bb8983f00148df847d1642024c0a786a70d5244b43638c1f22b30c2c4f24c1f88f62f025f7c1ab035a2fda002c0910d524a140024b618ada2a123c8c09105621aa41a5835f16c10016002879117e6030c04886a717de479c5fd902917e20284156924297df00143c88b5788de2fca3c8c14f01221a9c0d5879108be2d5c2b191e70aca139c90c863f008e499c611871b231a2dec407928c96af1a9c5ab921b2356309a5abc45f23cd1e463c8847b035602440a791e70dc6024c383880f0e761a9c2b18565008e480c2738b1d231648640ed479197de479c8b4800517de479c37186a720521e448ac80910d8e30545e080c3168d1e460d580930e1220443c887510e5e053c60d8b5720d6030c18581e5236e106c0ad824b085601940ba825d01062bba5f7c00508fa11bc60a86c718352bc64088790800b001424080910d4e1abc578917c968f0ab40504af188f60016240814f0d4e00145a38af117ee2ea40d6902917e2479c3718bfb01261c24408872f0f222fbc90a4b478d4e118c230923295e300148f386e322d21a9c81481ab01262bc41f88c1f168e45646114c1f8356024c38488110e5e053c004815d0616307c5ab4af18d4e40a4578917922b20cfa8bcc6a720522d1e38488110f22053c8bc8b5695e31c24408872f0e0e203c3ce86f303562bc2002c14f0d4e027c22f8b4717ee06b4814847d17e21b8c5fd80930e0e1c2440788110dfa1e4490a80052472490e30c8bb8a4731aa48f5825715ca0974217806aa42b186420d8bb9085e47ac5724bef8d4e40a45f8814f0d620dcc004837502b22fbc117822702ea2fe45c583fb0b72010c8918459079147be3638c0aa2f31b1c6058bc1083647ac2178aea968f11f422f81ab0dc6024c8968b4707e2307e3638c1ea25b1c24408872f035641ac5ab91b7225945a65d786c7176544b638488110f221cbc0d5845f0132053c8358b570836) (q (ReplayFast.packedGroup 6 0x307c288c47f22f9012e354804b0136067c2888b49169a2d0415391c324022d4c8ea91eb04ae096c2348b3f15a6097400780270e8e018c0538b3c8e8f00145528431085e2d2c7ee8b4e8a23012c04d80050d52144455c8ba90e8e2ee48ea825b171643d41148bf88e8f144488590e28a23012c04d80050cda1994354910b0a222af45d58c0f20d62eec12d90f50bca30342e489bc8a23442c371804b01361acc33686650d521d1c8ea91eb04b6066400b8511168600143538ac9154e2aac54f8469004e05e4053911f082a229a288c6a90096026c3a3825b04ae09748f591d50cca442c0cf865d0cda1abc358851108b243d42f285bf0d3e2fbc60d8aef185610bc813474780961d1c88586e3012a218487c840113a21acc0cc911d061618643548b7b15de44b60bc889ca23b1a9c3548bc515be2d6c0bc88a70d8a227287cd0f920d70c2c3548968968743d42f28fda8e8f442c025809501361aa40de87472226100488c906b001e00c412d8b42a0d7025402d4b438d4e1aa45a1830b02aa45e436388b720d62dea0aac61902a91d1e02581bd2216025404d86b30d5e1aa488990e704b61d1c1b582dca1cf439c8bc904f8a361b1c8275113800a2b24887c6c71585442e8e1804aa1f32ef45ad8b2508c202d490150e78d5e160c3538bbd16b6487c5b08bc0a18b1aa45758b75182a05e421788b2983f1abc2c180050d4e1aa47f28ac3157e2a9c2b689e296a31a9c3548961082a2572430c0050ff22ac2025c04b055a218460f8b4916a6494c3638b50983f2184354804b055a096c0078005183e2ae45fd80bf0142494c8739221067d307e43086a900960ab412b825d23d647540d58fcb183e43125f7c63b17dd43d605f800f21d5439e05f83d500b54316002851115793f2e0618c2388de028260fc04b0d520ab412d800f017e02841e9805a8a23001456484690a211d1e05f874697df1a9c4d4841513252cae184925495f3030c57c4861809611f415686468e93002c86287008e8f003c8a24511800a2abc55f8aab153e0a9c013842f0156018e8f2806a8097018c0258b2b2401012e2888b49243a012a288d21d17dd018e430851124021d1c871851700c62eac5978c0f03ca033431d87490431018e28b87f9017e0c2c35386a912c2105c59c8619083203345d981e52406045c390871f0fe61ffc37287550e62002c12581570036018c12e817500fa2bba3fcc005183d1d1e288920110c2145c0028ab117722eec5928bc5017e11a43a392030ff210045ad80a715be2746018805a8ff31a9c23d927c8e8f1b1c5e046c58612147428a86c30c2e183c7e54511800a0acc3fc874715490c1e36283070a211fe68a486a70d5e1fe423e917d056627445abc0bf0141274600286a70d522ae47f2915890c321845ab8c2313a2438e5f890798c322fea4e8c4e7240246b418584e7017e1a9c3548b7b02aa413c200911913a222dc835c17915dd413e61386af0b06306c35386a906161b1c4f1856d16f5308e0028abd183f18645644c05980e02d45b44bbf97e602d45b14b23800a2a9c05a8abe90c31fe44304aff88022742572c13b00ad27460188ff490c3139c88547f9856600145588747817e2c8228bc51705460a845d4451795ca2ee2057c2b305b902462b68552800b44cc00280910d5241e405780050a2e0adc15f8b990492492c30c90f48a2f1aa4048834f000902be94480058d4e145c90480050a2e2d2435386a9012205cc00980af175246fc5dc86191f662fea057c0af0a2e08ac5e445178d4e40a43a38517237e274484c8c1f0e8e145c8df89d10d4e1aa4048817301a2031c057904f213247b43fc906b165e2c2c09290bf0c7e024a3fcc7470a2e46fc4e886a70d5202440b980d1018e02bc8279099173247b402386b30d5e2ce43fc809308d2105c58c812506da2dec0a1835310c11fe68df8b390e161ffc38f87f90c322bfa3fcc70b0ffe1c7c8874517815e145c84c87f9015e46ec3a386e3015e145c84c904f0d4e1aa404881730026031c0688b23177e08fc60290ff08d244b2602d16704ba1a9c354809102e6034406390c702ea413c84c80930e0e1c2c40787ff0dfa1c7c602822b2456019c56e827721cd3016593915116052efe35386a9012205cc06880c7002a431c0ba9099228630125cbc35303a52bfe8a88afe96732e5c59c4b99979a46f45da4b238d52027c12d90f88e8f11f492780af0a2e42643a387f9835e069458e4747815e145c84c8091209e1a9c354817301a2031c924874716462bec5d5812502221c843f9870d0ff2024a3a3c47d0c8608ac3a347f9815e1acc3578417177d1d1e05792608a2f00148cd45118a2e14447e5414fa47a2e645da40af8d4e2d5c0a78bfb2416053c05782ad1771053e5ab80910d4e1ac43fc8747237e0abc0a7911d13a212042128429247649ba3a3c6a720522d5c37187f901221a9c35490e32132431c0b9814f02ea005406380d1055a3014611861917562cbc58581e5003e049460481130e361c8440787f30e261d1c07882190992171c2e48bfd07be0fec6064c23a1322eec59281af2285301659c8b19178a2ecc0d7801f024a07948898c230e361c8440787f30e261d1c07882190992171c1178c0507be0fec61551438d4e1aa4048817301a2031c84c84690c322bfc5928125021e1c843f9870d0126) (ReplayFast.packedGroup 6 0x1acc35786a906da070404d8243179a303c5b4835301662564185863f17761dcc16742438382026c35786b300960db40e486a90a2206f41218257061209dc28a8b59228e2d7228ac61706a6145448d8bb28c2f1aa45ed85150a3b0ce44b445158c7a145428e86a90c2d090e35786b306da49245cc86c304862d6a361c63d0166105c9018b388a231abc359804b06da1b0c5a041558d4e1aa40aa89c883831abc02581c9249206ac00286a703822af45d58bcd181e2da41a980b30a22485c605874700c228742b1858513aa1d043f9870d22ca024a3a3cbcd16d202cc3538ae7061205e404f85630c7e15948c84511979a2da41a986af0d660db43548bbb039b0c2c4e641c18d5e1acc025836d0392001435381c10a221b0c3a381cd16b22a9c01880b913de1aa404f825704ee451a30bc6170c1e2cac4ac41cda49206ac00286a70d5e0d4c05981cd17662abc89f847b0ac6161486589d4839b02cc1a981ab0d4e1abc4e1846901261c1c407873b039a28742b189d50b092876354809f08e2095c12e8277220a08945c941cd816611a400281cc938702cc1a981ab000a1a9c3578ac91386158c2c289d50e7e1ffc38f925f13ff033408b49d58aca02e401881d903b605d4090807f092e01624e1c6a9013e095c13b891b844a2e723a3c54b24921acc35381990612027c2b185650e8e2dec5be8ad701522e0a3a3c353016606ac3a3817915de11a49019125159d1d1e3538b4a8d87012c0e48747222602e401889c50cda199436190eb0bc91d1e35786b306da06643a38b7b0d8e2dd2448c03321611d1e35386a906a61d1c4ea8aeb111b05e446286c511611d1e3538c2715de146c0bc88c48d871abc359836d0b061b0c5bd8b750a360cfa361c353143a1a9c60d89ff184d144635786b306da492400286a7156a2d7487f89d517aa144401880b908f627ba288cae1014e2b6a184c6b30d621aa486e82568383012c0e482c10382218418480b908f60282184c04b03921abc359836d17321ac4354829103320c244e181c10d5e1acc025836d24921a9c28884710ac6159448d45118d5e0704353847b22f90c2635986b10522492435386a9178a2d6c56f835302f22d34462888d116214dc28e862906121b0c92043378c322ac20e0c04b03921abc359836d0a220cdc3a38709249207048278bae8393072435482b904b607a4025889117562f341128b8e9123012c0e482b911221ac435982b90d52095c12d81e9052a001456e847f014202e457d8ab495bb1abc359836d15ba2bec05c8b2095f700148a78aae95bb001435386af0d522ad45ae8bd50172146c05084730b062f3c2b68a0f0672278a0e4d1c30391270e5ac909115b9144635786b300960db419b8ad28393012c0e48bbb0616001455e8bcd0d661a9c357836d16d20d4c28880b90062270c23f89ef8ac616144e2c40100b5270e35386a913921abc605854d0b02272a288cbbb179a1acc35886a921d907262888473009649240d580050d661a9c35786a906da07245578b9f17462d64060830b06a602cc4e48415082e146c4e28093175e1c1c2b1880f0aca125c39d81d903b605dc0bc812115f62b7401c805883931abc359804b06da144423992490d4e0cdc2b18565123602f44f7830b03922d3c018863d16a62dc420b8b83059a11cc3548415138a113c24b8b670c86270c1f485d316f12e0e90184e716392d4e3548353082a271424b805a969f001435386a9154e44c41a989c9082e073690184e7154507260258511066e492435786b306da11cc35385630aca246c4f7830b000a2ad45ae8bd3006218f420b8adb169e07340e48bc723f21d445934b4f88e61aa420a89c5089e125c5e5864313860fa45c14adba406139c59349ef8d5e1acc1b69249176a2d6c059863d082e491a48dc1ab0d661ac41488199169a0c2c0f28b4f123627bc56b82610152092c20b8ada93df2d4c185891b0d66066435886a906a602cc83f88b104c227bc20a841715e600d44e2920308b62b3c09d8fd896a700143548aa721222a7a5a7c30b0d522d748968ae0969b06ac3538bb515be2d6c0bc80a906a62d2e0ec88c50e82105c8c747758e1a024a19bc6af0d66012c1b6924903561d1c19b8b41219e146c5ba83530166105c049870d0fe61dd48ec4b4197aa275628d863c866f018435786b306da12045da8b5b066e44ba3a8c13f22d51d1e35986b10d520a440cc874706161d4448d851b16ea4244575491b8d4e1aa44e4891b06a6098456b47518d4e1aa45ae8ae117aa05e428d88b68e8f1a9c5da8adf16b62f040bc83530a362312384c0050d4e1aa45588ab5154e3f94185918c8a231c245cf830b00962e8c35986a70d5e1aa41b68b5906a6272428d8511175d1cbe230913a8e13012c3a392490d661a9c357836d13aa14440e0c0b903562b4c18581e516961c24408872f0ea2092c12e911b168205d40ad8157019a07025a5cb43179e2db460a80b323f52d0e2308093016e02d45ae4b41806202e4358911b0102446459fc3fd08a92b4e35785830d4e2ed45ad8bc1177a0d4c4ffc51b0ada283a4eac6af0d66012c1b686a70d6211640cc85110d661ac414886a70d5e1aa42c189ff0616431428d88b713aa278c4e4891b00ca072c56b49ff8d5e160c5da8adf16b62f045de842f06a615b44ff4747800a2ac418586a70d5e))) (q (ReplayFast.packedGroup 6 0x2ac455a86b30d4e1ac4354915b01a22a7c148906d04c2247c0dc89190c2a186c1838ac281270244025814d000a024c8bb8ab917e22ea45b18bc90346090c28b80b305362c1406481230c7a431c0dc8bf722da430231ecbf516c62c140918ba90536001455c81a30d6614460ba819d0172016c19f840117e50cfe059872f0ae2434c38340938096426435786b301220db4002865d0cde024c55e8bcd18322da459782430a2e02cc1a986e316160cfc090871b09b63024407896f0e7613240ed8bfd0ae23f74603409380961abc359809106da18f492484170a22145c37181210e1206bc385809501461d14049470b8096024433286af0d660db431e84170a22145c37181210486105432e805b07c21c2c205869f05f51c2e9248709035e1c7c383880f0f3a1d140dc870b01922c0c5868b11162615a424380b315e91d1635386a902e6031c385471f9686024c5e780b316d91c2e0d790be8e13426458e8b27034a02cc1a980930e0e203c39d81db03a62cc42b58175166606e486346e384861acc02b916b012a1d1228bc0d10282461c83645118c7a105c9249099000a1a9c3548ab522622a8c55381af06a6024c383870b101e1ffc39d871f067e2a84068817105f205d4870433f8192048c08743378526072605d82dc8123024402590990cca19bc8d080130a2a41b20aac005156d0246025809117e2001455c8243017e1acc35386a900ae05548f582ad04b6004c0b8819d02822f7a0aac0051572090c05f805716c605348bb81a30a2e2ee430c8bfb22922fcc5df846101261c2c3ff871f17be04840d18005157205048ff40918096024412180bf0d661a9c354805702aa47ac156825b002605c40ce918905b90556025809102aa1b8c35986af03920dac19f8091017e0cda121c03304850cfe05f90990d661ac438482de866f1a9c35482dd0e8e026c8af41c9812202fc19f814103922714121c6b30d4e1aa48ca41c981220cfc09081410a22090c19f8121028242640e442438d66067412190c6839300c43ad81c917562e3c1148c0c83932ce40d787730c322c6419b80c903911dce5cf8b7f04522f0a3adc0bf21d51d1e35982dd05be026c13f8745833a431a288c091067e04840a080bf22f6026c8d182438372067c84c86b30d4e1aa4288819d02e2031c0e491ef181d072659c86c3218105568a482b30096024405f86b30d4e1ac4354815523d6096c22c800f0026015c0b8819d2312050431e8be3082a07220aac2b30096426404880bf0d661abc3588517048605541b582d50e130a4c8ad8031028a45aa0e4c1c912d905561598091017e0b74048833f028204848a4909906a2055460c8b69180a2cbc6038b0b181203242b88617a2d2043a0aac091017e0acc8a481550d62185430d86170062016c3848b3f01011c2605f803100b60cfc17b82b30c8e191404e91d3218e179c2ff807b0e8a105435389ad0e12269a3a2c99713221c2634186c584063f2230bc091067e050484c86b30cca19bc0ce90c70a2b06e4276433f817e1acc35386a900ae427c00680332325090e025917b013a479a0aad09917762e7c5ad875b164a2ef423080b501261c2c3ff871f0e8a0554087812102462fb20aac0c7000e41b410c809d2279024600286a9155e2af455382a7034a0244564861915620ab412d801320da06e48874091800a1aa41599149157e2c8c23080930e161ffc3a280910432077c0f2825b156102461598bd88097012c8df809121764802048c04b237e0cfc35786b304860db402591bf0d5202445e68b6917760d4c0e640918d5e1acc121836d00961454048815501821b14185861713891b1606086af0d660db48df8bb5178a2d6c1a9840113a22d6c35986a70d5206644468ade8d8711842348c1a82ab012c12186af0d660db428a91bf01221b0c185861702aa1a9c362805b08f616142b183d701360882362c6a70d5e025404c917c8d871a9c3548bb5178a2d6c1a98a130d8a27320aacad3209e0c2c5ea8b7506a6055230bc6a70d621aa40198031222e00dc579845b116e10544594515a37e1c2492888608487090c0028abd0a2a012a19bd0a716f5090e0258243066e145605f82af237e1acc35882d9230a0a4c018805b07ae088219bc005159200148df83368487090c02582af227114462888b6d01562b5a288c0b5014e2ba2121c04b237e090c19fcbf1177242ec83c424781261c343f987cd0aa5090e0258243181642ec90b42438096024488980bf055e46fc35986b1230a439c57f829305b1024685d804b8122012c5a48b450d661abc1b68b3d06a625e20e0c0371fb102460e0804b17e20244121833f17f6001455c82470c3214445dc433f97922ea41168bf8848f2f245d48bfb0d52490c123825b03d24602123c09b013e49fa121cbf1000a2ae45fb851b0486091c2888bfb0cda19942f2833e8a23030435986b10d52102c883805b001e00c414a8258848f2fdc5fd8ae31771090e5fb8b630d4e1abc5f9858316c102465e48ba9000a2ae404882430182100412342cf806a016a123c0051572089402d80351715090e23f91b324fd02465fb851b01222ca45dc8005157203045e486b30d4e1ac435489e5048e251c146822d220e2fe2048cb6303422f24059829b17ee119c049870d0fe61f3428d809117e5072619c8b508383072402592490356) (q (ReplayFast.packedGroup 6 0x1ff43f5862086fb19cc2df85bd00860df41e34c19895e136a60ac3bd0b85303e8239174981b152c2974c0b866a0c7a604c7391031301e0b3852e980b0edc81e4bfd8b2600625fdc54d0a452fe6341869497ef0e843c3879e97e32fc41784bf581fe13725f9c5930b2200625f8c6510d292fbe258852c97db059c5f1c4b70a5d2f6e19486c08a4b14e42924bd981f6136a5eac0ed03151f163f587fc8f331e643e24bd383d209525e7d19d0d2906260e58188979b201434a4bcb8b161882292c4ad0a492f2615b831922112f1e234878e978b00341054bc3a0c6028257fc1d315fe019a5e0c03f04212efe5e081a9177d2f065e08e030362397a5e0c1af035606cc7034bbf835a06ac7144bbda1ae1bf25ddc18100cd2ee633e8210976b02a4218802900c52ece018807e975f157c5d5c4b70a592ea60da80d702d52e8e31a845a973f149c7da4b9d80ce2e6657f81d4972702fc5c7c0371fe52e2e0da909a821f06bc0874b83896e15542964b7f8296047a5bec0ab005210dc0354b7b81860b622efc5db0bbe19e25bcc5990cf12dd6158834c96e3026c08f4b6d870a0e0c33c4b6988de0f7a5b3c4af09b10a3e142828e96c7448c13f8197065e0b7a5b0c33105252d76256851e96b706ec1a64b5981860b725a9c3fb07bd2d462328d7e969f118c3c74b4d812a0d125a5c1bb01412d261af82d4968b16e43054b4386ca1b025a0c04f167f473c0344b3d8df62ce63d2848c966700fc598c0cf027a0402597c1bd023d2cae86b90d096530acc16a4b2785660b623a9c75321f61442592c0c309450d8e1b186c096470c2c0d58156963b0d7c15882dc96330d0c0504b13856206fc57c4b11837e2bd2585c1d50e82002a582c4af20cd1e460dd8790960707540348aff8dfe1cf257dc5450d592bd615f8ffe95e71c5c3804aef85c60c32575c43700d12ba60608ffa95cf1bcc572d0d7153d2b8e1e48ae1802e084256fc57103a92b760f6821095b7044456bd01900152b4e23784a085130a2414386c0959f005c1e44ac98ad646640ea4ac78f1e4342561c78f21e12b0615f8648957f13240784abda06e082a55dc11121b6056255cc47d1fbd0a3e228808085170a3c35f828a956f0de41fd83ca956b1e742434ab1a022169a557c0bd089e0202555c37907952a9e356878106ad0dfe1bf837d0cf12a9601d828908a60202551c2bf06992a8620182ce904704a454f481f8552436240ec6232005206e80684ec902f0e0480b4815816249a2408c46324091b6e16186da901f19ec80f4807807e40923ffc6a920691fee0d192128feb1a9c80547f38cf6401a3f8c8070ff51f7e40387de8fb3205c40a4797902e1e5a39ac8170e691b863ff86e08f6f1ffc3db47178ffe1c5a3c7c80f21411b6640786d88f07203c3c747818f061e023b8c7830ee11d9e3c187668eb31e0c3ac472b8f061caa3ebc7d90fad1f1e3ec87c68f5f1f643d7479b8fb21e6a39cc7d90e711fae3fa87f08fd31fd43f447998fea1e623c6c7f50f191f863fa87e08dcb208c37247d190461faa3bbc7770fa11ef63bb87bc8f4b1ddc3d2478b8eee1e2a3e6c7f30f991ee63f987b88e831fcc3a046dd90221b723c3c8110f0d1ab640f86ac903320743564815902a1ab23fec81b0d591fde40c86ac8cb31ff432c46e58fee1962005c6e500151b86370800a8dbb1b7400546d98db2002a54fc0cd21691b0e0d086c2943b02e484f49ef8d1241824f2c68b20c9273e33d89ce93ab00fc81646a58cf61a924e8c0c11fa916fe33e85be863f1aa418f469f8cf61a7a26dc67f09b514be353852e8a631a9c29845338d4e14ca296c6a70a5916f633e85bc8b8b19f42e245c18cfa17022e1c67d0b85137e33f84de89b319fc26c44dd8cfe1372351c67b0d451a8633d86a0864b1aa419243218d520c8218ec6a9063914d63538534860f103c18349c3800a433248fc13d23e1246e01a8ff492330304883488d800a2b22430c00515811dce0028abe8eaf001455e4751800a2aea3a3c00515691d160028ab08e5f0014557472d800a2aaa390c005154d1c7e0028aa28e370014550470d800a2a7a385c00515491c260028ac68e0f18c436046e3826a0752361c0cb02ee055a31ec7f50ead186e31a828c8c2b00c43a845178daa0cb47e14515812e1922288c1ab23990dbe01c810086d30dbc35c8368860f012c158908c848700d4817414f80662b92048c80f0e59012e025809102aa053c361906c829f426406881450dc5024e0548265004e019a048c091009605340028093237e053c183917715722fc45b18bc90346145c0598b050192048c5fa8243037218f48604243809605348bb8b63160a048c0488bc917e2001455c8243034646fc0a786b30a22431a183c0910096426400286650cde0c1c55e8bcd16d2145c05983530a2a42645978b0b0192001455e86e302422da460c8614860f024404991bf029e1abc359836d00960c1c28b861b0d8706e47f5463d88ce48c230dc04b01221abc359836d237e053c18386e30242186c0d782430d4e1aa48638173033a031c05c805b0c7a044439087f30e1a100438f463d88be028415e84010d85186e04891bf029e012c84c8709217643a2183d099000a2ad48988aa3154e06bc1a9830715420324091861b03722b0c23390c08c37001484c8aa30c2b43bc8634307800a) (ReplayFast.packedGroup 6 0x2bd605c8af4a53b0fc42b8848ca53742bc08a50778062102c83b4bb381722eca94cc033019e04ec081420f83d2083a94bc4b10a5d4a560dc810aa52702ac2328062a0bb14f482e52918cf20dfc947c59700314a361ba842d08354a2e1a7834d064e408a944c5d3237940fe0f7903ea507037c2958172904706a40948b2b10454a0601783e50b3e0e8293fc4770a52158a44bc0d7165919160ff8203112d190e321809f0c8949f601b840900b1168631585a0a3031a142c491810d2549ee29c84ad099949ce0718c18a4e306740b6526d8a5205b2933c1a324cd2bfe0538afea4d706040bb8d2ca4d31b442c2526781664302932c1a30221498e0d191fca4c306c4088525f88863f5c92dcc2b078d495660c83c6a4a70cac0cb5251970605b2927c181014e01a2926c7170e61492e01280a715e5492633984dca48f099403552458b1e16f2921c8090d2d49062a987770e492d0e1b38b42a47f1bac245523d865605b291dc76705e94156349905505e148e636a8580a46718b410282f5246345142d4522f904245fa915c36516b1489e5b38108a44b04ac0d181da995b098c656508ba1161d12183c3070ead44e629c9138a443089c76d521f8ca20bc290ec58b0c4a168a90dc58f0b7d47de8fb8ca8a433182c304858f0b85485e2c485a0a42b1d7c17a4af383022bca909c1291b19483e34186c8a41b0a9c813520b8c6a01ec22e52098672416a861c1a92185452e4018c6b8ebe0bba620c20322dd30ce8a58696986330c46218c2d02f23102618cc31186605f46354c31830205dc6184af380d22bcc07851f5865647d2902c023009e0e843c386f4a40703a426a5201844a089c65d51ffa28a0bba631ccc90256318a8fdc35523f31e0441651f7844a32f2806c331201947d60b38196a3df1d7c17851ed819243028f5cc83045a32128f3c22f046e39ea8f2c32706d937566ea8c49045e36fa8ecd12d22e9475611582271d91474e007821aa39f19cc33b81f8a3870ca418f51bf806202e402c479388c210b420d839f0f121e4a8dec47d07bd3a362ec90ee9d0b3a341158e84a377026428a51b786f61082293c52702e546ce0f9821aa35b0cac36051ab8a3605724ffc1a913fd468e25c83890cf1466e0699195801e04028c9c529205546461508218975f06bc08b441d883a2eba8c7c3c3007e170a8c6c67908f20e2421151898ffa1fac30e48eba31220e407488eaa313039c0768874a303200c3ee85a0a2fb1aa419386c0a03b1b5480e44d1806601721e7c397079e134432986570b4e451417843cf8f5a1ec43f08767079d45ee2c585a0a25f193c328912ea2f312dc7ea852ca2ef092415f8644a2e31a0c348516d8d7e06640cb80390101454e2c791529c5316fc2de80431c5145ae29b854d0a3d45a6198863500f60a421d4c3a9077600628b3cef31e02186478551658da61fca8afc0a5003a018a8aec0e305e5456e3fb904705dd456627d8543179d454e2ff85bc9aab09946aa5091a12215d28a8c4970b09196632c87af0999364e6d18d9302f2340a8a5c8030ebe45d28a4c2f10ece203434a51478c6619f436051458fc21d8a8a1cd9f02f233ea6aec26304be3572807d00f22dd44fe401875f22dd3b2e6a082611d9544f62c585a2a27713cc89cc4ad099d44ce071819aa263040460c512f899e0bc4896c7670f61442625885329c6f0bdc8854d378ffa1f842d047c58f8a187a693cd27221236940be8d369a4f349c71b512592360dc288fc2e3209944762a68520a23712dc2995119803a013c8e7922ca22f0cbc0cc5113865e0daa887c6bf0331442e34586a09a5706040bb8d2a9c0f381c2664d958d161b4c3504d279b2a0604693510982ee05e4682510782fa34f2882c2af21dd440601e808084d71d7c3ec826b05e941d6314863b20e943fe35a86af21f307d40fb8678a1e319e40fb9022a1df079c10e50ed9f860cc403f50e9818612925a9c37916a5439e5f18428a1c7119c3c750e1846e3c227cdc42d086e35b2751cf9b0ad215c47514f9b9f3615b475050dd817609d404050d9836e0c640b550d38d0e1b2a868c2ad05b1433e23784a2a19b17d452150c78bde17a451f482190422002862cfc70d2542fe25c84e5070a19e285dc42f085a341a85acd0d025a33d26c0c7bd0df535ee368868b05f21a825a8cb511b0211a46bd50b1803a10bc0344b5188c22d42853c03f020d42862f0821ca13f1ccc3818068a13706a40668156a1231f5c40c4abf805a2afa846c2b7014141fe26485048e2b0fac2648715009d41e618b8346a0db03240668cf68e2b1c54078506b81ba05ca832c379007a114c0408633079941862648940a09f06a48fb503d8086006281ac1e304c6092a817c5c30c6218cc042502d813e026410e800f00b53f5623a8fd4a04f068c8808114a04b187c80fc335047e0c7216fc0bb01010b5e16f809705ad405e823877ca01b01ec0ce5007a00e0dc2805c47f1fdd401e5898584a00716242d14fff8da61b02085c0d102d50416085800d02093fee30187f29feb136433985bc9fe712c48334feb856e0d327f2c4b109b13f7605e84a49fb31b4c17b86a09fab0e041ef43cf85e619542d343c5878a00441e74fc3817a020272fc03d089238a61bd83c69c0f1ebc40c4d7f8a9a14dc2ba4c2b8962136a613c4b109b9307e1db84de9837))))) (q (q (q (ReplayFast.packedGroup 6 0x193c3109129279308fc9e453f9934a14ec4c753f783da082a899c0ed25b518f63fb87fd208e18f4179826f00c244ca9fac0e3032d4fce3bd8358a7e3072c604818ca1cf053487353ef8bce17029f6c6a900320ba494853eb84ca0bd29f4c3bd09b14f9e1bd8feca7cb0ef45b34c6ba2fe3f24401865518d54f8e32891fea7c34c3c34b53df81f6137a9eed14520054b6e2a192daa7b7150429b8a54a7b3016c0a453d78a9a4e8a8c1c1cf23054f560268138a067408c819831ea7a726bc9e8c537134d4f3e2428572a79b3c0c1158cc69507296c29d8a82a797231429b88c6a7930cd41905183a3061a529e3d0470fbe0bcc9da85a6a78b13641c590c4a78712c426c8c2b06f64f0602083c8a77f17d47e453bd979e4bb63fb865125d94eee1c580e327734e2c80253b78d1a4a42490c62512414ed61c580e309b9297e52f88e50a8223f252fc5490a86297a9d9c0e318554ec62a085431181416e07184da9817416c0a68c0aa13b0b247e9461d8c76187484e90d2a5ef4bdc12a53afa75e14dc29e88e8a75f29a42a188e6a18b1894862917aa753151c9d453ada02245ea97bc59325ed4eae3b38faca75314e429f88f0a35b1aa48d653a780860f2a9d2c629103120ae41593a38c761a1c36453a1895a381a9cfc4f125a14e7629c85450a7e294a9cdc0e9263d10fe0be843ea7330534190539789e226ba9cac20526c524863148920a7270b848114bcb847e2f2a8d0c00f23414e4629f88a8a71f13d498f538d8b8a16fc1e08bfca717451417a47b18cea1ffa395c0c924cd132e34a88030fba1d7c80284cb05e904de3d8872b026d24fe497893f0c4e4e2291dd23b0d594e263fe87eb0c394e1e31293868c3b163431d861ca70f18a43138932a70b019440c879b087d4e0e278938181da4c7a9bfd37b26fa236c2a088e8a6fb150c2a48a4aa6f7151429f854711bd4de601d807e954f072c55353778fc61f943b387af26e20bca9bac4f111514dce278931fa25e4c7a9b8c65709a54dbe313862514c536b60fd82ee9b3b36746d681791a254db62368422a6d718ac7654c1b8c4e306a9b4c38108ea108a9b3c63b21a54d9618e81b702d94d8e2c586252022168a8c4c58b0c4a46229b0c68d0cf14d7e221846d09b212cc258842897b71aa45ed535da2ea25929add30f0d294d6625a84d909b60dec07b8018a6af17d446b5355885211b422e535389f613fc4354bf58c9e1b325e6c3bf17e91db63b6868317994d461968ffea69f1fbc3ef917aa69b03440805219a43217129a5c2ad04b54cb604d809d26594d26060805aa68f038c8ba5345802a004408353438766482a9a0c49901414cfe33d86d10d814cf625c8018a3af475c34a46ef81d21bba5e5c62517954cee240920aa63b163434287cf26394ce626993378f5e1f8a99acbb722e94cce23c82b926594cc6214838906f616f2997c1f703d216fa996c25b002e10a2977d2ef104d4cae278932989ea28ea993d0510d954c961d99152a64706d4990c0d702d94c7e34a92d590061d7c3d492d4a297452c34b531d90061a4a90fc7d90fee200c823921f0d254c6e0e5818c8f4f1e9c26952458bfa491298ccf391d1215b479e53178c76290a98ac2f706d54c4e31d8a94a62318ec53f4c1b8b1a306a987d21510054c36256916aa61700641759309897619e2983c4ad0a4a1e9c2665305866a48ba981c0b715854c062c586c58bee1b1297fc01104214bf61698294a5f72d1c1b64fff8cf63ffa97cc8210d294bde0f485c2876b0ed422e52f58ece0bc2979c3c125e308242e152ef900a45fa976d04705e14bae1e0845ca5d307ec17a52e78fb2200c8bf52e581d203b441b52e386722c6a970c4ef09e2236296fc68b0cf14b7615682dca25b135489682f4a5b7072c0c352d981a2042296bc1cb143d4a760f4821096e74a742b4857116e54b4e31292d29bef36ac6f8856d1bed4b56267865705e14b4e2c58c1aa5a31a0c5e7519da33a1a5a94ecb6f0ada30725cec0a717392b260d38ac896c702ec5b1481d8c6220728f3c0b12539460623c90e6904702b44114ecb8bd246023c9c3750f253a168f38e849abb357476546e3815a1b8a94fc625253d491e0139246a27714e489d51ab835a46aa866c5e921992bae0558aeaa59f030c867504f819a413a5ddc02517752fee29b8bfaa59b050417c51cb8546472a408c0b51021474600e91d0a59707c410f528d88c24a3293fc1b924fd4b260dc926ca49f009492750058c4a4012963c1bf154543b605e90ec9717035c5c5428f817a0a3a916c0a524591fd600287f4a58b1a9c3548171002a05bc04e8429036e012a06fc1b901bd4b0e368910aa57f0bdc6ca4b9f83722e7a95cd2b9257e0202960c425084612c41bd84dca57f003c0088255013e108a95ec1670a614aee297867720454ae604b809904aa005c21152b788fe0ae405052b5840a09ba959c0e305e94ac60b39296a55f17f434f52ad8bda08043169002a5570abc11052a98026003410852a780261aa4192831d03e60cac25b816ca54b033c006801518320f2a951c1e7043d42b6856804e810702f404152a1837e158a8c8c1e523213da601f81089e573da47bd86191e554a7e1cc9004a4d7189c3128a60a20f49ac8838e3ca18f030c2bf4a3d817e0b7246aca3101da2352293ca41218e28f206fc0df0a4d) (ReplayFast.packedGroup 6 0x1a74301863110ca0cac5398abd0b860eb4a1b94250656408c81982b700262d6c82093d928692556522882b8d5617bca058629150e15344aa87c710552916522853f10321f1c546ca8d183714fc5438946951b14fc40987d110321f1c8128a87151929163d889411477204c3e8902514fd1ec629b8a6c871f003c0099434858b0b2c162877486fb29cc1c7837c8dc31b8453a43c18c620cac3d883c1147528b634592ae94431adc34f49bf86564fec8b680970db1091612289c0932f1f6441286c8922f0f5c51946e18a8a2972298c7d90fa6059c19585730a96066495d92b90a611b661a6904a887b11dc2114361a0460c7c15b911c848b0cac122816706c221945f6854b0dc2245c19a86d910ce10f489349178656059c18f8677284214ca370d2eb14ba151452281670656449c19a831f05c24fd482646d989e214fc9fa931e8a9f152c95e443d8a82293a1bece2906fa14ca1cdc0e922750e3e81b87b105d20bac1d4424586c2288436c8a91280e219452488190f3628b42568faf136a265c20a8fcd0ad210ec21e84c907ae245c1cd8415280e1fdc8238245137e0b9c60d826305e50916256940710321f1c0ba8305132e3f041c784151f9a153c1eb8157137e1cc460d82450dc13ebe51688651492501c40c87af095a133c07187c7152e3ebc5434a2d90ca2a0236cc36114421b644328a49280a269451684f1179e1a141eb89a8a0eb07a4a0d4a2d90ca29b2372c4f927351b661b08a2125ee1b9427884ad10ca29241f0886710321fdc9d087af0f8e411c40284cf01c6039407786d9145a3ebe0a69252945b12b47e047858b1e170236cc38b09e20cac2cd890b0db205345398faf145a1a5a36cc4f10a4a0dd41d087850db207f47d746e5948a21945248a5d0dca1a1483a46e590321f1c2568fc1029a1054409832b0dca41d61eb89b08dcb163460d86e5047e4e4a812d0750c76163481252f7a61a4bac43292f7082a0cac5fd530d90ca293a975c86514e929269ce8a4894430d845104a2d83f64fba510c865065628849ce8a2d261a501c4d688190f8e4bac4cb530d90ce4e7a516c32b10ca288452289b526524e7440c87af131e260c4d2839324f52886524899b25ee28845168a6f0d0613ec5e74a21a5ee2884a088a50a5ef189c314892ea5d710549865173895a3efa88ed2f704aa29a60078017078d292653485410a6e2922534ca4b0a7629a281bca730ffe16fa510d2d109f62884a088a2c97871ab43b382ef0ca22f3a543c4ad223929163138629126128ee1958a730c6216f42df83ad206e509a2f7c62912811336342899e86c30cac1b08a730c6213341d985c3157a01dc01f819a899b50ec1b09063065629cc3188865099a12dc20e8533094e17bc55e85c31cbe06622f7c63100ee4baa266c63106560d8453991cf157a170ca1d83ad0b7e18248e7943706860d041ee8bc286c318c4a1d8167239e50fc26685bd0b7e0caca219083068245cc19a83b3071621941b0940915022a1c4da943d095a4cac2778a4520ea24b21b0c6312876059c8e7943f099a16f42df832b2886420c1a0917322d60d8419a83b3071617bc3418a3b09e214fc34a88030f5249eca058bce947750ac2fd8a3aa857190c9898f7a8bdf21942f791738d1a45ca2f7c6830bde50ac413880528661a52a15d3110d95473e318801100ee0f049aa44cda39e50fca2283b30bce18240b383ad0d1a058ca1584ab07660e2c43284cd28122a04a20932b950e381a266c3ad0d1a058ca1583b310ca1334995943314e91336255838b02ce13344d054458c620cac2e19443a3c2082c174831ca88326d42778988a87b252483a8a8e899b1a5c40187a9099a14fc29c8a84a39f50f418c83ad076618243468163285616e4a1385d9239d50f6a1e943f8b261644a13543da8760d040af81670c62170c105801726aa01cc05083dd07a61822a1dc6d722d529ce33a8593206517be2f7863b14e52a1e29f8539150d27ce4f98a04a8731aa4a128678a86f0cac18f82e9284d50d608392529f771944365435585920d522f7ca73145e17bc7dd49f389f627caa19c4fb12fd50c6994899aa60f14e4983542f9f4a3aac2b68fa8a85b509418e425183f20944050542b8cfa4fb2a14d425063d509e195942500323e260b190329d3f509c7c485711d3d509e2b585691d353e2e74e8f870ada3e2aa12c2e905d60062a11c59303f15086195832125720662a0fc53715214d569aa845aa83b116c05e84a6a8370ab412a5043863a410c33c541981e242540ea541790261efc7e0486590ca12c495881670a6611dca0ac4d9077a504e1bd8422a2931a0c8a45411882a2feaa07c67d0d520ba42c9867897fb2c14253486596ce0ef443288678c4e18a449a486596ce26cc432886717fa2a42433c32b17f610541de8bfd14cd21965b383b7077a26cc4328a5710ce1504968486789fe13ec3b08866a81b163431d902521a5219629b832b17f6105496884ff09f61d84432540b8c52251aa04c62912ad501e3138629126d4e6611f9398a80b189c52b54038c522452a00c2e105dd47ee8fd86caa7ff07fc1774bfd87860ebc33e86a9095e306407b8bfd0d16006417486788f6316f43d885c4a7fb18a44a653fb813606fc82553258c624c928b5c67d0c6246b25fdc53710261efc3fe87eb0a9a2fec8b5814d0ca6)) (q (ReplayFast.packedGroup 6 0x15dc12847ef87561372362c58b0d061b123acc6950c7f200c40087c11f6e302c290463d8d064be230fca730b450e461c885778d061894980454f8a7e4e7a136c32b02ce09b45f644cba3fe4012173c32b05cd0e76102839d0fed0e4612884af072214dc31287f704060e763ef904705ea0bbc07186551c5213721c8c26f072207dc548439184de0e440b389ac87230944257867f04de1894195831f204629149298a8d066a08fc9fd80e30d1a4ac4547863b0fdd0b9e958816704db158452241f7865607da128cbfb04de2a5c137826d12ad07de0b390230ffe40cc81f832b02ce408c0fb8017063e0d0c5f684b70abe14cc1289063084509b6265826d05c214fc312899e84db132c2a7826f0c4a14fc1958175060a204c7c887bf04da08fc17389ac84db081429f87fd0fc240141ce8391072e204c3e887bf0d5a1d9c3ac858b25a6187c95a826d0c7e02a403486fd0e0a02443c187a5083612242a68a870aee1b0c17a454f8656059c811823f063e0cd429f86250fb218f496988250ca2103c2a786cc9f2314fc7c4c205127d0cf60b3832b0cee0bac60385330abe158436c8097067a21925fdc245179b09bc54d4b5ba35e121a561c7bf22e529ce3f0924292474d3c414490f89fe21e2265c26f1501131626584c5098e4ee23d8d00509920bd23a4c6911f8e44f2279c399072e28a220cd337200909be13789b2882f0cac0098f88873701dc0ce433d8676108c0088bca8677059c195841f14e65092137c33b048a09bc95f86d30cf6105c20c833d14d60e6a19ec6d30cf609148be833d0c6d0e6e3fb87ab134e29ec1cd8884867709bc20c833b0f62112e1018fae8677189495f86d306761fdc3d5844b13420e6c427444b9332112c102890e8897411c17a80e91091106613786d30cf60cac0b384b722fa14cc9b4844b0331105e31191ac871f05340cb433d8cf61a2c58284af16ce2f3434f8c190756181c07b93ec84df0914137938706560cf4a088994867b2d6c4d5433b8d162d9c34f838b0bce4eb2173c54d0a6e0c748118335029a44a43278fbe859708147d7426f848a26e4122832b1c6e1a2c2158b5b13560cec3b0833d0ec2268448a858b0a6e0cac0ba93a50d5a1ff45fd8f910f8e1d643f084190c322a1c0a682050c7a4014136826f05ce0b941ce82cb0e9201a219ec5371246282c10293950b163e4435687fd17f6179c30c87590fc2103c34f826f200a1adc030838b08b50cee5ad82451c6e26ac7dc854d0a6e0cec19e8843039e13cc848433d8982162c29b82451c6e0cac9d28bfb1f221f1c30c8a87029a0e3c170863c8677153429b833b108625040e78b05212213f4495433b8a9a14dc195842b0ffa2fec3f0841706762d9c1c5820520090cee3ec877b10f2415c0e7833b067a42442bb835909fa0b2c5614fb98a6e218c49182050ffa1fdc3f087ab200a0e2c5b3839b14153ebe5b393bb18313e462a685370fb2204c41287bf0fa21b3c543861f066a4e6271bc6290c4a2542714c38b0b4d36b686a8af1251918f6102863c8fdf1fbc414c58b0c3d1fbe3f787eb208e20a47dd82f09aef4bb48944b5b8656059c5ad8bed096e15842af85331837108c00886d9012e2f2e040819896b7059c33d832b0d1612dc299841f151a2d6ca124a8d8d5243c48194a7381f201dc0cd47b18a7e1ec2535c53f0a6e29aa524cbcd07565092521c205147747fc89e4a21a02e0bc24dfc13d032d0e3e195838f206512462489340933f08148ad499387162d9a4aac167221110ee2b4843a8f5b10541cc927b260e1eb40a687eb1796408a49fd011253d24e61c98f951f2210bc6bb4865832e0664415c039020d14c6354904286c33ee434a4245848a0d8429891648d4b0bdc3524531848a0d84369916b1366219430185fd10562fb42a589390a82219c3ec8825133e24fc29884852746290a49fc6d309de13cc71b886c9273219c5278a65274614fc838482b90ca1b4c8b58a490c0617f419588670fb22094415893f1272504451b493989de24e249fd41114d924e624286ad0ece1f643e9857312720e4c9d08e07128e195c9ff49398a9a29b2415ca5727ae29921e0c48514650df601e819a86c30914432832b06c220ac0b38bed27f60f04522866b14420df2415c36113660914432882b127229242c786891356219c40c87c7065625540a6893e905726cc415886710ca29243ec88250656264c4d549a9875216f24c9cbfb0a9a10549d1899290570d844d98865239e0f040a6882b147629cc1d689bf1332509440987d110321f1c1958c1b204a26a2539c5370fb2206441287c70a6e1534543899fa746267a51dd1cf0c6250fc2de49bf90ca14fc536495597f62a1c20a898a927f1ab43b3832b144240dc2df82e11b5924e612286890b1e0cac31891cf078216fc2de815f075a509ca2181e7154617921b0c32b12aa0d840b38bed14e64fec52286770a6611dc211801106f62af44df85c286c309144aa85fd0c0626cc4328a4906c20b8443386ad0ece4ffc48a4361865624e40a68361148a02548b6493990ce20643e38a8d147624fc497841512712556122832b0cfa18c48b5869912aa059c5398b5b157a170c1d684b728712d6e03b8198948b408c7f5831e92ab091431885fd1366219419591cf148a05344aa867505d2082c2e183ad284929168e7824522d6) (q (ReplayFast.packedGroup 6 0xe4c2778f9484db4bbc90742518aba15fa102c341163107de1028e3703ee091436a85810eb21614249849b065609442fa826f06822514170826c84a3091436a85810eb2161424b849309360cac128894505c217dc521892a84a30d0413741f7848a07dc10286d50b0210642c28e370eb2152c24b84930936094419582cb05ce198c54091ad15221144256853903320674523814d01c60e5c3d3852085cf091420c832b05ce2a040a68a91095a14e45238521072e1f0c3ef820320090b2e12286d50b021d642c284970926126c128832b257e1a2c34f85e704de0d041b68b47063a0b844d08a43125613dc4214205848a1b64102899f05961a0c490833a85970b2c102433b895e4f12102c9150db207dc71b833b1492081427a87b1146d08162c58683040a4efc4bf433b848a0cac354816703320cec2288447082e4af4330857a9493091424b833b13421ec44d54949934213e442747b18a721ec236cc6d913810cee195816712920cec5224949848a0cac9fd857e8db31b6452482448db3252471b86d8928f152c2c046d9848a1b4420c868b0d3e1b642f3890d128e14e4484839727592526122894914931d846bd499f9fe6267a4a4ce3703ee268412286d10d161a7c2f38205227a1f943b382f5098e13249d642e7863e423481142018d1a17920fbc24506561aa40fb867f04021b5436082e70c6d245e91882ee85cf07dc10082518d52091433f832b0daa245c360420183ee080433b84db09b203fc12882fd03ee080433b82e685fb0de41e44201840207dc1228949149a29244cf86830d2a200c3ee82fd09be0e2c802820512290bf634780e301f60bf452487dd0ebe29ac1c583a7200a3fb41028f67128e105449a4a6b9ebe167c17a4a4d83ee080471b869710061f744c9917a949317d44c3499f8762125c83384b30b0a1adc22a90090afd24de1028c6a924317d44954621847e188220bc1670a65080649081f70cfe091420b8c19095e1d8420c80e301fe03dc26c82fd126e0ba481482131ece3b741008415152124de1c586a915224ee41008205276e105429d910d2311105e33f86a9126e105c60c84af0ec2038c07f84d905fa0e2c9db93b90c8608148868f7692930cac0b392b10eb2291249bc67714921362490c24506561aa499f86370da207dc48bcb67089a1612310c40f0c411d2604b80950699080610089368bd717ac54e44c58a7215144c641f783ee38dc4908749098a1a0c4a444c5840a2f0c34184c48e93250434182050e9217a42fa891714fd25264a38539179d248620c82448f5b29b42afc53b149d14961c58eca873b0e641ce41f783ee1eb4312866306561aa429286370d8224842af8a8115224e841cc8a669243091436a86770656059c60385330ab2155c60d4525848a1064312866306561aa45408a910a7212b49d0881907160e5c3d787c7099e038c0cb819d029a1484292854b081e248435b8455092e291a490c6c108a2160a19dc2eb0cee0cac0b38533067621923d6c24506561aa499f86230da219ac34f82e10bce09b61018a3a83ef09140fb826d0832157c490824508324e1c19589490f5a299a4a4c9491f122962490c1f704da2a0220cc55517d909b6122832b0d5218dc99f41f7924209b40fb82451502267c24b8a91148e0e5c1018418933f09143f5c6d50b09106620c927a84db255c5408625065609b429c84ad1c0e1ff41cb87eb204a291c1eb8a9c84db09b45484945a5f60c72490c2450da21a2c34f86a90cf61b642c0858509c221be33c90bf0b9e2da23acc32b02be4fea365d1f90d951b6636891508abf157c29c853b14a1157e537854514b10e761cb8a2a87230e54265426f8936124c05042518cee2922122c25104de0914549426f84a209141c8826f0cee1b642a0839d09fe157c3b084d926a60ec4437455f8a8214fc33b8a6b149a21d40b3833b0a650e7636c826f07220944122875927a60b8433b832b02ce2fb4299855f073a038c8a447598db214fc128824514f51b661378677072209441228a730ec21b649a982e79832136407f83a7284909be1378251048a07dc9e8824505ce0e441288761151e1b6612283910d0638dc5e742e784de094412282e703ee29aa173c26f03ee0e44128824506560b9c27884fb127a28c431487d90ffa20943f5940d07ae29e2173c9a70a9a1a0c195899d095a1d62137c39104a20914173826f0db21d849e9899e8db329ac36c42e784a209144908537128a0b9c4d3494584a209141368a6a92430e441288245065629cc173876117962484314894510821a0c2a684ff23052f2e96884ff26a621f4582941110dd267e4cf92d1151f13fc4264a738722094412286d98db2267e31489128db34b44278899c872309145e68251936615dc128433d89e22682137c6d9067909464cf825107220b8433b826f12ae162c3128205278e507c3fb499f84a20e44174867706564ac40b385330abe0e7407f93588db30cac17582e90cee4ac40b385330ac2494c36c80ff012e006420f8bca873b13740cd844925810e464cf8a8f14e6162c1c881f7048a38dc48884af0739302e29d9416951f0e44488899f095e29cc2c5862505ce0e441cec205073a2a3c2fa8fc917f74f8c2d14a8fa7f22c144c14a8d8d1a19e42cac595251d29ce1c8826f152d1ec631282050fee411c3ef87b0933f) (ReplayFast.packedGroup 6 0x7cc8214e4f9cae08ac80d81f31c9d0b061f0860b18e631b41198c7e84b30f8400980d308e2406c7f086790aba176c2ee8259058147561b28b2497f74b143854b258d821134592406597f61afc36a8c19008205e4053930d06a2159426091d524a24d341b68371123e019462b8e0526822b8e9ac86f880cb1b545fd86bf269a0dc460c836d0b0206fc19a80410fd61134311854b030a05d403080d102164364080834105ee3ef4032863315c60a2a032d12700c94d363f58bfb089a1b542c0847101860fe4251525182ea04849a6934ea3ab30640ba930d06a2159426091d501a21b542c092c9037249428eac1a3021a01040bc80a7269e4d4c8ea4bfb8daa30642c0804102ea4c341a885650cfe45f494a934f17f54d663dc8504a69f05e40ba81210202033c99591d497f71b54053930d02f230642c081750cfe45f494a870b0d8201041a8856509824d3c9a086f90e821ee40ed81a503464d64282817517f54d661ad8b311c054d3e36a80a7261a05e460c858102ea19fc8be92950e161b041a88565098231f49a781a526a7076c39f87b70a094d3e63b835b18e94d0600e804ea65704d40958c56a3ab029c63e8e05003a068c09491d503b528ae04a809d094524b6236941280cb24b40328a2aa65308346225327a2ea247298ac1b902d5084e2d982129257005c00a892a8c2f068c30b530d8daa37fe83d85849bfb44f40138dff00d62d1c1318dfca6131e2c3825307806a084410586330b794c06060840b094e458424f846d08b52b7e05a8ade9f173a7c7c552fd8b1e17f42df52fb83de0ad410d5187819e461c08f4b71a53e088406d8b70a35302fc8d452f98066041a97bc0c313894bce15992231fdd10f61c485330a5e17041bd843ca5df0af41104c6b9aca3a4c5fdc18102f2376494a8e5a8c9b31ac3268bfaa5db03b42a3931e8913118424442138086084a975c6d10fe542462a19090871319cc2978533071210f2969c47708414b3e33b866b09d94b062a9815921ca1f2a95fc53d0fb14af62a492e6a5771da418752b980863c427eec4471fb94ad6368869ea55f18d416b402f86ea00bc00552a789ca138487c529f83e6087a947c5d916a540ce00f80cb02ee02b40ac9033009d4a062169280a4c7032c0d0815896830fac2188b40a4a715ac0d386e2a48f035c9644715803e1c5268fc4c9073d345e05e846d088e01fc0088420985f347c617822f1a2d484e909877aa48704a470951f9834a47e2918c14d23fd45261719148a0a341448ba52138ed647fe171830ea3f302b40e991d5a282013a808d0110b41471e31992490b8546be1db8fe4a3131b4c98a51838246498a8bdc07b174520a63128828a2e3151c9be516da7524eba8adc63525e5452e312917a982b18c460a4af5837e2bd289ec0a9248d44ee3688580a23b0ffc9674bbb814e2eea812c6332049335e3548cd6a17b049c85e510d85d24a9a579c02515e544261f38023009d43c601a905884d743c4134c26904d64fca878c7d90fee1dec82393eb06b142de16982d1014142a629d87f6a12f00cc02c508b81da45d2838c041078d41268249174944328845e645758396150c2ba50638c4e299a410c82122e1415e03892fca09700dc02e504398fa391c1138e4ca0830b8c19c86eca06f16441d785bca067439437a49fb865e06724bdc97b13f53fb67f6804aa04b164c10385bea01306740cc80d1214d3fae4bf80189f9319b42de41638032058ca144eef9dde33bc1138f1a9f8f0ce4993916e9f8315545f142158e8e08543864fbb85c63e425e5c1ff17953ee62aa85809f570ebc25984dc9e4319443664ebf847e2bba75ec68d2611357635c819c9aab3c7c6aa8ebc9aaf35747908d5704ca3afa7d4c17303313b167628f271abe098c76842c185820282762cec504be09946ac4ec59a8609847624905867224127c8c339061d35ee3a3804b1af61cb219dc16506753e3636091c703310b5604f82d49f130ab412942d581320b5210ad0a9042a09843a24aeb80522baa7b3c1b501ae047a7a3c1b702e52f160098bc49e7f06640ce8cd701a240e4020804b1e230dec00c4e299fda16441bd85c29c0f381c6d5921318a1381e0928c67025e3832092c123024a322a6bdd0972115335e00b80130d4e05cc85b809d183749dc0254387870e10824bdd43109f625ea376c6ed05dd1f3e6648f3b04563c1228cc76b0f9e14641874c07831e052a5f6c47b07bd2f3619c835697970d5480b916e92ff12fc0b2897f131310f4299497f8a5e059400c416182c214ba395c4690e5525ee4bf898309e226223d8c7b112f52f0e19c895a969b068c8604945928a324c8ea8eb2963307fc8b74aaf812e2d32493c92909e2249a535c03d155d253e496894f09de250a4a2ca6b12892a3e7d58f8d0d8e3ea2250c471094129e67a38cd704563c421b0c68306c129ce2a084850af129be7828edd044e3322535c231044a327a526cccd1e7e08ac7844a49896a006407b84da94870b8c8a54a3780f611624fdd441134527de278895e93e727cc4fd8a0d09de28624f9c9f309ea13c44fb499f9e760d4c74949459dea4754659492b85da0dfa490c041020d1ec619c896a8f4f034c06a867885cf0b9c77a822f19651d6617189628db344fc8bf449381a20662165c48505950cee25f852e85cf08b411b8c9e8597)))) (q (q (ReplayFast.packedGroup 6 0x368606481a32831365e60d837b009536462578c1909b201045984d398d06431269acc191a53010426c4c6b80820402589c47f217123d663588f51625349631885c4995b034406a852e98e31af40cb4c6b83022c4a632c18102ee348a631c263086224d259dc1a5016a1c4256ac5470fb12b4656a8b3b03022b4256ac17d02ee2b52630cc6102fa05dc69c4c619a52060471c4b25964a33f262fc01100b5316e6868d9b02f236aa62bcd9702f2369a592cd9102f23682589cd3502ee349247ac17d1c69084e47a82129227080c0ff891291eb17c42fb8a988e9f00d49fb4213953617b454e41d98bf22a6a0abc22b1aa50196010804e800b1b541a885650cfe029c98680651832135c2c28cad000a04848c5888f02ae0cbc360821310de1d3c1af836b01260894381823104661d040ec81a318d2317420285b50c0e0aec8d9868905fd1d3e053930d183232b4002806502ae462c33f86d5065e1b042c0821310de009c2c2844d111e11c41a8856506da47541db84050e9e18dc12e80670e061d040ec81a5034631923a7c12911e9084e36a832f0b76084c1b682810419084e44786d50b0a0d7c10985bb089a18da109c5bb089a018413c83f918d5055e9868c19195a00148c5812100ca0d442b2867f02ae097480e86330426201c4374213814e009c03386fd0e061d3c3a081d9033e02340d281a10346315c068810b060a40d410981351c320c64713421398ca436462f4157a61a32b40028157042621ba447cc63026a04a4710415782ae001465686d50b021614032930d0aca0d4401381ff111d23d609a82351c5d223e053806716261c0c3a081d9034a068c63281351c4d055e0ab8005195a1b542c28065261a0dac47a821310de09944478231046610146344213983200140908041042523d6053930d183232b40028121008201941a885650346076439e86ff012621bc109cbc50201055e053930d183232b4002918b02421b542c2858108e2135c03283510aca19fc1f0815706f2406c1b588f50346076439e82130dfe024c43748f587c20de480d804d231604846338501042621bc13282251136317494792ea86d70dac09a81291c350dae47a8c60842727540f682130cf1055e1f0918b024211c402080a706a22c948ea836b064e040494a8013018e315c0d081d90e7a43940ab804d1f1232bc1858cc090df21bc09a924291eb04ac65d486f992e04ac62d45d580260402002ce030daa30642c2858108e2135c030867f06f2406c7f0855d0aaa00147279116800b19fc2ea80051c060de436a8c190b0a1604238901b1fc20104053806506a215940ee873d0dfe0074034842b0792163c3d381010cfe17540028e0306f21b5460c85850b0211c480d84d71fc20104053806506a215940ee873d0dfe0074034842b0792163c3d380670aaa3824656930d00c205248ea886f00324a9c0f68ec490df18bc1a881dd0e7e1edc26083f50a0e4b9c41cc53b11e9175636a8c190b02161470185550aba3f841bc8471203638241a8856500ca029c0ee873d0dfe1cfc3db90fb195a135c98680610cfe130472791171cc2141c2ea80c701ea034c932871f0cf221bc2c78c690bea20e22eac061222e0de4238901b0082029c00c85d5034631c22eac379008200647f0847120361c7c94892a703da466c62d814923aa1752638c111000203340338bfb254e07b4638826318d939866338c7d03464732727c04101a24fb40b94e0980ca380c60c886d01f6235a701c6d507f21612700c7a7020137f60f68bc09bf703340ac4cad8daa31d627385808bab009c0498cad00cd16c623b8529236d0d6e0f785d5043901960328c188683154c06382598a1e05b2032c259261a05d40bc8bfb00ca1fac36a867f09ae16041ad917d068216c2635c041079218dc00b8bc1051516c61f0844d08e201041bc901b1fc20f248d985b50b62191c2f2435b8cfe1b543f58065261a09642c084d706a215946fd835b09ce05d494a8471008205e45fd8061029204040698c7518d6005462b83e107ea37f480a8e089bfb031c05381a3233248926fdc6d50b0205d433f87eb00ca4c340bc8bfb04b21b0422681bf08e20f841a780970945315e9958c7d025238121b5c35d1649096603283e10fd605e40ba930d00c21b541a885650cfe09641b58369065a0c9c0618c190082135c2c08471252a157470181a51c9e040400980c7019e128c105842b1bf6315c7004dfb814e076c39f873d21f61bfc0888dfd1bf5393e27381489c074a545fd83e118ee39741fa8e6109ce0de480a814901a6466c1764c5782ea04ac63542598daa09642c042c1853a432212ccc190daa19fc3f5806507c24c340ba817917f611c48ea836d064e4a540ba86d50cfe1fac03283e1261a05e45fd847123aa0db402084d7065a1afc12c82c1075e315c7018bc50b7e163c7f04e038d7e2fec00c85930b7e406c0f64c57a61a05d40bc80650fd619fc36a83e117f611c48ea82590582010459885b91c9e380c090812b026a04040678c569c9f4a3c8214e038daa0db4196818502f2029c1a885651c9e1cfc0ed9225034a380a727c5e70aca13043db850710ce4b9a160c04107c20bf212cc4d700821b5433f87eb00ca0f84986817502f22fec23891d506da0c9c19683ab077a126c12c810105ee083430580190582393c1fa901b1caf) (q (ReplayFast.packedGroup 6 0xf7a770c0a52231236601c810891ab19f433f88d90bee2352758c0410211122621684889a9702c41f8848d23b6013a649c44726d130f633d82fb17d530de61b8ee11e12089c6664c37986e08bc1148c92986f3acc11a8c9e986b0c8c0db831c82af055c61e8c37045a30d261ec22f046e352a0abcd6102ae30f2526c2e714993a1674291eb1919375669388949b9708a41178c9a99330ce44b14c539baa3264629822b1b95327606e816a99333f441168c46991f326464e8eb1191e326464e8eb119214df606090969463167c518537582f22e7264ecc99046608d41148c9c991f08b46475371817e4d8601b805aa6bf02fc02f5359801e005c1e5535381da4dc48264c0b8c4e302a9a7c1cb20b94d362579360a20f0fe42de4e4f81da393a62dd10718b54c861db8b66a2871fcc36982f9101d3f4611782371b7d38c631a8fd0954f150c5534a2185c628826c7d1431b1d34c66988e3102fa367a758c22f046e08d4758531582fa34ca987ccfb0b3e341a97ac17903a94bc61938320a5c318c49c65291a61e45fa924cfd516d21162909c017002a0bb28fcc6310b7939861de9249182931d631385490fb131c68a590c50fca194497a4c25984a22e429f88b4984b150c2a389dc9827005425e8b918a664c542964b89940a150c4614b7791de14fc47e49db93b614f429c88b493b722dc2a389da93c72ddc4f18543116d2dde29e85371171283e9e585430a7a283a5afc32916be2d96127942c96bf00640b4942896ab18cc1e192f0966b0a4c05d807e963f164c1038c1496370ef4905935f22f51b2e19c86cb17992be619c8aeda4262f32570c6b50b092b6623c8ac0950f0f9c9904a3981da228243fc04315c20f2a31fcbc905210e3e10181ff129500ae31f838f005628e433d80e302960bec1a880ef01da050c090867d0d7a1ad433f8a8706da2c6c43f897b15b226bc1f08aec90ff1ad435e867b05f60db408d81190cfa197c33185850b02030c2ad855515f242dc5a3926f05663bec18e887f02e626fc3224b1b8cfa1af433d856509de13c456c89bb15db06741018aed04fe0832576caa916aa47e45c44a8781c619ec07684c7099219f419a8aed0aca13c456c89bb18e2080c0a68b1b12d647d44d68a870f86411c3ef85a515e719541774aed81c6050c35a8c7513652b8e027914103b92b669ba88ae90ff19f433d90b7041a18145cd463f8c7e28e433f887f14ea19f433d8b6b15c62b645bb4ae396d619f433d856b184a2b661ff860a90ff0e3c071802b10fb139c0a1486b86da0bea31fc38f01c600ac0a186b518e9130e571804e80570e3c0908a390d6a00ac26484c310d62fac600813f20f62cd42c28c172306068c87d873f15be05d41fe863e90d7100c3cc463f8cf619fc07692e111fa13d460944c38cfa19fc5bb8b65006e2ada015ca390cfa19ec0158b770806182a015c02b0c7e130c1c78a390ae221ac09f8beb17ca102c3cc486b898615c41c781211472196c33084ed10d645843cc8aed182e2cd405380c1094203242158af290d7100c43547998cfa19ec305463f871e048451c87990c7e2e6c5c2813f163e03248c1871d0e4a109c3de887d22c22b64012818101e121f61f0840b0a0a15c45c8463f871e048451c883507c218fc5f5813f166a460c39287bd0a0a15c4435c401182d18fe33e863e906b19f401a821103d2083435e86bb22c2246c14847998cfa2ddc5aa863f841a00d410881e90d7a1aec201875b22c20a42015ca390d6a15942c2802b0c7e2ddc48c8b548c7f03041c781210f320b3c8b0805b170a2b6400d813f014e06046d08b1e80571ad42c28565071e28e433e867b005618fc3cc91610c1604845f58aed027e029c0c08da116691e661c7812114720f84205850517d61ecc09f90d723062cd231fc67d0cf62ddc205860a871f19ec1c7813105fe2d7a261c67d0cfe080c538438f871e19ec444438f8cfe21e427a886d09e2220c07684c7098613241c78a390cc61af4948854b0aaa1e6441a8e6122fe18fc41847999472132494885550a96131c261838f01c61af435a91510b0a0674638887f10e21204030814d0c5611043cc8520871f28e4071867d0d7a19fc47588750992130c26384f509e221ac440917f10061f04948854b0aaa21f41c78520a5231ad4948857ca65711b425153219802010c8db530d8dfe493a609ca2f01da234a5b5cb7318262daa962c7bd0e85304e2b5857118254a9e2278b86a5230fe41ff8c009a6f162469b526581624422928c6b5248715742c048d98cf619fc51a80ed11b147de31293aca3ab4c8452251cd806e2aaa8dbc67d0cfe2aaa8ccc0e911dd3e2627884f9110528e651c85f70bf240d433d8a4694733e2433e867b147213d454d4a398cfa19ec51c9035148128e67c480e30cfa1af433f84f109f228e4273903510d623540ce9161028528e651c903587ae40d251cc67d0d6a160451c50358cfa19ec1094f898cfa19fc53d867b0cfe17dc5404efb84023ae61eb860a9cc3080c36c453186362e7c2984e4f8a8e413271cc533252a14b271ac24f06452b3e0078ace9c5f18cc2df4e1987ce3d2a1c3c4b7070d326670c91f71931386670c822b044e3b4a70cceb904623bea172c2e505e135ee35986b1051a35ea704c2990ee9380e00b800f065650b249bc6830c5a24da6d3c6a70d81) (ReplayFast.packedGroup 6 0x2b2c7f88d0b0a2e1f341148d110ba6405468982a921864fdc67b8d050dd60c5c842805a96772d5c68045179fe2342c2328d1325123444114c229045a33ec48d8d00822b2cec616851707c2045468580951a1a4d841f18d069677145c08a8d0b14470fc46864617a212341a28bcd0d022a342c28b84631a1e06fc68281bd19ea33e40dc906d0f9a15c40958b3b0c2d145e08a8d0b033e33e428b8d05037606dc0df8cf520da343ca0381110e4a165e3d288108a2f045468587cd0a2e33e42cb8cfd033e0a9c3ba8741144633d40de8d0f0ada2cec8f481da9677025404d835106a60b746804a238b2e33f408a8d0b0f9a207e15393f68f9b02d467c45178b8e0454685859719fa145c6168cf9103e100c1fe8d111a0e34342e485711a260454685819f14462cec3ba878f0f9a1e74243842b2056143c2b085531a1d2cee1c0859719fa0a9c68281b7037e4602511c1151a16165c67e819f013634249c68375090e1e843ce87890f1e4a04150829b19f633fc68081e904e2095240fccf9022a342c2cb8cfd013a02541ef8fd500220de41c18d0908ae016485d8121023633d49068d05036e06fc67b85351a1e146c51145178a2e165c10b8cfc8a2f171c2cb8cfd013a145c6838b53045e344228bd0f5022a342c0cf81e18dce442208ac59719fa025408a8c2d03c234441148cfb059e04542008c2c83c304546168cf90b2e33f45668acb0a22340414d80b303c11446205809d012a026c16c8b59094e145c51541e1822a30b4205809503c2048402f41e1822a30b420581e11a1e498440f41e183c206f467a41e1837233dc0df8d050a2242bc2cb8cfd022a30b448c8cfb03c2102c04a809b043208942e38d0300be34049158b592312182240fc115185a102c0cf877520322cec40f8cf49677025484d481f99f2165c67e881f20da06dc9068d04903f067c0884115822a34140dd81b719f233d4836881f20321fea40fcb3b1a22045468281bf1a1e50340dd8cf5036e41b467c80ad103e49842cb8cfd033e089c67d90ad0ee9498623584671a26506468450ad8b2e33f404d82a10536504240fc3e1080a341c01190ad24c1045659d8d110b2e33f40cf809b054e045467a81bd1a1e33e405690f528263404a0b941b0e76207aa0dc19f21c61e3c684846b1a260ffca0cc3812511505e1a88b58a827165c5bdc22b19f9207e0ed856b1a19045687a819f022a165c67e819f013a026c39190192146089c1158cfb1a022dec1388cf919fe02b40f29191103e171c7f78d12a82333fc680827116f550360dd90b4a81743e412d4b3b8b2e08bc67e4b398886128a2e0c5d90439165e97d8cff0136086c0078221012a170402d8cf907c2178420085971a2634346858d05054a119405a857116722ceaa03c12b1a19170604d82211696170461651e9812a026c09090f5185a015c00791e9280b086c67e51e99a1a43d46168cf90242025402b803519f647a41148d10a7ff1b1c68251e9826a30b4090840300bd43d6686813519f12d2e2ec8d10969309c416c45c18b8247a22cbc5d90b2e344461685c183ce08d467d459783ce0aec2cb800f00ae016c2ec83d507fa34445a585c1028a43d45a493d8a7e70a9468982991a0217849f953fba5f633fa9fcd18519f54fde0d791150e1e45540038218a7eb344c04b846508d611a46858d0f1a120f5c81485551ff14fce05f8c2d0186342c04b822719fa4fd49f9821ca7eb02fc616822719fa025c10e80a3017e30b40618d0b19f2005c09481a301320f7c1f08d0d00ca15c437c86f70e824f8c9128d0506a21d229f9cacd1596118c7088d0ea3bb118c8ee529b9a1603041ff8c2d24ab08dc68850db806e49527f8c4010182016c375c03519f6089468090db19ea02fc02f8cf9034604841148d1103c200dc68380112512344c15486eb1a162da42e3929b04311bae67a81a300be048468680b51fe20f8c2b884651a1211d47ea868d218633dc37584870856464c1c384ec9fe3118405a8403171e017c02d8d07217600449448d1327de33f41548d03027e343467a857107c6068c7f853ef8806176481683dea1d743ac68853eb834a0a743c753e3854644521adc29705320a6c14f8cff19fa0d6c68952f786be340a87ac00f03de079c14580bf00ae33fc87a92f71a1a342c681813f19f233d42b881a3235233e405a8d1102420d4435281db0e760d7c67c80b51a0a0a8c10985e10f1e119468953d999f64f5e1198d00a7a7026405f8d0127ae100c9e953d7802e0f7c2ec93d3846634429e8c09900b54f2e205805ea78f02dc24651d3a3a6016a8d0d1a100b54f161fe9360a77f02cc67c492d888624b29ddc52920514ee60d184e719e94ede195819ca75f08c467d53ad99f2069c9d4c4e71a1d4e9667b81a119f1436e05f909b80be04fc68149ff93fe436c84d53a187f64a229cfc33100e206729cec355202e4ffa73bc5710ad239da6c9c4f909fe29c247ac8f51b254e664ba897786722592483c9770672259a482c905120d384627084e503e5382e7498c87025a382a4b9c7b112e60ce44fb8c9892e725bc27889729b0b04b409981351b0930d61948c349a373844131825f1a35384668a82611c214e5627880ed118d283650680ed119d4e4e85d8de6a71b4e346f684311a154e3621b842d1a1147ae80c802ea23343ec8c14fd18022))) (q (ReplayFast.packedGroup 6 0x8a404c846f08ea342c68482551a020cfc1ea891b26c2341c22b90bb0f0a4c3c1f28a26867f08a42378d0b19f211ec687856d0afe2a5212ac2290586026404f81e11a2208b41198cfd19f61b1c1ea82ce84530784688800304523404116823319fa33ec01a81e700320de41c293068453078468890ad19f2045405f8b4716ae49bc67f82b119fa07946828229034a100468582190f9a45549ec41e184aa342c36f8cf503c2344c20185d325123f5400b8c5f1a123ecc6878cfd068234320f0c4030dbe33d40f08d0f0a2e34320f0c2551a161f3423286df19ea102c680835b19f2068c38887770c72078467e856d247e10ac19f91371a110cfe2058d0104aa342c36f8cf519f20cfc68641e184aa342c2ec81e1043d102e05f840300b600449f786e884ab102c060805b00224fbc12a46e98dd633f236fcd030006045459b46c79a0208740f38617846633ea2e0c1e10b8114565668acb1c22087a22fc021210909567f88cfc8227044c2e98d108227044c23985148227044c6808473022a095467e822b213630b212ac2bd0141045e1bc93a0822734442398acd1596030c15983ff0946340c0618b59168618d416c410f834e438a06dc0c321e9022e1a892c68007036c67a9413018e000c22f847b08de343c68581b10f9a1c3a001c00d0116000c685810f269230b2087c10f1a02005404583df045633f42ec9254821f000c685801501160f7c08a810f01863f2c87a93f48007005404583df0b8e036c67a94130f9a045c6878d0d0a2e30b430b8113216a0fc468087232032095485186f919fa013c00182188a2f145c0958cf88c2f036c0899019216a1be436f8b7a822f1f3406d8cf52826031c0d884630e1d022e06d811720321be43638c2d011633f412a8d01277e185c68590b50dbf4efc88482371a0e4a3c688461787fe0fe485a8d112452341a12ac013022a043c157825481171b1c616811720321be411586171a02022c08746c7822e1c943d283e108020ff467c8d0b1a0e34342b891e92311185e06d822f1a220ffc1fd90b50c2e342a08bc0db19ea045c0d18cf88227036c67a80c7216a044a08bc0db19ea031c08b410f81b633d4a0980c7002a1b1c15982af05620ab46898cfd1a0a33fc0d786e9222a1f3468586df07fe34442e49191214610043918c2d216a043a36fc3df0b8e2ebc85791908d8f036c67a9413018e04540508b57014630b467c81291699095691a90a11a25036ea0980c7002a035c67b82552386036c68982b3057e0ae46808d0519fe4efc18584e71a1e460468491ab08ce1b7a06dc25501b6340406b82b11a0a036481886c681b7036c06c8013159a2b2c8758cfd2832087a875c255012e0034115822d21d630b28e1c0d72749095667c93ad1a26470c06b8cf70342035c67b9413022a4a6c05080a30eea1ccca0f8d0904aa34140638015069e0c140ae94218a1e10a2a0fd3ad1a2611a408a929b0142028c12a8d0501ae33dc06c9413018e40c41a78d0f060a06b436f91aaa75b191c94dd3ad2536506e67f847508fa342430c8d12a75b1f34a0f529ba75a11d406b8cf72826117c3ba8733018e004c684825b060a46ac23d8d0e84ab035c67b80d9018e004c19a941b25361ccca10847f08f2343c68491ab06160952a10d41b01b603645668acb0bbe5082a13c115045a08bc6808b5718595086324941aa75314bc214529ba836508406b8cf70356036c06c9413002a04543ba845f01424ea45668acb08c6342c06185df237a4a6c6805421822a028c3e680a108e6342aa0fc46f1a15095612a8cfea837344c27386c78d8e343a8e1c0d901ae11ac8188d0e84ab096c8e18254a83317742f18678a827504c14b8013043540fe8e1903f0649504e14b8cfd0552344c3238cfd0552441623e8d12967b3f5461683f10ad2118c3e694131a022cf468883fb1a0e4424a0b86f30df61f243d28553102a143c215902a967b1f3459e806519f608bc8828cfc967b118c3e68b3ca82711d461694131a0e2d4c92a5413a82630b2a0bc1b1035a06cc67a8cf71a0a504c0908896a827008ca08c56908c6352aa06c56908c61f343c7879d102a4624215902b0a1e091a0f0cacd159638446878d1303de33fc15284650f9a005ca0683df251e100c6838c2d280e40a425b81f309d633d485a81b103c150366898cff08ea501e30c8d08a3bb069c8ee523588ca11a468592351a114fde3e68a239446013a9ecc465055644529dcc6f30f1e4a0668281af275a33d2930c7a1102148ae243842b226f44dc81551e987c215c43e6848f23bf10ac9b451898f9a1204684938d08c2121a59dc47d022a0acc5ab434188c61f3423e8cf9022a04ac9068d05057e2cec19fc12b034e118c2b887cd022a0a6c19f8711218643040ba8777068233da89bc50f0aa543d61599136a13708941168cfb12323442842ccf9145302b409a804e8a2f145c0088a291a222ba462fc0110eb634041ad8cf901660e0468483791a0e342c9c684611a1a15c41f184870f3a4ee43c74a298a2e0e041bc8d0718be115c9c68d0b07ca28a262fc5170182317a28bc47b19f22fb42738d0d19ea145c67e85e10bb2344c68890ad210a426c685508588ca4212856c115052e0a7c59d509b9a22045406082cf24de4f62842c1a30f9a15c41f791de8a2f11ec2738cf509c22fb42e38115159a) (q (ReplayFast.packedGroup 6 0x168a2b3c33925a22fe431e880d0ace34122b7c2e309b6038c510856f20991b3619c86831a061b3431e882d0ade34163c08bcc9a07152c2b38be3029a2be2680d13f17f128ce3f982fa89e713cc5198395149d33fe2a093ce99fb04a40958c3a99f7068c0ea4cf982622b7a67bc131157d33d609790329957039c07488c28b33295c2cc90452329245e1718916990b0ecc6924c5f80c2346c70782651c2d30b603082611aa9308e009801714d24b841e54c0584ca09847604baf886e10c47c14b7b8daa45f21c2c27107092dde35c85808aa7119c2b58552969f0fac5a6d253228228a25a5c13115be425455f471581961c525a4c1990072065a0cdc03f0076066a3a9c753227a098472147539c8a098c72841e583ca1d4c8e54b3d81aa4cf259dc55b08de15fa59bc0d102d917ae01c807e8227044c2fd85eb153515662ac8160956f080c55b82f4964f2c9c59b8c85044e39ea59bc231044a320a593ce6f190208ac7364b218052029c0bc909f02b12c7601a805c959b39c4772856b1dc52b2e5658f1d1de2089c6794acb9b9632ac11a8eba8b430e642d04abb8662065a55bd1450b492a2635c924294ef48f418e4a57802a00440804a3781d2039c4764a2781d2039c4734a23944609841318ecd086e3b3a511ca2304ca3c8c21b8f2494473b0421b8ec286b70d6c6b08d4504be356a447c49708b91f3652b862b15111dde36a91128e4718d4251424996260922388c88f1c1518760a6830b0a66103c30e470f8c5e4e121d8c3b109bd1bae31985c28dd319a460246df819a2aea363cb770a8e150c53b46178c6a09122e0c45b0a4f02f403e45178cfe1b0228ac635146d117e23181b30f1d111622493e687ab0cbc1b6435b86b63ca41318ed286b709941308ec6867f111c7e1801126d9085e05a8b4e83c318d422e41138a4e43345234007817609d48684003800633f40f08cf5000e044c10b918519f64fcc9fd4217842e3402001cd0303c2000c00382a71a0a0a6c680835f022b050c17c4007822a34040018c2d045633f408a8d01000e000c616833f275d045600381130132025c08a80c3246a342c689835b19fa509c68885d31fdd0d6e23184651a1e344c2f08514867f079c0898097000630b410e833f1a0208dc7468d10867f044c04b8115246a17846894007800e0cfc67e8113012e000c6168221210633ec11a8b4a867f078467a81130146000c616822b1a02030c6858cf90252068c3c786f3067e0004860433f8226028c0018a231859001e0f08cf50226028c04c8003185a34140d782171a02030c6858cf902520cfc67e822f000e344219fc2171a0234140018c2d230a33ec010811303c233d467c81290186342c0d780a325f633fc9f186f727ed085e0018c2d046208ac10b8cfb03ce33f215ac0970435085e0898097000630b41159404800f1e3c88a90c10de6455400391090432341c2e38b5283c3000c6168cf903c204d468641e183c2085c67e92ab0d1a0cfa10bc11303c233e427380c31a1634342b88003185a0fc4863821713620f5c4c142178226078467c80c31a1634342738d0f056a028c00185c7167a342410b810e867f044c04b8acd1596138c8d942b59a1a044c0018c2d03c20ad467e86f30186342c1f8845f27f10ad63d986f30226078467c80c31a16028c0018c2d045e089c6888cfb1a1a0fc409a857114524424282801b1a0e1304114c5b9156d078668082290226025c5668acb09c613ac8d9411382260784114ccfd000608ac61641e18452000c616811303c20a5c15a8d0b046e34442ec83d50a2a343a15ac113000630b4114823707fe3442114c113000630b492a81e1056a33fc15e8d130bb2145a0f0c1e11a16045461141e183c2000c6168d11046e044a0f0c5d90b82045459041139a020784688811319fa176495541138226342c680811506b608a42328d1305660282114cd0104520cfc67f82a10226342c3e68445222a45548c844459a06340458e928086b7506c19fc003185a089c19f41139a0204540f08d1108de49bc67e811307fe129c88e92af05ae000c6168acd044e33ec13e8d03267e0bea089c1e11a2211bc0898d13022a2d1c67f911d06b61114a03440ba5f64614149435b959a2b2c5a18d0284530d6c96e835b015e344c2e382291faa342430c8cfe84530f841148cfd03c234441ad80af1a260aa41ff83fb1a16341c30b840b022a000c61680231a161f3423280a109ce0ac485a93b9009d185e23d840b87aa343a1adc5c703c234440018c2d06b62c9c16c8d13013e0a5c15882ad19fe2d4c68380230816145e7ea9406881707846888003185a0f841ff8d0b1a1a1f3423293b921090f561fd8d071a1a0f840018c2d282e50321adc2d1022a028423d91051a1e4bdc9ff42298b8e4aaa0f0c003185a08bc11a93f919f9000e0f08d110006344c59d8d010c2e0f540f08d110006344c59d8d0106b6025c877822887ab078468880031a262cec68085e104510e1601a91e086b7000c6898b3b1a0211f40f08d11022a028415e8229845a33f2001c1e11a22000c11485c70b9233f41118cff06b633ec01a81e700320e04a03435b83c2344411485c919fa171c1ad809727a608721adc1e11a2208a42e385c919fa088c67f8115280e11d493793d68683016c8168fd0867f340467d8255855a2d22114c1e11a22) (ReplayFast.packedGroup 6 0x1eac474919d13e6179c50588cd01da1354685838b03f6167c2e28a1a91d30cb445c89cb11d213c450549cb9172272c4f9c329065a27324e5d3b311d222e41968331229213ec17189cb0a864ec458288be9397184482648e9865a285c45cc329066222e447485430d9a2272474c8b9096e1b1c297854b0662272c904833905c63c8431e8825105a1d7c3c082f106ae038c2638177185623a24e5c32913d122e625b83290d8e14bc308854b0a3a449a363c329066218440a690b50a964a5436388b9139627ac9688c2b13be13c44f449cb8c221b1c19683290662053485a854b252a22e44e588c725a213c461588c293970cb41948611083a0cc485a92950d8e05342a588b913961f64412920f0d0630ac5e789f309e20f5c50449cb93960b8c7278a0491730cb419483311172150c2a38a0d140b30ac5024a0d9e42283245ccc251172231c790d20923723eea612cc2518562e22612c6cd141b30ac61246c786520cc485a92950a96053420e832d0c22097436349eb8672204c89487690ca23e42363cc2b0d8d27864f58925117a072c84846c78d8e1f643fb88131032209482387690e7228344f58925117a44cc4f04a0d941a0ce47908f90941b28348ba50b586620ca45d48faf896e13b2787c5410a9223ea51cc0a700d5281e4b5861d8f6247fa20ec3310652107434584b71f82155485a441d865a0ca41988611083a1874503833106521ae4787895e940f18744e686b91e1e187444e8c2501da302435688191c9e1d9c3d7875905ea4d4c85c92db03f60e2c1cc814d221a4d7230ec6b90d7a1acc78782e3147218749bf88130d5a41343b48781140e393c86f4a07914a22a427788a08c3b1a2c34f85e705c63c3c25b8ffb13de4dfc80788130d5a41343b487810c3a0b8c7278a068c3b4dfc409876905c6413445284c9119a0ce47dd830d0c3a47dc4db4f0f896e2d9c60c87f3219a43aa51cc2e30d1612dc51c8ffb13de0d1c94f8f0f1c9e45c480788130d5a41343b48781140f3ebc1018a069e1f0b8c452937b201e1ab482687811e1e080c85e4f0f867247041128f0e94730b8c25b9109114a4dec4098819209a1da43eb889f26f63eec0a6852f0a9622a451c93cf114544261718e4f22e2204c356904d0ed21e0486fc96f1f5f2f340bb8fba883b1a2c35c841d0d3d27765c483391849107619683290662184435c841d0bfa44242f389b913ba3ebc45c8a3b85c6080c51d4faf9a06080c29f8faf14760b8c45a49dda1be340c10185471f5e28ec17189dca1bf150c681441d883a1ae48848b0521bd2e265c485470a7e231a86fc979115a26842a380ed209a437c0e58758a1bf28844b449f19206437c50f89f122262a0246dc8db11be13bc468511381da288285dc3312175282631d8a088d97072c365510d8d7e0e242e1476d8eda3eea705ce0b17f135a68248d6890ab4c7c418c855116a03a4418485581da039c42a441f93be03b445d441d883a107c1ef47798b860fec2df4611865225a4196897906520cc4313910d06720b8c25b88ad03962be41ab814d0ef61de4297876b1f6e152c18686110d9d42e64b6898b114642e44ae510d8d7244347dc898ea21b1ae44d99109883e2e0c2aa857d092e434285cc0ed2171441631289b8a1eb189450d50f38c4a2212877c4b71c72306270ec1231c3943ae71c83fb27850a8e15382a31de5438e64c8a16a1c3220c43181cb1075437e54b92d71205434625b8be31752206a866d321096e2d9c60c87f313ca0f0c1d78e39166217f45f6881aa0a3414490450c782ee2f3231ec3390c7942f646480ed140d42ee47f8a7b27022a6a85cc1cb144142d65d484ec981b053460650afa6ae23fa856c0dd02e1428607a80fd00313c8e0d08f2299eb068467a4b4f80462d3a609c67f2699107e20f8c129af71aa46bd497f802625fa82bc32f20ad3cfe3548f3e83ef166c0fb4bd58a8e2f520c4c5430311427e11590e0a137030c68c5095817e4682594c0c31651085686f8214a10b02949a04fdd88da3f72841c479082141660bb9262a06712bc69a4795836a1e52818c47d0d4e40a485c804aa05b02f49535007819242f20b1c32b02c528ee3128a3a927f18ac49f4ff183de44324bfc00d12fd3cfe3598f3e824f1ae47dc4125824e0492491c62512453ece2a393829f0749048fe4f2d841a07e2569c3f915a53ca625787610a5a05b2792c03f20b13c8e05392f49e3b05049be4ee58b0a1adc22a4ed384c2455a766c20107bd3b1e01e837b08920f2259cc46d16713b0e0da8fbc86c706dc846435d86ba0d8a15cc2b917a52b260958ac89d8318c424b8ebb87661152746c2bb044139ee1bc90f29ce30914737c635235939b603880c49ca303f41dc84dc8eef1b5419790070eed390e1d384d89c2f163c60a4e0f8c6a2f6a705d1a71799372e30089ce9ad303b42a381869ac33cb46b482611e81351631d8a9c9a3718c420f83ad08b5346623984a69043069c0d288209a272d1c74541618ac20582688c0d905d9317e62f8d1b1a31343e2aa8b83125a15fa686d21316d9342e17182f29a1339f470a8129193d341e779830b1df934162578c1909b20bf602082fc9a07080c2d14d018fb2449c968877b0ad60d5a378cb6712811bb634182e322de3404376875d0ad61bc2579c029073e4c2403445a38ffa1ab43f0876715e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9740d080ad09d209ec68e8a9f0e3a43ec890873f03b6159c6af827304fa35646a181e3044e472c6a88d71055e0d2a2b3c329065a0d4c1a38d7084f704dc01780470126159420984e902860614090818306620ca41968d1704f60a1c14188d9205a031c2f48567068e389c7c28f2f1dc63dfc54f837503c6008456b45e99e4e3b447a78f4b1c36078c8f58a9e8acf02b40d0835303b608c439f8e130a9f43ec54f44e9827a000c14382831b7608c46e94413808e038c43e42bd8672227a017c093026e04842b2802f09d2104c80c8a9f057913a62b28137012600bc065812106520cb439f873d21f6439454f84e902ee153c09f83471876335413d8b231961153e19886b918ce0b9468e44138aca04dc049802f0242104c15ec4e9034205dc0ea80b3057a04fc68e82831c3513a6645813f1c19104e3aa80e30126157409b81210aca0cc435c810d0352050c20982e5029a0ca4196825d1a7a316c0ea80b31abe09cc6ac91cb239235c2209c1a901c605340908565082634f462d81d50166357c139827d1ab2078c6a1441381c604340a183310d720b965d9915122c100be090818305ca2a7c87d90190e7e00bc2098141187609ec1438cb103c6325a209c00304f60a1c6e681e31b7500be20982e503520334090802f028236ac27480b303a900be1988c3b1a2e0a1c8168ce5192e00bc66e44e9829a0cc462d8d17050e40b46f78dbb005e37a2209c2bd0282000c1418dd2857b30ec1418cba8127061409b81210aca060c1988329065a097415e809302f206847918b9d0e7e009400e90fb153e0b96172813d0282319a172cd8d027e3142049c55b0aba0bec97583471d3a0b942738061029a316c0908e0d02862a7c82780c112321c741858e750dfe3a1c0498d1285cb048409e81411c1a322c54f871d20321bfc37c922d210a10ac1f082e51d4210c48158ea685cb40ec75842bd82420af4090833104ba0464749817903422e7400d8025021237620c2c13706620ca419686bd0d661ae412e84af183216045b380f5030a364409d84e91256428479281f314dd06165b386b90b02306494a8565030a050472d8b670aca306435c8581030a05048168d65183205040908565057b388454f90fb0e7e3c8c7494185a05a1af43598185095e13941bc8121068e42840f990f9057a34746b88d5903ca354215ec567057a319c706801d26e90af654f90fb0e7e3c8c74e8e8703ca3a0a0c2d295095e13941bc80f50d7a1acc8508f251cad04de2b2818306620ca435c825d026e0af48198c1916ce040407180c7019e03442a78e050b0a15bc7eb81c1205a152c7338c7d1a5a38f409480ad003a1fec0c281a30e3a43ec37f873f1472076c21a89eb0d5a215c3b3841305ca1b722a7c2bd066204dc0c1825d0a9d177e2e78c128acf06ac0d48e268a9f3064819810101a6033c0638b67095e1af435986b90b0216142ae8fd7038240b42728fe10f4e177c2c78e7b085609bc14b85671c1a3a9c6458d3d0352153c8af456782f2068468e8d7d1b0630ec67e8469015a430215ecb7709ce2ddc2ae855b026e1ae42c2832903060cc40b7810518b6345c13d8287050602f405082970ace0af42f48df91bde18646e645e98bd205dc7538e870c323ab22f4ce3d1c0a399c72a8e6b02461caa2b3c5670bd2391c72a82251c9917a60bb8e751d16089474145679b76374c1128dc88a9f1af435984691d5a177c7f0413786520cb41a3832903060cc45bb855b0d721acc35e832d107615942c28137095e13648198c190382038c08080cf113a45d43ae87670ebe1da4406877b17f2153c467868b25d617a43d3454f86723eec5e68cd51046389a09bc55d02de041409b854f09ce18422a7c1050c260ce42a78de10ace04bc9758cd5099f03049e541379d3a36ac09b8339195504de45b89db116a20c430884ad099e043409b4613918a230c65584d48c2320c46c689ff1b3517a62e78b528adf12bc7f184d882a702cc0a9456791ee107447784d51179153e2a789db10aa22d22a7c6830d2a200c3b5875f05c60ce48ba876d0c7a0c3451385130a32184c968435786ae1dec3be875f100a2fc226ad1d92271054e187830d02a6078c585441d883a039c8cc441d90f603b441e41838d723ee419683290662107430884b704ba1354340868d0a9e1b340c187590bd222742b785668bd3150c8ac8aa725ce241c5e185e926424e623acc183065a0ca419886110a9e2564474889e83070cb419483310c22153c50b88a90eb232644b188b902fe45d4510875d02f64aea0bfc18302fe2be2366c9b50f621b3446789250a860b8c939904c8d9b2a9c457454f89aa1a0420e832d06520cc430887ab11fa22bc2a789dd0fa5153e2a788b511861b3468048fd8a86204c3b488fd0fa644a42a58be3029a281c8ff92d109e2271a47ec543154e1f4e3d8897325a11eae1948759066218444cd86c79c9e22a226ac4b70d8e107419683290662184412e84d50f56272c3e989b50ade25aa3e9c4b70a5e152c20e83310c2223f43ec87d3115e15d44da48fda23612dc3d583290662184420e832d04ba14bc2a589e109b230ac0718a5f089223f42a188ae91fb23f4510817b030a34b24e5ca19124a233c474c54311731fdc823934718551eae1968329066210744f844d5865a0cc430886bf1172272c5c487f7208e) (ReplayFast.packedGroup 6 0x3940c18331035607440f182bd11424c84582830d0a6e150446e430d960a4134451862b11550af68ba87650e720b8c2a1934f209a26049908b050f99078e07281ab03a2060c017833122da4dcc0c391750eca1ce4476934f14d907460d580e5005e060c198832d141e07449b989f9141603940c3802f03060cb41988a0f05c6413458289750c5625b20e8c02f03060cb41988a0f0356061c07281d1264227e20e8d373140645d43b287af03a225ba0d5c02f1365061e194802f13d20ca40d5818301ca0cc401789e303c627dc1988329263e22d40e5818683c706ac0c18329066200bc4f180e5065a4dcc4e341ab865a0ca44e68329066222740c18329066200bc4f180e50396078c0c3c18706b2475c3bd865123dd061e0c382330d064d6a0c3c1cb06ae0a749de825d0d2e4f84401880b0e6a1f5c0c3818d0aea15e40d580270152118c21c806283c70ca419884fb005e072c0c189e301ca078c16183590ef61df43af880505e20bd4328830d0fb1078e19484ff09f60af40e580e503c6414c3bd877d0ebe201417882f50ca22a9c186c6930b3a256c990935c857b12bc26c838b10a22c14990885310b24dac1eb885a83c712bc26c838b1832060c1948331005e278c072832d03c60634030830d0d1a2f0c99082bd27323b2c4b3430d81ea0ca435e86b312563c948508303a1f20a2a15ec329160a4c844f683290c56275a0f1c7371812411c40282f105ea256c32893210d2616749ae41d189e244e20e1d07b260103960718c19065a070c505832d03060cc40e180ed118a12b40179395057a283c07282e30d7e07440fd81e30bce1a5c40187a924f60e2c375858f263a232a0f1c5c5243616fc1c588cb0b0e1a1432c41d1865a060c19881c301da23140179395057a166c50780e50d1e45bc3b287670f5e203493d86970d2a0e2c0f1868503a2232a15ec1c301ca00bc198832d057a13049ca90bd0bee080c52141c383860b9607682bd81c630644d042878bfe486a10ccedd1e76089478241d18d7e454c85d41c38386038c60c80e503060cc419c81d109e21bb410c854d11cd086619c9209245e20b43c082332381074601783311151070e07282e3005e060c19881c306721a0c31e8bf906c21db440185130fb2183428c41c385c623c419c8e0b0c7a2fe42a8876d03860744401880d019605643b587810e660c3470491c083c717ec19888d682ff0bec0a241538ab61602072c3290662038c60c841e805f078c1988183005e05fc07280ef865225a2072c33916ee152c0729051115e26b429e815106963eea072c56501c6306407280ed0432268c0bb8f2081cb0b8c19c88a7115e2294341920909f2131c25680e501de2094413882d0fe21d7c3b587c10f020bbc28f8bcd23820ddc0a9421981da26640a88af882ff1ae44a38329065a0d1c96192eb0bce1a2c34781e3005e159419886bd0d661ae40bf84c1095e30645b3858101c64a541c583fb125615742ad8b530bb240542e385fd01a60bb417c8d0503be048428385850f761edc816826f21461cfc14b8219050e25dc2c58ab6850f39fc7258f231a9d05fe0f183290a3a0ca40f192eb03060cc435c817f167616042c282e512c2257c4ed84ad1aee0af43ae82f105c20a1a172d1750eba3edc3df87690d9e3eec4d5815105c905fe20f82e3060622944cc817f02a23e441a5c76f0ee21f1c4168bf50a410c0e07688ac857b3edc3df82bd0d9d0b9645284ad0a7235dc15ec60f0a3d0abe0958c3e850f1af435984e107fe42fc80a427d8c4e275a0f1c6b3065a0ca40f182bd0662060c1438c1901c6097413e82f10eba1d9c3b4880d05ca0c0c15788ce86072edc17842e5a2fe249215ec2e312b109f6194832d12b20cb419483310306078c60c80e30d660a1c15e82e322ea1d743b482e504fa0abe50a81510c3909f6196827d0bee286a13ec5e7055e1acc196833103c60a1c5b38c190d7e4c8481285bf075e428413e89d5163a0c0c609821f14990b96198832d119e413417288c9264217ec45f42e58bea18ac45f8b0511810abe359832d06520cc40c181e3050e306407182af057b0af41a582e50826231429d88c1160a4f9445f85f51191104e29e854913fa2c149f289f50bea28421a5c8b10a7a2722172d335057b233c29e8a14855f0abc0f186b916ce3f842c242af83c60cb41948c190b1e038c4e690f5223d0a1e5b3838b1832038c257868b25d64b0c6c883fb06f213b45f685fd0bbe0b8417885e70ec61f848a58a1a83c7078c5bb428382a203b46b4427ba04a26a2139c3ff220d078e0c1832906620cb40f142298406245a0f1c54b139a227c4b8853d02a225bc256852101da303c3e141858a9e1cfa017c6b9005e161209bc0430451024e15e889c805f0ca40c18331151205bc0178e5b0652060c1988137151205bc0178093050634b413e8e47004e030c0908565065a1ae412e83471cba160471e855b034a2e7462d814124de410a049c1370652060c1988a8902de00bc72a8565065a0d1c72e8e5b02420cb435c825d1466024c63e813f15d205047028e3d003600c40d78d2d18b62e72049c2310456391c72685d9254500be35c8581012600bc6b28137030a00bc19886b905ca05240a5811911b100be049802f03c634f414382831cea08c474541e38aca04dc2ae8093005e104c0908329065a)) (q (ReplayFast.packedGroup 6 0x3caa192c893183505c604f809923a501462f185e1097e044c1a08785028245841bb800f001a014485581710cee425497d821b0516026c04f84df096e1384814832502e6065421c82fb0d3e4bac35b84d513a21154307863d0cb218746938bc313f110e60ca8fd90a2648e425341d983b217dc2fd8a3e83b3076452343919d5e15c47d3438788ea0e1a0b8c377001a003c1a0817108724bec1c844398bc61afc35c86b30d3e5064176917d05f50e461bb800f2156178c1a083910d6e1a7c84a886a872305c41bb800f027e0e4423a902924ee206ca0c8561277610e21c8d161097e05c41bb800f21560144006813f0282178c08983410096506484a84ed033a086c04d82e1052613743c282ed064205b42aa845b09420e447628909121624e43784391a6fe1a5448483911276252c498838f127d0e46277892f127a244c1c8469586b6261c30ec3ef07d235d46028f4882e30ddc00790ab00a200348b08141097e044c1a087850d761af4331819d0c3a4bec149831d205205c49aa869515a219145c68b9b172a0fa446a461d8cc61af435d92fb063a2e449b490d10aaa3fe422e437786ee004c15a43778226050402d84df01820d0405f80a3012a025c8b0813f0bc612fc3c2801903e207bc145861d09da152c36786a70aaa506471b86bb0cf61ad435e845d05f606741b693690d2a0cd4015837717fe30842cf8b948d9f0a2c2f087852052115c36e94190d7a49c436746dd9126012a367c1950d2a2b44015864517291a5657e8b0900062c1c6318af68c3b07bc14581f109be178c2f087850cc212dc27090290afe08747da861d25163fc230ec4570afe0a2c090834f0a260bdc31e84d50c1e1a5432c8d9d1a4e318430e93990b3e351a26ac28b1d8a316c26a88948d2b1b345df84570516183c62f86591a4e0aac34a8a2321861e3c37e87528d9b119423584691f411a565a8906d2181196614588db0c8a024c5118d408c7b15fc1458a8f06b6183e4828e9f1ba9144e1458e3708ae15fc307835b0a25183e307897b18b518760c0817d1c7d183e85788ae843b0654122817282270d0425f803707fa0de4089805b00ba02640a0861307bd044e1fe9095022608741bc8037068212fc1ee860f0c26016404a90b2843b0ff401b8379068212fc1ef809f0132016409d821d1832308a089c3fd006e0de41a084bf212a187431e822317da0f7c7ed8fd51572027c04e821d002607c46118f29095e1d84276928b0d1640fc59d8659077a044c7954659959e2ecc8128659129a4c4c6b0465986d23e2c98c8905185a355412f8d3e8c7b18741fe9095006e0d0425f93d10c1f0de430785e30bc246dc257861301ea18f40f980188c7b224c6cb461d87fa412a309cc190c1d184601782948c1f0f2c1e38631243512fe01a81e7097e0ad2306c1a3035e3a6a2ffc329063917a625a84dc897f4a8c2f484bf254517d685084dc8747132401683a28bbf05d496444bf806a177a25ec6a70cf212fc25e80188bd30ff40f380350422163c98345df83ce424a2d2c635111d167631388e28b0f00d4108456796b2027c15e42498492012a2a8cf691d62170a2a7c03b0421148e2a380ed247514869b4852c8a3f180c407432594ee0c9228ccf0f11c6150c52e4513913224d495e895688f311e4211416982d213e625f80e08683100c9f785d9002e0d0404b821c89d3025404e84a689ab19140498acc830716241018182898f0c9c18e44ad97da3ff221dc4f509e224a2209c4131d5215a4a17420184021a340f942b5856a016a21cc00d00a2028415d832105d9104e2b5942e86ef4dfc89389ba86af28dc076883a861b119498142e5868e509452242bd8186129a141c6b70b0906ae8cb823c81bf037c94a84da830f080c62085ed27b9060e2f685a481df4fa43398c1481cb3f3420a843a805f03941988187120600bc0728187136a03bc0c380e503062a441868151039603940c38329065a1ec457641878d720ca419882bd061a1acc35e82e506ae06ac0c389a103960a0c4b44357830600bc1988329057a0c3454286b90d661af417289e911f6266c0a8908b0eba1da47dd430d805e0cb450b830d03060cb4509430d81ca0c341968a1e861b1ae435986bd065a0ca419882bd061a0b94505430d865a0cc4194830d139a23341a5c1510506422c2b58ac30eb90c3619683290662256426a80ed113d0b963f9868b16ce0b9449583fb17d90b96345830c857b0cb407282bd143e0b940728183057a061c12e900122ea1d743b48fbb02a22a42172c0e5057a061c076927315010af61968331005e061c0d582bd0d720d2c35f818306ee0b940a8835686ef1a3434f85fd02a214f44f7841322ea1d743b287bf0e7241740c58061142e442c2b591731f7e148c255840f1416364468284ed1fce11621a5c2bd030e06ac017818306620ca419686bd0d661ae41a583770827038c0768c1914150dde50b815106ee1354505910b0fe617f434684af1832177c0a08dfd0bb242b4821437789aa45d43b2873920ba071c42f8c1916ce1fcc2ef8a570082034c8cd8018869706ac0c382bd02a200bc1a583579366412496d434b85ca061a186c4af13ca364427642bd8d721a3434f85fd0bce061c0d5853d065227b40f1c6251a05074627e93d48357060c4d54187866222b2072c18701ca4cd42fd818705c6) (q (ReplayFast.packedGroup 6 0x4f944be80e30c4e4cd4973895b0a7610644c04559a642260a0e2c0e70be2140427f81c51832038c2ac86e5a20a4b9a2accb67071631c44c28b05266a26444b2853b118914966158fe5039f038c1c58c70838b26bc4c1862507ae2d9c29289b08273189c97340e7909e039c2f88979122a1a5c406878110121d3416491c503fe08f409793e081cf17c44bc81cf0d2e20343c0880b0e5222b40e2875501ce4f8411881388aaf46744ed8916839f17c40e785571352106437745578aae1aac45786e51341155e34b880312d61f620e7c9dd12f2073c2ab862713c5155e4ee89e3085627742f889790d2e201485485f10d2e200c3af868f060226ac25889770ab2047c2ab8969068e45d470583391c39155e25892b112aa155ca0a41cf8be21a5c40587d713c21aac31389b3132a073c1de872a93c317c434b88030fb227844f1cb1b132927862a089b293bb17c44dc89db8b161894101861e93a7163c60949cd838a23324e5c29326960a524e4d1bf09a206724e3c0ff01ee2fca4dbc22b1d1126d69058f110a29259e2a1919c926f2d9c1c5914b1a1e259a445c5f11c6e1f6448b8937111526b64b489bd06724d9a4d4c84f12d226a44d046ef909e1a0c4d086ef1355206e0b08b830aaa42cc40d49a981d230ca4d3c53f071d268e8a589b886af0d5c51b88789337190c7bb490d933a24dc48649998c4e2652310c1fb07161882479c0710141237647988dc919b23340e788fa92e302944b8489d8b1e22724c5c0a51da521f61f0887c92ff22e4970416f836e05ba4bbc01512fd22e62c888b88fdf12cc3f74531863214c24b9c6a926151c3e2a4870e861b0a7c186497180522d024a7c1ad258124ee0078c228aa7069c2a9471582661c52493c0b327d5085e0d3821690fb0fcc543443b8876253a310c6ed0c4245ea21dc927087613ec49d4079802201e4020935490df452c9ed8a82821721bc211809d021621f21bfc67906fe135c838496b936614fc4d048cf8d4e233a4b3c8ab0a7a269a4abc99d0a7e26ba445c88b0a8624424a5c99d15aa22aa4a3c9fb01a2445a49cc77711a71d8417f48af915e212c9cd899a8be3234c1eb85f092631adc35c828c91b71e6c4fd806108810b7e13f82de91af236c2a488d6925f40a422a49298daa454219ec33d136524960718c2691e714dc46f48d191a223ca48bc9af0a8622aa487c9910a9222aa485c9af133a4e0c45549099f6622b22f8c5f11379240e0a580cf029123f61948a4491e7293c2a488ec9197136c72190a08d0b1a144db48c3964a319498a8e3285d7230c4ce416985d605a2440cd9311011b8637085410a7e262a452c8cb1336150c45248ef807e0062474c01100f9209e1938826913f227c14648e185fe2c740aa45178c6a145a41cc8e11072238a473d0a1183123862a4853d1319236e479853b11c1235e29e8a5491ab113c79f88b491a717ec4c348d18a8e151447148cf896e2a32465c547272123261c98a60918b10644d348c38a72269a460c5950bc922fe1d78a48917b0cc48a348b9875a47e245bc03b007e067227cc0f309f122d636a8fce916318cc80e48af9f12243c53a4855896a2152451c5f1152a13c453f427b8c6609ea10ac2150095228604b807e913f4de4148489d8b2212b2449c627082a4e22440c88109e221d2447c00d010121f694b847710dd058625b816090f705140a480f900b521be2588e3890d700f40ce485b8cfe1a9c2588678842b0c1c10a48599a6a006242bc03309b90efe017829287570efc26d84d9075642821dfc4b3096a42841df84de90ab428426d454f851a153c14848539f7a1612428d16f202e470241ec0e31c6e403493544f982ca13e2372c53f0dc920c6450854912f920a60688102904f0814a164823824636823f8c81b07b63f523edc3310fa701ec0cc47d18daa0f523e6c55524711f1e2a292e68eef1ddc91c47c3852207b42a747bf8fb61f4441447bb9142150c4c147ab8f5615242a18a248f57234c2a088d08f5321bc640478582e6445a3bec0e320191dee1c592328edf24ac1e446ed86621bb219bc33705191db605f80588eb3182c0ec8c20830745140c14755838a0d620fbce0f03ed160e51585828ea718d49a8472ba67615e2378c0e927151bb631a807b05251b767cf8f930a363992367c3c3231e13721ceca35073a290234ac5ad0cf119661d584d882df0c640b7463d8daa0cbc1b8461d990e332c2b68cc683bb18c475d41d79b7e31241138db2810f077404381d686d72c9c1b58135025621bc1128c5c8c1f3a140c081568bef143c0ac45e38aaa45e22f0c33100f618d414a45dd8c5616248084513834e075226ac231194d0df6020837c8873274c24289d686ef180c1db869f0d6e3fd21adc6ab22590c9633f87a709ae3c9215dc59303ce16fa15ac03300b507c60f88d8e82fb0ad40be81791b510ad600181771a75080630c8f3683e334c40c081771a4105c60ec8bea80a3014484a82b506d2014484a81710bc20c9425f916125f60a2c2ee83410576086c007801303e2016c609809501820d6c1008e1109c60d3c2bf8145048a04221adc6b50d7a0dc215ad09522c20d0425f92fb02261e1402889cf03b20d6c1458377056a00cc6ed8f6109be41847ba4377868212fc089878500a205c44e781d9187a178484a832525f6178c0f984b72052) (ReplayFast.packedGroup 6 0x8048b3464f97da0f7c30fc64f09d915e630f85788b17162c3fe83eb07e23d223feccb907c632da2c5c58b19750afe39087ed0d521f443a382bf0db51fb60d081a30e16426438f47bb889e13a47d447ad8b0a1604061879b88e2128a3bec885072e21e2313c62718611b9628d8ce68bd31b942f483f507d20fbc66d460f8c1e314a3b5c3eb18611cd69c693931bc91cae8888d7a8e1f31141128c468dcb17a437283eb07c633b2372cce107e23e62327c09d2165193600a83ca82533a9467081291c5917a62f4864d07ca0f9c677464d99d20fb47d2462783e2089c461462191061214438412d9e0a04b470a461f8c3e32941f58f128c3f0fc41f18ca28bd33e747ca83f319b9135626a9201192e08ac76844d59df2135475b45a580820f2a2c5ce191ea115e66538f1507ce3c5a153c0a72191098e7598d4d04c63bca100c20104561caa100cf1f04023d02150c2a105520a9c798442588ba1092138c27120e90af623782bc857f0afc8954559803e00740014557815a076a292c0c100bd13362428a66898b027c89a44a99a8a266a22fc3fb16cd10663539146867f0cfc73043558a8214ec2a488f0867f0ef43188fab26aa00ec2f48b1f00fa026405e84290fa90b36258813906f614ca0e7c53d0a76237a093c5e10dda0ab4a0540eb9f76431c8ba40e789f629cc2548fb080db049c075818900da03ac09385f10d1e0bec16b917f101a1e0448a8979067e267c1aa40e58c7626f2036c0e501ce03ac0e781270be21a3c17d807b04ba05d4215856502420cfc7498d651042029c5cc806c81d703ac0e780e5264a1a0c24b85f10afe152c34988011f6e4e8c4de41cf859a039409381ce867f268427a8986859b0b34a0181c4859b049c07580e50be20b3419f8189915a26840c48986867f0bac99283b3092e1a0c2d282510d2601844018801115a26844bc87351f6e03b45ea9055135a053417088fc85d7266497342cd81d6039409382cd05d6403407189a1271e261a175c49726850b364cc81c58be24b9a0c4c4f525d9049e07380eb01ca1d842f893e518322d9c0718d0f10720622075c0eb0d56039407385f1024e45fc40187dd0ed60714175894b08323f044b29399246107163b08936824f17c407280eb038a0b3409389a10a8e22b2093c5f108be243429c89ab0be21554093833f0afe067424b80e3130e0e5c638445f8d561a0c42242cd8be2039407581c5039f20c40d9c4c50f59063603e849b0b0903ae2f886e481cb06cc07580e501ce06344b583bd0ec2073c7f288a90a7a26920c6c0eb01ca06cc4b585f10d2e200c3af80e7077a0634166845f03f6133445493e10a7a038c61389a4899b150c29b88a7124a4f8222fce61182a03d407e8bf2859b0ef407d82451cc2309c0fd82cd0a6e10fe8b78962859b45bc4b0418d877a200c3af8b1f031a4284071859125d230520d9c0eb0d56039407385f1036610fc1668957121a269c326443f836603ac35580e70be21a5c401888b0ec2255c486858b134e187a0d9c0eb0d56039407385f103660b343628956859b1d840e78917115214f429289a4839f13ec29b85430ec2229c7f987ba83671aac2ab87610d2e200c3f687dd0d5622944ab858b0c3e18848a540eb936603ac0e780e50be21a3c0d99403233a467c4bd84f1264a13320d9c0eb067a039407581b3121226820d9c1b31341073e07585f1039e078c4a441cf81d603942f8869710061f643128e37121626740d9c77d263d03ae07293e501d5063645791c681d703942f880eb031a26bc4c991f6831b13ec9738625160a2612075c0e501ce17c434b880310161cd43af87d7233a189471b8975135e1d8460c83ab095e00bc45580e326ba15640e740e581ce2554072833d0be226648ce40e58be2039c3fe876101d6219c8cf919d0c9e487c0718c2b183e137c1c580e512fa13ec4c740e581ca22a448889a5082a1c3a075c5f101ce1ff43b080eb031a06cc4c784fb183e25f20d9cc2b0c4e20648cf921f0f36193c60f84df0716039445489a5082a10fc60540e58c4e20643cd84fb01ca26020c6c0e30313266490f40eb84ba17c40738761233a1a5c313859d1006202c406896d131e1cd43eb8781039615d482983590af2152c23181b3053a0b3422f86fd031a03ac0318189029a4a5c6bf898c831b1a5c401873527c244f40c647fd81ce1ff44aac6e10ec214624a4d39713391ff693585f112921ff4681890a8ffb49ac3fe87e10be2268c25793b5243d252693585f112920cf48ce49498ec2039a462d1610529194e32984d2915f08242f4486fa2c2327a422c69310061fb43ee88449097343c5b348458b164314310921c867f2e0c2aa833f0afd20c69b48b829037219c8cf47558d1e1822395ccc5199e18646574729a2c22e4c14a46ef8c1240922acc575181a4b6a280c86f233d13fe1de8c26839f0ba41279023186a2cda09cc4b113124a5a073c0e7129204e407385f1039e4f94423862709fe4af441744ffa7ca211c2578c19264213640718845075e487c27d853b1096206c42441cf827217c442681c5895e30640e784d88273039c4a481c501ce14042f884ff27ca4c84418813912f913fe0e280e70a0217c45b3838b09fe34e44c244ff96ce0e2c58286830d26431440188ab18ea26420e2c0e7129217c4073850109fe07142ac93211832)))) (q (q (ReplayFast.packedGroup 6 0x247c10644339e2e3d441158ce8858b00c4147857b21da125c8b042418a524b4a0fec703086610d423380a717761dd40e981fd04820b147e240e18ce619d407045d5801e1752512c5771371288e28d894e8f2713243c94a21916e082a50dc2031435287e908836c943707fc4a949c3a062004450d888d0d52005c4e1804b0eae444430c87449387103c4e14a1b8d52458402d80990182421c2124a19849a093c8e7826f1369285635693ab233d28463d687d0941f17f44e74a0d895e1a2c5b384db075e193a4d1d01f1f891e064d18a1a81d71e043b3877101d5282e1048207003128260f58d10938f271c50346a581261a940828125105d281e53c8a07046e08bc77b4a07996a08b46504489885a12241ba8bf6940b1adc22e4a038bce203a249c493033927fe36983d493fb0a4c14a82ad14792736204904a919b23340e389cd142d27de35c86b705ae481c5a38292921f17f471748ff9436243c47f493d83fe24f24fac24504ad27ce5d78f9b1add224e27090148a7714ec4494183830631024f8c347009527b636a87078cfa1c1a4f5c4e509c207b24f3c1051b4527963d390a690c711842168814907f008c0279265015a3a02157c86313ca20fa092ce071b0a0abc092813118b10abe6c282af18852796164884290c70b24431436b86d613524f1c09f24452786267926893bb08b465d49dba5f64aac145464d801a19324ecc2b10bfd271e307809293631adc34e85c4935b46fc249c49325f126a649a84851299269e1de8d2490af016493e8856934b1814109870893470b244a8499f96b245a22e0c5c1093d267612794229337262425a84d893270cc431a807b1f1905f60be8e3b02fa34ac6cc49918c66272a4c7c4d9075e42824c6d025003208244bf49898c66164c10385c2896b19cc5aa84b4930b07b41aa49838d4e1d4a1fbc3bd07ed26061da920a90ab215425a83af09b11f162c687c48f1b16b43c6486599ae21924bec6311f19226e4a180ed113525ee03a80c48fdf295c3f743718d6e1afc1b8437d81fe0df426e4541952e1504533497589ee480a2eec5450bb925be2c48ab0914f0cbc07c44cd952e13345234355a1f222ba0e7c355039d14de73b8eea839f14dc0e788a692db458402d803708b9259e060845c92cb093c7014921896a232a1e5c03707950ed603d8331201a24840cc407780ee0ed24b1c3312011257e079819691ab113446a495d83723d9c27649558fba452a490c0d112410e6e9a2892126a903e607c839a928f005c97f491f8512402244bc91f112e065a2c1c1b90b051e0e3c18ab4921f072c5494909805e0cca3d5c7ab139523761cc84d291930adc03646598cf6232229bc35511b9073e29b81ce896712cc32c46e98dd20dda298c6a72052012c0df928686270c4c29848bf816a4772134c6ab04d1104e2a584129003068459046c5833a03447a342eb89ea039a15bc5f1009245fc40187dd056e22fc9358a9305d6298215bc6c5056e45fc40187dd117e01249358800917f080c90e46c5917e012493586c4917f0124487868310d749ac8cf481b9792443a400c90925cd1ff63fe880090172e6c5d882271589106619884188f8f03e443547ab807225522fac4af0be91e5e98884f5262d1e3633989c709b91e162e184090b7d1b86084814a821743bc6158fe506f6042a367ce29009511060228018838b251c3c240498be22664220868f0092071449c806c888326544d982eb8a824b9a0e2c99905d61b840e242eb809201b42f8867d088218cc175444190ce17c44d087c7132910165aa88be85d7407482b866d05d61baa1fbc6eb138e471a175c6d5116a48e43f58dff08e2128c2028708856f1a3c49c40e781da44bc96a8690809301242f888d105d5012699082b712ba26542f886cf0c6601b4347921907160adc1a88519136626643d5869710161f5c404878d10061e5c12e80e7090a33fc1fb8441034e0124026896715fd1b3e15b85f110ce257428c919c856f17c415b83b709b23f9434188390ce61bac40d42b780da1b5433e895f065a18cc8a3894b0cde19b471486cf0dd616fc02588af0e52422415b8b87060e0c224afc5f10d06219c5b38d0f12bd2586171896892bf20e48cf495d936613ec4c3495b85524a4a3d5c7ab2339255e76b8efd044a3cca4aac8af0bd6025c12d494b8daa369a4a4cdc31896089c6da493783623e0a492c22f1df1245e5ac852b0a2912f65f984bc882b276420a89e68487287412182908107020c2c248f79f6a4c8c27648e594c6105454547bf8f7e48722a4c1ed16f10b7e01d82de8a7b14f447b853b11c914f62a4853d14b12446071833e90a70b4442945dd8732177227fc62b13290cfe27f833e921b02740b548ab8c4a2a6a1cec8ab073920c64188a669217318462b800290db006459e80cf09d91886310886c921326742a2899091fb275c2a289de905b20b486945a187324ce42d048f1863a0d340dbc31d036e408a3cdc79b0b01237e4ae833912d9116e35f845d08b613a406090f6919312e496f48af966a0a32455c8ab115e29f2461c96f0672257a457c393072e298a455c395072e2942454c6d10d41229e2a18a52914b2fb4967488b826a3a52422cd4522ed20c61cc8a809043502c145480d919229ea400ca710726296a3fec395072e292a212c6a70d62012c6cb84248403) (q (ReplayFast.packedGroup 6 0x91c64f808d1a9a39f409a806b1e0615c405d8ef50e1a20fc37c86fb0e821e94394808f0aae0d441a987491df90e862308f00811b39f41238c9f003a3c1403a870d00d63c0c2b88a29026a1bd437c86fb0dfe1d043d28f231c920e8477f85b1085610bc04645b18e1a01ac78180a3012a493c03484871b82118436b43a1848e327c782801d0e1a28a437d87a50dea1bfc0358f030ae201d404a843715d6218c92786ea848f3c1403a870d00d63c0c05180950172353473e8571048e3bfc21b83a102ea06040bc8dc11c921a6459b84799e02143c230878325190e8605c8d4d00d63c0c1238eff086e3c1473e857100ea1c340518aeb0e061c143a087a5090e023c56f812b0573139c70a42478e1a0ff44c3416f9c9202362d88f0080eb01ac7818f0700ea15a478240759e0e091c0b78f01070202346a680b901763bd414f82991e163bcc23c807505722512046cf0700d63c0c231808d0e021c1437b87a50e523bd405f83a1193d0236783824702de3c041c0808d193e02fc77a8e7d053e0a647858ef308f210ac814913d249e3acc6e08cad03d223ba046c16f1e0202340358f0308c61c3405183a10de61bec3e487a52455199e0bc8e48874339f400e870d074105be0358f0308c61c343a287a10f3e1bdc3c48af10dfe05bc77a80bb017e353473e8c9f003a0e865148f0482df01ac7818ba5174e0a7414f82991dfa3c2c77983a11a9a10bc89e8eb303d205bc77f81170086427c64f87570cce39f20b7d28d15d6143c28d817502de39223abc09906f20ff400c83df2036176c3d343a1858602e464f8a4d1e161c340358f030bce045c77f8023085a0dd41d082310f7d1d16386806b1e06028c243842f1a9a02ec9e38ef4848f01ac7818f0708c6091c6a680bb1dea1ca473e806b1e06085e10b879c8e531c3403593c71e05091e1238e7c8e1b01ac7818f0507e20f8c1f78c9f1dfe3c2405f80b9022e3bd46a68e7d1e1615c414f870d048f3c1c0d382468e1b01ac7818f0507e2327c05f8ef507de3c241f18eff022e3c2c14f84651cfa15c405c8d4d014602542738e150256068c91f85e1158e10bc375cdc10daf1a64780424780d63c0c23180a3247e091c215842f0a1e40ac78045e183022cac8c1434f812a025ca12834e80d701ac78580c1193e178478286b387d60fd477f81171e111a660ba81791c92034493645e18182030c4c383ff149911ae273856b1e0d09be09a8f0480d73c142f08eff01863bd414f80c1193e02f46a6801d1cfa028c1f58a290de601ac783846b034e1e3a035c0a30186030405e8d4d1cfa178477f8c9f003a0fac51489450dea1bfc77a809700d639240bc898b00ce3bcc12e8bd280d71bd437f86f30bc23bfc0618ef5053e030464f80bd1a9a007473e80a304de249c3c78efd0346385406b806b08623c0429492470f2a05d44c5866986323bca035c06b00d209840ba90d91de509be04a809708d23c048c9852904de4082333d24f1b8117861fc809906f2406c0618ef5053e030464f8e7d174a2e9c78281350bc2139c70a866708d23c042218fd70aaa127a333c37924ce251406389eb207917860608c9f1cfa3c1409a80c31dea0a7c05e8d4d01460254783856b08d6069c563824702ea05e428788f71c9104be73e8c9f1a1204bc8598dc0892321cc0e5883287ef1e748f343b5962e2c5436043b3931240943018a68875b179423e841087372334870430982364752183c66d22b618cc18385bd07660c2422791610ee61c244c383ef10c10c26359839b00b64dc404b830905210e6e3538215a0520852183c6a707360c1c2dc827707690c1e354839b234a057c35986a70ce219b4332866f085618cc12e87e307660eb43948bfb0e5a1cbc1fb82950e1a0c1c013844326661fd43b9888d035a256a1fbc6a9234a1cbc13a82250e8d0e6e336915b0d661a9c0af863307360a4c817861b088a2e4c183439b8d4e16e41cd83b5a0522e8a1cdc63307361a9c2dc892e8737429448c804b0e8a1d5c8a687f882bf19f4198807b073640343e980d102be39bc718841912fa3d1c66b809b013a109412d899e82bf403419887d301a201ec0af86ed14160eb468d902922f5057e0af86af201a0cc43e980d100f619f41da8a0b075a346c8bd91a306364cb483543b5a01a0cc43e980d1073617841fb91cf17e61bac1d68019049e0ed21fbc5e1055a0cc43e9815f0d5e0e6c33e8167122e502a0afc6af201a0cc43e980d10cfa19a4335866722b6057c4bf86eb0d320ecc5468608876b481c0b9415f876a403419887d301a201ec50583ad1a3645ec0af932d02e5057e80683310fa6034450588b90d3201ec68d83b50736057c50c86d6876b199c8ad866b201a0cc43e980d1073601ec3769169040e282c90389b51a362d644ec817287370e6c80683310fa6034450584910b720e048bd439b892219f403d83310c661bb41fb900d0fa603441cd88a717e6170c1d983ad1e7e006445a8753049e07d430488cf02e61eec99684588737403419887d301a201ec31983b5073626240b38990892322e4198898d201a03443e940778c6a124403b89b4944f0bcc9bb87650b4e194e3d786528c5f18bc3fb491f8c0a084c7bd48db815a2b1a432c0ad15c51f8e33e85c30d6219e221ac7e301c6236a1e7d2a9116e10d4432821086b703a41ad83ce886b) (ReplayFast.packedGroup 6 0xc4c0478eff02ba0ff47818e7d016a0004783808f1dfe0104782815d07c2022c64f81b107ee353410b908502de052437d81bd0f4a1a64780846100e90fde05a808b00d6423c2f5842b08923c0423084870f421bdc0328eb3224609dc8b38ef516220fdc77e41b1993e3c0c73e80011e0e023c77f8f0502ba0f84045817502de35340c78e4903422b7c39f90fb03620b020b7c0b50116007484286f50df21bfc3a0806921623c8c215816e836300040c2c4e71e0d00067828f0302ba01ac0c28175000238540a78c9f1cfa0f8492985970e8500060c281751e063c140ae83e1011606c42758c9f08f2435c0888e7d00022d32275c08f1dfe0ff40ae4185830a39f223cc3e10162118c2b49274830b3c0c231808f1dfe01040ae83e104a6022c05a81a7030a385423c88291c920fec1fe84eb153d11e61fe8148842f094c04588290cce20da0c2cf031e0a15a40ae83e100d6053c64f8811034e02d404587a10f46085c37b8741210a01942ab8d4d058e3acc8918ef4811f3c14781815d07c2022c03581851e0e15a42318e7d011e38540a78c9f24ca2d3c37d81750f4a16b440a408f834e02d423185690116023c72480cd153e2b2439281750f4a16b4243408f8116023c2d68487246e1e82047c175031e023c6a641859cfa0ae47818f050ae202d40ae83e1030a16b42d88e4901a206e4964847902d916c6781815d0b62327c782857107c2094c0458a9f0e4a1ef420183d70a16228c784418583463c0c782808b02ea2b7c39e86ff15d635340c781851c9116c67818f050ae202d40ae83e10116499437c86fb0e821e9467d8175091e16b6035842b086e17ac6a644eb993e022c87d9019222a1be414b90851a9a293421dd1b1186d0fce30581d91e1105760ae83ef87de0c5677f8f05193e0b661f58986856b0ad464f42a7a5b239220aec04104a62e945d38aab054e392416c8eb10026031c06980cf1c2a05742c78ebc82bb06a41bc808b1faa0f7c5f68ab91e02027c7838a9f0a361c74872815d060a096c8b342d984a601045558379078e057c16c8bc500d603cc84b825300822aac18a85ad186d0c560208aab06f20f1c3188ba5174e1e9c2df85d7022e3c2c3458f050f2e351216cc25300822aac1bc83c700d600645f9805b02be0c544a2893b1d663c1403582d9013e2d4c50781ff08750c561bc806b026e4d8452682d9013e0acc76642a79e0a094c0208aab06f20f1c31880d117e61544035825300822aac1bc83c70c6203440818019174a2e9c0c7815f0322492436084e309d6283c87f8f2504c610ea081c04101a2040c43d81068207010408193610291094e04582531e063c141538315069e0fcc2d8814910d116c61298f0306263c121f9c2a707df01ac15a434f80d60f8c1f88eff193e010402d4315854e3c141298f0300d60c541f183ef07e23bfc7848c9f09ae04ec42b43159e0a094c78184c10116139c78385690a0a1edc9308e7c854f117c15343138ae239f2160ca9f1c290a9e5b383b707ae203c1098f0884a7094c5b342998802327a137c06b08da1292129c25300d62b4a129c06b08de2ff20d7c13b038104be54f8e488117022c73e412d820a040406a84d882470fcc4c3408b824201ac1378c9f0116385409190fd1b81023621b8af2811709bc64f806b1e0a04c40a78dc080eb10bc243406b812a02346a680b9025a02346a680b901763bd40458f071cfa01ac781870d025e3bcc03a8277128904be14c88be80eb02346a680bb1dea022c7838e7d034e01ac781856d08c601d4051809703ea094c18a8efd06a60b02096c121025d023e21b8b5b15d5022e03a806b1e06022c77f808f025a327c93286f30df21bec86b87410f4a139c7828e150b622a7c77e8e49035e037473e85710dc6218c0ba92c91e0104b6047808b1dfe1c340358f03014602fc05c8ef51a9a39f421b84e71e0a38542b881a30bc20c346e08f0b006604b4380870321f61edc3a08a9f0a0a33ec72484c102ea4b62096c0750cd601ac7818ba515d62df40ba817904ba09847248ef306264a52047ce7d09ce3c140958e14811701ac78182a7011e11942308f0b1e02045c2738f051c2a022c2ef8c9f025a0d3a2efcefd0e1a02fc1fe8ef506d239f41a989f8869f39f464f806b1e0615c41a786f30df2435c3a087fb153e1b8c06385df1c910d3e64f870d210a353405d8a4c811701ac78182a709ce385478284651e16028c1a78c9f025a16c473e90fb0ae21cfc0459224854f3c14153834f193e1b5c09a8e7c869f01d401b8379069d1b5e1538c9f057201ac7818e7d0b621c943d291e68b6339f40d180750e1a01ac78180a30ff62a7c0008e4920f20d4412342a79cfa3bf478286d7193e02fc77a8353053a06942d88d4d00d63c0c04a8571054e0484098812b1b8242cc70a46d7834a16c46a680750e1a01ac78180a3003a3c142b8813514521bcc37c90d70f1e1d041518f230dc6496472481751c2a0c6c5d445b180d63c0c05c80bb193e3bd473e83f71e09091e2b8813524ba28a203ac06b1e0601d40468d4d0b623bfc1238ba5174e11942308f0b1e02138427284492319091e7828247193e39f409a806b1e0615c46a586d71e1616c477f808d1a9a02ec123811714991b5e0008f05048e327c0468d4d1cfa04d405d8ef500ea0a7c93382b887ef249c1fb45b19e0a))) (q (ReplayFast.packedGroup 6 0x3c0203ac0471c2a00040349323092e1482023c06901162e945d38047002a034c06a80d11c9201d4066810d1e06056c57381b082b711bc1ff9014821b033464f804701a239240028eff01162b9c93240cd808e0334000800500d239f478180b51dfe16b403a80d11c9215940458a9f0e4a1e9424740cd808e01d4200898680eb03540698015000a3bfc7828ba5174e0f841f183e900e9011e0028eff1e0a01ac02383e107d60ad2023c10d000a01a40668e49008e327c0199226808f39f40028eff1e0a01a400085650116011c03281490df21d04791836f1a9904be034808b210a044646c8d4c819b0334782810d000a3bfc03480010aca022c0358e7d0afe044464f814900ca1be43dc850509820412088c0331389033608680051dfe01a4035847b03724b245cf8b3701423c0426c850f052e041473e8149034600cc02d84011e06118405a8dac80cb008c514400580823c1403480010aca022c03580cd0222327c1fe80591d6204ec2608e15000a3c0c2bf834f0a0a1ecc128855521ae2cdc09740058222327c1fe804100d6016409d8e15019a01a4758800100ca353473e800501162e945d3815b0ade1134425857b0aba242459b83051c9205e48274111819a01a400081111e060fe49618eb109ae056c9f483f282b70fe4237806b094504460328d4d003a033478280010aca022c047842b085e3c048158d4b08c61554783408f81163c141f890850df61e9437c8741014a01a40008565090e118c2308f071e024b241308e4880cb3c14034808b00d6423c2f5902d08923c0c0888c9f01620fc404787a10dee0194759912304ee293408b82008223010403583fd00b5033603480010aca022c03580c7019e034470a8e49035203346a685eb205a3c0c08181110e4a1e940479361193d023e034902d1e0601ac2f58f050002159405883f1011d040e2248f0108c20f841fe83fb193e3c24058808f0f3a1e3c14b843b05cd03360678e1501a239240d480c700021594045811121f61cfc13040759e063c24237901480d33c1400080691a9a056c04580751dfe03347818e7d031e39240d0856502ea02d40ea87430f4a0f8c08181912056121c2168f008207022c03a8eff019a3c0c0348d4d1cfa063c72481a1000215940ba80b503aa1cfc37b9265193e1cf4872806b0a1e37ec081419188c24da4780415b811601d477f80cd1e0601a46a68e7d031e39240d080010aca05d405a81d50e7e1bdc9328c9f0e861e9439e90e508563c142bf8ee507c6121c2328f0b15ea420c77e8ef30616056c2879028819b01d477f80691a9a39f40c78e49034200040ba85650116033464f8023015a075439f86f7009e0fac78240cd80d235340c78e49032600e40ba800100d611bc20080590276385425180cd0aca2e945d3844708a23c042bd8f070a36119c4a7407580d23534035807502df113c12940fba0f6327a03ac06b00ea4f1464f407580d2353473e818f1c9206840008565011605d478180b503aa1d0c3d2873f0dee064c0358ba7008e01d40328eb3154a4cfc04782df149a0fec5a2408f885611241d0848680eb03ec7814069800205d42b280751dfe023c64f8e7d00d23c0c07d80a5011642140b786f91e0e1d042894069835e39240c88e7d011e327c03a8eff00023c140ba806b00d2094e1fc90ce80d300740528ba5174e10ac22680690af61c0c783874124a506be73e808f193e00740528061000205d42b2808b00d6053479181990e7e1cf435c86f70dfe421403483e108561e6c2c2414f9e06327c07dc3f11e09023e047800100ea3bfc03580610afe161435c80fb0331040e0a78e1481f701041fe84e7020603ec02c408f800201d477f826f00d605d42b2808b080e06bc0e08e1501f639f467d873f21f6040c097407584de3c1403580751c2a023c1298e490002159404583eb210a1be43a082619e4639f2129c14f193d023e73e80751c2a00a40ba80010aca022c047842b00d21c0c3a081d5034e0612047ce7d005205d40008565011601ac04780690e061d040ea81a7034a3c1c77e847b23260d8c0aecb1122cd023e21b84311e06023c7804075805205d404580750e062bac0348f03085610c4780902b0a1e023c72481a90dbd023e237817500d6464c7838e7d169e0a64251407582ea00042b2808b0e8233ec73e4001811605741f0800100ea3bfc047825302ea098421584471a9a00a4131829884df029c73e4263a10a029459f4261800209bc0474253811e00040358253088e17aa129c00102ba0a646a6825301a239240ae83e10116421437990d7019e0b02129c001011e11b40ae82531ed20f846a6808b210a1bd437f806b1d6612942158ee1227a09741318ef524222d1a047cf0504c23534129808f054e01ac047814f00ea327c77f81751cfa2d3c0c242a7819e2362130c2a71e1201ac047814f00ea057464f8eff1e020dd400083e1011625c405284311dc2481412e859b0b3e3acc01f820f1cfa3bcc0bc82610c32392477a8f0b036a036a153c00107fe057210bc2970141023e000815d07fe3c140478033007e30da047c00102ba100470a8f0102ba0f84129808b193e023c0d886f321ae2a7c15341b1993e022c8428a4d186e448c6a6408f80ea3bfc011815d07c2022c0ba89711a9a063c73e8e4915ce28a203ac00107f20572000cf031e0a) (q (ReplayFast.packedGroup 6 0x1ac0468efd0062043415192b7037239240bb80cb034a3c147818009169635340478efe80633c1c23f8f05000237040458ba5174e02d405380b31e06353477a803101b641dc14781b9037a3c245b1814520f60b1475985c5237e3bfc874859f0762132443a410d9e0e03c4785847f011a3bf40d28f0500023704045806b0f1e1cec08681771c9206e405082b31dea0d4c0ed85650ae22744781410d834a435437f878f0e76053c6a691150f12022c563807515be159477a8f03213641dc2038f09021a3bfa0a7c1a500023704045818100122eec03a81d304ba3bd41a88b2881e300046e080f11a9a029c0468efd055606947828f07222a401c15c40f181e23bfc7828f07029e05740668c9e82bb01ac1f8816f1e05053e0468efd0556069478280011b82053c64f801f015a05663738a28829f03c477f8f070002023e1fe808e822310c492540f1804a3c04782808d1dfa06941558065193e00046e080f1021e35340538431261a4352087c3e122c103c6782808d1dfa06941558065193e00046e084c9071603c405a80a701663c0c6a68ef5006241dc1478f090802246c75985c509be28c2086c0251e020dd40008dc1099200b41d1839f0b3e10ac16f8eb281e3009478081a50556019464f837500023704264802d011644545e387890e760e7c21584311a9a00c45d9817500ea3bd486e80f080cb0fac05686e700c903c630c8ef2811b3c1c04681bf00d611c4846802502b9023678280011b82022c7818571011a327c00f8d4a811b00246a68f0708f60232066c00107c2023e09791be811b00940358af5037e42348b34009800237040c08008804b00040128d4d011a00c40478eff08920ff40c2408f81e205d41c08475019a39240478f07035a00046e080cb004a3534782808b157e1c4c04881590a1e10842238f03169639f2078c0251a9a0234018808f1e0e03347248f0500023704045806b00fe111c2248f031dfe0f8c2b484c90a0a00046e080cb01161ed421380f1157d02360478f07004a3534207808d19263c0a047c0011b820334724808f01e305dc73e408f804a3534078808f00f600046e0814f1e09023e0128d4d01e2112477f806b0856111c781810d011e01f2086c0011b823c14264802d07c6022c018803b193e3acc93286f50f0e080c1d240f1800237040788eff08ee033472480251a9a3c1408680110062108464f850f07d633d473e410d81e23bfc0128d4d00d601fc047c1751cfa00046e08f05019a3924065808b157e1c5c0d08b4b1e0604340de808e81e300940888d4c819b03349dd8f06819b03347818f05011615a40788e7d034e02d40ea87430f4a064477f810f1021064605a85690116069c0ea87430f4a0f8c408414f88923bfc26f84c911d903c60128d4d081e0334781808d1e0a15a423180011b82022c0ba8bb30856112477f802d09920f8c07884870f421e243db83a50aee1432078c0cd1e0602d473e408d993e02c404640cd804a324c6a640259e0a00046e08061004a39f40538181029e002478380cd1c9214a47eb8eff099203c470a88230aca49fa078c52901e2491a066ce7d029e3c1c0008dc10302002478280cb0342023c0de810d0e2e33dc0668eff0e7a3f5c87285f6821b1cfc086414f881e053c0008dc1004a3c14045806b014e069c0c0856b1606002421584012655053e64f80a5011b3c1478080011b82327c00f808b011a5044781408d9e0a327c035846d011a12940008dc1003e022c21584470886353477f83eb04c6060473e408d993e01ac04683f9167102362b28f050002370400f808b1dfe0fac26484c2801300046e0802501160024046810f029e327c8ef8262829f053c004418586f6496c815408d8012022c0008dc1004a3c0c7828f01085e023464f814f80d64f12046c3f104c500267818eff00120f8c78240099e063bfc04580011b823c1457587010e2e02ac2648abf00120232097c4e7028904460008c1900d60004088803d08920dec1e6892d1e063c145c39101025e3c1c2b48463088a3c1c31980011b82022c2878161067624dc5058bf31c2a1e145bf412f80d61124880837b170e00041208aba8223306472f410f87c20dec035810f02222ce4781411189020f8400090db029d043e1f0806b08864d840a740f1a76e1e5201bce150017068c0008dc1019206040538025011601ac8c185e10e3a43ec80c85650dfe109c39f924f01e210ac21884c11dfe00dc20383c709420dcc78381fd001503568c18e14819b00046e081770196022c78280cd157e327c06a8efe821b01ac87b846d0002370439886c3021a3bd45a382b11a0d04360d0808b01660754782846b011d03561bd8037080e497a066c0011b82068467c8f03011e494c0c2408f834200046e080cb1c2a023c64f80ad200e1c543988eff02b2143c7eb408f8002051470a8dc10196022c0e08eff157e2b94389407581662e5a034c42b085e0f1c01e8d4c808f00046e0808b037a06e470a8e7d1c9205dc67d4005a4ca476c431400180d2001477f80471c2a033c0008f030b5a2d9c94c8c9f011e0442000c00500022d9c0238e15019e001477f8f0500d24a6464f83eb025d0006000800507dd00062008c9f00d601a400084970bd6353405286f90e821bcc0238e150aca022c73e8f231c924c8c761829709ce3c1c03a810f0a56) (ReplayFast.packedGroup 6 0xf4c40787f30d721abc34583770da64bac33e854b09ce138400581fb13d6450c94f80250ac64a840dc9207003e038c966803f1e4a50a43d380f30b6610342408a0712d6438c46186a51d0a072c17a87650fae15cc509834b12b1007e0a183fd006a007c98340258cfa138434583d70fe61abc4079143001627ac0fd84e707a20f4c975837712d61b4c2cd83e10a1e158401292cd00aa0ff4200874f21e24c1c07081690142097493f8165068e0a5c0ee8bb30062190c01e8f7f1efa3e0474b8571262500f64f98065007a000c6b78d6d1ae200b43c9403d8052011c0c0803c80cb167480788b2808f00a474d8e990156122201ecd891bbe36946f181a3252500c6461809301da1cd446f40258fe613842b0867d0d160f5c3579143253e002c4f584e707a20f4c35c86b706ee1b4c9758025081a16cc1d487a70285009628781210cfa0f847f082730cea009410584bd04ba031c27c814325b20b9452283890a6610ac24c8fdd00622d1c01e804700ca3b846468c7f10023382032cc2f1ab635cc0f28d2e808f01946a9403d807a011c871809300ca348c6998d4903960732032cee1190631bc4008ca2808f32847708d4e807b08bc01e8cd1187232244008c76807b241c87180930b9617244b486cb12f100c60ab8a071d0a3b84049817918e631bc1168c7e804b00fc0a1401f8372038400c400b89c2139c1eb83d3101e1fcc35c86af0d6e1a2c1bb86d325d617140028c8507fa0eec00582f925d61a2c33e929f003e10f496c8142803f158c9038c8e80170f441e98feb0012158c0dc895f003100261fd9142800b164c3bc40019cfa00c40058f030ada02d40048d4d000a3bfc035806508562e1c0ba803d0102011c2a580251e0200046e0837900d20f242608bef1576022470a8823003e21ba044c79501ae50945248a0b13390196018800b1e0615b405a80251e02119c0d380011b82022c03290d5158e44840ba81771c92002c0028eff1e0602d40128f010062119c0d380011b82022c1bc808923da3852044c06b001600246a680051dfe00f403e825d01ae4c8c5d4801916be0c1418c81df04963bca032c00b001235340028eff007a011c000806b174a2e9c14b80651c2a0234785829f01123bd2046c3791572045c23e868d0bb602842718679023a184ca1281eb05d9022614b800b001235340028eff007a01ac5d28ba705560a9477e8ef321ba09d4229835d05b501960008dc10062002c781856d016a00947808467091644643d04005808e002c0048d4d00623c0c2b680251e02022c002886e808f00c40058f030ada02d40128f0108ce00046e083e1008e3bfc0168375085a121c3d087891a3e3c12023c3e1001600246a680311e0615b40d380011b8201ac1fe8f05193e011c0819102806f11443918fc280173c1401b8eff004a3c040008dc1099200c40448e490122119c0d3800b00ca327c046808f0a1e4c8c3ca84df015a0fa4784832b20ee0672056c0311e0a15ac51792c30eee01b451a4091804a3c0401b8eff0062119c0d3800b00ca0a62047c0371dfe00c478280011b8213242b5808b011e1ecc04883e10a09024678280251e0200c401b8eff08ce0dd403585530f962bc420d846f1759023e0128f0100621f242a94089819605dc28d8cf7249a4162005c089006e002c64f83150002370401b8eff005a00c404583e1009e1be43dc8f050ad641fa005c40100163854018854b004a00046e0808f019639240da80f117561e52047c00b1c2a023c77a829701223c2c1558efd03763f2a048c0251e0200c423380011b82036c84d81b50aca39240bb8a22811f01ac14e829f1dfa1e44785400b804a3c040008dc12306023c64f800b22c63532047d0190df243ec39f8089052e00046e080371dfe00b401881a7011601ac02783e108de129c2b280b303b500de01881a7000237040458037012238548c190fb0e7e023c14b80890199023e01880911c2a00046e080c9011e0f840128f0108ce069c04590c124ce02b477a9371193d024601b907b193e024472481b501aa3c12078c06b052e02842398f0b05560a943348efc81ab0094780803108ce069c045806b0ad611bc10b88da8123327c05680011b8200dc0128f010062119c0d3808b0a36416439980910eea1cec14b80cd83a602ce1a882c716b23bd2047cf05006e00c40d380011b8215ac07d8047803e28a48a086e2806f00046e08175030240b46a64031804a3c040008dc11e0e3c14018846108d23c0c7858047006e327c00f8a290de6435c27380d4806f3c1c0128f01006211847818001080200dc77f84e7011b00046e08f0509920094780808b1c2a051406491bf02223532023cf05000201ac1f086b3193e00dc77f83e91e124a242738011028a016201bc12f038100c67828f0701e23c2c01886b3193e00dc00480cd1a9900de0788f0b1e0a00c43598c9f1e0e0094780810f1a9a139c01b403181e23c2c0468efd034a3c1478380011b8201ac0188c9f003e02b451481590dea1be414e82a30dfe1d0477a92b7029e011c0dc8d4d0ae2392413a8f0302ee1c545358efe806303c4785808d1dfa3c1478380251e0200046e0806b174a2e9c018810d053a0a8c77a92b7070a06e40de8eb31c9205140658177011e14440e08f091dfe167c1ba8cf707461e2c38c408f8002370478380f11e16))))) (q (q (q (ReplayFast.packedGroup 6 0x261c2bc8b6914ae371462383eb1b91043e6e38dc907c63712079c1c703a101be2a282030c560e64513403780de00da078c0d91d79028690880a080df1b4c345869f0bfa27bc1978d9505ee19ec03792390fd6156c2ae80f11a0a128c1e780c3017a0f547c682010c6d03c691c855d1b2a0cbc17b89c90fd6261c369868b0d3e179c33d88d513262d9c106810f009a03cc07890b301b6080c3d4410f910a07dc099406f8da61a2c34f85fd13de179c1978d9505ee19ec0378e7102c22d9c1c58195021e22120cac67b0d161a7c2f38161130e013407884fd08962a4a0b0ce71130e04cc026817701e327240ea80f11c6208344a881ff192d04ce442877d021f43cc114885c80df1b4c4f789870d161a7c2fe8d9505ee341424f83c5021e01bc43882cb10f101be4f7849f0d161a7c2fe8d05130e13f40998a7b149e0f040374133930e13f41e282cb14c2080c279835a821f220c5498a750ffa05dc101835a806f00dc4de40f193920754718820d0406325a037c68b0d3e17f44f7842b072a341424f83c51f2900de08785c71b2a0bdc369868b0d3e181c50681ab01e207fc0378133006e4d143274133865e1b4c38386a703ad00de6ca85c70da61a2c34f8607065e0bdc33d803702c2369c2db85b50b561f8c4bb811f1faa229420b9212806f171c0eb80370cf6171c34581d7253e1b4c34f860702662274276867917da091490941339b2a0bdc7b38195143a213c0da89ff165a2f140de8133026213520dad21101760772037c10f0356171c25c81b51b2a1b4c345869f0c0e0cbc3378707096e12ec33b867305ee283433d806f13ca0dfc41585c3221e05cc12284e1247101be3698d950b8e12e40da84e30d161a7c303832f0cde1c1c25b84bb05ee01bc01bd2390ab600da037c21d143a04944274037865e1fac99f89fb094601bc01b41b5813a0f7a0d5c5c70da61a2c34f86070832075c45e40f19b2a0bdc42189870b8e03c46ca82f70da61a2c34f8607141a2502078c04d1b2a0bdc369868b0d3e181c506832f09ee03a40ea8707035648e43f5855b13c203c43d68897094602f48048e8d06d506ae24f89a90355043e08791650c06117c48a8d9505ee07fc2e389a1109e1bc40da4201852a206c145410f821e1b4c0fec4030fe5043e6ca82f70da619ec8b285e70c06117c4dc810f1c62260c03d8214821f26841018589109e13fc4ca80e92006451408741e5826a47420eecf672166047c447819483b7004c006904512e5075e6ca89c3065e0bdc814804b112e41a2067c0cf095a1e9a0eac9c910c103ce1978d9505ee1fac0cb84cf01e5074e6db8dbb07c636e20e6c423172107064e18c1a837b075c3878231045636ba0dac9b9255a26f20d8d221198d04ce73a8c810266367a0d7c49110bd06b64e684d109bd06ae67484d11be1043e1798657021d069e9358a9d034e485c3ef8a6721522a420d3ca630a762a2a096c8b9128d03be1de833f01de00fc096410b8962419c085412d825a137a0d0cc4d1bce0fc46f441918a8e03b40c6c20305ea2adc3298764830b3f4c80786ad058607ec3b88ebf051905e6077804882ef13f427b8a7482df1ba450640cd8da2033203ac1a500e905a695189da82cb0edc4cd415d8a8a23720acc67f2039055e29c8b5c829f163c4874145870211d493b8816825f0d9c429411d857e18f201cc039031904460a09124821f15142d0410d85ee1dda081c393130d03ee2a1826504ce4fc2079cf67024903c63698a1081cf1a9c4e18fec81c325ac1758a7481b7221427b8a7a81af46fc02f904b12cd03560d5916e81a329d44b5839712e9033636990e28197305402440c792564f02002c603000902ce34391fa815b16442e140a186864792023c203008d024e3608663063902462598858811f151c073408d80562e52045c3ab0fdd00de05e8036811346fc249406b8cfa22c2034c03901a2063c0804065999e08ac7a0404783fe210201ecc6d1c8208ac7224025804a00f467982311de100f611b8233193500967ab8cbf046a3b5200fc413072250ba00dc7b11d1d002e0198141020d001640787f30d5e1adc34586d30d1e19f41f083d307a20f5c005801f1f5e2f8c25b80d70a5a4a7c7b38b8b024204fc00d85c5000a0ea200dc0d70cfa282c0f692b905ae082c00d803b084610ac629860f02ae3a1492782630e021edc0128031994e277467740258a12142c264856b19bd007e00587f30d6e1a2c1bb86d3101e4bac8148025003e00c42768ffd095612ec13985bd04f607741fe886712d6230c1c582f910321ebc26980e3028500c6012801f0fe61adc1eb83d10d5e1a2c33e84e30f2a4a7c0188675141216fa018c7f30da61a2c19a86af101e19f433c803102320be2018c5930d721abc369867d17e60ea45a489b1166643c4505803b05ae271a012c7f30da6203c17c87f30d6e002c1e886b90da6203c9758025136216f433a8ffd061204645058244804b002c34583bb004a138c08c940f075100963f986b90d6e1a2c97584ed259e3ff425d85bf04f61ffc8f0824526c9007e00583d707a21fcc35786b70da61a2c407801f05f200c41fe83bb007a13b47fe84bb0b7e09ec9518024807b0f4433e84e3023200640f6800480631adc369880f136216f49518ffd023204fc505802585ae281a00fc7f30da60d1a005c3d707a2) (ReplayFast.packedGroup 6 0x421c9428b87211a0a2a012cb0511920f4c1eb8ac107fa0fec25781bf037613b43458d45004903463548b050d4e2d9c9f3804b068e001c83783d707fa269205dc0bb0f55033e87c83be8177003c1aa40a18a824132030c607101d017e4b28244809b22ac831815f2811011e2b58536804b2b2c955802480834bec955828c806f0414006ca1d0925001e00386d30d121a7c30080371b2a0bdc0208987008e00349af904b00be134402e8b1d0a4a025c00781d30436043c1128dd31b9e0f8c6e8400d8da61a2434f85fd0c02365417b83db0cf600342e7804d095e13b460c88071a5217541ee84af0202034c3d38973028a14c43958c1a809b011c36986890d3e17f430089871b2a0bdc0828061009a036c62840619b2a0bdc36986890d3e17f4442400d808e1b4c344869f0bfa18044c38d9505ee19ec7b38061020a1c6c05080bb0ea608342c28581165e003407885270ba22214313804d0c8a311205dcd9505ee1b4c344869f008e01842fe86010cf6041438d8105130e173c27380f1023e13a44d78df702ee13bc43a40a18bfa18044c383c50142127c40681a081431c6c1ed860109ce19ec2bf8a2b023e12ec06c815a80c336446ca40478da61a2434f85fd1b2a0bdc0718c1911d501060038037008e365417b86890da61a7c2fe86010cf60104257905b035a080c2f392150e9608ec11e84af1832201c69a85cf229e3802020c2031b2a0bdc0828357008213cc1e28c4d163a36da020cd9505ee0d5c082806100821ac406b871a80c3261c1cb89a08083365417b85e7130e0d5c02081050406018447684f706b501862f38d952466080c90a872705ee19ec07982f50ec61d943f087af103a03444f0901d26510106020883a808f1b4c344869f0c02365417b8987009a213a020c8790efa151c0c6400780821b4c3f9845f000d011610181ff1265001e02086d30fe6100c6ca82f7008e00dc08280bb00821b4c7fd868b0cf61c6c5b88007041a06f4908811f0026005425d80d916f1001e33d8d9505ee1a2c02380bb006e041438d8b71008a1b4c0208ffb005e033c1af80a1000e448c030894912d245d43b28739134226e44568bd504060c2c6d840a192d2365417b810500061b4c7fd802f019e0d7c12e8f670fe6179c1f091750ec61d344dc82030142156405281512552047c04e819f1fde04ca0a8c00303e236ec0f28d9e8267080c8ba87630e9a0b0c11c87e105a6097412a82a1137a080c00190030c5622b403186411b39033e1b680cf16590286622823d25520b0c05040479b2a011401b82f7020a02ec36980410fe6179c7fd83e10d1e0d440b4812510ba45d417187630fc21d34023825d005e04cc1fd83ff109a000c10181511dc201bc315900310ed05460018c3f18863134627823d034610dc161815102c22b641b641339b2a0bdc082871b0da619ec144802f0e3604cc1429350808f04941f0820d008e31146dd8d9f1b0e068c1ff8db90ae2142c962855682d31b4c0fe804082c3312462a830d189d04ce0de8223043e08840b4861b001e2282067c0132552087c0de40459b2a033c193803705ee041405d86d300821fcc7fd868b0cf60114099816108060fec1e883d3037a076c85b816d064217fc7b381b9259d05b612780070881058619386d30d16365417b83d306da0c9c85b8271186a0c8433b895c826700dc02086d30fe602ec6ca82f7020a011406786a90cf60d7c0b6840307fe0f4c1028289018901166ca80cf0da63fec3f9820d008a0d7c0b640459b2a1b4c7fd820d019e0c9c3f9868b07c20bdc33d8133008a0c7c7b38a1f02c205b620181bc82c3365410682f706a2001c92b82ad168e2d5c05180c3024a011c6dd8d87188a36e46cf81a30ab2091a022c67505d2100c1fd83d1037a25cc0038044826736543698ffb041a033c19387f305ee0c842638f67259e100c0de900b024a011c4438dbc819f088c9658e8d098d02ee01b80ba808300dc02080bb9b2a0bdc0718c1906ad01fe25b8fb48083010410f8221002e027c1ef407d80fa01fc017861a81432cb41b640418d1600dc6ca82f70142058402040a194ae04141ef8bed095e187a020c68b1b2a0104050802f1b2a1b4c34f80a10e361b4c8a3860681430bdc38d86d30cf602ec08f809d07be028468640bb802a2f141ef9257037901060928d9505ee00dc067882f0e36010426f8fd50da61a2c33d8133064e06ac00a84b907b22db427682e105e21d9439c81b500c205b405d81bd128e451c83e40bb864e0d7c05d416d829a06e40c5816d0bc625aa0dacd9505ee20bc4c386d302a206d418b81b923ca05b406185e3094d06d6485876b18b506ae33d8d9505ee1a2c020871b105e04cc193898716d20f7c5f688a5013a13b47d78fb520460c7c1af81bd0b16478c1158c308267137c7ea813300c234345b481518e6a115c42340bb81760c7c97888a504ea23a2099c85d22ea1d9439c8d0d07be2fb459d8faf12d6062c0a8884880831b4c345869f1b2a0bdc33d8b5306f2026404e847b00821c6c099811f09da3ebc2578fb5026e06f41b28125105e189c8328ffe826712ec27680d90d2a4a92020c5d5008221b2067c68b006e365417b867b0266412c3978fe106f206ac0678c6a8357365417b904b188e37246e3819587e2261a099c0371b2a0bdc099816180be017404c8fd08267)) (q (ReplayFast.packedGroup 6 0x2ec20d2c0930cfa19ec0d386050426088c5628bd7034a08c45cd41a5812619f435e86bb03ce06920d3c1b9034e1764562823103522e6a0dcc1a7012617645eb41a7812619f435e86bb034e024c0dc8ab3046a2e020dcc237012619f435e86bb0466069c55441b580560ed20d6c093045e08b455941a9812619f435e86bb034f079c97d81a58a9e0832049c67d012608340d2867b0cfe06b40d48a1b0aee24f41eb81a6835b06b40d241a78cfa19ec4c3860b03b213d46104093835606d404982d3034a19f433d860b03b22fac17f81b9216e046c92884a7182e13341ed81a70d7625b20dcc3dd034906d604981a50be206ac0da83dd216d06d633d867d0c16261c33f925101fe30820d6c67d0cf60f5c0ec41ab87ae06920d4c67d0cf63ae45cd41a7930e19f433f85e90b4a050a049c0930352278c35d86bd240e06941588b5716b2072420583d7034d024e4f181a50cf60bec5ee867d0cbe1af432e86b50d7601b43d8809325f6104477d41a98cf60bec33e820d12262e120d3c67b0cfa261c30581d9182e2b1443e880a834b19f433d86050cfa19ec10981a50cf6190c6a28c28834b17c43218c290c7619f42bb8a988343286c57b418f8c5a427206cc6a901b209120c5c1330daa106445e87d105be03c2075c0eb1059038607088f883072bbc4f440ff89ea03fa0bbc629123905b68b7841f05e905a68b7827c82c718849e68f3882c3240c370415d865e1b1488b4139871e10fa063c4b120fa2f14063890d0271034e4db8c868063034c0184075834a0a74865807482b740dc850859302a316f419285be828b246c9b885c482670c1c035410f88ca2b1a085caaf0849040619788b5032e335c51040ff89f629d207bc43913d101be1cc82030c5601bc32a86570b4e4cdc0ae4041a5460102079c4b5131e136a078c633060e1b3a06dc05f02c50366195933e81a7034c11582371e35034e4928f5481a3035c2c340cf84f2083a063d07d178a0732058c6d5222e160c0e240a180f627ea034c6331f9201aa02cc1050cfe3802025c6a913e1006e25784db019e00bc004876100d212bc1be80590162012c180806d11120d1c3d88f5b198204d400d404b895e13641bc80cf095e136402580f701c602c4004867f01a23c9409380c700d6012402680a081a31a34257802f00d20df407b801909b2002405887db0dde2b3a067c4af09b203dc017806906fa0de4012405980b202e40cc404b80d21d8400484af0d4e19943549029009642248f88347098a425c276871f0e1614c458892a103521d1c36d877681630024257867f000e02c435486af0ce20d1c3f98145009502c65b38761183212bc345837901ee00bc034837d001219fc00c80251e4a43e437680c7029e05ba034c4af0cfe306407f80f7031e01a43458b671e7e0de400f80191e4a1adc06740699832063c07b80ff0ec20024257867f11a601a4346859501621db40aa8c1301a60bb40f590f9024e0efc319876f16cd02c60178c19031e234c07f80f700d21654058806d01a2036435487b117bd036660c80ff01ee1654346818f095e19fc60980d305da07ac18140d381fe0f6ca1240d1a0720d1c18b8c1281630da41b8863e80d32d9c60c80ff001201a47ea83791fc214541e440698ec23d9c004889d0dde101202bc7c30519007e01785170012451c682400987ae002402b857716ce0edc00f8d450c860bfc48f4057983202c40048b6707720edc00f83e104ba034c0ba806905a20b4c11082ff0c0a084c02b8f75199a10ec6b3888b23a101a6069800916ce0edc03480d1153501a6058800916ce0ee41d3801f160a00bc1668feb00d2035c17f837081a32d9c1db86850be20344582926b07161a4c40187dd0a01035e8f9829481a72d9c00483b7160a007c06b8a9a81a32d9c1db80b10772007c068867f18321b542c080d30202166427287a681a702c400489388163034c004801f06022d9c58284c10aca0f8403684a91a8a190c28187b70f42343c9f38f6b07f20ff47b98ccf0162118424640d7900e232200dc3470035034e03680d300122d9c1db838b160a4dbc54e8541042634da069cb67076e26e2004cb67003e002205dc68b07f60be435140a192c2028200fcb67160a1d84069801f076e232405d800726de042c29e838b07ae2a741098d371375007e05d8007160a034c464801f074e0edc1c584af1ca200bca16823f07ae2a6c6a28213124502ee00f83a7095e394401780d716ca30643b0810b160a034c464801f076e0e2c068802f095e19fc1eb80d901760fec35b87f30426069a06ccb0502164f9c46483b707161a2c06c8a9c81af0e9c47340d3803e0e9c1db84af1ca200bc069929d2859034e06883b7095e394433f8add0d161a045828761021607ec1db80d326de035a06cc7b105f63d6447281830829035e346868b153a1d84582853d076e0e2c4b789ba81a715dc2f888d710d5009600c94251c69007e1db84af1ca22c1473d83d707f6009412881bf037613b4345801e804b00941fd83d7076e2c142578e511cf64da41d380d1005e19fc069801303da27ac3458f2905ca1fac00fc213003e26ca069c4af11950096582876107a6009406983d7158212bc728892107ae2c142578e51005e0fec1d394250ec223241fe936901a219fc009824f115e0c8c35b8f290fe638446a28aca81a7) (q (ReplayFast.packedGroup 6 0x2c40c58071098a128c7f440218daa04343f58495247200842f385f1009a18cc0358419266209241eb8d44809b04343f589290ec200842f88053009a12045408a9b14ce1514101806f086a4012029c5e7071601a402940218fd60084319806b0cda09ca010c0212472152c3f58929092a12743b0810d00a60adc4a380cf260a306a067c32f116e1b540c48153019e0a0441387d10f9a0572029c831153500860ba81210aca0d443bb87eb093a0f8436a83f90402014c1ff825d1d4a33848e888651af200840a98ee680a704844488053027e2ba46f58e2d1d4a460c8da808684031d44601805315d103ee07d826b27e103ee355826926361cdc39c90470efe0bd407d835883fb00bc07741f792a208a448e412582860494157410198f2146c66c400d801a040202bc00d00ad07ce006898483db00341e741e9801a224a0f2c00d13d50776006894a83b700342a441d7801a0dfa0eac00d16d9074e006882083a300348094127801a049a0e7c00d1169073600681f6838f00345bd41c5801a2a320dfc00d12e506ee0068dfc837300343a741b5801a4a7a0d6c00d21e106ae00693ec835300348d641a5801a2f6a0d0c00d1fe10626006901c830b00340f9417f801a43e20acc00d217d054e006828881ff00340f640f3801a3fda077c00d0d8103a6006867881ab244c91d40b7a3ea26aa01bc0cb006e2c7405b80cb006e00d451280f3041502de05b80cb006e00d407481fb144a261c00b859303d6081c2fd805b0132030406a901b10b5035621487d5039e219c50a40b7819600dc01a805b01821fac0364037816e03a40658a25006e2f145b383c3226100de34780b705fe055403680d501d2032c512803701de16e430480ff13a619dc26e40ff801a081c4ea84b5202503be24f85f1130e33347b883f102fd035605b80e901de289205bca2527ca03a406581fb144a261c07f8b670b760ebc2dc8153093e01b42f88159031213ec9b4818503420fc467380b7058609c41b2835f01aa50b44f440b788c232a40908cbd016e0a6c6c88c69204e32320d0c5b90be21c2467681a11e3106168c28184834317c42dc85bb001a2d0c1158f52831303a40a9817e830b0aec97d821b0416025c196889e82ff032c0fd85f10d2e200c3af8fad0a3226648cf4159944a032c5b385b902a617c424f8987199a3dc41f88f7482a701b40068a2501962d9c1d785b30b7603fc36a87eb16f630640a984a310aa421c0f580e720360dfa07fca25001e00441e185f481d3006c00680ff10ce289406585f100da07ec3418693100620143af916f12d226541228b7b0b7642a407440ffa7ca2892074cfe51355032e512804901d203fc065878d134d03fe512804901d2057c2f8898702b225ac07f9403233905c62f787d882b3003403680490c6222d433786650cda19c43f188d50fd503a651280490312385c3aa89a6811f1a0c34888090fd2023c480858d014318ec2e64093a5da22b203cc00d0daa0cb431a8055014238c403d87db129601e466b82111395023619c8184811307fc16489a31fa501d61cb898680ab003470740378412081c319815902ca2154470402b8be2307c071817903f64a42006c1ab0cfa19ec3cc81d902e206940158f1d001a1af435a86bb036900ae4c3800d0cfa19ec0dc879903b230041f18c16801b19f433d8759034a100c33d8c210cfa084c006809317a230840d2865f0cb6179425f8233172900360d286bb0d7a06a4006867d041a00d45dc86610126035c30a865b09da06940d486bb0d7a003433e820d006a2ee40f482430282015403a400d806e00ac0068075034a100c610400d806e01d400681a507fa00ac33e867b172a2ffc2cf8a9a806f01d40d28403034a1af433f8089006e1aec04986bd011a0a54006867d0cf60682046c089143a0692044c1a9034a024c35e86b50d76050457b8b0104660ed203ac1a501261af435d8089118a01d2044c835034901d60d29161034a06a403a8141001a1af40ce808901d20234006867d0cf6286a074c09315ee2c0413280028113261c0d2867d0cf619fc4a9894311360e5c8e68b0680eb00340d481a5012619f435e867b0cfe1aec58e91bf01120a5420e81c5034101560d28055035204fc04986bd0d6a19ec03a400d801a152c31c80e18be209b203acb1106da05fa006c1a900ea19fc0d286bd001a069432d8661038d01d60d280e1080206a40e280e1035a19fc31c8093037606fc0e68bd116de307460880b708c62dcc53a80e901da01d41b041cd8cfe13245b58a74837f07140d2865b0cc206fc0e3c13f09d906fe587867d0cfe15dc44041bb837606fc0158b06838b069433f8141020906fe1fe81a4837719f46088b730aee2a4a070c1ad0cfe069433e898701fe06ec07091cd17fd038633f80ff0cfa30445b983e514ea0e5c07041bb837e06920d6c6b50b0106a60d481ad206a2faa0d6c403034906a60d681a503762fac0df8be503522fa20dfc0c11a3106f68c18bbd249d06ee4c381b917c20fa45f441b9834a19f433f91cc835b2b840d2840102e319f433d860b0cf619f40b841a9834a045c2018be1034f0f8c4c341a5834e069433e867b035206e455681ad1d722b120dcc67d0cf608dc1158eb9176106a6049867d034a069c33d8ba1035a3ae45eb41a7834a024c33e867b0c0a084c5628bd70456) (ReplayFast.packedGroup 6 0x3447cb401b82ae1b74085801a80af0e6c4f3405583aa07441a4403d8b364e1c1c785a2807300244b5402783fe07da012c54f03ce24c2010c079010e1fc4013401f8106023a00dce691f4e146c7d14019989e37c40658df28013012460c868b003e002400c8007095e34d417c805d02aa203c0dd86070b9e176402c801b02c9007e0048019000e00e401086d11a0a160402a801f0ab60d1c0e04021807a03d407e84af17b21a2c1ed802109da009406f81ab16cd0096257868b004213b40038019007200f41ed90a107ba03d407e802f17b200240128347183606ec0bf805700de4da45b386351d8e0a4a02bc09b012a481c03e81d28043001c00c8039007a0f6c85083dd01ea03f42ca802f095e2f64004868b1662046c09d84e72216203c07986b70d5e43fc2ec81eb284a327402b83470042159c9d480ab00ce330430e80cc80cf0654537403d81fa12bc5ec800900321a2c01e806706922cc4030404d99c6146c675403d8012006468240398032083407a84af17b204843458007098202442b286d1256a4b0c5b39243007237fc2c0813d0ab6021c16b8259251e1354593804d0f661edc86b873f122600f454f8f231a29024600c820d01ea12bc00480e30d16056c489891502ce050439680bb191e06140488d04817700640718913041a056c48a816702821cb4004860702d2176416484d502a232440ca80ba82d30024071815b000e0064489891502ce08340a0872d0c0e176426a8151164e02ec2b88a1682cf00641068007101e3b242f387810ef62d9a0adc00705ad0546004868b095e323c4a2813d0d3a13b423d807116ce11ec2578bd90012006400382fd0886113427480ef00de0c4419940bb8012006464a8ee91d9e032c1158eed1d6a176430340098012117c3f9400996ce1abc00480190d16083400382d7095e02ec6e5880f036a10244a240bb8d5e002400c868b0176083400382d7095e1a740a083d7036a323a05dc00701762d9a00cc151003205ba0a8c68b145a17f42c783db0d6e1abc0a88c1880331a2c00c8a2d0bfa1adc357815b183100662578bd927ca1ba43458b67183234d41d780f506922cc488586b70d5e1ae400c800716ce0ebc2578bd9183234d434586e906922cc4885880f0d5e06d42dc813b02cb0b5c4a2415d98b630c40ca817c803307cc00c4159a23e03da099c63b0d0e1f149e49072815704cc7b240a9815602a46e8415799e21b9463f41539ac63ce41328eda82673dbc28d8e58825f26f42f689b881f703ec4de4129829a023a08ec079004d013e1f0804e801b0f840064111871a261a086c483130d042e1f3898681f717cc4c340f18bf2261a070c3e5130d03461f68986819f0fa44c340cb87ea261a063c4ef130d02c628785628127143c0b9408f8a5e26aa045c5351355021e2aa89aa8107059c4d54079896e26aa038c15903d101be88d8562807300e4041406d9e86394c28d8f4480d7251c95481db01fe0bb2034c485130d019e00b808a80a7072c07d400d801a1422026c00d0a0d012600689c0806f18ec54c402ba2c2246c068400d944a00ac512800d006e0134319804903f625ac2f88a151332268419e815f0125012614380ca806f00344b58a25009a014c0af804903f6266401b4053801a26842f8808f09e226ca026c00d0be245fc401896b28061f6201bc5f11429007604c86a9021500360368067001a17c48bf88030ebe289401b801d25ce05dc58c8053266a05c40768898803b003403385f122fe200c3af8a25009a00744d580690a8e01ac9938911128101ae0ff8b1905ea24444ef401d8d5617c48bf88030ebe14e495f801c809b1aac2f88a2500922344063804c806f019c0068683144a17c4354832713da219c8cf88d1005700ac01b4067944a18cc03681c7144a01b4099804903f618cc19681dd001a17c48bf88030ebe05a4026c04903f620e450a401d9176014c476400d801a0074036400d809a05d4512806913564f940068ec1264a125c207806b0a9615fa006ca2502be18c42f8917f10061d7c03680cb038e00340fd896122b90136026806f00e200da026c5f1144a01240fd86d922fe2014033804d13ae23f4317891c80e328942f8804903f645fc401875f00de4acc60f406f8be2289402481fb10ce06cc50a406b8be245fc40187c101c2055c9884069944a1a9c318806d039e22b2033c037235e2892026c1670099014e8b781fb02f10136195819b1579009e29689aa80434a5c4d5401d8daa0074010863300d6057c20c81c7004e02c48df804d04fe0472026c007004201ac319815f0092009c00e81c70daa106405891bf03160cbc4448155112e462a013c6d5004210640af806b0c66001c013828700922114078402780420594035801d12c6287413f802680430084003801d05fe18f2013c63d0fa2007439087ed0e8e1b6c5899238804300843bb92390aba04ba010c007003a0cbc4e4802105fe18f40aa82850311008600d800700f2007419786d503da0adc1e28199139222240ec860b073a3d9c094401d821a1d84010804d00f20074512839c803b0134010876100f20f1436a810d0242159412e832f02ea0d440ec860b1d4a300c04381890e7a1bfc02989fb1af2029c0338027003a3b9c0888ce080a7300c8b08153050a338477382311e99013601086d50c6601ac0af8419038e)))) (q (q (ReplayFast.packedGroup 6 0x3d407740d59c6e0352003c007022a041a06ac00912d61fdc823891302d9008600b800f0026165406e80990236306c074942502fe006c055800926b20b8407f81850042139c08980d50132025404b88f316c10356004896b023602640528e3710261fdc3b49047027204c406280d521ce0162098c11b017a01cc09a8f8b00d204f206ac0d51aae05dc76240d582620c3c48e40218012025c0038107022a038c077802f0326029406280fd0936008406a85390abd035671b80d481fb38dc4b580d4800f1ae407a8007014a251200dc0dd01fa1adc35786b9003606140bf80ff012e001c0528c8e80370374009800f0b2a006c0f783ac8037002433b81790202004c0078595003607e42718f690229006e04c809501ba03f407980790162002435c86b702f205f404b8017001e0aec8409359000e50842e0801a82fb025403f417981ba004c007859502f203f407986b90d6e025403c809302fa030c05e80d7048905f604a80130126037407e80f30d721adc06e8099012a025c009800f0c8e091446088f3081639b20bcc67701fa1ae43578197033202f403981d709c20e1c00d80788063281c01880cd819a05de063812a82eb403c07b41738442018c4a24135819604d47ca8f7d0256031c0a24135819604947c382d919a504960958075026901be0378f96800f001c19b401d800e007206cc0070249012606c804882e328b4024404b800e012a066c0cd00910456003811482df001c5ba414f829e01220b4c3b30091059e00389f682cb001c3c0415b800e23fa0abc0070391055600389e282a7001c9034151941e01220a3c0071211051600390e28283001c478413d800e237a09dc659009104de28f8048826b001c9cc4131800e2412095c0071185048e97e8048823b001c957411b800e1d2208cc0071489045e9228048822744ec0244107a2160122082c007154504064e7804881fb1a7c02440f58d3a0122079c6d100910386345804881bb1a2402440d1800e231a067c0071401032e0038346815f001c1a240ad800e0d32055c5fd009102a63008048814f001c4bc40a5800e0b5a031c00705f10186301804880ab1a84024404f800e285a014c7f3009100662dc887e8007001c00180191be600446278029009e002409b8db90462278c6e840298012012400c8df30bb2371c2fe80030022313c1bc93a7044e36e2008c04906f22e3c04c8b530bfa00241e540038092003400c8df31be2379c16c8c4f0682371c0088dd10536458400180a90d3600a402e805b027e36a404b8d8b034601541c183811bda1cd40308df50ba6192a030cb0d178e11a437e8bb5227a09740dc8db880ab012400680191be637c46f382d9189e017409f8d8b00b6026404a81210682371c0088dd10536458400180a90d362c3494483df1bea17f41128db9041a4aa4108802f035a07940ce81e1070e01fc36690c31b3100a60088dd1003237cc6f88de705b2313c1a08dc7006a08946dc4011800e379c00680191be637c416c8c4f22c2000c01483411b8e4d7c05f875b027e02bc6d480111b1637d40d180a70552015416b82dd0562377c2e383dd03c2108c40f84691bd9015600380031faa0f7c5f687350d9a0b5412e80628033006402a8de68033179c0308dd100324dc462780a5008608d46dc40a580122aaa030c0551bce08dc1168c4f0226371a02ac0cf1be1006602480071be60154344858f003217946e382b3147a08bc6274019800e00148d48018800b00140244055809200140038055028a18cc16b4055800e37cc62780d11bce278c7ef404f9be20b645a98de6807701242f392b4806f4bac0244033a4d20122006c00d1db6080c02480330046180c300803b006e3dca01dc049000e00cc0118601001a3b6c9798f39044a4bbc0004023901e0122006c049001200cc34580551ee2180c9548be707f6100c7ae8cc7001a084407f84e30046052408340239eda03846eb8147099221e2006c02300663db4070803b007e358c6eb80a50992013c6c0800c80ab280c02440338092001c0198689141e1a8435b86b900aa458401589fd0092001c0198a0f00aa1a2435086b70d7200ac76d916111523db416b838f02a6031c0048940805700ac10640558012012401989cf1eda331c2ec800105b23d7409b81b0806701247b680f317ce00247ea8033198e0b640658f5d1ee23f7c04e847b0d16047405580610976046406e805480c3012488586b706f20964603845920e23572019c0f50066012488586b701320f7c7ef80ad00c103d602480091eda4b0c4078aa123763dcc98880c7262500ce0048f6d26c2016c7ae8011006646f46eb8f7309924c42079c04901e6002407a8cc7237e442c35c89ad1ab903d602480f51eda0b640658f5d1ee23f7c08b847b25863dcc7b78e910ad64c4a07ac04901e63db434489cf141e1a8435c89c9198e0b647ae85d9000206c4004887e81e7001c7488f6d01c2021c0048105035e375c06392e481c303cc0708cc681e73a440908f6d025604c470f91871bad038674881351ed9037e00b80bba84a093c2ff4057800e0d5c02b409183fe2452047c0750319021e9618048803f152c2a6801e800f001c024406780d2253202cd41d093d006e00d805900ce01bc068804d809a31ea037cf8f0a36398a033c12301c2040202cc0590246038466f405999d6) (q (ReplayFast.packedGroup 6 0x49aa008c137255200247b4814a801f001c09b800b01fd001e00581070d6e021c008800f00260034003801501fd001e009800d020e1ae435b80870012005c23784a7017a001c3088211116e00fc0a58056802f021c009800d020e1adc00ac1510035003e008800b020e1ae435786b70046021c070800922c2070c0068a05001e184406b829100560b3c01a85af012e096c0df801502760c6c0cc855111ea009a007c1070d6e008c04381c30012003c10680350006082a007c009010e041c35b80230386003400b806900ce003c02782c91e69005e04381070d6e008c0e1800d22c2281400b8151043201140d38ed8802f021c08386b70046070c0069161140a190c01880168023008c00880230012002c00c89448017041c043800902aa00cc15e800d003a004c00581510c9a4d641e28047014a041c35c804b0f8e26d2025c0091d62052a00ec1550039011e04382bd001a02940aa800926be015c0058013130205441e240338046179c043800912d604dc019803d9a0626e2019c1372209006e7f0801a806318ec532402d9ef20184106816504063b7a010c0a90201007605f891b22c2059a00dc46f1faa016200bcf77034e3d8a009c013034e065466140139ebe042c664400f820601a453a400b801633240858fdf1ebd002e0d381951fbe330a001c017003a2fb42bf8017003a2fb4007800b284a07d40f5867707be027c04e80ad044203847ea804b02aa000c02d8013003600840188f8b12d600b2018c12702d100b64f493fd0d5a403c3b8818323fe0534045806d04be2532010c05b021205ac03e815d1f160a2c02a400b802e00741ef809f17da027405680e11faa012c0aa8003001e016c2c9801301d2138c01080df005a017c084814301b2018c0058f3a805b03cc2be4021802e00742c98fd500960384074807907be027404f8bed04420554001800f00b6004c0498021005a00c412b81f903f616e42db803d10ce011c019896b02e9011e037804d05b210ca01ecfd508a900c60b4863503f900b6010801d002e0f7c04f822102aa3f54001800f00b6004c07980f512d600b4505816902be05840b9402d81ea003435b8593001e095c0fc85b908aa02040394021802e00741ef809f013a02b411081550006003c02d803100510076001800f00b6164c00980dd015605c481286b70d72029415d85bf265e23040f5801d063a00c200ec6b9019606dc082400b801a06546594003800e0144060800b0012000c00b800f284a00cc4b585e70172007404c809707be01c40e88011015601e408d80bb041a0084489845b1dd239cc023803d1525002e04b8095000e02e4060801d000600240058017001e5094019805101320f7c0e880ab00f2004408d80bb00be0834010807f1226116c0f880268017004c00380c1001e00cc084811b00bd000e0428095012e02bc0288009000e02e406080a303be005c009800f00ba0484061800b027e031405583cb06824a2406680cf01a2000c74d8e251ade00b430680c9037a044456d40d1834e389c6f08d711d3a10dc0de40cf9efa3dfc6ee8f0d1ad6388c74b8f81055206040d18571021d0336090812b024a16140a280c71f2a3a847158f15021a4832062c099002e0f7a061c107010b01440048007017202fc06080170d6e1ae407980f501ae25ac006808502a20f2c50293870d5a1d9c09c8069019e24d409e818f14c1021600380c100a203d4006800901e625ac05f86b901721adc06b8095012e02bc303822100e6006410c80cd12ad01ce007801317e603cc35b85c3140a07ec07b8867201d014604c801707be001c007805d0026026404b801701ba014432388c080ab27a444a8bcb01a1009e47d806911c5008600b800f284a025404b8013023205044fa8258800f026400b800707bd006e0a2812b018e1352003c027000e008431a80850cee006c08e80dd0d7e02ac04a800900aa327403980c5033a126c07180fc80ab002431a86b700aa1afc009800f0186139c08a810900e6443a061c05500c613b42c089bf01a9021600380210c6a006c055820d000e008431a8097004e095c00d8013001e16542ec81f8804f001c010811b0d7e1ac4009800f0b2a037404a8017284a50a407480850936009a042c0950506009e30b807e8043046c003801b0156005c0078021017618da010c0070d6e1ac400d80ab01ba025c01080c3017a127c2c084e103ca074c31b4021802e002400d80ab001e0f2408d80dd000e1adc02a86b10c46179c009828312d602140e2813505c2056407b802101c6403c27380270216069c0928cd4804f3a8c0138a75273e1b1a042c00912d602ac27181350043051c08a4007803602ac009800709c617640049359004203bc05280ff018a021482f806311b2050a042c021003603bc05280c50156001c2ec84e10afe19dc009800f0b2a025c04289f51e5903be004800709c200842bf801b023602ac9ac85d909c619bc04b800f01be00bc09a80ef02ae1174098811e828f038c0ac411f8e22052431040ef92f603bc07a87110292058a010c0c3017a008400d80ab000e138c2ec80c301fe03d400486770026003c2ca8097041a04540fc81090352095a07fc20d1289008601780d6800f002400b800f0026165406e80990236306c074942501fe05fc0c2801b012a025c01081470212001c08f81610263) (ReplayFast.packedGroup 5 0x29c0598007002200640098914803300342a2899522d61472009c00d0a3a45ac195899510ce18bc04490472801001e4dc8009000e2682006c00d0001001e00380ed115a17b4000800d002617744b481cd1329001e2f68203242a162434387e70141000e05480018012268400c853f003a001c00081fb000624fc4ca4003803a00bc29f85650002001c2cd81fb0c4a403c2918969000622b200ec009014e268448a801d115a03b42a3805300310076000820d003a18c40fd80a7122a0b24428804912d10076004800103f6029c48a82c910a225a44d08867132a148c57d8545115a1d9c19582ef05c20222003c009000207ec00380a7134226e44ca8545003a26f4343863b1f8e25a419489990a7604cc29180831159007600482090c66045c1bc8005078d001e05380071372000409688ad1416007c00c8009000207ec4d080ed05ea1d943eb801d0ae9007e004800103f6268445680ed05ea1d9439c854b022626cc2a692db097604a2003c15f13710006003800101e20f5c2cd812e800f00044dc8007000a03ea003c9b924361adc0144001806e0024000896b1366029c00389b9003e091448a896100364e7200fc0a70c66053c717833102be26f4072867313321a1c0468997003e25a2003c00912d6078a000c9b300122684003896b00521adc010800103c6056a000c0290d5e038409185bf000a19cc44e80c7036a000477740218012268473c8eab0406031c00289b88007001c4a38635201a01ec07c8bc101b6000c06b401d800a031a00dc51d014d006601b89b2802f03c404740158c76001c00a89bd014e26e44b480dd04060b8c9719041220a28ec265900f00760e2c0bd896b27be22b200ac63b137a26e410183d701e24d8c90e87e50ece0bd407180110a72151c05b88ac802718940c3401180122682007c2c91229000609f8000801b03d4000400b8a96044a003c0630001000e0a9816e8003041c35b86b90002001c97d800300820544012815524f2102a001c001020e1adc01180870012002c2ec8607043e006c001400b820e1abc00080e1004206d403c8087000e087c74681a1026e00244b580231c6e1fdc82381390a9a088404f80b1014a179c0168f3c800f026c00080230bb20882000c00b02a6067c04e809b0046179c04380090002001c01081370c92003c3e780d300ca0aa400883ff0019004605a857108ca29d454a8a930bba48fa005c00b001f001c20180228017001c09b80230bce021c004896b007a001c0058945001e041c35b86b9026e0084357808701c2002400980150022015a00ad2a900f645a406b821100ee010c0cd824d22f64a0c0354013826e))) (q (ReplayFast.packedGroup 2 0x1e4dc80010bce004403a81911159001605380090016001c0068005115a0cc40af800f0196039c8a3400f801a18cc0d2400b8012001c319800b0c76006c0758968801700340d240098012003c4564009801224540ff89a101da0bd43ae8fb70a8e029c343863b00a61b2400589b2801f029c00780910c76) (q (ReplayFast.packedGroup 1 0x2ac002c0051379001e4dc8011000e00042f3807512aa209410180090d5600e42d481130fca152c3b382ef0ca2005436440098002179c00b883d1a05) (ReplayFast.packedGroup 0 0x100060012000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37632 : (runProg 6 (evenMask 217) (s37632,get4 s37632 0) p37632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s37632 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z877 20),(R (R Z5605 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 Z1851 99),Z6622,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2700,(R Z7178 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R Z296 u69 69),Z4883,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1115,(R (R Z5786 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2030,(R Z6779 u80 80),Z2030,Z2030⟩,⟨Z3018,(R Z7418 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z5048 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6126,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2262,Z6890,Z2262,Z2262⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z663,(R (R Z5446 u27 27) u91 91),Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6358,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z7030,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5653,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1919 u69 69),(R Z6694 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R u53 Z2744 53) u61 61),(R (R Z7253 u28 28) u108 108),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4954 u27 27) u91 91),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1141 7),Z5960,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z6809,Z2078,Z2078⟩,⟨(R Z3120 u108 108),(R (R Z7464 u80 80) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z546,Z5241,Z546,Z546⟩,⟨Z1497,Z6180,Z1497,Z1497⟩,⟨(R Z2318 u61 61),Z6918,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3427,Z7634,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z6406,Z1735,Z1735⟩,⟨(R Z2581 u58 58),(R Z7069 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3691,Z7834,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,Z5696,Z1024,Z1024⟩,⟨Z1950,Z6732,Z1950,Z1950⟩,⟨(R u63 Z2842 63),Z7307,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4980,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,(R Z6016 u108 108),Z1177,Z1177⟩,⟨Z2136,(R Z6839 u28 28),Z2136,Z2136⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7504,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z586,(R (R Z5274 u56 56) u120 120),Z586,Z586⟩,⟨Z1581,Z6244,Z1581,Z1581⟩,⟨(R u62 Z2362 62),Z6950,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7696 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1757,Z6484,Z1757,Z1757⟩,⟨Z2610,(R Z7097 u28 28),Z2610,Z2610⟩,Z3735⟩⟩,⟨⟨⟨Z247,Z4830,Z247,Z247⟩,⟨Z1079,(R (R Z5740 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7368,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,Z5006,Z436,Z436⟩,⟨Z1235,Z6060,Z1235,Z1235⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6861,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3321,(R Z7529 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z629,(R (R Z5423 u27 27) u91 91),Z629,Z629⟩,⟨Z1639,(R (R Z6312 u28 28) u80 80),Z1639,Z1639⟩,⟨(R u107 Z2440 107),Z6990,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3566,(R Z7746 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z5549,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6538 u28 28),Z1818,Z1818⟩,⟨(R u99 Z2658 99),(R Z7141 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5612,Z909,Z909⟩,⟨Z1860,(R Z6660 u108 108),Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),Z7186,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4901 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,(R (R Z5825 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2053 u56 56),(R Z6784 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),(R (R Z7434 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5210 u27 27) u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1459,Z6146,Z1459,Z1459⟩,⟨(R Z2266 u43 43),Z6895,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3384,(R Z7595 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5452 u27 27) u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),Z6366,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7788,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z974 20),(R (R Z5660 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6710,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u62 (R u53 Z2781 53) 62),Z7262,(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4959 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5974,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z6816,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7481 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,Z5251,Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z6196 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6924,Z2336,Z2336⟩,⟨Z3437,Z7641,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5483 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z6416,Z1741,Z1741⟩,⟨(R Z2586 u58 58),(R Z7077 u80 80),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3708,(R Z7849 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4805 u27 27) u91 91),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u53 Z1038 53),Z5709,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z6737,Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7322 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1193 20),Z6028,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,(R (R Z6844 u28 28) u108 108),Z2151,Z2151⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7512 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5290,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6260,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2368 62),Z6959,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩,⟨⟨Z772,Z5513,Z772,Z772⟩,⟨Z1761,Z6500,Z1761,Z1761⟩,⟨Z2620,(R Z7103 u108 108),Z2620,Z2620⟩,Z3750⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4842,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1092,Z5761,Z1092,Z1092⟩,⟨(R u7 Z1993 7),Z6762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7390,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z456 26),Z5014,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1279 121),Z6084,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2234 107),(R Z6874 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,(R Z7557 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z644,(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),Z644,Z644⟩,⟨(R Z1653 u80 80),(R Z6328 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2459,(R Z7000 u28 28),Z2459,Z2459⟩,⟨Z3589,(R Z7757 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5569 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R (R Z6554 u28 28) u108 108),Z1832,Z1832⟩,⟨Z2668,(R Z7148 u108 108),Z2668,Z2668⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5626,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u53 Z1874 53),(R Z6674 u108 108),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),Z7204,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u7 Z316 7),Z4927,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,(R (R Z5835 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2057,Z6795,Z2057,Z2057⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7448 u28 28) u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z5215 u27 27) u91 91),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1479,(R Z6156 u108 108),Z1479,Z1479⟩,⟨Z2297,Z6899,Z2297,Z2297⟩,⟨Z3390,Z7603,Z3390,Z3390⟩⟩,⟨⟨Z684,(R (R Z5458 u27 27) u91 91),Z684,Z684⟩,⟨Z1720,Z6382,Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z7055,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7804 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),Z5666,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,Z6715,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z7293 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4966,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5984,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z6825 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z7490,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z559,Z5261,Z559,Z559⟩,⟨(R u126 Z1546 126),(R Z6220 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u110 110),(R Z6932 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,Z7659,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5489 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z6442,Z1749,Z1749⟩,⟨Z2592,Z7083,Z2592,Z2592⟩,Z3715⟩⟩,⟨⟨⟨Z178,Z4814,Z178,Z178⟩,⟨Z1060,Z5715,Z1060,Z1060⟩,⟨Z1966,(R Z6744 u108 108),Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z7332,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4991,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z6038,Z1210,Z1210⟩,⟨(R Z2160 u58 58),Z6848,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3302 126),(R Z7518 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R (R Z5300 u56 56) u120 120),Z609,Z609⟩,⟨Z1606,Z6284,Z1606,Z1606⟩,⟨(R u63 Z2409 63),(R Z6967 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3519,(R Z7723 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z778,Z5524,Z778,Z778⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z6518 u108 108),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2643,Z7123,Z2643,Z2643⟩,Z3757⟩⟩,⟨⟨⟨Z287,(R (R Z4856 u56 56) u120 120),Z287,Z287⟩,⟨Z1103,Z5768,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6767,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z7402 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,Z5029,Z462,Z462⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6104,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6881,Z2254,Z2254⟩,⟨Z3341,Z7566,Z3341,Z3341⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5435 u27 27) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1658 u80 80),(R (R Z6336 u80 80) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2472,(R Z7005 u108 108),Z2472,Z2472⟩,⟨Z3596,(R Z7761 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5584 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z6580,Z1836,Z1836⟩,⟨(R u20 Z2675 20),(R Z7163 u108 108),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3876,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z943 u3 3) u27 27),Z5636,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u53 Z1888 53),Z6684,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R Z7234 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4934 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z6804,Z2069,Z2069⟩,⟨Z3102,(R Z7455 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u107 Z523 107),Z5222,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1487,Z6168,Z1487,Z1487⟩,⟨Z2308,Z6905,Z2308,Z2308⟩,⟨Z3420,Z7625,Z3420,Z3420⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5465 u27 27) u91 91),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1729,Z6392,Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z7063,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z7810,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5687,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1940,Z6722,Z1940,Z1940⟩,⟨Z2825,(R Z7299 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4972,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5996,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6834,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z7499,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z572 u28 28),Z5269,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u63 Z1557 63),Z6232,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2354 62),(R Z6938 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z7692 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z6460,Z1753,Z1753⟩,⟨Z2602,Z7090,Z2602,Z2602⟩,Z3729⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4820,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5730,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1974 u110 110),(R Z6749 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7357 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z5000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6046,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6857,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3317,(R Z7523 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5418 u27 27) u91 91),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6300 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6978 u108 108),Z2431,Z2431⟩,⟨Z3534,(R Z7735 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z782,Z5540,Z782,Z782⟩,⟨(R u107 (R u99 Z1802 99) 107),Z6528,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u99 Z2649 99),(R (R Z7133 u28 28) u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3763⟩⟩,⟨⟨⟨Z292,(R (R Z4865 u56 56) u120 120),Z292,Z292⟩,⟨Z1109,Z5774,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6771,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R Z7409 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z477,Z5036,Z477,Z477⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6116,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2258,(R Z6886 u80 80),Z2258,Z2258⟩,⟨Z3355,(R Z7584 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z654,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),Z654,Z654⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6344 u80 80),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2480 u64 64),Z7014,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,(R Z7766 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z859,(R (R Z5595 u56 56) u120 120),Z859,Z859⟩,⟨(R u99 Z1845 99),Z6596,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u20 Z2682 20),(R Z7169 u108 108),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5609,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u99 Z1854 99),Z6624,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2706,Z7179,Z2706,Z2706⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4886 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1116,Z5817,Z1116,Z1116⟩,⟨Z2035,(R Z6780 u80 80),Z2035,Z2035⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7419 u80 80) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z488,(R (R Z5054 u56 56) u120 120),Z488,Z488⟩,⟨(R (R Z1446 u84 84) u90 90),Z6128,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2263 u43 43),(R Z6891 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z665,(R (R Z5447 u27 27) u91 91),Z665,Z665⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6360,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7033 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5655,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6700 u108 108),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2772,Z7257,Z2772,Z2772⟩⟩,⟨⟨Z334,(R (R Z4955 u27 27) u91 91),Z334,Z334⟩,⟨(R u7 Z1143 7),Z5964,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z6810,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3121 u108 108),(R Z7465 u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z547,(R (R Z5244 u56 56) u120 120),Z547,Z547⟩,⟨Z1498,Z6184,Z1498,Z1498⟩,⟨(R Z2319 u61 61),Z6919,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3428,Z7635,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5471 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z6408,Z1736,Z1736⟩,⟨(R Z2582 u58 58),(R (R Z7072 u28 28) u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3692,Z7835,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4781 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u53 Z1027 53),(R (R Z5699 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R Z6733 u80 80),Z1951,Z1951⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7308,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4981,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z6020,Z1182,Z1182⟩,⟨Z2140,(R Z6840 u28 28),Z2140,Z2140⟩,⟨(R u63 Z3229 63),Z7507,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5275,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1582,Z6248,Z1582,Z1582⟩,⟨(R u62 Z2364 62),(R Z6955 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3475,Z7699,Z3475,Z3475⟩⟩,⟨⟨Z768,Z5509,Z768,Z768⟩,⟨Z1758,Z6488,Z1758,Z1758⟩,⟨Z2611,Z7098,Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨Z259,(R (R Z4835 u56 56) u120 120),Z259,Z259⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6754 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7372,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R Z5009 u56 56) u120 120),Z440,Z440⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6064 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6869,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3322,(R Z7535 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z631,(R (R Z5424 u27 27) u91 91),Z631,Z631⟩,⟨Z1641,(R Z6316 u80 80),Z1641,Z1641⟩,⟨(R Z2451 u127 127),(R Z6996 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,(R Z7747 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z5559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z6548 u28 28),Z1829,Z1829⟩,⟨(R u99 Z2659 99),Z7144,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3863,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5614 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1863,Z6664,Z1863,Z1863⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7192 u28 28) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4922 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,Z5826,Z1123,Z1123⟩,⟨(R Z2054 u56 56),(R (R Z6789 u80 80) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7440 u80 80) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z5211 u27 27) u91 91),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1461,Z6148,Z1461,Z1461⟩,⟨(R Z2267 u43 43),Z6896,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5454 u27 27) u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7048,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3641,(R Z7791 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z976 20),Z5661,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,Z6712,Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R Z7268 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4960 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5976,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R (R Z7484 u80 80) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z553,(R (R Z5255 u56 56) u120 120),Z553,Z553⟩,⟨(R u126 Z1536 126),Z6200,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6927,Z2339,Z2339⟩,⟨Z3439,(R Z7650 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6428,Z1743,Z1743⟩,⟨Z2587,(R (R Z7078 u80 80) u108 108),Z2587,Z2587⟩,⟨Z3710,(R Z7851 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4806 u27 27) u91 91),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1044 u5 5),Z5710,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1960,Z6739,Z1960,Z1960⟩,⟨(R (R Z2877 u117 117) u127 127),Z7323,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z6030,Z1196,Z1196⟩,⟨Z2154,(R Z6845 u28 28),Z2154,Z2154⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5292,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1603 u127 127),Z6264,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z6960,Z2401,Z2401⟩,⟨Z3509,(R Z7708 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z774,Z5514,Z774,Z774⟩,⟨Z1762,Z6504,Z1762,Z1762⟩,⟨Z2622,Z7105,Z2622,Z2622⟩,Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4843,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1095,Z5762,Z1095,Z1095⟩,⟨(R u7 Z1997 7),(R Z6764 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7394 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z457 26),Z5015,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u121 Z1280 121),Z6092,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6875,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3328,Z7558,Z3328,Z3328⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5429 u27 27) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1655 u80 80),(R Z6330 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2461,Z7001,Z2461,Z2461⟩,⟨Z3591,(R Z7758 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),Z5570,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z6562 u28 28),Z1833,Z1833⟩,⟨Z2669,Z7150,Z2669,Z2669⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R (R Z5629 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,Z6678,Z1876,Z1876⟩,⟨(R u53 Z2726 53),(R Z7211 u108 108),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4929,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1127,(R (R Z5840 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2058,(R Z6796 u28 28),Z2058,Z2058⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R (R Z5216 u27 27) u91 91),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨Z1481,Z6160,Z1481,Z1481⟩,⟨Z2299,Z6900,Z2299,Z2299⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩,⟨⟨Z695,(R (R Z5459 u27 27) u91 91),Z695,Z695⟩,⟨Z1723,Z6384,Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z7058 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7806,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z983 20),(R (R Z5669 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1933,(R Z6716 u80 80),Z1933,Z1933⟩,⟨(R u126 Z2816 126),(R Z7294 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4968,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z6829 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R Z7491 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z561,Z5262,Z561,Z561⟩,⟨(R Z1547 u90 90),Z6224,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u110 110),(R Z6933 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R Z7688 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z6448,Z1750,Z1750⟩,⟨Z2596,Z7084,Z2596,Z2596⟩,Z3725⟩⟩,⟨⟨⟨Z182,Z4815,Z182,Z182⟩,⟨(R Z1070 u69 69),Z5725,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1969,Z6746,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7344,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4995,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z6040,Z1222,Z1222⟩,⟨(R Z2161 u58 58),Z6851,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3303 126),Z7520,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z5301,Z615,Z615⟩,⟨Z1614,Z6292,Z1614,Z1614⟩,⟨(R Z2423 u43 43),Z6969,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,Z7725,Z3521,Z3521⟩⟩,⟨⟨Z779,(R (R Z5529 u56 56) u120 120),Z779,Z779⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6520 u108 108),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2645 99),(R Z7124 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3759⟩⟩,⟨⟨⟨Z288,Z4861,Z288,Z288⟩,⟨Z1104,Z5769,Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z6768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7406 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z467,Z5030,Z467,Z467⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6108,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2255,Z6883,Z2255,Z2255⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5436 u27 27) u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1659,(R Z6338 u80 80),Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z7007,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3609,(R Z7762 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),Z5588,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,Z6584,Z1837,Z1837⟩,⟨(R u20 Z2676 20),Z7165,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5640 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1893 u5 5),Z6688,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u53 Z2738 53),(R Z7244 u108 108),(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u71 Z330 71),Z4935,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6805,Z2071,Z2071⟩,⟨Z3106,(R Z7456 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u107 Z526 107),Z5227,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1490,Z6172,Z1490,Z1490⟩,⟨Z2310,Z6906,Z2310,Z2310⟩,⟨Z3422,(R Z7628 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5466 u27 27) u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1730,Z6394,Z1730,Z1730⟩,⟨Z2560,(R Z7064 u108 108),Z2560,Z2560⟩,⟨Z3677,(R Z7812 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4748 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5690 u56 56) u120 120),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1945,(R Z6727 u108 108),Z1945,Z1945⟩,⟨(R u63 (R u53 Z2836 53) 63),(R Z7302 u80 80),(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4976 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z6000,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6835 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),Z7500,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,Z5270,Z574,Z574⟩,⟨(R u63 Z1562 63),(R Z6234 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 Z2356 62),(R Z6941 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R (R Z7693 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5497 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z6472,Z1754,Z1754⟩,⟨Z2605,(R Z7091 u108 108),Z2605,Z2605⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4821,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5732,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1975 u110 110),Z6750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),Z6048,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6858,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3318,(R Z7526 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5419 u27 27) u91 91),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1633,(R Z6304 u80 80),Z1633,Z1633⟩,⟨(R u107 Z2432 107),Z6980,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3550,(R (R Z7737 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z783,Z5543,Z783,Z783⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6532,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2651 99),(R Z7135 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3775⟩⟩,⟨⟨⟨Z293,Z4866,Z293,Z293⟩,⟨Z1110,(R (R Z5776 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6774,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7412 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z479,(R (R Z5039 u56 56) u120 120),Z479,Z479⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6120,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2259,Z6887,Z2259,Z2259⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩,⟨⟨Z656,(R (R Z5441 u27 27) u91 91),Z656,Z656⟩,⟨(R u65 Z1692 65),(R Z6348 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z7022,Z2488,Z2488⟩,⟨Z3615,(R Z7768 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z864,Z5596,Z864,Z864⟩,⟨(R u99 Z1847 99),Z6600,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u20 Z2686 20),Z7174,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),Z5610,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1856,Z6628,Z1856,Z1856⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7184 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4891 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1118,(R (R Z5820 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2041,(R Z6782 u80 80),Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7421 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z5208 u27 27) u91 91),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1447,Z6136,Z1447,Z1447⟩,⟨(R Z2264 u43 43),Z6892,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,(R (R Z7593 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z667,(R (R Z5448 u27 27) u91 91),Z667,Z667⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6362 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7038 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3632,(R Z7783 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z971 20),Z5656,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6702,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u62 (R u53 Z2777 53) 62),Z7260,(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4956 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5968,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6813,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u108 108),(R Z7466 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z548,Z5245,Z548,Z548⟩,⟨Z1499,Z6188,Z1499,Z1499⟩,⟨(R Z2320 u61 61),(R Z6922 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3430,Z7638,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5481 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,(R Z6410 u28 28),Z1738,Z1738⟩,⟨(R Z2584 u58 58),(R Z7073 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3696,(R Z7844 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4801 u27 27) u91 91),Z87,Z87⟩,⟨(R u53 Z1030 53),Z5700,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1953,Z6734,Z1953,Z1953⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7309,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u80 80),Z4983,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1184,Z6022,Z1184,Z1184⟩,⟨Z2147,(R Z6842 u28 28),Z2147,Z2147⟩,⟨(R u63 Z3230 63),(R Z7508 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5286,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1600 u91 91),Z6252,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2365 62),Z6957,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,Z7702,Z3501,Z3501⟩⟩,⟨⟨Z770,Z5510,Z770,Z770⟩,⟨Z1759,Z6492,Z1759,Z1759⟩,⟨Z2612,Z7099,Z2612,Z2612⟩,Z3738⟩⟩,⟨⟨⟨Z267,Z4838,Z267,Z267⟩,⟨Z1088,(R (R Z5744 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7375,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 Z450 26),Z5010,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6068,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6870 u108 108),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3323,Z7536,Z3323,Z3323⟩⟩,⟨⟨Z632,(R (R Z5425 u27 27) u91 91),Z632,Z632⟩,⟨Z1643,(R Z6318 u80 80),Z1643,Z1643⟩,⟨Z2454,(R (R Z6997 u28 28) u108 108),Z2454,Z2454⟩,⟨Z3569,(R Z7754 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5563 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z6550 u28 28),Z1830,Z1830⟩,⟨Z2661,Z7146,Z2661,Z2661⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5615,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),Z6668,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u53 Z2720 53),(R (R Z7198 u80 80) u108 108),(R u53 Z2720 53),(R u53 Z2720 53)⟩⟩,⟨⟨(R u7 Z314 7),Z4924,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1124,(R (R Z5829 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2055 u56 56),(R Z6791 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7442 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,(R (R Z5212 u27 27) u91 91),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z6152,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2268,(R Z6897 u108 108),Z2268,Z2268⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5456 u27 27) u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1713,Z6370,Z1713,Z1713⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7049 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3656,(R Z7792 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z977 20),Z5664,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z6713,Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z7270,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5978,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7485 u80 80) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,Z5256,Z555,Z555⟩,⟨(R u126 Z1541 126),Z6204,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u110 110),(R Z6928 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3441,(R Z7651 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5486 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z6436 u108 108),Z1744,Z1744⟩,⟨Z2589,(R Z7081 u80 80),Z2589,Z2589⟩,Z3712⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4807 u27 27) u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1051,Z5711,Z1051,Z1051⟩,⟨Z1962,Z6740,Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R Z7328 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4988 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1199 20),Z6032,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2157 u58 58),(R Z6846 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7514,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z5295 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),Z6272,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u63 Z2404 63),(R Z6961 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3512,Z7710,Z3512,Z3512⟩⟩,⟨⟨Z775,(R (R Z5518 u56 56) u120 120),Z775,Z775⟩,⟨Z1763,Z6512,Z1763,Z1763⟩,⟨(R Z2634 u35 35),(R Z7114 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3754⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4846 u56 56) u120 120),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1098 u30 30),(R (R Z5765 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6765,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R Z7398 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5018 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6094,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6876,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3333,Z7559,Z3333,Z3333⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5432 u27 27) u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1656 u80 80),(R Z6332 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2463,Z7003,Z2463,Z2463⟩,⟨Z3593,(R (R Z7759 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5574 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R Z6568 u28 28),Z1834,Z1834⟩,⟨(R u20 Z2670 20),Z7158,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5630,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u53 Z1879 53),Z6680,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R Z7217 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u71 Z320 71),Z4930,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z5844 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2061,Z6801,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7451 u28 28) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨Z1484,Z6162,Z1484,Z1484⟩,⟨Z2304,Z6903,Z2304,Z2304⟩,⟨Z3413,(R Z7608 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1724,(R Z6386 u108 108),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R Z7808 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z5670,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1934,Z6718,Z1934,Z1934⟩,⟨(R u126 Z2818 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4969,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5988,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z7496,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z564,(R (R Z5265 u56 56) u120 120),Z564,Z564⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨Z2347,(R (R Z6936 u28 28) u80 80),Z2347,Z2347⟩,⟨Z3452,(R Z7689 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5492 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z6452,Z1751,Z1751⟩,⟨Z2598,Z7086,Z2598,Z2598⟩,Z3726⟩⟩,⟨⟨⟨Z185,Z4816,Z185,Z185⟩,⟨(R (R Z1072 u69 69) u117 117),Z5726,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z1971 u110 110),Z6747,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2946 57),(R Z7349 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4996,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z6042 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u58 58),(R Z6852 u108 108),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3306 126),Z7521,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,(R (R Z5304 u56 56) u120 120),Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6294 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6972 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3522,(R Z7728 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z780,Z5534,Z780,Z780⟩,⟨(R u99 Z1797 99),Z6524,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2646,Z7126,Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨Z289,Z4862,Z289,Z289⟩,⟨Z1105,(R (R Z5771 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6769 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2962 121),(R (R Z7407 u80 80) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,(R (R Z5033 u56 56) u120 120),Z470,Z470⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6112 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6884,Z2256,Z2256⟩,⟨Z3352,(R Z7578 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z652,(R (R Z5437 u27 27) u91 91),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z6340 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),Z7011,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,(R (R Z7764 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),Z5590,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z6588 u108 108),Z1838,Z1838⟩,⟨Z2680,Z7166,Z2680,Z2680⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5644 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1899,(R Z6690 u108 108),Z1899,Z1899⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7248 u28 28),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4952 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z6807,Z2074,Z2074⟩,⟨Z3115,(R (R Z7457 u80 80) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5232 u56 56) u120 120),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1495,(R Z6176 u80 80),Z1495,Z1495⟩,⟨Z2313,(R Z6913 u108 108),Z2313,Z2313⟩,⟨Z3424,Z7632,Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5467 u27 27) u91 91),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1732,Z6400,Z1732,Z1732⟩,⟨Z2573,Z7067,Z2573,Z2573⟩,⟨Z3689,(R Z7813 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5693,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1948,Z6729,Z1948,Z1948⟩,⟨(R u53 Z2837 53),(R (R Z7303 u80 80) u108 108),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R u71 Z364 71),Z4977,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z6008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6837,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7502 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z575,Z5271,Z575,Z575⟩,⟨(R u63 Z1563 63),(R Z6236 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2358 62),(R (R Z6942 u80 80) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R Z7694 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6476,Z1755,Z1755⟩,⟨Z2607,Z7094,Z2607,Z2607⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4823 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1076,(R (R Z5735 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z6751,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2950 121),(R Z7366 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5004,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6052,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),(R Z6859 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,(R (R Z7527 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5420 u27 27) u91 91),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1634,(R Z6308 u80 80),Z1634,Z1634⟩,⟨(R u107 Z2434 107),Z6983,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,(R Z7743 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z784,Z5544,Z784,Z784⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6534 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u99 Z2655 99),Z7137,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3776⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4877,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1113,Z5777,Z1113,Z1113⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6775 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z481,Z5040,Z481,Z481⟩,⟨(R (R Z1443 u90 90) u91 91),Z6122,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2260,Z6888,Z2260,Z2260⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R Z5443 u27 27) u91 91),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6352,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7023 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3616,Z7771,Z3616,Z3616⟩⟩,⟨⟨(R u26 Z869 26),Z5600,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u99 Z1848 99),Z6608,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2694,Z7176,Z2694,Z2694⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5611,Z897,Z897⟩,⟨Z1857,Z6656,Z1857,Z1857⟩,⟨(R (R Z2715 u84 84) u120 120),Z7185,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4895 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,Z5821,Z1119,Z1119⟩,⟨Z2052,(R (R Z6783 u28 28) u80 80),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7430 u80 80) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5209 u27 27) u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1458,Z6138,Z1458,Z1458⟩,⟨(R Z2265 u43 43),Z6893,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1703 65),(R Z6364 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7039,Z2507,Z2507⟩,⟨Z3633,(R Z7787 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z5657,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6708,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u53 Z2780 53) 62),(R Z7261 u108 108),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4958 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5972 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),(R Z6814 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7475 u80 80) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,Z5248,Z550,Z550⟩,⟨(R u126 Z1530 126),Z6192,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6923,Z2334,Z2334⟩,⟨Z3433,(R Z7639 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5482 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z6412 u28 28),Z1740,Z1740⟩,⟨(R Z2585 u58 58),(R Z7074 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3707,Z7846,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4802 u27 27) u91 91),Z141,Z141⟩,⟨(R u53 Z1032 53),(R (R Z5705 u56 56) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7316 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4984,Z387,Z387⟩,⟨(R u20 Z1187 20),Z6024,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2149,(R Z6843 u28 28),Z2149,Z2149⟩,⟨(R u63 Z3231 63),Z7510,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5289 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6256 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2367 62),Z6958,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,Z7703,Z3503,Z3503⟩⟩,⟨⟨Z771,Z5511,Z771,Z771⟩,⟨Z1760,(R Z6496 u28 28),Z1760,Z1760⟩,⟨Z2613,Z7102,Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4841,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1089,(R (R Z5750 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u7 Z1992 7),(R Z6760 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7384 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z452 26),Z5013,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6080,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6872,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3324,Z7544,Z3324,Z3324⟩⟩,⟨⟨Z635,(R (R Z5426 u27 27) u91 91),Z635,Z635⟩,⟨Z1650,(R Z6320 u80 80),Z1650,Z1650⟩,⟨Z2458,(R Z6999 u28 28),Z2458,Z2458⟩,⟨Z3570,(R (R Z7755 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z6552 u28 28),Z1831,Z1831⟩,⟨Z2666,Z7147,Z2666,Z2666⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z5625,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨(R u53 Z2722 53),Z7203,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u7 Z315 7),Z4925,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,Z5830,Z1125,Z1125⟩,⟨(R Z2056 u56 56),Z6793,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3071,(R (R Z7444 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z5214 u27 27) u91 91),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6154 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3388,(R Z7601 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R Z5457 u27 27) u91 91),Z683,Z683⟩,⟨Z1717,Z6380,Z1717,Z1717⟩,⟨(R u121 Z2535 121),Z7054,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,Z7803,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4736 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z980 20),Z5665,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1928,Z6714,Z1928,Z1928⟩,⟨(R u62 Z2792 62),(R Z7288 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4964 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5980,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7486 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,Z5258,Z557,Z557⟩,⟨(R u126 Z1542 126),Z6212,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u110 110),Z6930,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3443,(R Z7656 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5488 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6440,Z1746,Z1746⟩,⟨Z2590,Z7082,Z2590,Z2590⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R (R (R Z4810 u27 27) u56 56) u91 91) u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1054,(R (R Z5714 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7330,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u56 56),Z6036,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2159 u58 58),(R Z6847 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7517,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z5296,Z606,Z606⟩,⟨(R (R Z1605 u91 91) u127 127),Z6276,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2405,Z6962,Z2405,Z2405⟩,⟨Z3517,(R Z7719 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z777,Z5519,Z777,Z777⟩,⟨Z1764,Z6516,Z1764,Z1764⟩,⟨(R u99 Z2642 99),Z7120,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3756⟩⟩,⟨⟨⟨Z284,Z4853,Z284,Z284⟩,⟨(R Z1101 u30 30),Z5766,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6766,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2959 121),(R Z7400 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u26 Z460 26),Z5019,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6100,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,(R Z6879 u108 108),Z2253,Z2253⟩,⟨Z3337,(R Z7562 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5433 u27 27) u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1657 u80 80),(R (R Z6334 u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2467,Z7004,Z2467,Z2467⟩,⟨Z3595,(R Z7760 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5578 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,Z6572,Z1835,Z1835⟩,⟨Z2674,(R Z7159 u108 108),Z2674,Z2674⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z924 20),(R (R Z5635 u56 56) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u53 Z1885 53),Z6682,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z7227,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5850 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2067,(R Z6802 u108 108),Z2067,Z2067⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7453 u80 80),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z5220 u27 27) u91 91),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1485,Z6164,Z1485,Z1485⟩,⟨Z2306,Z6904,Z2306,Z2306⟩,⟨Z3415,(R Z7623 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5462 u27 27) u91 91),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1726,(R Z6388 u108 108),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z7060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7809,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4744,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),(R (R Z5684 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1937,Z6720,Z1937,Z1937⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7298 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4971,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5992 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6831,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7497 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z569 u28 28),Z5266,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1555,Z6228,Z1555,Z1555⟩,⟨(R u62 Z2351 62),(R Z6937 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z7691 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5494 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z6456 u28 28),Z1752,Z1752⟩,⟨Z2599,Z7087,Z2599,Z2599⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4818,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5729 u56 56) u120 120),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z1972 u110 110),Z6748,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),Z7351,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4999 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6044 u80 80),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2171,Z6854,Z2171,Z2171⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7522 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5310 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6296 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6973,Z2429,Z2429⟩,⟨Z3531,Z7732,Z3531,Z3531⟩⟩,⟨⟨Z781,(R (R Z5539 u56 56) u120 120),Z781,Z781⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6526,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2647 99),(R Z7132 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3762⟩⟩,⟨⟨⟨Z291,Z4863,Z291,Z291⟩,⟨Z1108,Z5772,Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7408 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z5034,Z473,Z473⟩,⟨Z1439,Z6114,Z1439,Z1439⟩,⟨Z2257,Z6885,Z2257,Z2257⟩,⟨Z3353,Z7579,Z3353,Z3353⟩⟩,⟨⟨Z653,(R (R Z5438 u27 27) u91 91),Z653,Z653⟩,⟨(R u1 Z1678 1),(R Z6342 u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2478 u64 64),(R Z7012 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R (R Z7765 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),Z5591,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1844,Z6592,Z1844,Z1844⟩,⟨(R u20 Z2681 20),(R Z7167 u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5650 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1902,(R Z6692 u108 108),Z1902,Z1902⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7252 u28 28),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4953 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5956,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z6808 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z7458 u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5239,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1496,Z6178,Z1496,Z1496⟩,⟨(R Z2316 u61 61),Z6915,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3425,(R Z7633 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R Z5468 u27 27) u91 91),Z705,Z705⟩,⟨Z1734,Z6404,Z1734,Z1734⟩,⟨Z2576,(R Z7068 u80 80),Z2576,Z2576⟩,⟨Z3690,Z7815,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5695 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1949,Z6731,Z1949,Z1949⟩,⟨(R u63 (R u53 Z2839 53) 63),(R Z7306 u80 80),(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4979,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z6012,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7503,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z580,Z5272,Z580,Z580⟩,⟨(R Z1574 u27 27),Z6240,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2360 62),(R Z6949 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R Z7695 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5501 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z6480 u108 108),Z1756,Z1756⟩,⟨Z2608,Z7096,Z2608,Z2608⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4828,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1077,Z5736,Z1077,Z1077⟩,⟨Z1977,Z6752,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7367,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6056,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6860,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3320,(R Z7528 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z628,(R (R Z5421 u27 27) u91 91),Z628,Z628⟩,⟨Z1637,(R (R Z6310 u28 28) u80 80),Z1637,Z1637⟩,⟨(R u107 Z2438 107),(R Z6988 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3564,(R (R Z7744 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z811,(R (R Z5548 u56 56) u120 120),Z811,Z811⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6536 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z7140,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4880 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,(R (R Z5780 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7414 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R (R Z5044 u56 56) u120 120),Z484,Z484⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6124,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2261,Z6889,Z2261,Z2261⟩,⟨Z3373,(R Z7589 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z659,(R (R Z5444 u27 27) u91 91),Z659,Z659⟩,⟨(R u65 Z1695 65),Z6356,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z7026,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3618,(R Z7772 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5601,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u99 Z1850 99),(R Z6614 u108 108),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2695,Z7177,Z2695,Z2695⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37632 ok37632)
