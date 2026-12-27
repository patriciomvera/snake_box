import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14829 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 7305676355290286866468) (lf 1204357) (lf 1204357)) (lf 855787295844155546) (lf 1859747) (lf 126457528238156)) (node (node (lf 1543675923) (lf 936856480538820676) (lf 1543675923) (lf 1543675923)) (lf 954875284611965060) (lf 2007253) (lf 134705744511064)) (node (lf 1279072873654468628) (lf 936861435992506508) (lf 3391829) (lf 8191291192222633558024)) (node (lf 12550758563) (lf 135254830104726) (lf 7822194192156302082076) (lf 8560054943508725055508))) (node (node (node (lf 11074183301) (lf 936838888352776228) (lf 11074183301) (lf 11074183301)) (lf 106115691405471) (lf 9076870068535266394310) (lf 7822284280641524072506)) (node (lf 117108257235091) (lf 57730333745223) (lf 2105589) (lf 7674539163777948139528)) (node (lf 14966579351) (lf 14966972615) (lf 3482023) (lf 127552744914956)) (node (lf 8707709976289488437388) (lf 52232909840411) (lf 8486421093999130017820) (lf 108861986488346))) (node (node (node (lf 9887652997286160605188) (lf 792726998811541546) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 869299194305118384) (lf 16644907208) (lf 8265096220299510841420)) (node (lf 1253401) (lf 110514274869385) (lf 3383707) (lf 8560027915313891016712)) (node (lf 11544076450) (lf 1008921229322158224) (lf 3506557) (lf 101164465717260)) (node (lf 1450033) (lf 6510321741) (lf 7084387488397454164012) (lf 96768163708966))) (node (node (node (lf 1695889) (lf 1044949475108126800) (lf 1695889) (lf 1695889)) (lf 1613893) (lf 16040911023) (lf 136354877866086)) (node (lf 10404368998033204142098) (lf 13758980291) (lf 3391803) (lf 7231979435594699227144)) (node (lf 7046832167) (lf 12544200349672429731908) (lf 8264979098121896673304) (lf 6125057704176870785044)) (node (lf 12886417560) (lf 53332690051161) (lf 136351925076026) (lf 13154058308)))) (node (node (node (node (lf 1597587) (lf 7010555471708161441828) (lf 1597587) (lf 1597587)) (lf 12685107373) (lf 1603340847951675428) (lf 126458065109076)) (node (node (lf 10403094675) (lf 8560289157077627813956) (lf 10403094675) (lf 10403094675)) (lf 13893181639) (lf 2039929) (lf 6493884492663606050824)) (node (lf 103364630364300) (lf 5436465223) (lf 3391835) (lf 81373255860236)) (node (lf 26941055131661) (lf 53332287332425) (lf 109961632350236) (lf 12349259798))) (node (node (node (lf 4899151881) (lf 7305703377987562766374) (lf 4899151881) (lf 4899151881)) (lf 105565935485086) (lf 1908841) (lf 8265096210403906191418)) (node (lf 117108257235077) (lf 57729796874309) (lf 2007229) (lf 96766150443016)) (node (lf 11208532131) (lf 53331750395977) (lf 3424633) (lf 738667310608580620)) (node (lf 7449468967) (lf 122610245066907) (lf 8486457122796149047324) (lf 6125057707475405668378))) (node (node (node (lf 112710479126669) (lf 1044928579018358826) (lf 112710479126669) (lf 112710479126669)) (lf 1153027620096901296) (lf 130857723248810) (lf 8486511192379956658252)) (node (lf 48929945329673) (lf 128107132035269) (lf 3211543) (lf 747672310840082440)) (node (lf 11544076420) (lf 1745107) (lf 3408255) (lf 6051207677487115059220)) (node (lf 105564995961004) (lf 6241755165) (lf 112161729380396) (lf 108863462883376))) (node (node (node (lf 113261375897744) (lf 882809986475393086) (lf 113261375897744) (lf 113261375897744)) (lf 97926090784102505085681668) (lf 2023669) (lf 1103472078591655956)) (node (lf 120407194837147) (lf 981897982156300482) (lf 3440961) (lf 7305793433487435923464)) (node (lf 7046733833) (lf 134154714497220) (lf 9150485864056349065240) (lf 7231862348601457147924)) (node (lf 136352328261784) (lf 1585320401323098192) (lf 119859653066816) (lf 127557308317776)))) (node (node (node (node (lf 4630618117) (lf 792723700276658212) (lf 4630618117) (lf 4630618117)) (lf 12684992669) (lf 135805726957799) (lf 1785946)) (node (node (lf 12013723795) (lf 8560226109981379395658) (lf 12013723795) (lf 12013723795)) (lf 1646665) (lf 206716307046488) (lf 6124985639985762959368)) (node (lf 2080595991) (lf 7449862223) (lf 3408225) (lf 6125012663782550487052)) (node (lf 97318390292621) (lf 48933972287513) (lf 123155772080156) (lf 6493992586751244533782))) (node (node (node (lf 110511187435657) (lf 1044936279760633894) (lf 110511187435657) (lf 110511187435657)) (lf 21475369008) (lf 8121032807) (lf 123158187999296)) (node (lf 954846693886673028) (lf 57729259970569) (lf 25636487262) (lf 6125057697579801018376)) (node (lf 11476983971) (lf 123709085573321) (lf 3539321) (lf 7305676342096147333132)) (node (lf 16040468655) (lf 122060489244826) (lf 9150593952646429409308) (lf 8560172040397571784730))) (node (node (node (lf 112711552966797) (lf 8560145030894435418160) (lf 112711552966797) (lf 112711552966797)) (lf 13624713411) (lf 1941613) (lf 119860995244116)) (node (lf 101715094446217) (lf 1044949476249747652) (lf 3244315) (lf 7305703361494888349704)) (node (lf 126455515504802) (lf 1794259) (lf 94568200896536) (lf 91269397528596)) (node (lf 483379) (lf 15101321435) (lf 9150593961442522431532) (lf 15570763880))) (node (node (node (lf 9731940489) (lf 8560226103384309628990) (lf 9731940489) (lf 9731940489)) (lf 117111747322053) (lf 2023651) (lf 16442933274)) (node (lf 120407194820755) (lf 100344827939109294114947140) (lf 3211591) (lf 8191237149027105013768)) (node (lf 102816082665643) (lf 14967005383) (lf 9150539907251877609496) (lf 8560027921910960783380)) (node (lf 1414164371814629402) (lf 17181712606) (lf 136352327729216) (lf 6494001601647080685604)))) (node (node (node (node (lf 13221568645) (lf 936849888569327652) (lf 13221568645) (lf 13221568645)) (lf 4362592315) (lf 128108608413863) (lf 1884262)) (node (node (lf 7748434236364146507923) (lf 1044957166320730200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 40136939708425) (lf 1153058410315284664) (lf 666607517547266056)) (node (lf 10671579287) (lf 16040730831) (lf 3424613) (lf 107761535320076)) (node (lf 8707709976289488486564) (lf 66526963769369) (lf 7084387479601361141788) (lf 90170288537626))) (node (node (node (lf 109961364447364) (lf 1044926379995103270) (lf 109961364447364) (lf 109961364447364)) (lf 141300197744825) (lf 136904835915977) (lf 9150539933640156676168)) (node (lf 1252017190694215698) (lf 57730333745161) (lf 17249018049) (lf 7231862342004387381256)) (node (lf 15235113123) (lf 123709085524113) (lf 3391869) (lf 7010555458514021908492)) (node (lf 12819226791) (lf 6241869909) (lf 116559775957036) (lf 96768029491236))) (node (node (node (lf 918828892453732493) (lf 107764488273988) (lf 918828892453732493) (lf 918828892453732493)) (lf 15235342531) (lf 1941677) (lf 126458065109076)) (node (lf 101165338624136) (lf 1486237360290619458) (lf 3260715) (lf 891813890416492552)) (node (lf 3288653861) (lf 14698569875) (lf 123155503644696) (lf 108861583835156)) (node (lf 4228177943) (lf 15101321375) (lf 119859250413626) (lf 122058542137406))) (node (node (node (lf 14026940553) (lf 891820484265033796) (lf 14026940553) (lf 14026940553)) (lf 7822338331541218279556) (lf 1859763) (lf 16443490398)) (node (lf 981871590655615122) (lf 130306155323589) (lf 3195211) (lf 8560181037701221892104)) (node (lf 12550774955) (lf 14966907031) (lf 123155503644696) (lf 7305658332095684329492)) (node (lf 105015911211163) (lf 1892579) (lf 136352864600136) (lf 747687704002871332))))) (node (node (node (node (node (lf 1335429) (lf 765702102512386084) (lf 1335429) (lf 1335429)) (lf 846779546229620890) (lf 1603340847951921220) (lf 1671244)) (node (node (lf 1812111379) (lf 8191291225207982391364) (lf 1812111379) (lf 1812111379)) (lf 1468216364308684866) (lf 16712130791) (lf 76974940848136)) (node (lf 86322065875085) (lf 1062963875027697804) (lf 3490133) (lf 8560226073697495678984)) (node (lf 837765199746654370) (lf 135254024700054) (lf 9150359765465805717532) (lf 7231916391796985692180))) (node (node (node (lf 13221666949) (lf 8560226089090658467876) (lf 13221666949) (lf 13221666949)) (lf 864796144299262110) (lf 9076870068535266394278) (lf 8265006138411358617658)) (node (lf 117108525670547) (lf 48933166964745) (lf 2105581) (lf 8559982879317617229832)) (node (lf 14966841503) (lf 16040714439) (lf 3252619) (lf 828752500785184780)) (node (lf 1433647) (lf 12765570287955625001034) (lf 112160655638556) (lf 114359544709146))) (node (node (node (lf 9887797121270329483268) (lf 8560081977201117233194) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1153027620231151800) (lf 16040681643) (lf 8486457149184428113996)) (node (lf 13745439023113) (lf 128107132035271) (lf 3227913) (lf 6494001586253917896712)) (node (lf 94569074278532) (lf 1008921229187940496) (lf 3539325) (lf 8560145011103226118156)) (node (lf 4362477613) (lf 6510321693) (lf 102266124582956) (lf 12349390886))) (node (node (node (lf 1433759) (lf 127555697705048) (lf 1433759) (lf 1433759)) (lf 5167980613) (lf 131407076245678) (lf 134699301928968)) (node (lf 10404369013426501148690) (lf 14698520779) (lf 3522875) (lf 7305766411889671651336)) (node (lf 7046750217) (lf 12544200349672429731860) (lf 7822320290746845429784) (lf 6272631656766815633428)) (node (lf 16644571321) (lf 53332690018385) (lf 109964048269376) (lf 114362497499206)))) (node (node (node (node (lf 1597603) (lf 7231916400593078714404) (lf 1597603) (lf 1597603)) (lf 12685107357) (lf 1892455) (lf 1736788)) (node (node (lf 12013707411) (lf 936857580050448454) (lf 12013707411) (lf 12013707411)) (lf 15503794375) (lf 206716307046488) (lf 5682263782215928414216)) (node (lf 846763051944411276) (lf 6376005711) (lf 3539291) (lf 6051207673089068548108)) (node (lf 24741897609229) (lf 66526963769429) (lf 112160655638556) (lf 10067050518))) (node (node (node (lf 9740205143287027277828) (lf 792724799788285990) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 105015844126878) (lf 8121032807) (lf 126456320278586)) (node (lf 117108525670533) (lf 44535120437257) (lf 1941693) (lf 12349145096)) (node (lf 11476967587) (lf 101553310987325458780586000) (lf 3449251) (lf 8560027917512914272268)) (node (lf 11879702699) (lf 122610245001371) (lf 116558702215196) (lf 8560027925209495666714))) (node (node (node (lf 112711552868493) (lf 936849889374634032) (lf 112711552868493) (lf 112711552868493)) (lf 4765294659) (lf 130857723052202) (lf 123158993305676)) (node (lf 84122774184073) (lf 114912455598217) (lf 3227927) (lf 8560036922513145774088)) (node (lf 1368103) (lf 14698586323) (lf 3441023) (lf 84672327663636)) (node (lf 97318457409680) (lf 1826911) (lf 116559775957036) (lf 12752191550))) (node (node (node (lf 1140957193) (lf 8560172060188781084734) (lf 1140957193) (lf 1140957193)) (lf 112713432342723) (lf 2007267) (lf 1103475377126588436)) (node (lf 102814874558611) (lf 1679437) (lf 3522881) (lf 7453367386077380771848)) (node (lf 7046832137) (lf 134154714497172) (lf 112160387203096) (lf 7305649324896429572116)) (node (lf 1531963) (lf 141302345490641) (lf 123158187999296) (lf 15570108504)))) (node (node (node (node (lf 9463472261) (lf 8560081973902582349860) (lf 9463472261) (lf 9463472261)) (lf 864795044787617948) (lf 131407277777095) (lf 126458870415456)) (node (node (lf 14161207443) (lf 1044949469739286608) (lf 14161207443) (lf 14161207443)) (lf 44535120453701) (lf 141303956299961) (lf 6272559592575707807752)) (node (lf 4228112411) (lf 14027448523) (lf 3490145) (lf 90169349013516)) (node (lf 130303739125925) (lf 66526426865689) (lf 126454307012636) (lf 828752501456273430))) (node (node (node (lf 83572548509828) (lf 8560145025396877279270) (lf 83572548509828) (lf 83572548509828)) (lf 106115691421881) (lf 8121032777) (lf 112163608428616)) (node (lf 954848892909928580) (lf 57730333810761) (lf 25636487230) (lf 6272631650169745866760)) (node (lf 12013854883) (lf 123709085556937) (lf 3187075) (lf 765688908372852748)) (node (lf 11745452199) (lf 122060489179290) (lf 102266124582956) (lf 8560226083593100328986))) (node (node (node (lf 774704907479523460) (lf 1044931877553242160) (lf 774704907479523460) (lf 774704907479523460)) (lf 14161584323) (lf 893005) (lf 8486511196778003169364)) (node (lf 84122707067016) (lf 936859236700815496) (lf 3277083) (lf 792708307113869320)) (node (lf 15436406946) (lf 1728707) (lf 94568200896536) (lf 12349243412)) (node (lf 12550824099) (lf 123710025195727) (lf 105565599039546) (lf 107764890763326))) (node (node (node (lf 11879456909) (lf 1044939574134636606) (lf 11879456909) (lf 11879456909)) (lf 112713432342661) (lf 2023635) (lf 2007224)) (node (lf 120409073901723) (lf 114912724082885) (lf 3227975) (lf 8560172030501967134728)) (node (lf 11745468587) (lf 14967005335) (lf 8486484142194890063896) (lf 6494001592850987663380)) (node (lf 103916399648923) (lf 17181712592) (lf 116561655005256) (lf 828753601907441700)))) (node (node (node (node (lf 10000375941) (lf 101166076330020) (lf 10000375941) (lf 10000375941)) (lf 532543) (lf 127008828350631) (lf 2031736)) (node (node (lf 1220629) (lf 1071984262045827160) (lf 1220629) (lf 1220629)) (lf 48933703852103) (lf 1121531563521933496) (lf 82472499068936)) (node (lf 12819095707) (lf 13893198023) (lf 3457381) (lf 108861046964236)) (node (lf 8707655931444491223180) (lf 66526426767385) (lf 102265050841116) (lf 91269800181786))) (node (node (node (lf 109961364504713) (lf 828759099868315690) (lf 109961364504713) (lf 109961364504713)) (lf 141300197744817) (lf 136355080093896) (lf 9150593976835685220424)) (node (lf 10268893331) (lf 99135754527527676485877828) (lf 17248821441) (lf 7305649318299359805448)) (node (lf 8338730055520019054755) (lf 1008921229322191048) (lf 3416479) (lf 7305703363693911605260)) (node (lf 16040452263) (lf 6241869901) (lf 123156845821996) (lf 108862657576996))) (node (node (node (lf 1216014783430770704) (lf 1044942878038360132) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 14161633475) (lf 15906480301) (lf 123159932829786)) (node (lf 1269787) (lf 120410416455883) (lf 3424567) (lf 936849886690279432)) (node (lf 2617548809) (lf 46734814781461) (lf 1245208) (lf 114359142055956)) (node (lf 170428463464486) (lf 14967070927) (lf 123157785346106) (lf 127556100358206))) (node (node (node (lf 14027202705) (lf 8560181070686570725444) (lf 14027202705) (lf 14027202705)) (lf 918844288368394372) (lf 1728691) (lf 16443572328)) (node (lf 981886983952621714) (lf 114912724033677) (lf 3391821) (lf 7674755336560062316552)) (node (lf 102816082649251) (lf 16577716375) (lf 9150593950447406153752) (lf 7674593213570546450452)) (node (lf 102816351084699) (lf 15504007363) (lf 116561923440716) (lf 8560036937906308562980))))) (node (node (node (node (node (lf 1597573) (lf 8560054952304818077732) (lf 1597573) (lf 1597573)) (lf 855786745484361882) (lf 1603340847951921188) (lf 119860995244116)) (node (node (lf 1812127763) (lf 8560226106682844512324) (lf 1812127763) (lf 1812127763)) (lf 1468229558850871362) (lf 2040055) (lf 6051162634893771505672)) (node (lf 86321998758028) (lf 1062962225558880396) (lf 3227993) (lf 1044909887320686600)) (node (lf 1417261) (lf 135254830006422) (lf 102265050841116) (lf 1044936278552674324))) (node (node (node (lf 13221798021) (lf 1044925280483475492) (lf 13221798021) (lf 13221798021)) (lf 105565935583406) (lf 9076843046387410583718) (lf 105565599039546)) (node (lf 86321931657349) (lf 57729259986953) (lf 2105533) (lf 90169080578056)) (node (lf 1335331) (lf 16040845519) (lf 3375481) (lf 7010501415318493364236)) (node (lf 4228259887) (lf 12765570287955625000986) (lf 9150503880653881835548) (lf 10335485978))) (node (node (node (lf 112709673787525) (lf 101166478983210) (lf 112709673787525) (lf 112709673787525)) (lf 1153027620231151792) (lf 15235375275) (lf 116561923440716)) (node (lf 48929945346069) (lf 114912455614601) (lf 3244301) (lf 828753600028393480)) (node (lf 11074289796) (lf 1728595) (lf 3359103) (lf 1044912086343942156)) (node (lf 106114751783085) (lf 6241820749) (lf 105564659515436) (lf 108862791794726))) (node (node (node (lf 1695903) (lf 7305793463174249873470) (lf 1695903) (lf 1695903)) (lf 5704851525) (lf 811091) (lf 16442818572)) (node (lf 87421711769747) (lf 14698537163) (lf 3375425) (lf 7674701293364533772296)) (node (lf 3288637449) (lf 12544200349672429617172) (lf 8265042148516679974936) (lf 6493992585651732906004)) (node (lf 136352328261784) (lf 12986944728738600517712) (lf 112163071557696) (lf 13288276038)))) (node (node (node (node (lf 106663500726404) (lf 7305703376888051138596) (lf 106663500726404) (lf 106663500726404)) (lf 12953559213) (lf 131407277777123) (lf 136353669906516)) (node (node (lf 14161191059) (lf 8560226107782356140102) (lf 14161191059) (lf 14161191059)) (lf 15503777987) (lf 25233924200) (lf 81372987424776)) (node (lf 103364630315148) (lf 7449747535) (lf 3211615) (lf 6272568601973985820684)) (node (lf 26941055082509) (lf 53332287332377) (lf 116558702215196) (lf 127553416003606))) (node (node (node (lf 84122371432581) (lf 8560081975002093977638) (lf 84122371432581) (lf 84122371432581)) (lf 175926223028272) (lf 7047274569) (lf 112163071557696)) (node (lf 702645114753925252) (lf 57730333745221) (lf 140753864851644) (lf 9127526408)) (node (lf 12013838499) (lf 12396576851988690042896) (lf 3473785) (lf 828755799320117260)) (node (lf 11879702695) (lf 120410684874907) (lf 9150539909450900865052) (lf 6272640667264605274138))) (node (node (node (lf 112710479093893) (lf 101166881636400) (lf 112710479093893) (lf 112710479093893)) (lf 5033746499) (lf 129757540335786) (lf 9150593979034708475980)) (node (lf 101715094462613) (lf 128106595131529) (lf 3277079) (lf 6494019600652427411464)) (node (lf 843815) (lf 14295916739) (lf 3539327) (lf 6051225691885624573972)) (node (lf 105564995960976) (lf 6510338139) (lf 9150539918246993887276) (lf 13960151120))) (node (node (node (lf 5435957261) (lf 891817185730150462) (lf 5435957261) (lf 5435957261)) (lf 117111478853827) (lf 2007251) (lf 1103489670777962516)) (node (lf 120407060603027) (lf 42336231399437) (lf 3547567) (lf 7674728314962298044424)) (node (lf 1400875) (lf 1098995421161226388) (lf 8265096191712208519192) (lf 7674584206371291693076)) (node (lf 34638576050203) (lf 140752589668560) (lf 126456722931776) (lf 127558247841886)))) (node (node (node (node (lf 10000343173) (lf 855785095276511268) (lf 10000343173) (lf 10000343173)) (lf 1564735) (lf 131407277777063) (lf 1835104)) (node (node (lf 12013756563) (lf 8560289163674697580624) (lf 12013756563) (lf 12013756563)) (lf 48933166964805) (lf 141303956185273) (lf 6493920521460625080328)) (node (lf 6375596055) (lf 14027448519) (lf 3514795) (lf 91268860657676)) (node (lf 97318390243469) (lf 66526963769417) (lf 1277980) (lf 6494019608349008805910))) (node (node (node (lf 900803498022609028) (lf 882796792335859750) (lf 900803498022609028) (lf 900803498022609028)) (lf 106115691421873) (lf 991337) (lf 8265096218100487585864)) (node (lf 954848893111279748) (lf 48933703852041) (lf 25636356158) (lf 6493992579054663139336)) (node (lf 15235080355) (lf 114912724066449) (lf 3219847) (lf 8560054939110678544396)) (node (lf 12819226795) (lf 120410617757850) (lf 105564659515436) (lf 1044919782925336602))) (node (node (node (lf 918820095555379332) (lf 1044939579503476798) (lf 918820095555379332) (lf 918820095555379332)) (lf 15235326147) (lf 892973) (lf 123159530176596)) (node (lf 101165338640532) (lf 1044945627757707400) (lf 3391773) (lf 8560081958509419560968)) (node (lf 15436464295) (lf 1728659) (lf 109961363914776) (lf 104463537258516)) (node (lf 12550824083) (lf 123710025195679) (lf 112162668904506) (lf 114361960628286))) (node (node (node (lf 14026940557) (lf 8781695118660283990078) (lf 14026940557) (lf 14026940557)) (lf 117111747289221) (lf 2023603) (lf 16443375696)) (node (lf 120409073868947) (lf 130306155323595) (lf 3260743) (lf 7674737322161552801800)) (node (lf 102815948431523) (lf 14161600663) (lf 119856968712216) (lf 7010510426915794632724)) (node (lf 105015911276715) (lf 1859683) (lf 123158724870216) (lf 7305658340891777351716)))) (node (node (node (node (lf 11074117765) (lf 1044936279626416164) (lf 11074117765) (lf 11074117765)) (lf 516155) (lf 131407143297191) (lf 7379562422871689527354)) (node (lf 46731190542357) (lf 57729796874311) (lf 893021) (lf 84671522357256)) (node (lf 14966579355) (lf 14966972619) (lf 3506533) (lf 114358605185036)) (node (lf 8707709976289488486540) (lf 12691792317210304249880) (lf 7822338307344378200092) (lf 104463939911706))) (node (node (node (lf 1155085) (lf 7010555475006696325162) (lf 1155085) (lf 1155085)) (lf 106115557171377) (lf 16644907238) (lf 126457259802696)) (node (lf 10671562903) (lf 114912455614661) (lf 141303889002688) (lf 7674584199774221926408)) (node (lf 1351717) (lf 941365585509941392) (lf 3441021) (lf 792710506137124876)) (node (lf 16040583343) (lf 6241869853) (lf 126455380754476) (lf 114360215797796))) (node (node (node (lf 1302673) (lf 108863999901766) (lf 1302673) (lf 1302673)) (lf 15235375299) (lf 1957999) (lf 126458870415456)) (node (lf 50031738724379) (lf 13893214411) (lf 3522871) (lf 101164197281800)) (node (lf 7046750245) (lf 51133264076869) (lf 7084387477402337886232) (lf 9932832788)) (node (lf 170428463366166) (lf 14967070879) (lf 126456320278586) (lf 108864805060676))) (node (node (node (lf 936845489248239752) (lf 7674755369545411149892) (lf 936845489248239752) (lf 936845489248239752)) (lf 954873085387358340) (lf 1108019663920054450) (lf 134701180977188)) (node (lf 1286173) (lf 130306155323533) (lf 3178833) (lf 8560199052099731406856)) (node (lf 11745452195) (lf 135254830104774) (lf 94568469331996) (lf 7231889370199221420052)) (node (lf 855787295844221098) (lf 15504007331) (lf 119860458373196) (lf 828755800930730020))))) (node (node (node (node (node (lf 1335443) (lf 828759099465662500) (lf 1335443) (lf 1335443)) (lf 12953559227) (lf 1603340847549022244) (lf 123159530176596)) (node (node (lf 10134659219) (lf 1044942872669519940) (lf 10134659219) (lf 10134659219)) (lf 13490512067) (lf 2023655) (lf 6272523563778688778248)) (node (lf 103364630364308) (lf 1062963875027648652) (lf 3359067) (lf 8560289124092278980616)) (node (lf 26941055131685) (lf 1108007568218308758) (lf 105563585773596) (lf 1044916484390453268))) (node (node (node (lf 7231862348606289805445) (lf 828759099599880230) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 105565935583390) (lf 9076870067985174806694) (lf 9150449853951027707962)) (node (lf 117108525703317) (lf 48933703852101) (lf 2007277) (lf 91268592222216)) (node (lf 2886000675) (lf 1712209) (lf 3408249) (lf 7305649320498383061004)) (node (lf 4228243499) (lf 12765561280206010400794) (lf 8265096193911231774748) (lf 127553684439066))) (node (node (node (lf 95118293082253) (lf 8560172049193664806954) (lf 95118293082253) (lf 95118293082253)) (lf 1153027620231119024) (lf 130857723248842) (lf 9150539935839179931724)) (node (lf 48929945346057) (lf 128106595147913) (lf 3162383) (lf 7305658325498614562824)) (node (lf 94569074278532) (lf 6107603027) (lf 3383707) (lf 82473304375316)) (node (lf 106114751766673) (lf 6241820701) (lf 9150485875051465343020) (lf 127554489745446))) (node (node (node (lf 1695919) (lf 7674728344649111994430) (lf 1695919) (lf 1695919)) (lf 5704884293) (lf 679987) (lf 134699570364428)) (node (lf 102815008792731) (lf 14698504387) (lf 3408193) (lf 855758701897170952)) (node (lf 7046832165) (lf 117112149942421) (lf 109961363914776) (lf 7010501419716539875348)) (node (lf 16644513944) (lf 1585320401457348696) (lf 116561118134336) (lf 13959364688)))) (node (node (node (node (lf 872488965) (lf 7674638258362913259556) (lf 872488965) (lf 872488965)) (lf 12953559197) (lf 128108608643271) (lf 123159932829786)) (node (node (lf 10403111059) (lf 1044943972181147718) (lf 10403111059) (lf 10403111059)) (lf 1035941177416278210) (lf 25233924184) (lf 6051198663690790535176)) (node (lf 1302559) (lf 5302214727) (lf 3244383) (lf 6493929530858903093260)) (node (lf 97318390292645) (lf 66526426865737) (lf 119857237147676) (lf 6272631657866327261206))) (node (node (node (lf 110511187370117) (lf 936849888703545382) (lf 110511187370117) (lf 110511187370117)) (lf 21475369022) (lf 860263) (lf 116561118134336)) (node (lf 954848893111279762) (lf 48933166948361) (lf 7449862207) (lf 127552476479496)) (node (lf 15235063971) (lf 114912858317001) (lf 3506553) (lf 7010528436916257636364)) (node (lf 12819243183) (lf 122060489244874) (lf 123155772080156) (lf 7674728324857902694426))) (node (node (node (lf 112711552835717) (lf 1044936280431722544) (lf 112711552835717) (lf 112711552835717)) (lf 13356277955) (lf 130857051963562) (lf 136353133035596)) (node (lf 101715094462601) (lf 128107132035209) (lf 3195163) (lf 828759097586614280)) (node (lf 11678310562) (lf 14295916691) (lf 8486204919017992585240) (lf 90169885884436)) (node (lf 105564995944592) (lf 12913153249393756454942) (lf 123156845821996) (lf 1507416))) (node (node (node (lf 5436219409) (lf 936853182003937342) (lf 5436219409) (lf 5436219409)) (lf 117111747289283) (lf 2007219) (lf 1103492969312894996)) (node (lf 120409073885339) (lf 44535388872717) (lf 3195205) (lf 882780299661443080)) (node (lf 1342104577880973346) (lf 134154714382484) (lf 116558433779736) (lf 738671708655091732)) (node (lf 1414164371814629418) (lf 15101313232) (lf 1572928) (lf 130857453863016)))) (node (node (node (node (lf 11074084997) (lf 891813892295540772) (lf 11074084997) (lf 11074084997)) (lf 4362592315) (lf 135805324288199) (lf 136354475212896)) (node (node (lf 14161240211) (lf 8781695128555888640080) (lf 14161240211) (lf 14161240211)) (lf 57729259987013) (lf 1153058410315284712) (lf 7010429355525432049672)) (node (lf 6375858207) (lf 14966989007) (lf 3391845) (lf 104463000387596)) (node (lf 6936768500368374268044) (lf 53332287234073) (lf 136349911810076) (lf 1044917583902081046))) (node (node (node (lf 109960827576452) (lf 936839987864404006) (lf 109960827576452) (lf 109960827576452)) (lf 106115691389105) (lf 860233) (lf 116561655005256)) (node (lf 1237015) (lf 57729796874249) (lf 17249018081) (lf 828752500516749320)) (node (lf 12013887651) (lf 123709085556881) (lf 3375485) (lf 828759097855049740)) (node (lf 16040452267) (lf 6510321755) (lf 112161729380396) (lf 91270471270436))) (node (node (node (lf 918828891648401540) (lf 891820490707484740) (lf 918828891648401540) (lf 918828891648401540)) (lf 13624729795) (lf 1941709) (lf 9150593983432754987092)) (node (lf 101165338640520) (lf 1663051) (lf 3195179) (lf 882806691161735176)) (node (lf 126455515504802) (lf 14698569923) (lf 116558433779736) (lf 107762072190996)) (node (lf 102266595197074) (lf 15101321423) (lf 116560715481146) (lf 12751405118))) (node (node (node (lf 11879456905) (lf 7674737355146901635140) (lf 11879456905) (lf 11879456905)) (lf 954875284611965122) (lf 1859795) (lf 2007128)) (node (lf 837756402579759250) (lf 112713566560397) (lf 3457353) (lf 891787498916200456)) (node (lf 11611234467) (lf 16577716423) (lf 8486511163792654336024) (lf 7231871355800711905300)) (node (lf 105015911276699) (lf 843875) (lf 1638472) (lf 7674593222366639472676)))) (node (node (node (node (lf 13221601413) (lf 8560145024297365651492) (lf 13221601413) (lf 13221601413)) (lf 106115691405487) (lf 135805189808295) (lf 7527136375461634375738)) (node (lf 86321931657363) (lf 44535120453641) (lf 25502253148) (lf 7231817306008113594376)) (node (lf 12819095703) (lf 16040714443) (lf 3285391) (lf 9395961868)) (node (lf 8707709974640019669132) (lf 1794139) (lf 8265060165114212745244) (lf 107762474844186))) (node (node (node (lf 42334217805837) (lf 7305703380186586021930) (lf 42334217805837) (lf 42334217805837)) (lf 141300197695665) (lf 15638249672) (lf 136352864600136)) (node (lf 86871620378770) (lf 128106595147973) (lf 3547567) (lf 738665111585325064)) (node (lf 368677) (lf 1008921229322190992) (lf 3473789) (lf 8560081960708442816524)) (node (lf 8781505959783715651750) (lf 6510321749) (lf 1409068) (lf 127554355527716))) (node (node (node (lf 1433745) (lf 1044943977549987910) (lf 1433745) (lf 1433745)) (lf 8338874188302428700867) (lf 16040911055) (lf 136354475212896)) (node (lf 10404224882845128286226) (lf 120410282221763) (lf 3359035) (lf 1044936277747367944)) (node (lf 3288653833) (lf 48933972254741) (lf 7822257240352062128152) (lf 127553281785876)) (node (lf 136902151184537) (lf 1008928926708908190) (lf 1523770) (lf 114362363281476))) (node (node (node (lf 1204243) (lf 8560199085085080240196) (lf 1204243) (lf 1204243)) (lf 954875284410613892) (lf 2040053) (lf 134705745166440)) (node (lf 15944730714125) (lf 1062963875027697860) (lf 3244369) (lf 936823495189987336)) (node (lf 12550791339) (lf 122059885166742) (lf 7527046286976412385308) (lf 7674611227969055965204)) (node (lf 855787295844221082) (lf 1859779) (lf 123158993305676) (lf 7010528450110397169700))))))
set_option maxRecDepth 524288 in
private def p14829 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5401c435b88ca0d6c203498f85c60c124c6c21108b601440ce4935800224d24c5c21b045d24ae1ca83c311fd1cb60c6872c922f04fc204480983ae11f23cec33307e51d56243892a8e73087445247258316061c39c47178e4a06244044363868e0d8a206c40d08f9130e3ce875501fe1c5a25fc4bf0a6100ae007802b0986245a4c4c20f0211261e1078242930b12ac0844983890a126238fc54106c113e624284b909310c3e07f871e85b3128409bc137027211f2142c96f04220152126c30f049a0a1427c82d8927f093c49f49818356072a31ec4330c7922b6456848c84b30d4c1bb825908f925fe227845705d1172e01080b089a310740a8447388e60e7622b844886bf0d7c1ce44cb86be172a088c0250289037e04080ff0222132c26880de92fb071c106845b0096067212bc06700c205440018036839f0c6c12b41c9839e017c0e4497b914612d24bcc051021925de21a861a91af092446b83f292eb0fdc2024973897212b205ac08901ed02be05a8001015d09c61a5827092e306d4114428186960da212bc257051d09de13b8005050125be03a80568a83140c2a0496d86960daa4b5c5010a2e100c232836092d30d241b5494b85c6252a4b3c2e3075d259607783b092c70984201496186a20ec2488c911045d257e053836a92bb05e422449099212122a4adc17903f923fe484848e83f306d40fc88fe92b3238c0344957804205124aac3f9088d0f6e1ed8351075d254e08c808f01ed254622d8304929f0ea444f494d8232033405f494b86a20f441d7404380da004417780429293019c19e494780ba072a26cc40109b1251603180be92870c54147494186920da20e6c07b039924fe15f828e847b08f4256493d810e0334056493b824202fa491c457089908ee11d84ac91bb088403448d7835e048c49148c982462322467c34904e123361258282919306f446648bf80f223222a1c00b028908e611c84ac865b002c13d405b80b60cb229dc1bd08c5066e19188be8173021c05f40858222021405c4197833612ac0cb453988ae12b229ac07505f6015a299c24f04f914ae22c819c8997132c05c449f893e0956275822e84a70954129847c86ff06f4114408381fe020c0d3424786fe0e020d3c1a7048d148e23f88d68a4310a446e44f5856a13d228ac47f119d136e29584da8a0b14ec29c44fb8a7613ea26ac53b09a913b6291850480b714cc02d44eb89da13aa271c4ed09c5144e28a85128a07145428144f78a4213da28dc5210a3513be29a84ee893f150c24f45418a82127a29cc539093d14fe29f849e8a7b14f424f403380e2004c01948ef890623ba479c48511e5232e23f88ca917301e445c449788fe125a1b5c48106d50dbe240836e86d312041b4436d89020db224dc47f0935126623f8498918b005c46244d987fe0032123c11303da037c123816e89a70f7c1a883b4848f13642694241848e12941204939833e24de03981cc926b002413f4933823a248a498c11d070124be0d681ca925b04a40a1492b85160e0a494c321084d249e03b8003124b0b1c01b492380f60c5c03445998436166227cc4f10a6a13e2490c1ab00d1247e0d7822a923b01cc48dc1ad00d1246603080670395245e007804289fb01840e6432d89fa0cb2263c05d00c6072a02dc4c700b5245602e80630399244e095819c91f7021c47e404180d6010401584c38986131228fc54909c314ec27044d98a3e13620cac073032a23ea488c52909d1243e1ef8321070524360d6814e92171234484c49f0a4e14ec29c4509835a14da272c53b0a11137e27284de8a5314ac29445018a761402483c42b115d24160e8821d03e1240e18c806892030c941ef48ff823608aa47ec11f017d130e29184c28a8f151c26f44c1898212d247dc01d00a5135e29a84d691f3004c00a810a89e7148c27948f7862601a2265c5230995239e09488e691eb06e40a744cf858e033c1c141498a6a133a0a0c141000605222a2c08f01f514de094814e89bb12cc451848a8597006416544c18a8a130429b849e844f01dc0e54225844e018c1124271890209c41b444bf897e1372479c481093123c6099813508f9238e10788e291df11fc21c849691db0f0c1f348eb80920c1a474c12f0019239e00e814289cb1304272822e91cb12041a480a706d5238e024810891c311ac459434388ae0b8c17f433b867601841a148df825a04ac101447384ae11ca46ec8dd0dfe0a7437b48dd89ea1c0c15086f491b7082410148d980ba01841ef48d7890a126a46ac20d095913d6159829b0df1133627a851f0999234e1478417881e105c23e48d18812146624f85190a5614f2097c12d025e11f21bfc48706fe0c6c14748cf890a125a466c32500d1232e241849a91930b3c01b48c7862e0d02462c077006d230e0d8846288e70c6c1744385870a11cc1bf43eb87d612b2460c4bb095922f612888bc917f093c14748b9862a22e2165c079059600da162c315058a0a3a45ec2f311770c4c17448b9858a0d0245bc49f045a14e429d84e6916b084425648b3841e12b2283c3a3093e141c2a38536916304c40c148af891a1014456c5270a2f14ec28b48ab88da116c25648a9876e0e92453c331067201a2452c48d0966228e29288a18a8e151244fc09701f10d3e1a6834f001922760e8821703dd055e09881b302ad) (q (ReplayFast.packedGroup 6 0x1cbc0c687fe8e7b03ec0844733824607fa394c72910821cf40c588108e531ca40c3818d0e651ca63948189100529761df83e8948b03b45224a5b835606c42244a598356060a52bc119011e02fa4d8c11b01f5226e128800c8f171e2c3ae455f8716157a3c5c78b0d5b030c356425b84b60ba244cc321051d03960728106845f08641174873852e1bda367c0e90761189e10d86268c6b18d435b89b10fe518ee09183848ba3213440d8187108914d600f85348b8f171c2e883890b9918d652b86ce8acb226c43984af1131158e2b28563073218d22b2c3930716159231cc84910e607b43da4627843a189a2b4c63b0ad218e432b4a5782ca05643624a5583c6218a529c34f001a028c1b54a5187962722527c05106051b3e41389b10d9d29360eb82529497008c0584621843a1882524c0e90769192e045808d08f9097e1a9825e87cb192c1f24a47808e04224cac069008e2652522c3590761290e3018a41865217da4e4c9c9096128fe1ec83ee91bb087c46e4a3d88b2119251dc211008e071c0ce42f585ea12b251cc487084528de1c1893b06f910ae2158618946b11044314a3381de0ed2518c05f00ba08a2517c42d0cc128b613f82d0845b086c1164a2b89760fca21bc263086e20a2514c48708fa13be1fd84ee944f09bc1b64a258716182a511c35307f627e2281c50313a928861cc856e8c67099c1328632943f01340864a1d81b6041a1dbc3bf076d27c60668106865f0cbc4f84a1b84c22502487c90f070118e61cb863894330e442fa4971803e042a328c20312e207fa1dbc3b70ca10f961f286548c970f041df85fa87cb0f143254327864e0f2c1f24a17851609a231dc63b0ad128561c5838f072615924c8c9d50c2118ee1c683910c7517e624383df06e20c94213457b838608b22b8c5710bf2185c1c4860c8ae315c44c883950be515c62fa838f0c0d15a62bd8569071215c2509ca0d03f905ee09d817b00d128461ca8554941f28340ff47d98fb20f8c3ea4a0d83a607540064a0b821a01c40694a09860a01d41a043a781b60e9a278c00d03a613c2080c3c30201281e0398052940b013413a83068c1f28142c883bd0c1d28161db83c30b1d20be19483e48db720bc0af86da85430acc15682a110ed280e23c81fc94030d2c1b4896d04a22436011827a8bff24342ff83c90b2124361e083c30b1522de0e188b6920f11542824361871209941b0464184ce25aa2d3c0031219167e1fb89068b3b167c320859d0782169a320c3c3079219022cfc3c5077e0f1c2cf49ff803a01524fec5ad0792191a4fdc21b093d1506215848c8a33114c39243658a820d9226ac4d509cd101628c8404809f013c0ce49f9890e11f24fbc34f06d20dac12880a3001927d621985f693e7002400280b093e30cd403449ef88fe12dc25644b3843612ca4f6c48706f9147624384268a07140c28e49c99392152a27ac0bf070d0ea600681d506ab0d5423e406f875213d202dc06f00b527ae002814493d3071c0d0497388fe25ca4f3c025060d279619a89e384e60c1a4e4c5290919271e293848a8cf30b0c213843c8cef19dc1f1867893230e241c585f88e4b10ac4c847178e4a1c5a290c3270a41092e22c824a93730a944dc463d938e2722020c42b0c79003e007804093c304cc0a9431d823a0c72497c077125d13460dd84d093bf086c25a49dd82460dfa142c07505092536047894c924b01dc4924097823a025a4edc4b713052666009899893b3077c27c494f823a253a458c1b31161273e07783b2938b0c940db8068937710bc09f845512e906b60d681549353001c000814492ff25a413e47f58252054a3d2c97f0891016603a80588b03048c1ef457f804202ca187c30f0f49148614f89d087530ea429044f587521c0c27a8704875327144dd4097812e0ea227fc57f04ce1602279c34b076102d608e80b489e311f412984ef87fa0032262c22b0452081c101441388262692210c7f502be273a18ec31d07560f7a195c45707fe0b842234283827e15f2134c4870841092e0bc819880db007c0294011854e0bbc008806d0612092c4d484f109e613bc27f8269071a0caa021c24b0612010c26284f30505275e229840293230fdc4c8848c93ab0ee41a3836081f3043407c49d3896e0fca4e8c9d105560ac444649d190ee0adc43d49cf82b620324dcc29d137108f611f823c939b0a8415686e8939712ec1f849c9939221e415c887a93930abc158888e938f0a6415282a3110d2716151829f054a224a4e1c97b0919270637c82950de526fe0ac86a6937b0ee41b149bb93760ad415b888e9377222c15c888c93730a5c37646d588ee11c41c146cb8daa1b2a42fc3f708051e86151885e8e371e8407f871a936f0b8c223491788b60144183469d843212d2341c68d0d0603fc34e482988aa245a3fac7f502ca20a2369c15902b61b4a4dac34907051b560ac86d492f308444bc49b3840e09124d8c15f02b6201a4d7c003029d26b604a808b020d26ae0fb81d69353092c14a8282934f004c0388034934b0c8c14749a385ee268612882e887530ea407d499f91e2053a4cec20b095909761a9825d08f9266e128802300190b6e16d83da933301c401b4911922212424cbc8a707d926561088109021a022407d499381b607c24c8c5270a2e100a46ac2070959119625d88d4880f) (ReplayFast.packedGroup 6 0xe12481c44d033e0c7c4d14041808210cc51747c187aa1b3a3dcc457136d060e0058183036e0caa354c38b12111a9635287b90d52056c3e047b982ca26fa352c7b90d4a057c3db48db802e00e23bec45902f208240cf473f84ce275a39ac353051a0e0a002c009000a02b204ec60b013a1652395c77d0e7e1cac0c38734919b0ccc18348438976261a37bc29f05561bda418c45b0679204e22c8179089920164c7826f0f23003420081810caf0b8c49145ad8b5a0f1c1e1865680a70c1403a80528f13116c527455d843608742ae4783841e09123bec77d1086062c409477d831a06244024041808218fa3a3c463063e1132387c20b0e1d01ce039819113011c3e026883c8e17034c0f046c580be053a284c419087d095e0d98509033d01ae01b825700d51b0e0948a80836301ec0d846c18836107c23e41b18362240a31dc2931199047e08f863a8d6f0b1c20c8257051d169e03b80688adb0b3c01d4569935e00da208c5a7006d1036208840c853f15a4377829f110115a614982990dfd158e2b48563142a0e6c1ca856c8d571da43be81870f05170610d821d0b81031e3e786ab018e1e22311c627043618841c5821d0c45032606380c90e8d1a9e10486a68d6b1ad40c581870e1d1ad638581890f2101ae002828e805701ac01546b1803602ca0b4c0230165058e23f81e30cfd05760ae881d1062056c36f415d82d2058c0ae86b682d31fcc0b486c48d4f236c08d81fc82d705ac3db81630d4905ae0b4815d0d4d059e04a80f682c31b040b3816b02c21b040b3816b0d69059e360816702d20574361416182c21ac2542c29f05261bca53ec019006d27e6154888a93a301dc01d48b584fa002c53e47f18006002c13e4799878e0f24321475d869227e2187c30f0eb91d660f085228e37062c0c487648e2b116c45a47138786127a152c429054a2742366c7130f3203fc3a7416b82c605ac0b487f08d1303fc38a46878e361d62342c6870d9a1a140c386888d9b06240c586b48d67081c10046878d0e1acc0c686cc932f002c00481d68b6300241ab83b5150a0eba2d6c5ad077e16c2464c0a712f119ee00680f5141d19e60bc8209049601560cf807300a919d60fd847c8ce70b74223460d91922a5404d84a108fe19cc06c80d30c1a0fc4090867503c5183630686790716185233cc47f0c3519de09f85ba8a8700942a1827c8ceb0de433a89970cf519d625083f107e60c5c33b460d952a19e433a846b08d211bc254847f0902129c236860d06fa0f2c246852511422a6425a821d1392175c22e8a929533120423f860d042a270a549c1ff063a111a33ac679152a1204549865508fe19d433d82c308812a4e464809b0ce60de4069491b848a078a33cc47f0cf2110454a867a8cf3232404d867301a611fc06c81e309420fc41bc83f3062e048454a867795262a6433d846b0952128423f843d0cee091448d81b10a3919de235846908fe19dc0dc86788ce7232454a846908fe11b4339867b019e0e0c1638440932f11fc22048c988fe079c3394677894223240de89968ceb19dc33a4a9d87b20fc254dc4a102460fc2299c4810a652a6625083f107e60f644534a9787160e4c2bc4a9588fe25da549c4a106720fca4e7ca390a3a0a2c22049c787f211224b5c481116920b6325800c8ff70ed405a83ae8e6725ac4e344bf82ea236a196c003065910c617189ce83b7087421881db097e1232365c11d0e65096e1a8825a83b705340ed46c18ff61b2c36047fb8ff6057c0ad88128ff71fec0b2882c94c3002c001820b1425209e24084ac89630f3425840138026298240fc34912d20da4011893c83df25a4011836883a308740e881ee811b022404683b085db062c17685c88f571eac40e884f02b220c23d5c7ab02ce057441347ab900e05843f947a7879a2284258479f84c6275a338c3c70a09199633880ff0cc91c663cf80ff0e31198621a86608ee303fc3d340838f561dc43fd872b100a207c0938082952308742614661885e1982547c64b01592a36097895682fb11840be84489277033449d4a8b826e060a544c05d00ca0cf2543c1d103e12a1608e80f6949b002c0048a4c95070b2c1f94a81802e05124f7c21108b227ba4a2c079059e0d044cc833b06260c123ecc7d90fad06ce09881b3029d024e53681550126251253fc2e3076906ee0dd815494fb00940a34a7b8c9602c253cc4b70a2929de05d838287f70fec146842494eb11ec23a838092e7115c4b94a7385ce0eba538c4b7092d29be1bb8371026d29b647881528a9b106449f4139830604e422342558436277c12a854c932707444c94a6b841607fa0edc1d103b529a614c88848187030c357495b8412256a533c95d02f2280a4aec45912b92546028895084970824125498f88ae263a532c4b707e125ee0e381c500d114f61dd853c84f3008c13c448b92f6122a4f4c3cd0969011e02389e89163006401c4427889222c421348738c7a1bbc439870491330e0c44c838094c701241814a6180e2015a52fc05d0e792116107810c90830ebc1da83db023a01a22e5c10d021202242e5483d801a03ac507483b81d60262401c0a707e2041404b836a8fff0f444b047fd87a20fc21aac48706a91936252810c8c8f193432b83c10c8d19361df83c50c991cb641d872d0ff91cbe422884d03121d0238bc717107a))) (q (ReplayFast.packedGroup 6 0x50e0df82150a95044e06887d081e3121c2518515002600c4017866102a6050c00680e100d203c40d785e90226028404480e2822702ec28a84870cc211d41a8809907560e1416283ed0226214c41c81591049044e33087ed0b760f8c3f440f1890e128c28a8661141e038c1d587ed0fde12bc3ed40e3890e1ffc4b083770bc1038607883dd12c1022e0458487090a10f2045c7b90892116400984a3089e0b9425584a708a20d4417380c108fa17c42f68a0103ee165c3ff896104020f2c1ee860707061adc30b800d124a051c03f808b02160914220808583b21674260839f0226170401e808509920524070822f01c507662f985c1007a07643884617805a01a422081bf13b20722303c0cf130611022cbc351075629d41be80cf0d6e260c4e741f78f720d442f68a01094e11f422c80130956165c0fb83ab14ea1894065810c8b2f258409183cb0ffe0d442f684ab08a21ee410a844113b2165c47c85f38b3a13022f8c43f0bdb00bc1638a77001917ae04f81048bd306140a1872a8b4b169426045e7803209fa2f0c031067e00bc21e8a2c8b5b010421d88628b4b27f41e383c50b490b9e1ff82e7089d152e25a854b0a52123432384c0813b02742ad45998e121ca4355871b054e1dfa186c30d00b5165e1128a0d0ca1133626680848b1301ec1a0455789460fca036c30300da0bfa2aac45508a61722216c42d07ee1e7a26fc177080204ea10bc4df042e286430344df8aaa15641c4855688cf17a42c380dd0ba5085e1cb838d0be507c627084e503e2119c454408d8412177c1068589011a17bc06e821709be139a046c08d0c21164652d81cc8b1308442ca42cb859625122b6c1e301a9147e18f82e8893f11844aa42518cc210f431c4219843a166205ac0790ad9023625287fd041a082410882510a3e0d4405a84870432127c2c4808d06d209842c8821b0e2516463928592811b162410682090422147c1288219093e0d442c385d3078624ac10e84c10bc625b41b483cb0119162610682090422147c12880b5093e121c30981db0bb5127e30b86270b2e1c4c2f8421984a2083410482110a3e086424f43e9920a174a10cc2190b121c4c313862307d116262cb85ed0716163210cc5f104320fa224fc20d0422147c2f585910c0e086c1e3849e816b02d4128861a84330e2c31740b5816a08342f740b58c2a0d4405a83b107960824108851f0b5a1a7410c854909821e4c2ff83c30b1a233c2c483950fe516b62c283c30436130205ac20d0412084428f87fb079602d42d6881f0a0a14442a485e70bc226ac2c288ed071625b42eb45e78a3e16b4106820904221fec1e580b5103e14142a489ab07d20e2c4b685e6903f084440f83c3078e25b4303481f8b220efc4b6858c8b5b082410887fb016a0f2c128820d0a3e16b22f0c219098116b64b685ad0a0a15242f0869d0be11fee108820912a60d441c045ed87d2165a273c217150d0fa647f83c30b0a1fcc2c342df93ea186a128c21104120b7c24283510ffe0f4412842df8412084416f851f041a177c25287fb0bfe08bc2c38219093d08be1f4860b0ce2139c11743e98bca17ac2f3853f0a360fa42f188ef0a2a17b421489b687d319c4288832907120fa23fdc48506a225044b4851511e6207c3fd893b06360a2c49f42df890a129416f84968f27141433883bf0b21030e3af80c30f190b7e1048211149e0b6c16f848506a212a431283dd14fe254c0b387928c4b0d443124a4f85b6121425288ef0a2a0d4453f82e312a60e0c255893f05860bfa312c9e5075d147e2298209041a0d4452786250c5a087453f896701b60f2c482851f0969293e1a88a4f07962a041d74a4f93be15242708a4f15030b8c3014a4f86a20ed406d89050bbd207e24288f3103e0e0a507c92d12d118c610d863093cb0d444b08953048d26ae2ed869d0bd51e4e469838284a3254c1c0408d841a082410884a512c202344a98251070a0afc160879301ad24b605080a900191906229864086c30efc1b0475d853a2a122d8c4810eb90b7e16f85b0808f083c023463b80f6275a184c3090c75104603b841087fb005c496417d87fa05f21fdc48707f515161a481ee823304642a245f986a217e20bdc1d302f5010e1498042907b082c41e46ad812a26aa062c0c50d59011602289e491d3081c5074877828204ea37bc02111d1094605680af00460a0211dc01f04a20bdc13d4235846a08ea14fc6f7053e0a8c14d82950dd91bde37b8877055e0a9c37a487790ee0ad437446f78dee21e250ec2cf059a245a46bc1b902a91cce1e0826707161cca0fdc93b11e5013e22d81fb009e2832445c94f0705210e25d820f11ae210a1d2c45b12d50d8e1a38363074a026c50e4641878a190237bc6f71115285621c88ca93af0c641a04841890e0e0a386c84105ca01a4367c3dd0d9d1ad62268447036e118a01ec03d0d6a1c32043c383010e28da4dfc181027526de1fb873e92770d244b48369004609ec004824f06fa24ec1c149af88ae26724d1c35112cd20be32b881588ee29fa3f9c48f0a6213ac11747938a2a078a322c7f3102a07643c946338c6618dc13186448f2b0f04417478f86960b8c3fd836c837710540dd403d807a1ad43c7818d0f291eb601e81890e591ea625d88d48e231c443d6818b0f51261e084801b020d26061eb83ef062a) (q (ReplayFast.packedGroup 6 0xfca1afc26d12590d661e982e5075d0d5e1048a6686a70d4c51441f1843a27a41e680dd03e21522123c385048e0a340e7433f843a22842a384b507962a1c06d84f2865b0f3412a432789761e0a18dc3d113950c4642189ca835306a44e1430d820e046406a430b88be118403443018436087430e42ef80be2522176c0e712f50a1626c844e834b03ec4c4411784220a12082c9390331029e401895f014e0dbc1f983f1003e0bec04b810480b70c2c08b81a500b50ba626c895c85cf012452f410b842201444a8810b05ae0e9a162c3f9084d0a5e1078972850b116c028819e84d3222443f83a10f6107ae137827503d509460bc8a03102508be4028275131d07de19284d281c7038c539800c83d709ec53f80f50f21076626c847c8397116425641bf81d617aa0dbc26f06d106a61e589ca83470efc1e6836282f71dcc34a815b0ec905be217885e82d705ac3df86af02b61f1a0b3c39f05d1041608382850209058e108805108b606820a8c4530e6505263dc847712cd051e0b286c88287008c4b8412182421c0c534888c826b111c22681b715150486290875d0df103fe240864b06ce1bda07cc38b0b7100be38e80ff0eb500b6016841102420904016841101f210740d9841b00d606e40a78143026a00ba0a1c4a109520922090c411133201ac36181b3024200b446582df0e56065c0a18041002a1e1442d836f0996218a0a1c06b005a03e446582df02c610740d9841b083e04d447840f980ce01842b4402d88361074016800301f206cc0a78067026904ce18d825a81f300b4000800300d604cc0a181b301f1050e20f84ab094a125c36081d711aa078a07cc02d000623d420f806b01f2128c24b8411123504ce25381b301f3106c20e8448805b00b40038040805b0484068803700c2107403c807700ba266420d86c3001a04cc0988143005a065c20d841d08e60c0436084a901f204140a386650c1a0a0c33e41478cd619bc384866d05da19a20a1c1310836107409ac3510f490486160824f0242055c14781cf0336019c0a88135089d04960c38722824304841608019049e09f420f8533069225fc05088f10019048616088b0822b02340d04113852e27e2087c887111e0a4c44940f1841207f2071c35906ae0032070c1cd00ce162206fc49f0d69026600e8144812b116420081770891024610481790a5501ae16386b70832002c035805f02a1022e02e8065068102161ff84011259020e1a1832712cd020610381fc807b123c45184b2805b0b9c224844f0f72114425184a70956116401680830006001c00983510182022c2438a2911e204bc0e9851d139e0b1c49389d9130607ec196803701a2033c45f805d1416091c07b83cb07e61674260803d0436178a01ec3f30b3a13042e0803d0b320204042408b887a10fc24284cf1305020e22484a705ce0d4401687b908b2004c251844f05ca12ac28a802f0116020c031805d021e0f741f880bd07620cfc123838501e6046c14882c10cc2072c14082450fd6188c3a1887510662144438886b03520bbc186408385ce0d4422787b90892128c25384ab08b20b940168003005e022c28a801308a21984041828f140200dc02f807700f20fcc048824707060f2c1d58475098a261410182450226198406080df0c46270c2d2409180ee033c0a0824902761cac51881d30121020e1738351089e1ee422484a3094e12ac22c82e5005a00bc0458515002600c4078896d010604340a0813b02f6059c3ff896106f21782041c7b905ce0d44224844f08b20b9401680f112da179c018806903460a442518515094e00bc3308125000e004c2558451073e0304086808307620fc407b833f03d6038c04a809901c20f3c287850d09da135c0b7884710920d7c3c040e38cc21fb2041c013021a25b4172803100d21454330808b06a20f2c1d580e3025e15b404182450e560522078c4a3094e12ac0018351005e022c0038013019621dc23a8a7507060eac1608985050202ca070c1150f1902661858311112d02563f483e30fd5022e28a800700260d4449783fd11e204cc045866102aa1cac03181b903fa026407b80e3012a25a204cc10d012b034412280918b822152045c003006e017c0aa402f9472121c478402d889e0b9422484590956129c25184510f720d44173808b013211f4078802f005a14544bb402d94720ff44978269051625b428a80130e5600b41d583f10d5a04342ce85651216171a016c96107ba00b4020c6c5006d00b6000802d00d206e410081d6805f0b9c1a88449094e113c3dc845905ca022c04c80f112da11f42518515002612ac2288091000200bc00b802d051e01041c1837d02420f2c1d5810d00d2075c1008215035e1cac0a1409185ce0d4422484a7089e1ee422c82e501160264078896d08fa128c28a8013095611440068095012203840a3896102160e0c1e5828f006219845368069010617a40df8149842a050e25a89c30a92173433885828107198400981af01060a0c39087710ebd03c600a882c8133128c255845101e2280428a8487008211d4009835102a6044c04c83ab048e033c05e80bb021a050400689e5005a07f403481af0f5502662438153008211d400983510ffe258410183cb07ba0dec04c800d002e00b40348143035e020c2a5821d027e16ca06fc2510f0e1d143cb80df0f69) (ReplayFast.packedGroup 6 0x8aa0d8c1b10c0617fc2ce42798c06098e30a81510c1506c60d8824d890228f20d8c4c902df1674301405988b20f6a02bc453085a016201fc60104ce1822009c435002600fc02b816f0c06123429385550a2e10dc2cb85f5095217fc483416f8b6e00fc2aa85970b7501661e083950f2a0ca413183cd05e2093415d405780ae00fe01f8059091a149c28b8a1b1051016624484d70aaa06c201fc48d0a4e145c01f88290c16099c301403f8aaa242c2dc83c50b6d004e2448661002612240f385bf027e0162009c013007e155447285ff1215016621e881c807f12342938013097612240b781e709ae01642aa803f0363242c2be83c90b6d00fe28b813f137600fc391416f891a149c28b88e50aaa242c13f828104c205bc41485bc82bb235c0ae4013886a004a0d4c8ad01f303e44ba841a81f319dc09f80f8834b12242b840138026015e1f285551215004e244801303ce0c4415e4013863609e424482bd087a0694188805700260344422405794560ce44e58387023a0c5c02b8327124206c416a828706f2034c04f80a509b21e9202bc38711ba015a0d2c4890cc20694193821503510af618d827f0aaa1224330890a84bb265c12e42798912198413c855504c21c941fe890a84f324d413b826109760c6c1f6844b04f227cc4e583d9145622f415e83310672083c30b83110976112c06688dd06c61b54193817f1186113a1f6c55509121984392841112150f3e05283ce867b10842af86ba834b28ac19e89ca80af26c402b81a4870f083c1f6435386a6003423d828d070d069627681a48ab3239450885588c4312ec10781ae87b70f8c023821107b614844bd81730331187e4c8860a8c3b12f44b5459990361b740b2884c807f164c01f86008adf182c4de86108a1b166430540dd81ba184200fc50d003e1df2036c2e30f721ad414e831900d913d62b784f5072618da30bc9cb14560f6429a873c8c270e3c4ea460d8eea1a5c0ad87668a9305dc2a44607865e0c1a302c40f0da9016602c83f28abf108436381590da10b7616e806887330e642af4561872615822fec33311750a9619a82a48bf71c643ab456b8a1a006c3be45678ad6159a2fcc3f512c5060e26c81830019178e2f1845501f1170e22a85c28bdb139c2f6889c876f0edc32d83b90ca9171622a85c48be70fe450b45f185c6298c29045ed82da036c41742db85b60b8c35a45eb879611740a445e98f8201a2101c1fd045207f408d8202839f295c083419b839e066c22345e78616111a2f1c4550b9d0b2616483f28a7f087410d861e8a3712ac1838305011601e447b40e387a2038a1bec26b08ae0b8419982fe86cb0f441be435b8a7e0d9438f851b06b50a861ff8183830616ca14ec05f00c2118a089c17f0b65043e08782a10bc6221414d887a821f043c0898881053a21e22f1c2a7052a223202ac0550331178610d862087bb0a3c4d281cf00ce0f722e6ca5711f607fa2d9c2e112450f6e17283da8aa711542a945a188b206822c7c4570b55158e22082df0ac50dee4a0824f06f5158e2b1886285f70bec045873c867b01ec18b833c8983130434142b387421bf2156c5b30b420ae415682b30dd90d56439863d139a163a1a9c35506a600322e3c9a10d6916c61fc85b08b6b1a3c0ac86908b6716842d982af054e1c0a2d9c6f3056a2212090c2ff039e0482004c00904f916862d085b305520aac38245b38dfe0ac444944c18d9a056c260428595120a122bcc457060915ae2bc83290ad50a1619e831911ee0a122d5c747089116a626c84488b4b053426045a1910e220415b86ee828f051c36986bf02be20420a3c82b028e1fe2152c02304f9048615281208b1f18f44e042498f421b7a121c3290c9d06be1248243123e06bc4a3458b94f20d244b4848512820afc043427f8b160f2413f458d8b42163c1dc858c8b430f1c1de86048b3b114c485410b937a275404d810a8b330e3c2fb45978782242a2c5c58b0776163a2c4c595077a18422c1c03305a515be27a85668adb269c203810c8ad3245c44d87888acb04fc2da4251841a291a104c20904a1152e1a68a268a93240c22441fb890a07ea027c1f3009d151e1df86a88a6711dc2fc452186a21c32287c1c10f59143622c867884ff0ef42fe425f851a097a13cc02304fd094e23e825306ce09e227ac38f073615ba276c8450112262226bc31111ca079a085c2610215133e30983bf0c11132e25184a5033112be25d879c882312bc3cc8410899313242c683c50b1513261e383c90bf50f0e26485ab07861952264c3bf078e16ba1daca250c290dfe08d837e81e703cc1da83b308f61b2a1dac0f3076913063a886890f3512be3cc85a888cf119c1f444a991ca129e243828b0692021c4b4447387960f8c1a88a4509e906760ce819888a3116c41342a5854a26e437482a90de9112e1f9853510890f861f08254884713bc211442f803a00840864427897622ca1fec3fd0c920f14329441f952e288432a441b8cba0e2c32c4239846608e20cec9ff033910461e285a087fb0efc1e0864286bf25b41af828080af000402b43ed930e015c4c443e386a21b3a1eec1390895035606a80d7014a00da1e7c01f02190ec60f7800c875702340cf427584ea0dac1b4826f125909d61a6834f125a09d41b743a7833202640ce437b8a8a09ec4a04363914e)))) (q (q (ReplayFast.packedGroup 6 0x35621d8120806300c401a40918156287a047c457041e03ec08488e30476179a032c481014602ac26c858f030207d41a781d8808b0224525402391f6073a007c03f0046116c00d805113120114235800f03f208d44c64045803600fc01180511312083c007811b03f226344be8117038a247c2178145025a0af2007c01b007e008c028800f03b60242007c01b007e008c028848901ba25e44c48089001e107c0228241038e0714290811901f6035c06a811d070a0b0445c8916808b25e402889890112116c4a68047038e071411e852108da11a449880fa801f01444bc818501fa011406087eb0882287414880650dba003c3a040658182116c028818501fa011c11e8663001e199a023c98d02c605dc4ab404583ce1f3a018c07911d5008e0238141007e115c00d8489006211ac1fc80230472087c0ae40318036083c01f80dd008e050422b8045014a019407485e3034a06a4072805f00920cd4018810d037e181c181807d01f209ac221899b141a284c09d8237046a06ec33f4065841e029403180650442039c0478a6b13e223a423d832b08c60a3442040e98036083c01f80dd008e03bc07480e50092043404d81d081f30cac1ce8181001903a6244843d0fd50116023848901ba00fc22b801b041e079c20f8563011e218c21e80e50092238c022810d01d602c2072c30b02fd023e26382210481011e06e803f08ae006c107804708ee11c44708401038202940c1809f020e0394076808f121d02960528a1e808f03a407c8047007e0a8406e8457003606941458487058a117409180bd14a20e12091c45f08c2083c18589590092048c07d809f021903a607c803f0542037400d820f03461ee422e845f02462944074412385c6115c0248845131e0a9418140f981ba123429385170246178c07c412381ba1234293803f08ae006c10781a305c61ee435a8319068609840da404781ba00fc00d820f0912079c0238149035e090432b84c700e6048a011c20f08020ffc387883d03e2008c08641f188020ffc23c845701021c3c222830483d70b8c51941d18922149c280856e82ff115c1ce844702fe0b72079c45707be240433940ef85c61ee421880ef01e607da023c03f08ae037400d820f008e07044704047808e0524171865703f20eca074c45705c61ee4074830b0d69070606e801b007e070423b82e314fe29240768123009a13620a4c1a303a205220d1c4910a4e1394280801b03a2068c2ed40e985c603a41d941c1883e06f611383b711fd068e2eb81a30bb106d611387250b7a133c48341238c9a26240448a4b131e03ea06ec03f01ba28ac199850c81bb006c01f84890976083c29c84af08821a02023c123045606d40de839c807f004c09e8057091a149c28b840904c22504009813d00ae12342938517081222bc1fa859f01ba006c01f827908b207044d4820f145628f4217846d028a04ac0be8a3b089a0a1402385fc8383002c4f541498732158431440f582de20f206ec141002501b61a58481040e115c467896714fe230403680f5118e01d4117409989ba17ac245401b886a006c00f80dd091a14c42758525114205242f7822d0966070422e824b0122025404c4149891a149445085270bde16fc4ef84b3120e0f2c22e81490b11037600d801f091a149c27081f103d6177c27380dd0b2907c62e983e908ce074406d881483d717b42ef416f8302284a036c34b03d60d0a00dc43502de006c307801b02de123429288a104fe1654308861503e212c403689e88037006c00f8351091a1494450852709c229fc4b380db0796241425a89c900db085422e83570bbd006e0b7801f00360fe4140834b0575006e00f82e302de115c24685251142149c28b806d08ee0fd41ff840112ce0f2c25a8215057609fc24e840304c21e3c2bc836d040e006c33d42bb878609fe2468527120e16fa0b7c01f04fe115c232846b097608344558281049a1234293816f095e17da0b7c5010c2205bc305427f891a149c1138505003e09fc1fc82bb05aa0ef41e381d10bae17641a5828085ab007c0e8859a857712ec22b82070f52209c236858d05031ee44b3845d14a10746246852709c21ce40e8845d02da0e7213fc48d0a4e089c282801f04fe16541e3848d0a4e1414292860b0bbe0cfc2c4427f8976115c10387a9104e11ac036858c844f11542df416f84ca184a00fc603086a007c09e8453091a149c28b840904c21414113816e84c7074c0db416f88a61324485401f82de0a041318435099209fc24685250a6213ac19f821b0baa15ec00f85b682df10d40b7428184c6004c2f2426384c60f241408435099209fc246821b0a4a14c419f84eb0b0a15ec00f857c8503004c13183c90b0d098e22984351215089e140827e843b286c28c41b7880226fa089c3ff022506c61ff85b283230d340db415d91ae10f40ae82270f55057621e815c80af114c301404786b217a200fc01f0ad60dba009c48912ee180c0098459008e06c41318481032208d402b81db82f208243598357063e0bb20c8c24b00af123429785130a5a13dc29384fb0a2e18542ef805703b617dc2548618808f004c0d88a3d08d611bc22c80470576071415e819108921174452821d0bbd06460e2820d03220424515893313950af622c817912ba1a9c18585aa857728f422c820d064e092c0cc81b51536) (q (ReplayFast.packedGroup 6 0x42e25b810a814b1fd4052401b8036186a060c48706a502e622c8548804b009445a4031897603042408941153a0fcc18880b90062079c242858b06f626d207ec38d0e7e099c281404f809e03f2091c94f0ce9048616c819e821712e43184083949a2432036ca5b126d016e0c883b080a309d4036403d8212261c03a812080470eb444f401f840e05c410f82008037007c30a843500a217dc01186190a82007c30a843500a217dc011861907ee006c30585270a2e1cfc01e40518036182c1c782650922149c28086410c3e252c30140238516121c00f8615004618441a88364804710d4011848d0c06015c294853c803f007c00d860b0856054401ec0230c05007e00d860b0716003c2f7801f085227d42f9845d0079007e00d860b0716054424886030a4e14041fc801f04c2187c1a88280803f006c305838b092214bc28985270a02054430183bf003e0d8413283450106187a00fc01b0c160e2c248853109d614bc289852709ca140424481510c0617bc1df8123003e16544768a5d1222016c118401f821601444c786108037008c00d88e5003d006e096801b0ab60e6c25385f6825b008c301821d0c31006e09686110696003c00d85ef091e149c29284e11142277c10d83cb12ca13cc4c985de825b008c30183bb00ae23fa085c3470215048e0478141039217bc04881e3100d02c631387ca802b005406880b082430bf4418896e823b1334184411b855e17da08cc2bf1281044e15b85f6821b182c1df8614809f08344ad817906ae08240d88201063e230c02740fd841a11640bc835704120c7c07cc29d11860672079c4c7048903be506820481db128c18340e987060e141a888d881cf12e43c140e5859a22c206fc4a50946072448a8921033d03761b888d281ab0ab44a1835481930ddc1b8812e818b02bc3a940c38f16032406180c50d35030e064868c816b019c27e40a7816a274a052c1b3035a065a004c0010011027e192892880a7014c19d402f805e1e8a023c27106be0d2c001812f008d011602289168133062c41f404b809601f2048c1c30b7d023e09f85be811304fc2a8406d800a152a032c0ab02860db2026c65f048618fa023c13700a900ae00c827c8047003c22b801b0056008c108805100ca01344bc8109085e022426c8591008d0136032878905c6115c026805104220fbc4d4814502120254096811d01f627744ad40238056003c00d84890392008c0368333066e110421a88e503d200ec42786df0282059440e406d8046006c01588e507e61294467806c8047029c0158023011e0ccc27a404d809a279a047c48912ee00ac05383f3094a12841f7801b08ae008c27a80dd06fa03541ec83f90516121c048809905ee160a011c00f0056008c1998435091211040f187d0804700ac24483ef00460a8419581b106fa044c1928463036611041fd40238036003c01583ef07e61294052808f08ae12240f1814100460c3404f818305ce25dc007848903c60fbc51f83d70fa201a40be843c8047008c07a8a0d0d96003411481b9036d0116028821112f20114084406d814e17dc1cd85530866003c015801b091a149c28b894108ae28140c883ef14a6023c00383d707b2030c17b810901f601b450685b081bb01344f140d58056029c1ec83d7001e252c00d806d091a149c1e582270a0a03541dc83930ae90356007848d0a4a22842f084b48187115c17f85f90121029e007848903c61f3a036ca0d00da03ac3284099919a04341398a7a8123115c1818447124601244e2408f88ae0b8c1e983d50606012403480df08ee13640768a7e80db136407c853b01e900ae21a802a807f0b84006402b801e115c00d84890056079401f806d0c3a158a036c06500a2233c10885ca80cb01441088457022e058c4bc810902e605dc0e680890606266c183403f801e122401581e5007e01944678a3480cb00fc00d88cf0bee0e6c2ac403f844e0194015841f007d0196015841f076e089c484402b803623941da801b00ca122400781e3018201b4028818505d611041488a1d0e8200ac36e406d801e122452a4065803601b447284570036178c03281a503520b8c24f83e3065e17c2036c01b11ca089c0de803f807e23fa032c3b7121500fe007801b007e127404c85e10a8e18c201fc20b03d611dc077400f886a003a011c0eb013e041a007c00f0046093401f801b001e1204011820f12f20244051806504de0d9c00683a509b205dc04a898d022e248c18f88c3047e04b420687d080cb006c007803f004623244bc80a3041e02444a8891706260b840068177012a263446184a70c7500c617c84268047122401184bb001e006c240803f135e029c0f386208047006c107803f001e024424488e5119e0d2422b85f7011e01b4018826f141a03d42d88023043e0884032819b01e60e12032c47109b2019441d403188ae233c472836f0062028c26c80f9018616c450682e104bd030e06a829d13ad023e01f800f0902006c107848d0a4e145c29288cf0bee115c1a488e50912037413080e507ea0fdc06184870b6204d44d682e305ee023c4c4811d14ae0e02061c2a1041e115c46788e507ba10ec07480e7021a041c11d89a714ae111c061845d0aee1e9c2b940e7841e024405180e681d3115c16d40e7841e0bec037803500ba03ec47140e5844e100a06ec941001d) (ReplayFast.packedGroup 6 0x6240c6880080671cb4287818b100d00be14d85f680530a542fb4027852617da009c0af09022a3a008c4b7008d003e127890c800b0d241b5802711ca00140f3800e800b0044240801f11ca0014013808d0692019401783690146136400984870052293407f8058801f003c00f88e5000a009c046834900ca00bc1b48459014613640cd85f7145e16b421d8248801f007c4728005004e02341a48065005e00440078012805302341a48481090e16c402681d6802707a40098033060215741cd80290db900ce11281e90f95004e0f4803e80230d241b480a3004e0234002806511ca007c019825100760d241b488e500ca00bc051824f146e11d424385cd002210ec1c28317002500ce046803b049e28dc23a8a6b023e1942017c03500e20422013c94111ca25a41a48485010e093c051808d000a019400f8481001a00ec37b8137022e020a002c8e50692120452b89690156028c0818005090a25041c1824f008e003437b84a30065004e03785f6800b239400281e7002500164b480a30156136422c88e514ae12044a08981004e05e40bb81d7001a00140718a230b8d009e4728a5712d2260412680a30156136404684590206007c1a4852b089a16a452d89f7048e0dfc53083d9005d004e4b480a301561364240808d0396116408188e514ae0d2425e80130a5611341d585a9038a0c743a38487025e0302009c481011a072c25e8969014602ac00f81f902ee0904002818f0676004c013404d825e100405c4047811a11440fd801f803e006a021c913034100fe11280b0803f250400f8349000212144b48087057e078424d401f928225a41368085141e116413688e5119e02342408177012a113400f82e5008e121c07c403b801a283425f4033826e0eaa018c43f0a4500be1e88994800b00fc0068275000a09bc4a8402788b212f402682df047a1104430401f8892147c226401d81aa17da00bc00f0002186a008c8dd03fd000627c81df097211fc01880110906125c21c801713a2269c01d84070072236c0a1805d0006000405f8605003a085c00f802f04661684013402f93662022013c47d03ae07d43568729061e15f200fc351113e0c3c2ca401d89f2077c25c80a7092d005e27c81df002e25a404e84f903be156c00e8029002e25a434c83910c15007625c8483092e10e42fb401789f2077c24184b9092e02bc0a8840f09f2077c057847f0c961514056401182ca13e40ef84b9090a14540b1817b02ca12e428a8485006213e40ef847f015e004452b80170066039416782c7003e024c00e401f82ca12e428a8017058e0b3c27c81df01ca00cc0088a57006202bc0bd801e803b1c240c180810111005e27c81df0022295c00b8031015e05ec242847f012600740a0815d046e131c30680bf000e000403f8a590ea2009c093802f034e281c260402f8d16056c3a6401d88fe13e40ef8485002205ec01880af0126295c00b84b9011a007411b802f00e6065430687510086009c0f6874a805f13e40ef80af08fe12140498a57005e0522021c14d0bb900be27c84b903be02bc046801d046e11fc242809314ae1d440a68a910b250076122801d11f9004627c803103be02bc00880c2804f1a4c0ad8762802313e401881df015e05ec25c81650a2a121401980e5059e0b1c384817f003e050404082830ed21dbc3b5876d0e9a1d24008811c803f1c240c280a501fa00bc0a68592803b001c4d4815302b9005e018817b02ca04440138017051212e428a82c3058e013c27c815703be02bc11b8221043e14ec0ae8069135201f400e82e8802f13e4103848503be11fc0bf801f009e08dc1108017049500be34385fb008600ba013c4f902ae077c05784b90a2a12140a08027046e057401980e5059e0b1c384808902fe0202044c1410506153c3b7876b0ed200443b6408182821a1c366830f0bf600bc0088088804f13e425c820703be02bc01381ff0102295c079817d0489009e27c84b90282077c0578157040e1454242847f08f607540138a3704020b1c52b80c38186156a088c03102f613e40ef80af0321005e4d488fd146e0e1423d8351129e237c2628111028a064c00b82d3062e0fac2c0419182ae060a0bfca5702fd060e0a6875082ff222c1c2417d89f205040ef89190356169c06180890e9d009e23d847903aa074c51b82c7057e0a1c0ae83a900e6009a0abc15713c2235c040417b806213e40ef809b12d202720b9c351113d05c615a85f681cf0a8c2fb403181ce186427c81df0ab612e410788ef0bee00a401881fb04ee182c31983910ada1bba018c4f90bee077c2ad820f097211fc0b88391072e00c430541718ada1c540a0808f0d7d00c630a803112d1059625c8485087e125a07ec77b0e121de4021877681cf059414b840b01ce12e4242849709f2077c0a680fd13de050404787f881fb180c0a684850c2a05cc07e817082e717dc19d8329106d03f61e0814d085212142ad83f70c82099c07e8511106a18441f382bf08e5059620580e70972121424b84f903be05340b2861513de050404787b682cb12140b2855a82e3058c3054165872e0e3430585f702c725041a4836b057e0542073c8d7035a039a0aec17b0b6a05940af8760813f13bc04f41518692021a0a4c62b0b4a166a0a1c0e5080e0dba096c4190fe903ae07581b109b2115c509837f0891))) (q (q (ReplayFast.packedGroup 6 0x1fc420c837500be000c035808d019200fc09a830700a2031c06b8566807f012c03f80f1018e035c01f402380f601d4011800d001e002c00f8375083201ec01a80f106e2104c061800108f60d14003800309de017c0a08137027602cc0b68093022604e419d82d7009e026430a404f821a0e8c283850b025e170c271889c806b050431a401f8292035403d8075003e008e0468042803f035403a807b001e003402f8119003e008c091813f006a050419e814701ce00a435c4035836614dc01a4023823211ec003800309de018402e805f00160504029851d0366049c0778a61094a008c4a783f1009d014e20a8262801f002c001800709de034408c8073141a0204042808900021fc400780d5003e01ec03a8115067a051c09180e70d090146078807e801f002c0688085001a104c4e3400d81a203d425184a5001a0224042808100be041405e8160801b034407a84a3001a012423d80e3000e000c277806100ba030c0808051026204ac2128423013a137c221800e80a30344000847b001a043c003800309de0144212813b06ea15fc09b405180ba034407a80e3000211ec25284a3001a012408b810f000e1fc40288059138d003e029800e80a3046402e80e901aa007c05f8075024a0334028404980ba05ca006c0d1000e000c27780490186017400380fb01a203d425284a300060604075800c809311ec07a84a5020e042403a8049015e03541b88133001e030a085c10b020604820a4c0010fe1032606481491102219c090810302510526064801710de046c372401780de0482002c0170009041600b81048287005c29f401b91de006a075c01701d5042e085801a826f005c38540df802e037a09ac017126d02d600b80b481c3005c070412f802e1712094c0170c61049e00b8202824b005c10c4123802e1702090c0170bc1047e538801a8233005c5184117802e1942089ca65003504464c1801a821f232c00d40f5892e006a078c4950035038e25b801a81bb124c00d40db890a006a068c4830035032e00b862c8193005c11240c5802e088a060c439003502f600b81c88163005c0f040a98932006a053c0010165028628a801a808300643f88040813f093c000802a813b093c000827c813729e400d409593a6006a043c0170bdd020e25585aa80db148c00d406b8016019e506817501e1019604680b080b70274062405593b6006a028c5fb0d0e047c341404f94120cea018c0c100ca048a007c00f0062013c028811100ce1a82028c87d07421eba027c113022e0372018c0310226045c37840318e020444441400f824a09a408e800e803f007c01886e3023621b2018c029023e1b9a00fc8690dc2039c43240138dba216408f885c80230e9c09484ca801f1ecc44a83a11121000600d800112d100162b2832d0ced0006242800f02a2007c000834903de078401c8523014e10fc2078419002600140e48634801f003c008800f011a0284054834912be007c242803100b627b4420893d017a260c25180a7009e250402884d3113608ec090405189de0234242834912a6032404a805100a9016e1a484850002003c018828d125a028405484ef011a029c042806c806302a41a4895f003e121402d8051113224f401840678df60e84380405b803e121449d8030809f019c043809e806b1ca434280e70069003e0a08349090a000400784b714e2276c4a08a8307e203341eb838303921534352400f8692026c02d800112be003c2b286770506013c12a80db07960f34071405b80020722007c1410152007c24280010692003c06580d1006e0e0c2918a3100d61912007c1410142007c242834901ea043c00780870112016c177400f803e12141a481610c6a033424a838107060c84041894106420d244af801f0002003c17982f9011601fc26981f3042503d60a086a501520d244af801f090a028c044892d01ea0a3449e8817005e1662087c349003e121440c86bd1042203c066810f02be0e0c41185090fed007e24281270692007c4798515019a04641c1401f9282007c2428141000207241a4812f142a148c05182cd0c6904be00f8485024e050400081c90692125406680d10eaa028c0b04127890a00040a88941057e1d62006c0070016100400681810b52113418f8166824b1c1c15986a282470c4c0b340e58186039208fc2990bed047615585f6822f0aa42fb4111856217da087c2b90bed040e1c485f682030e7c1ef40fb873e03ea07fc2e30c2103f61e8861081870d4430840838106030a01ec4ab00790166191805881eb121c39a40f387c227ea04cc3cb01e500d607a80350e62061c39d4035806a026207cc2d1021e17da07ac8010e4e0624406405180160142079c3cd13461842036c459033201b40cf40e5875e1842071c4f30c21037634f83a10dd5035614f82d30bed0196032825c8193019409140c380ca0372060c06505e902e603280c8816301940e540af80ca094a056c065082d02ae0328134814f019454640a580ca29ba051c06514d9025603284f0812701944ce408980ca23c2043c065133d021603281368107019412c408180ca04ba03fc065095901ce032847c80df09942fb4069854e17da032c47f0035016620e84d100160a3a027c98b09aa0402026c455116d011e5218614807f159c36d884a80671cb401981250e6d00ee10580f4806b) (ReplayFast.packedGroup 5 0x2620283f70c3100160048005002e00d400a87cd0222129425180550002004c18a834100ea003408a8145085e008406c805a8027002c0094017800a015408884a300da0b2c3e6899901da011a002c11109460154000806d01b6005c4cc809f059629f44588019000a03a405d889b060609da00bc0010012150c31a400982220154000802301c21f3400b801500121fc413b8027017a04442528029079e15a2014c00102d2036200bc0b5002d009e02a80e10f9a02f400089d100b6005402282768047008c0a687c28047186400ec0c1021d005e03b88c51332037a00ac01500d205c436b401590b2047436e400f8a6a1f32005c00b0db2046c42b400b8052039c36b4007806e0352002c001001a01e40058007000a1f9c3f1802900561f7a002c00d002a01e400380170016000c506809500c20a3c05680c30232019c0a080050f79001e011805f00ba00340388079002e0004003800b0006283404a801500c20a3c05680c3013e0464033802d0282003c0b980050a361b3400e4007800e000c05981190059008e006800100ee009c034802f0fba010401140278002003400587e5004e00ac3f0402d8016000c01d402380d200bc3ee87c90f8a150c0ac87ba802f008c02e805f018a00040068079001600ac00b87d30faa01a43eb40178242005c3f0810307e604a2011c01500020034038807700f2002c25184a501c603c4021810d0f9a00ac07686151482032c2e4814300990056036800d00c2002c0018039019e005414780a101c603740744015804601b40068003007204640038001002a01e4038807700c2017400580d109de047c07a84a3094a193402180f7006200b401e84c30c2a1f6429980ab0172029408080ff0fe21c5c00e84ff10cd00f6326812502160c3a018c02b01f1008e036800d0006001c000801500e201740058a0d0046034427780f500e612943268049022d008e08c805f004500762d78a410b45003600e800d087d008e0058003141a001c26c8181010607f200fc171005e1b6200ec00d0016052400e400f8016000c506805f0302049a006c00f08ae046400784ab0016000c0b7800b000609ec068800f094602a4030800d01aa0cec1f8801f012e00f4003800306e6029c09b401f8016000c13d800d01aa01ec068808901021a92006c00f0956128c0068007000613bc068800b0826007c19d83f1014a03f4018844e803f002c000800304f6003c2ab80470191003e0068007001e007c1ba841900021fc4011803f017a00d403e804b11d602c435880d280970034007800b00c2007c2098007000613bc12d8446807f007c000800f06e2008c1f7800d0232)) (q (ReplayFast.packedGroup 3 0xe0058001010e182c001813d077e0014301805704ce03cc1ad4005810e026412a4003813618540028087043609544c583cb079a13a406d80c30702136c05b800303ba052c0b5400b81361852001c0cf0005001e0788002800b02c4001c1110946129400280030366001c00880b5123a095a003c005036601b402a8001017a001c00680150206002c284800f0066173a007c9990026007c007400b8d8604b4012800a802b001405e81b30b7e1cbc47385d0801b000430540078222001406d801d0146128c0d9806d037611dc224400380ba018c002806d00aa00040aa814f0182106400187f10116001a002c0230009) (ReplayFast.packedGroup 2 0x1001a001411380bd0282021c0488003000e10a404788110012006c037810311a2202c30a83b904ee025417980fd01c900260008003010e001404880bd0282023c408800d044e001c214843f001204341ae82c910150016001800700c9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14829 : (runProg 6 (evenMask 217) (s14829,get4 s14829 0) p14829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u50 := (R (R (R (R (R Z5405 u26 26) u56 56) u90 90) u114 114) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s14829 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z7505,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1497 u125 125),(R u121 (R u117 Z2551 117) 121),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z7808 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1764 u114 114),(R u126 (R u121 Z2997 121) 126),(R Z6694 u108 108)⟩,⟨(R (R Z675 u16 16) u30 30),(R Z1972 u110 110),Z3708,Z6875⟩,⟨(R u117 Z1067 117),(R (R u107 Z2238 107) u108 108),Z4927,Z7116⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7557 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1582,Z2660,Z5511⟩,⟨Z470,Z1826,(R u126 Z3200 126),Z6774⟩,⟨(R u71 Z749 71),(R u71 Z2021 71),Z3830,(R (R Z6944 u16 16) u80 80)⟩,⟨Z1128,Z2310,Z5007,(R (R Z7300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7639 u108 108),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1653 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),Z5710⟩,⟨Z546,Z1848,Z3341,Z6804⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z2081 u120 120),Z3878,(R (R Z6997 u28 28) u108 108)⟩,⟨Z1182,(R u62 Z2362 62),Z5222,(R (R Z7412 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7761 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1712,(R u117 Z2864 117),(R (R Z5866 u56 56) u120 120)⟩,⟨(R Z621 u5 5),(R u117 Z1903 117),Z3591,Z6848⟩,⟨(R u20 Z977 20),(R Z2157 u58 58),Z4819,Z7082⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z2455,(R (R Z5338 u26 26) u90 90),(R (R (R Z7464 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7513,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1535 126),(R (R u50 Z2586 50) u58 58),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R u65 Z418 65),Z7815,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u107 Z1796 107),Z3071,Z6720⟩,⟨(R (R Z702 u80 80) u110 110),(R u7 Z1984 7),Z3735,(R (R Z6886 u16 16) u80 80)⟩,⟨Z1079,Z2253,(R (R Z4940 u26 26) u90 90),(R (R (R Z7192 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7581,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1604 u91 91) u127 127),Z2666,Z5544⟩,⟨Z481,Z1830,(R u126 Z3206 126),(R (R Z6782 u16 16) u80 80)⟩,⟨(R u65 Z840 65),Z2041,Z3860,(R Z6955 u108 108)⟩,⟨(R u7 Z1148 7),Z2334,Z5016,Z7307⟩⟩,⟨⟨⟨Z288,(R Z7683 u108 108),Z288,Z288⟩,(R Z1658 u80 80),(R (R u117 Z2767 117) u125 125),Z5733⟩,⟨Z561,Z1856,Z3424,(R Z6814 u108 108)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u121 (R u107 Z2112 107) 121),Z3882,Z7039⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 Z2368 62),(R (R Z5265 u56 56) u120 120),(R (R Z7437 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7772 u108 108),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1734,(R u121 Z2949 121),Z6114⟩,⟨Z629,(R Z1919 u69 69),Z3616,Z6856⟩,⟨(R u20 Z986 20),(R (R Z2183 u108 108) u110 110),Z4847,Z7087⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z2480 u16 16) u64 64),(R (R Z5344 u26 26) u90 90),(R (R Z7481 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7518 u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u126 Z1546 126),Z2644,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z427 65),Z7835,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1818,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6735⟩,⟨(R u7 Z716 7),(R u7 Z1997 7),Z3759,Z6919⟩,⟨Z1105,Z2257,(R (R Z4945 u26 26) u90 90),Z7204⟩⟩,⟨⟨⟨Z185,(R Z7595 u28 28),Z185,Z185⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u20 Z2675 20),(R (R Z5635 u56 56) u120 120)⟩,⟨(R Z490 u90 90),Z1834,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6793⟩,⟨(R u65 Z849 65),Z2061,Z3864,Z6975⟩,⟨(R u71 Z1165 71),(R (R Z2344 u110 110) u125 125),Z5040,Z7375⟩⟩,⟨⟨⟨Z293,Z7703,Z293,Z293⟩,(R u65 Z1692 65),Z2772,(R (R Z5765 u56 56) u120 120)⟩,⟨Z586,(R Z1865 u108 108),Z3445,Z6832⟩,⟨(R (R Z966 u67 67) u84 84),(R u121 (R u107 Z2121 107) 121),(R (R Z4768 u26 26) u90 90),(R (R Z7069 u16 16) u80 80)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u107 Z2428 107),Z5296,(R (R (R Z7451 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7789,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1749,(R u121 Z2955 121),(R (R Z6234 u16 16) u80 80)⟩,⟨Z638,Z1945,Z3644,Z6860⟩,⟨Z1051,(R u107 Z2226 107),Z4866,Z7093⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z5350 u26 26) u90 90),Z7490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7526 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u63 Z1557 63),Z2649,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z436,(R Z7849 u108 108),Z436,Z436⟩,Z1822,(R Z3120 u108 108),(R Z6744 u108 108)⟩,⟨(R u71 Z742 71),(R u71 Z2013 71),Z3778,(R (R Z6938 u16 16) u80 80)⟩,⟨Z1124,Z2261,Z4966,(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z7628 u108 108),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1639,Z2700,Z5670⟩,⟨(R (R Z515 u3 3) u43 43),Z1838,(R u126 Z3303 126),Z6798⟩,⟨(R u65 Z856 65),Z2074,Z3874,Z6983⟩,⟨(R u71 Z1172 71),(R u62 Z2354 62),(R (R Z5198 u26 26) u90 90),(R (R Z7400 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7744 u28 28) u108 108),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u65 Z1701 65),(R u126 (R u117 Z2807 117) 126),(R (R Z5780 u56 56) u120 120)⟩,⟨(R (R Z598 u80 80) u108 108),(R (R Z1897 u5 5) u53 53),Z3522,(R Z6841 u28 28)⟩,⟨(R u20 Z971 20),(R u121 Z2128 121),(R (R Z4792 u26 26) u90 90),(R (R Z7075 u16 16) u80 80)⟩,⟨(R u27 Z1358 27),(R u107 Z2434 107),(R (R Z5332 u26 26) u90 90),(R (R Z7458 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z7799 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1760,(R u121 Z2962 121),(R (R Z6338 u16 16) u80 80)⟩,⟨(R Z647 u69 69),Z1962,Z3663,Z6867⟩,⟨(R u117 Z1058 117),(R u107 Z2233 107),(R (R Z4886 u56 56) u120 120),Z7100⟩,⟨Z1487,(R u121 (R u117 Z2544 117) 121),(R (R Z5361 u26 26) u90 90),(R Z7497 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7508 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1498 u125 125),(R (R u50 Z2581 50) u58 58),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z392 1),Z7809,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1787 u3 3) u43 43),(R u121 Z3046 121),(R (R Z6716 u16 16) u80 80)⟩,⟨Z683,(R Z1974 u110 110),Z3713,Z6876⟩,⟨(R Z1070 u69 69),(R (R u107 Z2239 107) u108 108),Z4935,Z7120⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7559,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1600 u91 91),Z2661,Z5514⟩,⟨Z473,Z1827,(R u126 Z3201 126),Z6777⟩,⟨(R u71 Z751 71),(R u71 Z2022 71),Z3854,(R Z6949 u28 28)⟩,⟨Z1129,(R Z2316 u61 61),(R (R Z5009 u56 56) u120 120),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7641,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1655 u80 80),(R u117 Z2761 117),Z5712⟩,⟨Z548,Z1850,Z3353,Z6807⟩,⟨(R (R Z913 u84 84) u114 114),(R Z2082 u120 120),Z3879,Z7007⟩,⟨(R u20 Z1193 20),(R u62 Z2364 62),(R (R Z5232 u56 56) u120 120),(R (R (R Z7413 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7764 u28 28) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u50 Z1724 50),(R (R Z2876 u120 120) u127 127),(R Z6014 u108 108)⟩,⟨(R Z625 u5 5),(R u117 Z1905 117),Z3596,Z6849⟩,⟨(R u20 Z980 20),(R Z2159 u58 58),Z4839,Z7083⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2459,(R (R Z5340 u26 26) u90 90),(R (R Z7469 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7514,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u126 Z1536 126),Z2613,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z7823 u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u107 Z1799 107),(R (R (R Z3092 u58 58) u59 59) u64 64),Z6732⟩,⟨(R Z703 u110 110),(R u7 Z1986 7),Z3741,Z6903⟩,⟨Z1082,Z2254,(R (R Z4941 u26 26) u90 90),(R (R (R Z7198 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z7584 u108 108),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z1605 u91 91) u127 127),(R u50 Z2668 50),(R (R Z5578 u56 56) u120 120)⟩,⟨Z484,Z1831,(R u126 Z3208 126),(R (R (R Z6783 u16 16) u28 28) u80 80)⟩,⟨(R u65 Z843 65),Z2052,Z3861,Z6957⟩,⟨(R u71 Z1158 71),Z2336,(R (R Z5018 u56 56) u120 120),Z7318⟩⟩,⟨⟨⟨Z289,(R Z7692 u28 28),Z289,Z289⟩,(R u1 Z1663 1),(R (R u117 Z2769 117) u125 125),(R (R Z5735 u56 56) u120 120)⟩,⟨Z574,Z1857,Z3425,Z6816⟩,⟨Z917,(R u121 Z2115 121),Z3883,(R (R Z7053 u16 16) u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2401,(R (R Z5274 u56 56) u120 120),(R (R (R Z7444 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7774,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1739,(R u121 Z2951 121),Z6122⟩,⟨Z631,Z1924,Z3619,Z6857⟩,⟨(R u20 Z989 20),(R (R Z2185 u108 108) u110 110),(R (R Z4856 u56 56) u120 120),Z7088⟩,⟨Z1447,Z2488,(R (R Z5345 u26 26) u90 90),(R (R (R Z7484 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7520,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1547 u90 90),Z2645,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z7844 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1819,Z3104,Z6736⟩,⟨(R u7 Z719 7),(R u71 Z2007 71),Z3762,(R (R Z6932 u16 16) u80 80)⟩,⟨Z1109,Z2258,(R (R Z4947 u26 26) u90 90),(R Z7205 u28 28)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z7603,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1633,(R u50 Z2680 50),(R (R Z5660 u56 56) u120 120)⟩,⟨(R Z491 u90 90),Z1835,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6794⟩,⟨(R u65 Z851 65),Z2067,Z3866,(R Z6978 u108 108)⟩,⟨(R u71 Z1167 71),(R (R Z2345 u110 110) u125 125),(R (R Z5194 u26 26) u90 90),Z7390⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7728 u108 108),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u65 Z1694 65),(R u62 (R u50 Z2789 50) 62),Z5769⟩,⟨(R (R Z594 u80 80) u108 108),(R Z1866 u108 108),Z3446,(R Z6835 u108 108)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u121 (R u107 Z2123 107) 121),(R (R Z4781 u56 56) u120 120),(R (R (R Z7072 u16 16) u28 28) u80 80)⟩,⟨(R u121 Z1279 121),Z2429,(R (R Z5327 u26 26) u90 90),(R (R Z7453 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7792 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1751,(R u121 Z2956 121),(R (R (R Z6310 u16 16) u28 28) u80 80)⟩,⟨Z641,Z1951,Z3645,Z6861⟩,⟨(R u117 Z1053 117),(R u107 Z2228 107),Z4878,Z7096⟩,⟨Z1479,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z5353 u26 26) u90 90),(R Z7491 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7527 u28 28) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u63 (R u27 Z1560 27) 63),Z2655,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z440,(R Z7851 u108 108),Z440,Z440⟩,Z1823,(R Z3121 u108 108),(R (R Z6749 u16 16) u80 80)⟩,⟨(R u71 Z745 71),(R u71 Z2016 71),Z3780,(R (R Z6939 u16 16) u80 80)⟩,⟨Z1125,Z2262,(R (R Z4976 u56 56) u120 120),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z7633 u28 28),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,Z1641,(R (R Z2713 u114 114) u120 120),Z5691⟩,⟨(R u107 Z523 107),Z1839,(R u126 Z3306 126),Z6799⟩,⟨Z859,(R Z2077 u120 120),Z3875,Z6985⟩,⟨(R u71 Z1174 71),(R u62 Z2356 62),(R (R Z5201 u26 26) u90 90),(R (R Z7404 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7746 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u65 Z1703 65),(R u126 Z2818 126),(R (R Z5820 u56 56) u120 120)⟩,⟨Z599,Z1899,Z3575,(R Z6843 u28 28)⟩,⟨(R u20 Z973 20),Z2145,(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120),(R (R Z7077 u16 16) u80 80)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u107 Z2438 107),(R (R Z5333 u26 26) u90 90),(R (R Z7459 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z7801,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1761 u114 114),(R u121 Z2963 121),(R (R Z6342 u16 16) u80 80)⟩,⟨(R Z651 u69 69),Z1963,Z3672,Z6869⟩,⟨Z1060,(R u107 Z2234 107),Z4887,Z7102⟩,⟨Z1490,(R u121 Z2547 121),(R (R Z5363 u26 26) u90 90),Z7499⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7510,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1499 u125 125),(R (R u50 Z2582 50) u58 58),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R u1 Z398 1),Z7810,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1791 u3 3) u43 43),(R u121 (R u107 Z3047 107) 121),Z6717⟩,⟨(R (R Z700 u80 80) u110 110),(R Z1975 u110 110),Z3727,(R Z6879 u108 108)⟩,⟨Z1076,(R (R u107 Z2240 107) u108 108),(R (R Z4938 u26 26) u90 90),(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7562 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1601 u91 91) u127 127),Z2663,(R (R Z5518 u56 56) u120 120)⟩,⟨Z477,Z1828,(R u126 Z3203 126),(R (R Z6779 u16 16) u80 80)⟩,⟨Z811,(R u71 Z2023 71),Z3858,Z6950⟩,⟨(R u7 Z1137 7),(R Z2318 u61 61),Z5010,(R (R (R Z7303 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨Z286,(R (R Z7648 u28 28) u108 108),Z286,Z286⟩,(R Z1656 u80 80),(R u117 Z2764 117),(R (R Z5714 u56 56) u120 120)⟩,⟨Z550,Z1851,Z3375,(R Z6808 u28 28)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2083,Z3880,(R Z7032 u108 108)⟩,⟨Z1210,(R u62 Z2365 62),(R (R Z5244 u56 56) u120 120),(R (R Z7416 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7769,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u50 Z1726 50),(R u57 Z2945 57),(R (R Z6042 u16 16) u80 80)⟩,⟨Z626,(R u117 Z1911 117),Z3614,Z6851⟩,⟨(R u20 Z982 20),(R Z2162 u58 58),Z4842,Z7084⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z2475 u64 64),(R (R Z5341 u26 26) u90 90),(R (R (R Z7470 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7515,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u126 Z1541 126),Z2640,(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R u65 Z422 65),Z7825,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u107 Z1805 107),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z6733 u16 16) u80 80)⟩,⟨(R (R Z704 u80 80) u110 110),(R u7 Z1987 7),Z3752,Z6905⟩,⟨Z1088,Z2255,(R (R Z4942 u26 26) u90 90),(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨⟨Z178,Z7586,Z178,Z178⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u50 Z2669 50),(R (R Z5605 u56 56) u120 120)⟩,⟨(R Z487 u90 90),Z1832,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R (R Z6789 u16 16) u80 80) u108 108)⟩,⟨(R u65 Z845 65),(R Z2053 u56 56),Z3862,(R Z6972 u28 28)⟩,⟨(R u71 Z1161 71),Z2339,Z5019,Z7320⟩⟩,⟨⟨⟨Z291,(R (R Z7693 u28 28) u108 108),Z291,Z291⟩,(R u1 Z1672 1),(R (R u117 Z2770 117) u125 125),Z5736⟩,⟨Z575,Z1860,Z3427,Z6818⟩,⟨(R u27 (R u20 Z926 20) 27),(R u121 Z2117 121),Z3886,Z7054⟩,⟨(R (R Z1233 u84 84) u120 120),(R u63 Z2404 63),Z5275,(R (R (R Z7448 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7778 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1740,(R u121 Z2952 121),Z6138⟩,⟨Z632,Z1931,Z3620,Z6858⟩,⟨Z1023,(R Z2187 u110 110),Z4861,Z7090⟩,⟨Z1461,(R (R Z2501 u108 108) u110 110),(R (R Z5347 u26 26) u90 90),(R (R Z7486 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7522 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1553,Z2646,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z430 65),Z7846,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1820,Z3115,Z6737⟩,⟨(R u7 Z723 7),(R u71 Z2010 71),Z3763,(R (R Z6933 u16 16) u80 80)⟩,⟨Z1114,Z2259,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z7227⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7608 u108 108),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1634,(R u50 (R u20 Z2681 20) 50),Z5665⟩,⟨(R Z492 u90 90),Z1836,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6795⟩,⟨(R u65 Z853 65),Z2069,Z3868,Z6980⟩,⟨(R u71 Z1169 71),(R (R Z2346 u110 110) u125 125),(R (R Z5195 u26 26) u90 90),(R Z7393 u108 108)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7739 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u65 Z1695 65),(R u62 (R u50 Z2790 50) 62),(R (R Z5771 u56 56) u120 120)⟩,⟨(R (R Z595 u80 80) u108 108),(R Z1868 u108 108),Z3452,Z6837⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u121 (R u107 Z2125 107) 121),(R (R Z4787 u26 26) u90 90),(R (R Z7073 u16 16) u80 80)⟩,⟨(R u121 Z1280 121),Z2431,(R (R Z5329 u26 26) u90 90),(R (R Z7456 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7796,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1756,(R u121 Z2957 121),(R (R Z6330 u16 16) u80 80)⟩,⟨Z644,Z1953,Z3647,Z6864⟩,⟨Z1054,(R u107 Z2230 107),(R (R Z4880 u56 56) u120 120),Z7098⟩,⟨Z1484,Z2507,(R (R Z5356 u26 26) u90 90),Z7494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7529 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u63 (R u27 Z1566 27) 63),Z2658,Z5509⟩,⟨Z453,Z1824,(R u62 Z3191 62),(R (R Z6764 u16 16) u80 80)⟩,⟨(R u71 Z746 71),(R u71 Z2018 71),Z3782,(R (R Z6941 u16 16) u80 80)⟩,⟨Z1126,(R Z2264 u43 43),Z5002,(R (R Z7298 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,Z7634,Z247,Z247⟩,Z1643,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z5699 u56 56) u120 120)⟩,⟨(R u107 Z526 107),Z1845,(R (R Z3315 u120 120) u127 127),Z6801⟩,⟨Z864,(R Z2079 u120 120),Z3876,(R Z6988 u108 108)⟩,⟨(R u71 Z1175 71),(R u62 Z2358 62),(R (R Z5203 u26 26) u90 90),(R (R Z7406 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7750 u28 28) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1704 65),Z2825,(R (R Z5844 u56 56) u120 120)⟩,⟨Z609,(R u117 Z1900 117),Z3579,(R (R Z6844 u28 28) u108 108)⟩,⟨(R u20 Z974 20),Z2147,Z4813,(R (R (R Z7078 u16 16) u80 80) u108 108)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u107 Z2440 107),(R (R Z5335 u26 26) u90 90),(R (R Z7461 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z386 u80 80),Z7803,(R Z386 u80 80),(R Z386 u80 80)⟩,(R Z1762 u114 114),(R (R u121 Z2964 121) u125 125),(R Z6386 u108 108)⟩,⟨Z652,Z1966,Z3689,Z6872⟩,⟨(R u117 Z1062 117),(R (R u107 Z2236 107) u108 108),(R (R Z4921 u26 26) u90 90),Z7110⟩,⟨(R Z1495 u125 125),(R u121 Z2548 121),(R (R Z5365 u26 26) u90 90),(R Z7502 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7512 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1530 126),(R (R u50 Z2585 50) u58 58),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z7813 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u107 Z1793 107),(R u121 (R u107 Z3058 107) 121),Z6719⟩,⟨(R (R Z701 u80 80) u110 110),(R Z1976 u110 110),Z3733,Z6881⟩,⟨Z1077,(R u107 Z2241 107),(R (R Z4939 u26 26) u90 90),(R Z7168 u108 108)⟩⟩,⟨⟨⟨Z87,(R Z7578 u28 28),Z87,Z87⟩,(R (R Z1602 u91 91) u127 127),Z2665,Z5519⟩,⟨Z479,Z1829,(R u126 Z3204 126),(R (R Z6780 u16 16) u80 80)⟩,⟨(R u1 Z823 1),Z2030,Z3859,Z6952⟩,⟨(R u7 Z1143 7),(R Z2320 u61 61),Z5014,(R (R Z7305 u16 16) u80 80)⟩⟩,⟨⟨⟨Z287,Z7665,Z287,Z287⟩,(R Z1657 u80 80),(R (R u117 Z2766 117) u125 125),Z5715⟩,⟨Z555,Z1854,Z3382,Z6811⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 Z2089 57),Z3881,(R (R Z7038 u16 16) u80 80)⟩,⟨Z1222,(R u62 Z2367 62),Z5256,(R (R Z7421 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7771,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u50 Z1729 50),(R u57 Z2947 57),(R Z6086 u108 108)⟩,⟨Z628,(R u117 Z1914 117),Z3615,(R Z6852 u108 108)⟩,⟨(R u20 Z983 20),Z2171,(R (R Z4846 u56 56) u120 120),Z7086⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z2477 u16 16) u64 64),(R (R Z5342 u26 26) u90 90),(R (R (R Z7479 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7517,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u126 Z1542 126),Z2642,(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z7828 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1814 u67 67),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6734⟩,⟨Z705,(R u7 Z1990 7),Z3753,Z6906⟩,⟨Z1103,Z2256,(R (R Z4944 u26 26) u90 90),Z7203⟩⟩,⟨⟨⟨Z182,(R Z7592 u28 28),Z182,Z182⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u50 (R u20 Z2670 20) 50),(R (R Z5614 u56 56) u120 120)⟩,⟨(R Z489 u90 90),Z1833,(R u63 Z3231 63),(R (R Z6791 u16 16) u80 80)⟩,⟨(R u65 Z847 65),Z2057,Z3863,Z6973⟩,⟨(R u71 Z1163 71),(R (R Z2342 u110 110) u125 125),(R (R Z5039 u56 56) u120 120),Z7372⟩⟩,⟨⟨⟨Z292,(R Z7695 u28 28),Z292,Z292⟩,(R u65 Z1689 65),(R (R u117 Z2771 117) u125 125),(R (R Z5750 u56 56) u120 120)⟩,⟨Z580,Z1863,Z3443,(R Z6829 u28 28)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u121 Z2119 121),Z4746,(R (R Z7068 u16 16) u80 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z2423 u43 43),(R (R Z5295 u56 56) u120 120),(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7787 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1743,(R u121 Z2953 121),Z6146⟩,⟨Z635,Z1937,Z3633,(R Z6859 u108 108)⟩,⟨(R (R Z1049 u5 5) u53 53),(R (R Z2188 u108 108) u110 110),(R (R Z4865 u56 56) u120 120),(R Z7091 u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R (R Z7488 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7524 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1554 27),Z2647,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),Z7848,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1821,(R Z3118 u108 108),Z6739⟩,⟨(R u7 Z725 7),(R u71 Z2012 71),Z3776,(R (R Z6937 u16 16) u80 80)⟩,⟨Z1123,Z2260,(R (R Z4950 u26 26) u90 90),(R Z7288 u108 108)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z7623 u108 108),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1637,(R u50 (R u20 Z2682 20) 50),(R (R Z5669 u56 56) u120 120)⟩,⟨Z493,Z1837,(R u126 Z3302 126),(R Z6796 u28 28)⟩,⟨(R u65 Z854 65),Z2071,Z3873,(R Z6982 u28 28)⟩,⟨(R u71 Z1171 71),(R u62 Z2351 62),(R (R Z5197 u26 26) u90 90),(R (R Z7398 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7741 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u65 Z1698 65),(R u126 (R u117 Z2806 117) 126),Z5772⟩,⟨(R (R Z597 u80 80) u108 108),Z1871,Z3519,(R Z6840 u28 28)⟩,⟨(R (R Z969 u67 67) u91 91),(R u121 Z2126 121),(R (R Z4789 u26 26) u90 90),(R (R Z7074 u16 16) u80 80)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u107 Z2432 107),(R (R Z5330 u26 26) u90 90),(R (R (R Z7457 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z7798,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1759 u114 114),(R u121 Z2961 121),(R (R (R Z6334 u16 16) u80 80) u108 108)⟩,⟨(R Z646 u69 69),Z1957,Z3656,(R Z6865 u108 108)⟩,⟨(R u117 Z1056 117),(R u107 Z2232 107),Z4884,Z7099⟩,⟨Z1485,(R u57 (R u50 Z2509 50) 57),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),Z7496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7537,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1581,Z2659,Z5510⟩,⟨Z467,Z1825,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6771⟩,⟨(R u71 Z748 71),(R u71 Z2019 71),Z3823,(R (R (R Z6942 u16 16) u80 80) u108 108)⟩,⟨Z1127,Z2295,Z5005,(R (R Z7299 u16 16) u80 80)⟩⟩,⟨⟨⟨Z267,Z7636,Z267,Z267⟩,Z1650,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z5705 u56 56) u120 120)⟩,⟨(R (R Z540 u67 67) u91 91),Z1847,Z3339,(R Z6802 u108 108)⟩,⟨(R u50 (R u20 Z877 20) 50),(R Z2080 u120 120),Z3877,Z6990⟩,⟨Z1177,(R u62 Z2360 62),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7752 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1706,(R u117 Z2863 117),(R (R Z5850 u56 56) u120 120)⟩,⟨(R Z620 u5 5),Z1902,Z3589,(R Z6846 u28 28)⟩,⟨(R u20 Z976 20),Z2151,Z4816,(R (R Z7080 u16 16) u80 80)⟩,⟨Z1439,(R Z2451 u127 127),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R (R Z7463 u16 16) u80 80)⟩⟩,⟨⟨⟨Z387,Z7806,Z387,Z387⟩,(R Z1763 u114 114),(R u126 (R u121 Z2992 121) 126),(R Z6562 u28 28)⟩,⟨Z657,(R Z1971 u110 110),Z3691,(R Z6874 u108 108)⟩,⟨(R u117 Z1064 117),(R (R u107 Z2237 107) u108 108),Z4926,Z7113⟩,⟨(R Z1496 u125 125),(R u121 (R u117 Z2550 117) 121),(R (R Z5366 u26 26) u90 90),Z7503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14829 ok14829)
