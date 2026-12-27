import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 864776894657396764) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 15435874358) (lf 15503777987) (lf 15503777987)) (node (lf 15638249672) (lf 134703731114058) (lf 15638249672) (lf 15638249672))) (node (node (lf 1663115) (lf 85770967105564) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 8634031095177303195712) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8560036929110215540756) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 116554944118824) (lf 483379) (lf 483379)) (node (lf 12544200349672429731908) (lf 9150639015030982262860) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449))) (node (node (lf 1279072873654468620) (lf 94568200896536) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105565935485086) (lf 8486511174787770613804) (lf 105565935485086) (lf 105565935485086)) (node (lf 17248821457) (lf 1103478675661520916) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 936859785516154954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3260783) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 837755296490635292) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436416069) (lf 109963645616186) (lf 5436416069) (lf 5436416069)) (node (lf 1071986469458690218) (lf 7231790286609372577804) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7526974222789667537028) (lf 126453166161960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 128655746220096) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 999880487445659668) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235077) (lf 1053958870097805396) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644571321) (lf 126452293746728) (lf 16644571321) (lf 16644571321)) (node (lf 135254830006422) (lf 1035944470984310868) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 8633913979596758794264) (lf 4228112407) (lf 4228112407)) (node (lf 12953526449) (lf 1116987274044571692) (lf 12953526449) (lf 12953526449)) (node (lf 13134568226422340206628) (lf 909817292937314340) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408193) (lf 936856480538820676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 8486340029205837201436) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557309112518) (lf 1008908577824047162) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438324327) (lf 828752500785184780) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 94567060717612) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 6711328808) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 6272631660065350516762) (lf 2105589) (lf 2105589))) (node (node (lf 10268893331) (lf 819211) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 7084387488397454164012) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818778) (lf 136354475212896) (lf 1818778) (lf 1818778)) (node (lf 3359011) (lf 7305703380186586021930) (lf 3359011) (lf 3359011))) (node (node (lf 12953313433) (lf 900803496814116888) (lf 12953313433) (lf 12953313433)) (node (lf 55531042021443) (lf 1035933474257109046) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 134702523875376) (lf 135805324288199) (lf 135805324288199)) (lf 3293515))) (node (node (node (lf 2751668241) (lf 83571943850008) (lf 2751668241) (lf 2751668241)) (node (lf 129204361732267) (lf 900805694092541980) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 1116994970625966138) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735))) (node (node (lf 663569) (lf 864793387331960843) (lf 663569) (lf 663569)) (node (lf 26941189365801) (lf 105559827677224) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322191048) (lf 8634031101774372962380) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3187075) (lf 8781397866791225835556) (lf 3187075) (lf 3187075))) (node (node (lf 10404098780955983101962) (lf 1138814) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 109962706092076) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 16644030584) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 891809489148756016) (lf 3375405) (lf 3375405))) (node (node (lf 1008911880251703440) (lf 123155503644696) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 954875284611965122) (lf 1008922871206674486) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908841) (lf 12349038680) (lf 1908841) (lf 1908841)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 6778298403) (lf 85768618180636) (lf 6778298403) (lf 6778298403)) (node (lf 44535120453701) (lf 128651317035062) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 134705744511064) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 1053928081826021404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 1008911876358930496) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 109960223506504) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 116556688949288) (lf 12550824083) (lf 12550824083)) (node (lf 12544200349672429617172) (lf 1008922871475208276) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3244301) (lf 1044925280483475492) (lf 3244301) (lf 3244301))) (node (node (lf 10537361549) (lf 954846689523843096) (lf 10537361549) (lf 10537361549)) (node (lf 21475369022) (lf 1008900882987483180) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 1103478675795738646) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 127555697705048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 10846928735012546469922) (lf 1008892084880850972) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57730333810761) (lf 918836585276473402) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 666609716570521612) (lf 1941613) (lf 1941613))) (node (node (lf 139275) (lf 1138728) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 1008900880973791272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 7822338331533634011208) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 7305658333195195957270) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848893111279762) (lf 14227767307) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136352328261784) (lf 1032232) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865737) (lf 14228111444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 7822284261949826400280) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595545776) (lf 954865381221548086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1044942872669519940) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 3288670245) (lf 837755301054070812) (lf 3288670245) (lf 3288670245)) (node (lf 99740291179273090748661770) (lf 9150593969139103825978) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 7231889365801174908940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 105557411676171) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8456159272) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 1117002666804543560) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 7674611231267590848538) (lf 2007229) (lf 2007229))) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 102266124582956) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 126452293746788) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 882798991359115306) (lf 3260711) (lf 3260711))) (node (node (lf 12953297049) (lf 8633995044390051610648) (lf 12953297049) (lf 12953297049)) (node (lf 55531042086981) (lf 1008916274136809526) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1103492971191943216) (lf 131407143526567) (lf 131407143526567)) (lf 3490125))) (node (node (node (lf 1188989885655154692) (lf 954846692946640920) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 102816082649251) (lf 7822338307344378200092) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 12482723851) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 105561572507688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 1008918473428697164) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 85772107743256) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 918828888695078956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1103473177566429196) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 8781695110963702595632) (lf 3506477) (lf 3506477))) (node (node (lf 2885984291) (lf 1116976278525476888) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 116556688949302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755017) (lf 134706147819630) (lf 66527500755017) (lf 66527500755017)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3342697) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 85770363011100) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 7527136375461634375738) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245347) (lf 5534689831825006821388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 95118293082253) (lf 85770967695388) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 126454307012636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1008911878103760960) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800679) (lf 7453367392674450538516) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 1035940073541779532) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328146415636) (lf 15033172008) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577716423) (lf 9150593983432754987092) (lf 16577716423) (lf 16577716423)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 10200989720) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 1116987273641754668) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 882809986475393086) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 1116978477548355612) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614661) (lf 9150503897146556252218) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 7305586270103599759372) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 94561624227851) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 1116987273641295912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 8265096218100487585864) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410180968632) (lf 936849887629803542) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 123152013983755) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 954857684640120876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287234073) (lf 15033204832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 7674728331454972461094) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 1053944574500094006) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 1103492970520854566) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 8560226107782356140102) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 8265006121918684200988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129206509478091) (lf 1116994970223149114) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 7305703363693911605260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 116557292929078) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1008908577555300392) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 9150639012831959007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 7305793443383040573466) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 15704342539) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 8265006130714777223212) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 16643981412) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 1044936280431722544) (lf 3457321) (lf 3457321))) (node (node (lf 15101075613) (lf 8265096191712208519192) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115941660810297348) (lf 109959619084342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1103512762401538096) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 1138699) (lf 1053925884748972056) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 918820094346887196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132727140365) (lf 918839883811356736) (lf 51132727140365) (lf 51132727140365)) (node (lf 811059) (lf 6125057704176870785044) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 918839882200645643) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 13422362664) (lf 106114751766673) (lf 106114751766673)) (node (lf 1522262859110170642) (lf 1053954470105088076) (lf 1522262859110170642) (lf 1522262859110170642)) (node (lf 3449251) (lf 792723700276658212) (lf 3449251) (lf 3449251))) (node (node (lf 12550660251) (lf 83569594925080) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856825886) (lf 8265096202707324796972) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738600517712) (lf 1103490769752735756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 891820490707484740) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 128653061865496) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347394) (lf 1117015860944044086) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500738601) (lf 134703328460868) (lf 66527500738601) (lf 66527500738601)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 11074289796) (lf 774704904525938716) (lf 11074289796) (lf 11074289796)) (node (lf 5973286983) (lf 8486367067296275890234) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 109960491499560) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 10470015004) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027648652) (lf 1116998268758032448) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2040055) (lf 8191246162823429537812) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235091) (lf 116557293060180) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 819240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510599366) (lf 14227898452) (lf 16510599366) (lf 16510599366)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 7822257240352062128152) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 128654404042796) (lf 17248559295) (lf 17248559295)) (node (lf 59930430971941) (lf 101166076616740) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 8191246189211708604484) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 126455515504774) (lf 7527109337371195686940) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249747652) (lf 8634031091878768312378) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 1008900883859898412) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 109955995058216) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 954873080621727816) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 7674737329858134196246) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190694215698) (lf 123153758814219) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 103916399648923) (lf 1053936877918666796) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601361141784) (lf 1035951068054077536) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3391773) (lf 936839987864404006) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 900803495069286424) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 918839882200645686) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1103478677137915946) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 1044949469739286608) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882795696851353733) (lf 3506559) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 128655343566906) (lf 13893198019) (lf 13893198019)) (node (lf 1076488969238724782) (lf 936849886958714892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139277) (lf 1105974) (lf 139277) (lf 139277)) (node (lf 16040452263) (lf 102263037575208) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 1117002667207360584) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 7305658340891777351716) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165338640532) (lf 16643981323) (lf 101165338640532) (lf 101165338640532)) (node (lf 12684992669) (lf 9150449846254446313516) (lf 12684992669) (lf 12684992669)) (node (lf 1576312652513787934) (lf 15436071014) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244331) (lf 8560145030894435418160) (lf 3244331) (lf 3244331))) (node (node (lf 864778000343957648) (lf 116558433779736) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 117111747322053) (lf 1035940071326974006) (lf 117111747322053) (lf 117111747322053)) (node (lf 8781695141208057757862) (lf 134703463465030) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473749))) (node (node (node (lf 614411) (lf 10201686040) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 918839885556187200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 6494001592850987663380) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 105562445217856) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 13690830888) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133264076869) (lf 8634112166567665778764) (lf 51133264076869) (lf 51133264076869)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 7379472332187444281368) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 116559775957036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401323098192) (lf 1103509461450686476) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 936857586492899398) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 10201579544) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 819254) (lf 13490512067) (lf 13490512067)) (node (lf 13282196222757367775272) (lf 134703462678598) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 918820090991149084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 126452293746742) (lf 15503843527) (lf 15503843527)) (node (lf 136355080093896) (lf 1103509465611436106) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 837755296490422283) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 9150593952646429409308) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 116561118134336) (lf 130305886871749) (lf 130305886871749)) (node (lf 135256306630834) (lf 792714904183635988) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (node (lf 417811) (lf 1035944469373550632) (lf 417811) (lf 417811)) (node (lf 12544200349672429731860) (lf 136353133035596) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326217) (lf 891802892078989348) (lf 3326217) (lf 3326217))) (node (node (lf 10478164980977407000588) (lf 9150359763266782461976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015844126878) (lf 8634085127377715462188) (lf 105015844126878) (lf 105015844126878)) (node (lf 140752589668560) (lf 134702523645972) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 114361558040656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 864776894657511452) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745221) (lf 900822188511789114) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458493610) (lf 7305577262904345001996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046280383705464964) (lf 128652189450280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 900814488306286632) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 136352327729216) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 7305649325995941199894) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 1053958868151468043) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261784) (lf 15704342568) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 128657088397396) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 101166210547750) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 864793387331960886) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134550210374361710628) (lf 134701180977188) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 8560226106682844512324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 8633913981795782049820) (lf 3288670247) (lf 3288670247)) (node (lf 127557309112516) (lf 8486511182484352008250) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826438324303) (lf 828753600296828940) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302667) (lf 94566456066059) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 126450682740776) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1008916276150272072) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 7305649328194964455450) (lf 2105581) (lf 2105581))) (node (node (lf 10671562903) (lf 1138788) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 7822257251347178405932) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899822746) (lf 15033417824) (lf 14899822746) (lf 14899822746)) (node (lf 3162407) (lf 936849888971980842) (lf 3162407) (lf 3162407))) (node (node (lf 15100797081) (lf 7822338305145354944536) (lf 15100797081) (lf 15100797081)) (node (lf 46734412161093) (lf 12885426230) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 1103486374122078256) (lf 135805324288167) (lf 135805324288167)) (lf 3342667))) (node (node (node (lf 4899282961) (lf 864774700399067160) (lf 4899282961) (lf 4899282961)) (node (lf 102815948431523) (lf 109961632350236) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 7822320312737077985344) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 891789697939456012) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 918836583665713163) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 1035933474257109032) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 116561923440716) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 828755800930730020) (lf 3195139) (lf 3195139))) (node (node (lf 10404224882845061103626) (lf 136348502573176) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211743) (lf 9150485875051465343020) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 1103463281961631756) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 936845485422542896) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880117485712) (lf 9150593950447406153752) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 7822338331541218279556) (lf 116554944118838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 134705074077790) (lf 66527500755045) (lf 66527500755045)) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 3020234789) (lf 1053928081825529884) (lf 3020234789) (lf 3020234789)) (node (lf 48933166964805) (lf 16643981366) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 134706147213400) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017446539126980612) (lf 10470088732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 10469802012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 8634085138372831739968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 936849887495585812) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946329107) (lf 954875280248963148) (lf 1946329107) (lf 1946329107)) (node (lf 102266595197074) (lf 123152013983784) (lf 102266595197074) (lf 102266595197074)) (node (lf 16376307908) (lf 8486511196778003169364) (lf 16376307908) (lf 16376307908)) (node (lf 3326221) (lf 8781695104366632828964) (lf 3326221) (lf 3326221))) (node (node (lf 12684861595) (lf 1008889885857595416) (lf 12684861595) (lf 12684861595)) (node (lf 21475369008) (lf 1035922479141126188) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 1103509462121775126) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 1071984267011932264) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253730) (lf 85768618295324) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5973352521) (lf 8486421110491804434490) (lf 5973352521) (lf 5973352521)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 136348502523944) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 94564711235624) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 8265060189303468556360) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284712) (lf 7305703369191469744150) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 954846693886673028) (lf 1117009264881107028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 837764092583657516) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 1117009264277127252) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 855775194571587622) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 8265006119719660945432) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 1008908577555300406) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 134702523793446) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 1071964470836396100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 7379562406379015110684) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094859710474) (lf 1008908579568877626) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13503584176538449985582) (lf 7453250294686092181516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433735) (lf 109960223064118) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 864793387331960872) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 109959619313736) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 7305703371390492999706) (lf 1941693) (lf 1941693))) (node (node (lf 48929945346069) (lf 15435874315) (lf 48929945346069) (lf 48929945346069)) (node (lf 846779546229620890) (lf 837764097147093036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 15704342628) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 909828291610361904) (lf 3309863) (lf 3309863))) (node (node (lf 15100780697) (lf 112160387203096) (lf 15100780697) (lf 15100780697)) (node (lf 55531042021381) (lf 109957874253878) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 1103496269726875696) (lf 127008828350631) (lf 127008828350631)) (lf 3178833))) (node (node (node (lf 1188989886728896516) (lf 83571944226840) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 129205167055019) (lf 8265060165114212745244) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140421) (lf 9150485886046581620800) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007699) (lf 7010438369321756573716) (lf 1007699) (lf 1007699))) (node (node (lf 1450129) (lf 1116994971229945914) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681310224) (lf 1008916274136809512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229187940496) (lf 8634085144969901506636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 9150287705672744402968) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705567) (lf 8633995055385167888428) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690051161) (lf 765688910721662988) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 882809992917844030) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 83571340247064) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965060) (lf 123152013983798) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500754985) (lf 1103490773108179006) (lf 66527500754985) (lf 66527500754985)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 774704901438930972) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 7822284280641524072506) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245323) (lf 5682263784414951669772) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479126669) (lf 85770362912779) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 128653330300956) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 1035933474257403968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 7674728321559367811092) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704458261) (lf 13690830859) (lf 5704458261) (lf 5704458261)) (node (lf 20669825044) (lf 123153758814248) (lf 20669825044) (lf 20669825044)) (node (lf 14966907031) (lf 1008922873220038740) (lf 14966907031) (lf 14966907031)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 12684861589) (lf 83571339870232) (lf 12684861589) (lf 12684861589)) (node (lf 12953575609) (lf 94566456524844) (lf 12953575609) (lf 12953575609)) (node (lf 15772442819) (lf 1103478676735262756) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 936853182003937342) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 85770363125788) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147973) (lf 918836587021303866) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 837764092583575563) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 94566456066088) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 954873078876897352) (lf 14027448519) (lf 14027448519)) (node (lf 1040507) (lf 101165136805910) (lf 1040507) (lf 1040507))) (node (node (lf 30238650343447) (lf 15033491552) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957843482) (lf 1008900880973873196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769369) (lf 1117015860944076896) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 882796792335859750) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 864774699795087384) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 12482723894) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1103496269055787046) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 999907975236354118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 864776897073512476) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 102263037919290) (lf 13758980291) (lf 13758980291)) (node (lf 131407411994799) (lf 855785093665898508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 9060515894) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 102261292744744) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 1053952272424058952) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902529086) (lf 7674755346455666966554) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462613) (lf 1117021359509012586) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107357) (lf 864785693166534700) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1032292) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 1071957878195994672) (lf 3522857) (lf 3522857))) (node (node (lf 12953264273) (lf 954846690597830680) (lf 12953264273) (lf 12953264273)) (node (lf 97926681115943860034904068) (lf 954875276826345526) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295)) (lf 3342675))) (node (node (node (lf 106507) (lf 1053925885017407512) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 8265096193911231774748) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 59928820162573) (lf 8486421113790339317824) (lf 59928820162573) (lf 59928820162573)) (node (lf 679987) (lf 6493992585651732906004) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 954875276826345512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 13691027532) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 1053925882802274328) (lf 12550627475) (lf 12550627475)) (node (lf 96114251522628260181950494) (lf 954857685714108460) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348696) (lf 1103492968776024076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 9150638986443679940632) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558448218178) (lf 123153758814262) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 57731139051561) (lf 1103509465208782916) (lf 57731139051561) (lf 57731139051561)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 8633850931400998748188) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028807) (lf 105565599039546) (lf 7047028807) (lf 7047028807)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 116557292929064) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1116978477951549468) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 105561572802624) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 7674755343157132083220) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670547) (lf 116554944118795) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 136347495727144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14899789974) (lf 1117009263874310228) (lf 14899789974) (lf 14899789974)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 8264979098121896673304) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 9150638997438796218412) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 1103489671851704356) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 8560181070686570725444) (lf 3309887) (lf 3309887)))) (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 7822257242551085383708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699792580) (lf 116560715481146) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906480301) (lf 7453178237092054122508) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 94564711235595) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 112155286749224) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1008916274405441608) (lf 14966972619) (lf 14966972619)) (node (lf 1007709) (lf 891795195497594902) (lf 1007709) (lf 1007709))) (node (node (lf 1252030384833749010) (lf 126452897726564) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 103916399583387) (lf 11543167020) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 128657893703776) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3440925) (lf 1044926379995103270) (lf 3440925) (lf 3440925))) (node (node (lf 10671595673) (lf 8633977029991542095896) (lf 10671595673) (lf 10671595673)) (node (lf 13624729795) (lf 954868679756480566) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1103489672254357546) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 1071971067906162768) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 9150449837458353291292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15772278987) (lf 1053944575842664506) (lf 15772278987) (lf 15772278987)) (node (lf 131407344681134) (lf 101164465717260) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 3288473613) (lf 442379) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 918839882200645672) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 7674593222366639472676) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 864785694911365164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913288357932668928030) (lf 136355146301546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260715) (lf 7674728336952530599984) (lf 3260715) (lf 3260715))) (node (node (lf 1008893188419813520) (lf 9150539907251877609496) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 112713432342661) (lf 1053954470104891446) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076843046387410583718) (lf 134703731900490) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133))) (node (node (node (lf 1155211) (lf 1116976279532273688) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 954848891365916700) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 1117004865827602472) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133264076821) (lf 126457528238156) (lf 51133264076821) (lf 51133264076821)) (node (lf 3211529) (lf 101166076330020) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 7822194189957278826520) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565935583406) (lf 9150539918246993887276) (lf 105565935583406) (lf 105565935583406)) (node (lf 141302345490641) (lf 1103512759985618956) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 108863999901766) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 136347495727158) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 1103503967784779846) (lf 136904835915977) (lf 136904835915977)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 954848888546983964) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 15704342582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644907208) (lf 1103512764146368586) (lf 16644907208) (lf 16644907208))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1008892086894460956) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 8560081965106489327636) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 13422911560) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1053958868151468072) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 13691240524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178765) (lf 936838888352776228) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873654419468) (lf 774702707247513624) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1103490770289606676) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 1044949475108126800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 918820090991263772) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 7822338323837052616762) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 7453151215494289850380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980976582794) (lf 1105960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 918828887084204072) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 12885934144) (lf 5302214727) (lf 5302214727)) (node (lf 206716307046488) (lf 6494001593950499291158) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 702645114753925252) (lf 1053958870366240852) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16644513944) (lf 128651317035048) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769429) (lf 1053958869493825620) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 837753102030815256) (lf 6375858207) (lf 6375858207)) (node (lf 17248559289) (lf 900822184887795766) (lf 17248559289) (lf 17248559289)) (node (lf 13134568224772871192612) (lf 1103509463061299236) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473729) (lf 8781587035567761784900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 102265050841116) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8634085135074296856634) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 7305658327697637818380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 102263641554998) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 442408) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1035937872303915080) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533))) (node (node (lf 711652314142883974) (lf 136348502524004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855787295844221098) (lf 837764095402262572) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1654938) (lf 1117015861346893920) (lf 1654938) (lf 1654938)) (node (lf 3211559) (lf 101166478983210) (lf 3211559) (lf 3211559))) (node (node (lf 15101075615) (lf 918817893578801176) (lf 15101075615) (lf 15101075615)) (node (lf 55530505183301) (lf 1116998268757737526) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 1103489672657010736) (lf 128108608413863) (lf 128108608413863)) (lf 3391821))) (node (node (node (lf 4899282969) (lf 900803497418096664) (lf 4899282969) (lf 4899282969)) (node (lf 129204227498147) (lf 9150485866255372320796) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 8265042170506912530496) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 8191246158425383026700) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 954865381221548043) (lf 1187981) (lf 1187981)) (node (lf 91880723694654925561987088) (lf 1053947873035026472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 941365585509941392) (lf 9150539935839179931724) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 7305676355290286866468) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 7822338316140471222316) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 666609718919331852) (lf 1827023) (lf 1827023)) (node (lf 3440941) (lf 8560226095687728234544) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 1053925882802765848) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1053958868151468086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 134705745166440) (lf 57731273498697) (lf 57731273498697)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 10469310492) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 1032246) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 1103509466953613406) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95117487743109) (lf 10469212171) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532859376786243596) (lf 1116978477548732444) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323533) (lf 123158187999296) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 101165002588180) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425491) (lf 1008918473160097803) (lf 5704425491) (lf 5704425491)) (node (lf 20669939748) (lf 1035951066443415592) (lf 20669939748) (lf 20669939748)) (node (lf 16376307860) (lf 8634085149367948017748) (lf 16376307860) (lf 16376307860)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 83569595039768) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421873) (lf 1053936877919043628) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772475619) (lf 134702523695130) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 7305793463174249873470) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109426215) (lf 1053928081825644572) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047094345) (lf 8633995063081749282874) (lf 7047094345) (lf 7047094345)) (node (lf 7315742797) (lf 8559955859918876213260) (lf 7315742797) (lf 7315742797))) (node (node (lf 385041) (lf 136348770959400) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 1053936877918584872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 112163608428616) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 792716003695263766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954848892909928580) (lf 116557293273172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 864785690750533676) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 1035951066443448416) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 8560145025396877279270) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 864774698050256920) (lf 1826975) (lf 1826975)) (node (lf 4765294659) (lf 102261292744758) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1103489671985922086) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 936857580050448454) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 7046766629) (lf 7527136358968959959068) (lf 7046766629) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 1053944574500438074) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584176538181550126) (lf 765688908372852748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 112159246352438) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 900822184887795752) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 126457259802696) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753864851644) (lf 936849887898239002) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 5972893719) (lf 126452897923174) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 7527136367765052981292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 1117021358502264932) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 936849889374634032) (lf 3326247) (lf 3326247))) (node (node (lf 12953297041) (lf 9150503878454858579992) (lf 12953297041) (lf 12953297041)) (node (lf 97926090784102505085681668) (lf 1053952271081603126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 134701986283568) (lf 135805726941383) (lf 135805726941383)) (lf 3211601))) (node (node (node (lf 1188989886728962052) (lf 83572212662296) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 129205167022243) (lf 918820092602056732) (lf 129205167022243) (lf 129205167022243)) (node (lf 59928820162629) (lf 7822338327135587500096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007667) (lf 6125012668180596998164) (lf 1007667) (lf 1007667))) (node (node (lf 1712273) (lf 102263642112058) (lf 1712273) (lf 1712273)) (node (lf 11215908654132547092496) (lf 109957874253864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5704933443) (lf 123158993305676) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 7305703376888051138596) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 774702701744554008) (lf 12550643867) (lf 12550643867)) (node (lf 69823216672799) (lf 112161729380396) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 1103478675124649996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1035951066443415606) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 1103509464806129726) (lf 57731273269289) (lf 57731273269289)) (lf 3318163)))) (node (node (node (node (lf 9518817198302440800260) (lf 3391851) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11544076450) (lf 7084324429206577840156) (lf 11544076450) (lf 11544076450)) (node (lf 5436416071) (lf 8265006138411358617658) (lf 5436416071) (lf 5436416071)) (node (lf 130307900137643) (lf 6051198665889813790732) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 3624206347) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1053928083168247836) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 1053947873035321408) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 7674737328758622568468) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 1117004866834595916) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 126450683117608) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 1035944469373681748) (lf 16577716375) (lf 16577716375)) (node (lf 3293455) (lf 792724799788285990) (lf 3293455) (lf 3293455))) (node (node (lf 12684861581) (lf 7084387477402337886232) (lf 12684861581) (lf 12684861581)) (node (lf 12953575601) (lf 126455380754476) (lf 12953575601) (lf 12953575601)) (node (lf 15772442787) (lf 792723702625468452) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 7674737355146901635140) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 7084387479601361141788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 8265096210403906191418) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 954857684640038923) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 102258474139688) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 116561655005256) (lf 14966989007) (lf 14966989007)) (node (lf 1007723) (lf 855766398478565398) (lf 1007723) (lf 1007723))) (node (node (lf 30238650327059) (lf 15033171979) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104749883086422042) (lf 94564711317548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426767385) (lf 123153758847072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326235) (lf 7674737338654227218470) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1116994970222805046) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 134701315194918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 1044943972181147718) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8486367050803601473564) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 126456320278586) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877774) (lf 882806691430170636) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7600842271574581133446) (lf 6711328779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1053944574500093992) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 136352864600136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14093884496544902398014) (lf 6494001601647080685604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 1117021359777448042) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 8486367059599694495788) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 128658296356966) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7305766433879904206896) (lf 3162411) (lf 3162411))) (node (node (lf 15101075609) (lf 8486457120597125791768) (lf 15101075609) (lf 15101075609)) (node (lf 117111478853827) (lf 1008918473160097846) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394310) (lf 104465953677374) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829))) (node (node (node (lf 221195) (lf 10201653272) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 954848889621086236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 13651140118577370775602) (lf 828752501322055700) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 1008918473160097832) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995625029) (lf 1117004865827799116) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 10200875032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 8486457131592242069548) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457348688) (lf 909804098797781004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 936856486981271620) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1053925884144992280) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850879559) (lf 126450683117622) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 66527500509225) (lf 1103512763743715396) (lf 66527500509225) (lf 66527500509225)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 11544076420) (lf 94568469331996) (lf 11544076420) (lf 11544076420)) (node (lf 48933703852101) (lf 9150449853951027707962) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 828743704692031500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 123154362794024) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 94561624227880) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 126456722931776) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 936830092259754004) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 116557561495636) (lf 86321931657349) (lf 86321931657349)) (node (lf 136902151184537) (lf 8456536104) (lf 136902151184537) (lf 136902151184537)) (node (lf 16510599318) (lf 116556689080404) (lf 16510599318) (lf 16510599318)) (node (lf 3277077) (lf 891813892429758502) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 837753100285984792) (lf 4228112411) (lf 4228112411)) (node (lf 12953559225) (lf 136350985551916) (lf 12953559225) (lf 12953559225)) (node (lf 59930162274341) (lf 1103490771363348516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 8264979100320919928860) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 9150539925943575281722) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833036972) (lf 8559982881516640485388) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 116553870131240) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8634085142770878251080) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 936831191771381782) (lf 893021) (lf 893021))) (node (node (lf 1252030385236410391) (lf 126453166162020) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015911276715) (lf 1116987273641377836) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 9150639026026098540640) (lf 14966939803) (lf 14966939803)) (node (lf 3490077) (lf 8781695105466144456742) (lf 3490077) (lf 3490077))) (node (node (lf 12953313437) (lf 109961363914776) (lf 12953313437) (lf 12953313437)) (node (lf 15235342531) (lf 1008911876090232886) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1103490771766001706) (lf 131407277777095) (lf 131407277777095)) (lf 3195211))) (node (node (node (lf 1368199) (lf 9060024331) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 864776898818342940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 136351925076026) (lf 15772246211) (lf 15772246211)) (node (lf 131407076245678) (lf 7453340366678639755276) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 136348502523958) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 954868679756480552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 954875277900152908) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 747687704002871332) (lf 17248821441) (lf 17248821441))) (node (node (lf 32437673631771) (lf 1106046) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 1576329145188204574) (lf 15704506474) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3309867) (lf 882802289893998640) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880251736216) (lf 954846692342661144) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 117111478853765) (lf 13690830902) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 134704134553680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285))) (node (node (node (lf 1269899) (lf 83571944439832) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1008892085149630492) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 954868680830386240) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 112158642372648) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1035940072937799756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 1044936279626416164) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 8264916047727113371672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935583390) (lf 954857687458938924) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321425) (lf 1103472078591655956) (lf 15101321425) (lf 15101321425)) (node (lf 3506485) (lf 999907981276201030) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 85765531172892) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 8456536118) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093896) (lf 1103509465343000646) (lf 136355080093896) (lf 136355080093896)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 2751766563) (lf 1008892084880736284) (lf 2751766563) (lf 2751766563)) (node (lf 1646665) (lf 1117021358502264886) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1103509466014089296) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 1035913683048103964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 954868682575216704) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007253) (lf 882806691967041556) (lf 2007253) (lf 2007253))) (node (node (lf 801725406134829203) (lf 1117002667811340360) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12550824099) (lf 14227767336) (lf 12550824099) (lf 12550824099)) (node (lf 12544200348022960848916) (lf 1117004866230616140) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3195149) (lf 8560226089090658467876) (lf 3195149) (lf 3195149))) (node (node (lf 10537361557) (lf 864774695634255896) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 9150593961442522431532) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103509461987557396) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 1071971072872398928) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 954848888547098652) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 8265060181606887161914) (lf 7047028805) (lf 7047028805)) (node (lf 1071985919098699946) (lf 7674512144379207122956) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 327691) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 954857684640038952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1116998269160849472) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 828753600967917590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7822122132367603810436) (lf 14228185172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261784) (lf 16643981352) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332377) (lf 136353669906516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 7527136356769936703512) (lf 1302683) (lf 1302683)) (node (lf 17248559281) (lf 918836583665713206) (lf 17248559281) (lf 17248559281)) (node (lf 13134568226422339960868) (lf 1044925281758674980) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506497) (lf 999906875724726340) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 7046766631) (lf 9150422815860589019164) (lf 7046766631) (lf 7046766631)) (node (lf 12175202411205714526218) (lf 123157785346106) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538450182190) (lf 828755799320117260) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1695883) (lf 102258474139659) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 136347495350312) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 13422592072) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007277) (lf 7453250302382673575962) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 136348770959460) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 8633913990591875072044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14899822746) (lf 15435874404) (lf 14899822746) (lf 14899822746)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 10537345169) (lf 8486421091800106762264) (lf 10537345169) (lf 10537345169)) (node (lf 55531042054213) (lf 105561572507702) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1103490772168654896) (lf 131407143526599) (lf 131407143526599)) (lf 3457357))) (node (node (node (lf 1188972293469110276) (lf 918817895927611416) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 129205167038635) (lf 900805695837372444) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132458688581) (lf 8633977051981774651456) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 6124994653782087483412) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 102261292744715) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 12885426216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322190992) (lf 954875279644983372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619))) (node (node (lf 10671595675) (lf 702645111464624152) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956063) (lf 8265060173910305767468) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1103472078054785036) (lf 1826975) (lf 1826975)) (node (lf 3457325) (lf 1044931877553242160) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 10201366552) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 14227767350) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498665) (lf 127555697860712) (lf 57731273498665) (lf 57731273498665)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 1116978477548240924) (lf 6778331173) (lf 6778331173)) (node (lf 4899528773) (lf 136347898544182) (lf 4899528773) (lf 4899528773)) (node (lf 109412288167125515646877738) (lf 1103512766159634536) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112709673787525) (lf 1116978478555529244) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 85770363502620) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 855765298966937620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 112159246549068) (lf 1946361877) (lf 1946361877)) (node (lf 20669939732) (lf 1053965465221333032) (lf 20669939732) (lf 20669939732)) (node (lf 134154714382484) (lf 123159530176596) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 1053925882802389016) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575613) (lf 11543543852) (lf 12953575613) (lf 12953575613)) (node (lf 15504007363) (lf 1103473179177041956) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7674728344649111994430) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 10469425180) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159881) (lf 112162668904506) (lf 7047159881) (lf 7047159881)) (node (lf 7315742765) (lf 8781316788803793485836) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 8456044555) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 11543085096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 9150503904843137646664) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 855785094336987158) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954848893111279748) (lf 116556688949259) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11585104751532957909034) (lf 918828887084285996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769417) (lf 1053965465221365856) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 8633941001194523066392) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1035930175722176566) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 8191291226307494019142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 7046832169) (lf 7822284264148849655836) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 12483067962) (lf 13893214411) (lf 13893214411)) (node (lf 110621361574202983892762670) (lf 828759097855049740) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 112155286749195) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 954865381221548072) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 128656283091016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 7674701303260138422298) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972893717) (lf 15704580202) (lf 5972893717) (lf 5972893717)) (node (lf 12953559227) (lf 7822284272944942678060) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 128651317035108) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 101166881636400) (lf 3408169) (lf 3408169))) (node (node (lf 15100780689) (lf 918817895323631640) (lf 15100780689) (lf 15100780689)) (node (lf 97926681079912863791333380) (lf 13422362678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1103509463866605616) (lf 135805726941351) (lf 135805726941351)) (lf 3244369))) (node (node (node (lf 1188989886728962064) (lf 1035911486239457304) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 6862972516324592599178) (lf 112160655638556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 6493947549655459119124) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 102263037575179) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 1053952271081603112) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1008918475173527628) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 10671579283) (lf 837753097467265048) (lf 10671579283) (lf 10671579283)) (node (lf 96111964126363120197550110) (lf 918828890439909420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555800657) (lf 134702523580428) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 104465953390654) (lf 3211569) (lf 3211569))) (node (node (lf 87650737709102135901454371) (lf 1035911485635477528) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1468216364308684866) (lf 15033172022) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66527500738633) (lf 1103490773510832196) (lf 66527500738633) (lf 66527500738633)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 7527046286976412385308) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745223) (lf 864793389747929146) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 109960223064104) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 136349911810076) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 12885721152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 891794095985967124) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 112158642372619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 128649974808616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577519767) (lf 1053958868151599188) (lf 16577519767) (lf 16577519767)) (node (lf 3326223) (lf 8560081975002093977638) (lf 3326223) (lf 3326223))) (node (node (lf 846763051944411276) (lf 7527109335172172431384) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 1035922480751755308) (lf 141300197744817) (lf 141300197744817)) (node (lf 1053968771877191842) (lf 134702523777060) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244351) (lf 891820484265033796) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 126455045701766) (lf 7379535384781250838556) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 954865382295502906) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 7010456379322219577356) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961593105864873607178) (lf 1008900883591462956) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719399) (lf 105557411676200) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 9150539933640156676168) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 7305793441184017317910) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856673923090) (lf 123154363039840) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105016045559979) (lf 1035922479140749356) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210304249880) (lf 126458870415456) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3375389) (lf 891803991590617126) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 8265042148516679974936) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 102263037575222) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 1103509463195516966) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 999913472794493008) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8633941003393546321948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 1035930177333149754) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 909828289194442764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 126452897726518) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 12482723880) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 13422805064) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544365527102) (lf 828753601907441700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393365) (lf 16644104312) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701855) (lf 136354877866086) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 855780692129726512) (lf 3195179) (lf 3195179))) (node (node (lf 15101075601) (lf 8634031073187070640152) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289283) (lf 112156897542198) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 134703329247300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597))) (node (node (node (lf 352267) (lf 10200743947) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 116558702215196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947084) (lf 9150503900445091135552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 1008911876090232843) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 112156897542184) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 112158642569292) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 7084324427007554584600) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 8634031084182186917932) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 134699570364428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 107764488273988) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (node (lf 1468229558850871362) (lf 128649974808630) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 13282128667113555558440) (lf 1103492972668338246) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 864793391492759610) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458690250) (lf 7010429357724455305228) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6346382602072256233604) (lf 6711214091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 837764092583575592) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 1035933475868033088) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264484952) (lf 8560226080294565445652) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108525703317) (lf 1035944471588290644) (lf 117108525703317) (lf 117108525703317)) (node (lf 12886417560) (lf 15435874344) (lf 12886417560) (lf 12886417560)) (node (lf 16510402710) (lf 126458065109076) (lf 16510402710) (lf 16510402710)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 8486340027006813945880) (lf 6375596059) (lf 6375596059)) (node (lf 12953559217) (lf 11543756844) (lf 12953559217) (lf 12953559217)) (node (lf 13134568226422340206660) (lf 1103492970386636836) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 909834882774548548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 837755299309240348) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325892) (lf 954865384040333370) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 123151745204264) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 123158724870216) (lf 14966972615) (lf 14966972615)) (node (lf 208915397443676) (lf 999881586957287446) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1252030385236402194) (lf 1106020) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015911276699) (lf 94566456148012) (lf 105015911276699) (lf 105015911276699)) (node (lf 1818826) (lf 1053965466563592288) (lf 1818826) (lf 1818826)) (node (lf 3522845) (lf 828759099868315690) (lf 3522845) (lf 3522845))) (node (node (lf 15100797085) (lf 9150485864056349065240) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 105559827677238) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063)) (lf 3244363))) (node (node (node (lf 1630343) (lf 83571943735320) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8265042150715703230492) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 12483280954) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 7453376395475658784780) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 401425) (lf 9060728886) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 8486457149184428113996) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303889002688) (lf 8560036937906308562980) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 1032203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8265042159511796252716) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 1117021358905032810) (lf 1843423) (lf 1843423)) (node (lf 3326251) (lf 7674737344151785357360) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880251736208) (lf 1008889886126374936) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289221) (lf 112158642372662) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 16443179096) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841))) (node (node (node (lf 1400971) (lf 85770966990876) (lf 1400971) (lf 1400971)) (node (lf 59926672416811) (lf 8486511165991677591580) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 8486457142587358347328) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 747678907909849108) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 450611) (lf 1008922871206674472) (lf 450611) (lf 450611)) (node (lf 51132995510293) (lf 128656551526476) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260681) (lf 7305766427282834440228) (lf 3260681) (lf 3260681))) (node (node (lf 1279072873654468628) (lf 774702705502683160) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 864796144299262110) (lf 1008900881242652716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821471) (lf 1103473178103300116) (lf 17248821471) (lf 17248821471)) (node (lf 3522869) (lf 1044943977549987910) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 837755296490520604) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 1053968763756265526) (lf 15503794375) (lf 15503794375)) (node (lf 16644907238) (lf 1103512763877933126) (lf 16644907238) (lf 16644907238)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p36275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2094326515181820be28a7d0e50eb144de06f84a5226d453624e83b3229710541f85143a28602da8a4c7cb09a1451e25e865aa28b0b5432d51438e224506872806a8e2f1c5c05b455d8d9e157289fc6cf06e544f605e80cf05ed44ee304844ca27343943e75137849e106c37351358e1a02da899c27905cd421e843822aa263033c32d482d908e20b433a512f86c22ad2896c23f007a019a860d0e50ee1424e01f842700d11d2e86087ed0e9608a4007800521254306380872721811d0e3a1822c8f33208c3cc512b817a033c17c51298e461cba3aec7ed0eb9449e06984e8a24b07cc15647b98f3a1ee2891c39105f11bbe37780b6a243013c14a821383e6084a387c70f016d447e06c808700d24476872870884af0cb412b507980ba41e288dc2cd06fd446603b8256a22f0b8c1c5511581d60e84885511386c20e1a888c8550f17211c3c5475b90461d6a887c0eb05f144363e8879d0e15442e16582f8a1ab01ec073829b21a9442641a87a28dd71bac3e84233859608ca883c6a1220b1afc41988471089440e3bd875190521d42880c157075143fe0d481448de71bcc3ed5079859641e287ec4eb0ae5416634586a08f1341643c44835906e20d287dc715016d1f5642387d4a1f30c0418750f7870e417e82f8788a1eb0c0418650f38bc63f52878c30506d20cc283fc0e520fd43be25b865a90a3214c42890688e371c6c42086faa1db0c04198878910a620c435050eb896e0352874c1b10705438e02d81b50289427e18090e28eaf096405b909f0ead1d5641f8754a1cf0e141754747905e1d1a872c82f0df9436612190d8a1c70c348258330a1c3214c3c450df81a20e0a86ec30d21b7419c350476f8eae1dbc17350d98076019a383c8410e0d41d684182e68dab41d436a50d7a0ea41a237bc6f710a2413a86ac04f013d434e03b81eb218e096485dc745216721043ab4743a1761d1a377c70d107e1c12375c0b70dde1c5a370c7430e961b8437586f90f6e42ca868c711016d1b9e05b870d0e221b8437386f90f6642ce859806aa19f0eb4866c0b707e21c44865c82f0f6543263a587ed0f6d431e0f5822aa18b06440ec50c387660fda4fcc9ed13f219044f850c180ce000c09b476f90821dba85fc081217b12c406a50b9a17202da391c82f0e4542ee4178710a1731c4c8068136a16f02dc38890b58dce1c8c09f42e9816e1c5417487738dd61dca859c00707e142c60f8905ca0ff01ec0c8907e8e3f20fc38f50af80ce420605b90810df142b616b90ab80ba08ca854c8230e61429e1698382a11f423c3a150a5907e1d0a396c8410e591ebe41f87aea14702dc38890a18dce1ecc1f7509f90821c3a84ec2cd072a0dfa84dc0f9213302dc38890978dce1c8c09c509581f60512392c72510461d22849c13700ce424638f908f907e1be2846c8410e35087603f821ca1171bac3a5508990aa20564238814a10f1d2c05b86eb0e2908761698272842b085400e821ca10b07ac1145083816e1db4840c83f0e1941fe026809ea0fb02f405f8382a0f7017416b907983e208ca83bc6d320eb214437b884390861afa7e4c3ed0a3d0df63458fc886f70df4067837a8f0f1a1c1ec850a8deb1bd43c3504ba0961e22839c6870d5941c60fd81fd0d0541be34285fb0d551bce379883aa0db15342b9506b81261262834c68b209d419e4198777908e1dda378c8350de21e8c1c3506585be0e1a829c6bf0aea414c42250638fee1bcc3d38388a0c33ffc01a505f8dee1e7a82ec04f042d416e34986d4a0b31bdc3cf8388a0af0e2418c90558f3e1e064298780a0a7211c3f950518d0e047c286504f8d661b523bcc77907121bc43d1504d90a2412e4298774a0930c3c800c6bf20021de2823c2ff044a0c5a3ebc8370fad411637887850631410e1a38349060e09c2820c73b207f20dc3bc503d805e00c42cb503b84020b5413850398cf23f6281bc2d304dd40d61688270a06718dc22b849089d720d441b87f489c3138406084eaa0631a4c1b28316a05f006c01883e2a05b07d40f9834aa0570d1c1a5807f03e60b4c138429383e60a4c13750298a26041a813c0ff024940960a880fb0249408e6798d030bc633ea810caf319ca17c466e46b18db21ac280fc125005e086280ec2e70e8620fc3b6501b86a20d2a80cc6990d5d1e5641f8794a02f0d543665015818203440ed501380be1a6c2025011800e000c24f841107de04e4807c7b5201b208c392500b80be12e4804c4050b8316e42e08682a00f031c0668034a00b169c801c6bf0ffe400641b88489fff07d40fb86829ffb1a6c28d805f097210127fdc6990d553fe626180d49fef19f428e4ff58d2e1aba3f2c83f0fc9049e0a880fb024d078e05d80c903bd07760f180bd03b92d665ac835118393fce2be8ff1896a13a27f7c2f91fdb033c0ef4feb81d60e8417c4fe9859e19727f3c5810d993f9636e86cc9fc7147428d869b1fc312cc02f8431076a10127efc6bf070e211442387a09fbb1a3c29986a29fb70d643664fd986ae1b327ebc1f904dd3f5635085a11fa720cc3fec8470ff93f4635f87671052212a7e7c63b0d993f362e8823a89b3136426f80d49f971a2c35985db0bbe178431f8fc98d421b4c7e3c8311f8b214c4284fc38d1e1a8a7e0c66706193efe3178b229f7b1adc182835f065d08ee0fc82d10475) (ReplayFast.packedGroup 6 0x1a0a847d08f0455485e1668391241d485690a839f874e0e7c36649d587fe275290ac1951fce0be417d80d3013a139a909c4b3080946fe15091bea423079c896908f0451270e27e89c2a41f03bc17c520d88661012905d0010621482602d81b501a90e6e1cd86cca40f00e4210846f240b01a4901d11d0111480607d8153024947fe0db8144a3fb015c1f451fb8c6e18928fcc1b5059a0e441bc51c7857a07ac03b90fb0eba471a8c1c05b230547de2c385a4a3eb0e54166910ea3e70b0486851f18afa077a8f7c1b906f1057e19682bf0e561d540af800f04b90e5e1cb86cc82bf0cb40ce815ea3db0e448f5c2cd05f147a61bb80d4a3cf0b340dc917a9ff306e47fc51e58cba196c8f1c58d0c4947861d683eea33f06d402d919ea39f130c8e751df80260fba8eec2b70b5a19227fcc2db1ff1476e180832ea3b316a430051d78df21c7c8dc51d5806608628e9c30d0eee1e841c346e9a01a1ba2876c4b309c50a9607290ec85470a9415186cca2cf1fe438b86f90f72459a8e8c42b00dd459e8b3806aa03b407411551498ff245228e7c2db0cb9473627e8116a25304e48948160a3971c7437451c983d61d548e3c25d06560de28e2d13500dd470e26083b5080944ee06f842b227547061d683f0a37f123405151bd8c720aa28ddc0fb028946e60cd80f9027146de16d82ab89820352153c2ab0d960a9a8dac3b508660f9a8d9c6370d9946c680185a4a35f00bc10d51ad86560e141bc51ab81d2122c05151a9876a0f9a8d3c639055946561c9831ea2fb1db4173516da29e01aa3b7c2b503d21dbc12c515f8d7e1ea41c4515987721a0a8a9c19f0ff1452e3548320a277128c268513785b60e0289ac6f90e3e04e288fc30d062e43fe3c08774a1e31d24806813ea1db13a48cb84e4a1af01340c89194a1a743241f8509f81f204fa377c0730ddd1b5635986d4a0b71a3c876500980be402280fc079226d3ff67fe851ca0170eec805425780ee095a80cc0e122bd3fee03c913a9fdf01e48b6455d895e1572429c2c322b1213e25390c2909b1acc86b484b80e6447a1bec6b306f921263429018908f014c80f484581d63fba420c05f22f920fe24f914a906f01cc8a9482f857a434a414c6b7213d209e35b90f0904b1acc82d460f8d6a183a306c6b50c19182e35a860a82bf01d40af408b80e6022a12cc07704b1058603a816082c701d40b1408780e6021a224c0790891111e03c8446889701e4225408980e6022212ec07704b9113603c844c8da31acc368432f8d6e0cba19ac6b706690cce35b833286631adc19846d38d661b4a36bc6b30dad096e03b825a903b1a147fd481982aa43fa405c83710151e1641b87848fff20dc3ff47d3908e1f4a3e2c8470f891d8e42387628e73211c39c46e5905e1b923fcc83f22691eee41f881c8f5720fc3dd47a98f561ea23c9c7ab0f251dfe3d5877e8ed71eac3b547538f561d4a39fc7ab0e7d1fde3fc87f68fb71fe43ed47c98ff21f2239ec7f90e79204e4148818901b20a440647c790521f1a400c829100119d6429867483df214c0f7480790a6204a3cec853100d13c63ce84f090471e7441348118f3a20423f7c79d0fdd1f8e3ce87e28fa31e743e847ed8fda2092407c7ed101d1fae41187ea8fc3208c3f046e390821b8a3d6c8410f591afe42786be9057213435f47d3908a1afa3a0c84b0d7d1bb642486be8ceb20ac33a44f18fa613c20f7c74103dd005637680148dd31ba400a46e58dca0052371c6e300294696196819d057e0dba119c05d0465468e34b906ea0e71a64839503b80fe40ea81ac07f206940de03f90368d631a143584ff58d0a3fd2813c053204d0a4e03f8292a34303b47f940a780f6029a051c07b01453f3602e8fcc88bf020422f423780ba08da11ac05d046908e602e823884ef01fc13b426f80fe09ba138c07f04e109ce03f82729faf01fc7eb427580fe09d2355c6850d551436343850c880b017c202414580b60512050c07b0141027e03d809e814b01ec052450b8d0e142a287c6870a1d1abe34286ae8d5b1a14356417580fa05d211dc05d0475467e16d90eaa33b016c0d48155028942560d4805b02a242528cdc59300691bf637e882f0ee20baa8ccc77b0ecf20a43b350d981be43628cbc48d1fcd4656072807b0142027c0ec91950c760d54154519581ca01ec050809f03b6076431d82a31fc9464e31d82a89f9f1b741aa8fce8eb709e483f47318eb61cc28c8c0ed09c91e6e3f6879a8f871e743e1472b907e1caa8c7c07301b60a140218086a31b0abc8c5c0e705f1462601883e8a30f01f40d9917aa30b083c7ea50ff80ba43fa8c1c1a901a9050e0a1851e8e270ffc28f40b7816e1c4c41187eb0ab144c60689130a3031c4c05b517f835214728bec0ef096603528bdc0ef22f312d406a46ef8dde022a8bbca2106ca28d28bac2cf05f11c76411871ca2e71ebc37c517188c213928b7c68b21b545b61d9913a8e871d0c05b5085857a42128b5c7b10f7b21043de47b380fe0b2406a470d816e1c3441f86f900d600148434711816e1c34388883f105e1be43d9916980d2459e00383eea2cb039c8b051638f9613528b0c05d059603528afc421099d45660ce807522b1457607280d4a2b703ac06a474b862a1d2a8acc0f922af0c5485b515584f2085a8a9c03901151c5605b87150fda)) (q (ReplayFast.packedGroup 6 0x43c6878822ea79f032405d81e106ae076a9e6c365104a4f2e1c393c98f52216a9e3d03f0fe94f1606580bb05f13a1674282471cf14f0e121823f1dd14f0600983f690bf090c42f53bf802e009410c53bd819a02ec27451698dfe1ed420a9168a7770adc84346e18dc208aa9dcc351068d4ede1d6840b07dd4ed60f393b3858a08aa9d8c3f1016a08aa9d7c4cf228345043e753ada00e10129d5c4c108094ea62c68626a74f171498b53a5a0e242aa9d1c3530d9944fe0d282c7227d427e0cd909ea743068c87d539f81ca062404f539d817602e41db805500694e6e15e822ea733068409f5397889e48c29cac2590ebe208c3245353a6a619229c9d2670d4913662c192df09b14e463a088130c154e3e9c78967022629d29c7c10f022a274a9c3c05d046a00ac06a501790661ff42cf47dd869e1b323ecc631270d141636e901687d70f1c1f585050cde19cc2d29359061d0fae3ec87dd10021dfc1f5538d8ce20c429c5c3c7271316242cf53478cca199c9a35387878a17bc2cf538583564b3a9c1c60b21121b429c0c68b0d3d4dfe22b849688f718d404287410f8e11ea94cd03f0ffe4a64187537d8d86114424a537b86b218ec04e82aca313006c8c4537986ca0e228f1c08100fe478a3a9c8050ea609429bbc20f255d4dd67868f1f0c123ca29b9c6db10394dc61ff85daa6df1bb481f830ca11f423c035536d8aaa15d29b5c2851c8d4da610685a6a6cf020403e8542a6cb00ac85552d3a5a615ca9b1c7db0a014d8631f86d2a6bf0c3c9aec77f107a1a8a9adc5a126b320043bd535785fe043c187535585fe0c3a389c69b0e251c562548714a6a71fb487d48a9915217c44a15351a00243d28f2d1e50c454d3e419877721e94d362c485a0a4e31524292882b0dda1f6c938534b80f600a400c807d0256065a9a4c109032d4d1e2819345861e4d0e3bf87dca68300e4033533f85f20a9a99ec7411002167a99dc2ad2673031405c82f8a47f129491f533780324cd60158218a08b411442b533386324cc637a883ca65f13a424a532d86024122995c08100fa1512994c03900d2447441b53279ba61b3282bc68f060a0d7c82b53258d321ab293cd2790dd94a7694e8500a6471a6436d86aca6430b2c98b531f8d824c760ff82010d054c6e341820106954c6603b82b521f54c5e0f88234a62b4a841ac80a0a62712941d983f722d61132988c0ef09cd48361da920ca61f12a41d985b107ed4c362d883f4a61701e425387f8a613093c7935307858606948685305829a04f22adc56d0ab54c0e0d8834102e94c0634886d2a5ff03ac0d580d4a5fb0e8417a52fb81d64be60d680d4a5ef0b2417b52f589661392979c2c925e53d267a482c91eb94bce14792f183e609ba666c5ef19994bbe3199004a5db17a42f18cc690a3214441852eb9fa61a8290cc51124314b7e02d92dea5d316242d252e788ca118c71052e5a20a3f0a919d23307dd4b8e714814d1c214b863f187029d5b05240a78eaca5bf017c28d52dd81da0394713523ba4760fd296dc6090edd4b66029812aa5af174411a52d5817e0782969c7f71055473602491cca5a3182432552cf80fe0b4c06a52cd8c6e1882965c42509fa14da38dc42509fa1c6c03452c981e603e4709471b8e36045a246c48d09cd4b1e0d58380a58b1e841c452c3835602fc1c052c180ae086295fc05700694af60f4828122314aee17883550c76025415652b9856a07a413d8258a56f12b42d583f0a54712e495152b583620d0493a52b3868240da306c60d06ba094c1a242fb81ce028a17ac2fb017e0bd23d1d03f0f454ac61128f18a55f161c2d052ad8f3a1fea42cc5730fee2162955c6db0d9904be07e8174825304bc00d8128a5530b4c1c052a781d2139a952c31d0d594a8e1dd840487d70c4433885a487c30f8400f83eaa54303a4051529f85fe1dfc186529d8fb620aa94dc62b24a14a66338859ea52f1f543fe859f0cde140294ac54f079211e2949c36106654a4604e928f82da065a946c63f0da14a2e17f836506314a263a088130c1d4a1e4038760a50b115c91352838f1a40fc87c528184ce406a93fc5550a8149f622b853ea4f70efc28552798fae140a93bc68b0d4549d6169837ea4e720cc3515271906a140c33286a2a4df048c287524d8a9a4932936c5250a020efc24c84c50af149ae0b68540a4d30d443665267a2120e22932c1cf037e0352931c115030549863b5828aa4bf204c3a0525da1c21cda92dc2670c410cd6421830121c20cd292cd1050d3d495e1338344a4ab0c0419a525383e609c2928c07900ee492a927d1050d45493603a80730301492e2c4860ea1d30b4c1a090e8a4931edc865908b21a2002c115524780f212a43fc515d80f64572922c0510141490e0298218a3e303b48f85241849e48fe1d9841b247b0fc491dd17300d545e60d680ed22f1213e427900f027d48e601f80df049e109c03552378b1a187a91ac03f081e0fc4919d17300d148c62b2853ea45f06bc0808174a45b18ec24b522b8b56192209bc1a1062a04da914c50d07d1489e2af853ea44b03f40d3818702e9488e06e804508de022a3b7c27b0edd431606984e4854303ac15090c4a44303bc17b521f807a01aa8cdc595233548762e385cd0d05165e2cb8682854341fc0c8804d054204bc343839ea4370b341c05219877a) (q (ReplayFast.packedGroup 6 0xf3429384ce9cfb076c28281d89ccb18c42cf4e638d1a161c80b86a09cbf18c47ea4e518b0e178c35088330ffa20b435c859e899316c49d940cd80b6101c06684c90832105475e93bd00b613240668419082a3af4a01857d1d7d39160c480a091571b447e386a290ff079c79b485f82121432149c3370525133644d811510fd132626480cd00ba106420a8149099a506479c885f03aa4f147b180df21b2090c15b86f9214a4efc782921103ce22aa42fc0cd082a1064a0c84c91c8a217ca0a8f6290bf017479c814910bd1336066840727a21334302857a925704544954e45a8323eda718c0f302710a960d18138819b017c06684071f664fec9de40cd89920424203805f00b6009c00b9415283603347568f6108563d7c72f805f054a394406c805d1e26118471886fb225a4efc7764e3181b2017c02d8eab00ba3c4c01d80230e0e022404593bf02ee05e47be8eed1d960a0486b8f4124224c0c18a8f54819b101ca0d8f010992017c71881491c8a03341528e9504860adc86c86f9214a4efc73e81e723b208aa730c3a52295033602f8407019a02ec00b94131cee3a8427193151fcd3916718814901be505401d840700be391474a90d90df21bec38f8707277e3994730842b1cc5399601380171cca11841f24e458212009c00b8e451cbf14341f14e459c8a4efc7be4e4588fa11840a480df0076019c37c86fb0e3e1c1c9df8e45056e39948d08e5e9ccb017c0128089011605e4375827904fa3bfc76192b31dc9397e02f8e651cbe068c9854e3181be00ec02f840700ba016c00b80251d523aec121842b029e3ae403386fb0e0e0a947188ed908c2022c13c8285042e3a8a152cf01019a02ec00b82a509164c5277fc05f00b63a8c77f80f3026d506e02f941728334fec2664ea1880e017c73b8ea11da1505ea0b842b084a3e52a0bcf9708423eb2a0ac3a12789504e73b848b1da150460ca86cca7b7109c6f750d780be008c15b82c3057a3d549818f409efb3df402f93db047e3bb284bc0f3212d41fe03b81eb0dc5045e0208179022d0a86150907f052e435aa07c05f00ba1a6c2ed540d8d361482375c28501150e8e41c86a487370e8c1cd44d38dd6134aa05c2551f79502637986a4a80f1dfc18944c98992500e2aa92dea8031a849fad067061d431e06f8243056e1fe484c86f90006019a7dbc05f1f673ecc20c84151f053ece7bd842b1ef13b467688f97085e3e6a768c425084e3ed244ec40f083610647d4457b8832105420d8fb889933b4420c8415113a13242bd940128063e0a7d7c1eb210d3e9e319821106263c0e9ac85a68af7101c20784191f5e15ec7d38f029f5f3c046f84fa78832103c20386cd1d4215f47d34f038832106c20a84071e063ee2768ced100be4fd473b4ed1913a13242be8ed09f330af48634ed9819a02ec2724ea1819a02ec7504e459efa037c02f805d1db2391401e8285106e44740334f7d85be090c9ed4ed18af6101c06680bb00be3ecc7be8dfb084a10ac7cc8faf28063b422bdc57b082a10642bf85811f6d15ee02f94071ef63df4215857b1ef1501e36c86dd064150164289058a807055c011801703260492a00c4c927f715f496f535d8e8e08aa79bc23d27753cd686d93549e073cbc9e885fc9e03009c00b868707cd3b463668ea18912139274fd35d21f13a7611f8ef8899313244994e998cce0c3a74bc8330eee4d5274ac05f00ba3cdc2158f349cfb3c0c2158f009cef39dc215842d1f6939de7d6842f1f61227644e805f1cee3a542158e969cef017c44e8e990afa133244ec4c9080e3a749de8415113a4efc73b489d80ba39f411f889c9d3b106420a8ea10afa3a72264c569099117762c4862b0b4115de33e851e89933a7c2f084c91da210642ee86a510761fdc2bb4fbb8b0e167a7c6c2c30e9522ae7dd822a8bbb3b4420c85dd0992101c9e880cd0176017401284e91e72490c782823f11553b469e88ed10a5e255a768c4c9080e3b42797c69b27a93b4606680bb00be3cba74fc4c9080e033405d805f1d3e3b442178f2f89d23eb2768c407019a02ec02f84e91f613a7e20c841b0992101c06680bb09d23ee22eec4c9080e033405d93f50bba106c2748e9e9d6f1ddc18945dd8992101c06680bb00be3ada2ecc5dd0cfa176275bc4e91d29214e20c8f7e899b101c9de44c980be1054264842b1ef51326210842d0856105426484cd080e4fec0a3940527a2032405d805f00ba016c013801703b64f3c0f08187074a0e4ca0086870d9a500c1f28eb71e5e3e344298ed0a80b4fec215841500be016ca0281491d75501620a842b00be3a5aa01c629129e255c49f8589202e1a92a00c05f004e005ca0053fb884210ac20a840700be009c00b93fb0a1a50061f38f96a7ff1a2c36853fd88ae187a9fdc15710e94fe60ab850ca7ef18ec04e8498a7eb4f449f9c4070c094fc61b09068a7df0ecc223509b8336426a9f6c83327d71ddc18653e9841e43d29f3c2110c66169a9f2c013000a48f24a7c637129d4f8e01f8069079f0f3c9f0c7ad0df54da63199368a7bf1be43d783eea7bb044c2844227a25a1be411387f8a3a70bfc8e95235875a48d29edc05f00ba3b641248f12a7b34d6418653d7a1820b9a7ddc0c900be016c75e8fad062a16c47c991371f754f5602f805b0a3d4f4e3d683cca7a3017c02d86990a3d) (ReplayFast.packedGroup 6 0x53a69ac8312a9cf162435a82ff0d26536c3bd8775100219d427a8fd6a9cb0844a52d4a51f854fb610882ff27da1a8aa71c6a310661ff43bb8fd709fe0c4a905cd5f2416301aa70c69b07fe146292fc5ef24bd52ce34694b2a9bf149492754dd8422536e17f830ca80f501c35f54d9a9a634d2a6bc2110625535631594d48c17162c320860aa53f4a7c35f520b8d660bfc9054cf18efe0c425b5ccf10c6618c45b54cf1971a18d467854d58c5e18b45b4543da87a177aa69c52529a30454a2d54cf94d65334534854b14e553362a6855319b529ae2a785490aa229aaa65c04f014153266368553149d531e1b2915ea98b4d6418854c385be0aa2a60c52528b552fe2588582a8b74d1ca2d545786ca515aa5ec6730a0d52ee316862b19d152e6316862b19e952de3ed8508a8334a5ca0c5067a0ce1a7a79ac68d0bd63cd2a5ac15b0a8152ce2f186a0a9631df43bf87db0d7e19ac28354af8c62398a976d2ed0a0d52b61dd84b908bd52ae0d381ab069152a639c87a0a94f400c2d054a585fe4fb2a51c09b05594e4635a85890c564e42a50c69b0d05527e9448940a93b11f4285549ba12a146aa4cc4b109d1525e87c830f05fe2eb258ac5f50bd22c525d8c2ff17615256a2586a2a9270204285850d076e046c01a5491a91e32ec29a89dea91f14bc29989b8a91b03441c0526f87be49baa45c3552555522607e8124920f0334483548786ca50a21bfc1b106fd521608490f8a907056c92a54818062007c095547f8a4a49b4352547d82120c3aa3dc2ff062151e626e80d4a8ef044c18754758d0a1b64366547385be0e2a925c62b249551c62f88b24a8df1a4c1b286d2a8db06ec06a546b8212056c0cb54698cc61a7a936c83310761f543fb926ca8cf1a6c28c54658d36177a98ad31523b5518e35b932ca8c3141c3ed8802a2df45bc87c5427a84e215aa2fd35528bb4134369545b8d464bfe41987770faa4bfaa2cc0ed09d1515e3bc9354a83f1acca0f54558bc2175274cc7d30dda20cc81f8e990d41514e34c8518a8a340fc189544f8eea0c32a26c6411a3d512e75b8832a8930454a215447806a0c243415445a52e20caa21d3550f460e2a8a4c0e3229151062c491858be24612a1fc01f043150f633b86cca877044c4d0543985e20ac2955c685255513ae27586a4a86f495482590f4a86b2144351543389b6160aa18c4dd285f0f6c24c542d8efe0c3a74bce971f8550ae9fa8fc2a853499c7e15427906a4162a12ca97022a349aa11d03f061d50860d380d4a83f1f4c4199058a83b1acca0dc7d3283320cc9c04a658a461494532541585920be2a09c8330d3d4fee8208312a7cb14249a18312a77f07e41688276a77b10d42ef85fea76703f409653af834e077a9cdc4af0ddd4e2e3158a8aa62b4444369530d8c563462944c6b50c564a2297fc50325db19cc18743358d6e0cd2944c58925114ba6359868b249d441688286a4a5231ad4927524181c24eba23dc55308f548ae2529240a453015c914505b8d6e416a731c5e31cc545a607091689da3038c175455b8942156a427c1a3109d3aa6256922a8dd718e4754411781ea045a021c0430dd5227644e8ed0a4c3067c0b1525f8c564e2a246c0e90919481e256930c999b178c66651f181de4bd28dfc2cd25fd44b61a99290a0bb03749034257857e095a7fdc4a91ff53fbe2528fee8abb06942ae484b8072212a81dc1fb046d111e24e8446a05b0b3c7f54fd78c564ba2773c2d925ad3b1e1b288249d8306e489b4ea3835a47c26d0c0e9237d20de06c88369aeb16ec751429385a60a4a6b5c6d92649206e18e93228ed7186481d476985a23f5a3b0c62900f201cc03b912d0c7222f44a0821105161dac3b487611aea1afa3b0c769225a250440d807300f218a403b8639117a0844145876121c24844474846100ea35ac7638ee7009e05b40534d6b8ed244b44a0807300f218a403b8639117a0844145876121c24844474876b04da41746d086be8ed344b44a080730c5201dc31c88bd04220a2c3b586150ed235ac35f4769a25a18544a080730c5201dc31c88bd04220a2c3b090e1242223a436580750ed214f4760902d20b91da6039862900ee22f414587690ec2438490888e90e7a49ac03a807303022232928c45f076e143a919c5b10dc1150e0b68542a42301d403b9254a25b44b44a851d989860b5406a48a78416229a8a5d041061d44b635a86291282497c92850e384220a2a86cc1f12155206e4a0862900e601dc86c89130c6e254445e92510422498440d50d98c76244a86bc5e7041a18cc9575035859608e27dbc02f00360862388c711000200349194f7d83e208da7b0c0df0dc13d7e1d683f29eab03a40524f41897a0b5430d86588dc34f943704f3983d64e6a79bc05302593c4e7808d4b0c6233fa780c62d0c5633ca73bc9e713960f244ec4cb386960a3c8154a6199660454530457b8af639da662ccc925da331277fc72502793b960f382c304513b660d9812e9d971a0c8ac8ec38b2200d2223c3af08c6111a75fc38307020d3c1a54ebd8b7a4eaa75dc1f920693ae608090e29d5b18dc2c984550c3d3aae755820b041e2862755c9fb0422282232bc69b0ba9195632a80d30cad3aa613382a89d4719f433c9071059608d2750c051013d3a5620e846f008a037424f83ad276e1ec486587ad0f9e)))) (q (q (ReplayFast.packedGroup 6 0x301ea958c0705fa152440b95cb2b3e56b2603d52b102e1524ae5959f06a605b41a3834b06ba094c9a4959b2b92301aacdc35302da0d2c129834706ba1524ae587d32b7a4a2442a8667088a566c8275349a692303a821c4450a89028e0b683530cfe49ac2a2932b0aca159c82180cb017e028c0f055cb8c6618ac5cd55c982da1a4c93f86d4ab8f205c6a855c581c6134232bc6810cad0e8e40083a2ab8714cc4ec552b902e349a586c5e30be22c32939c68f24e5538ea7184f909f654aaae0cfd709fa0c4aadfc6330c562dda9a6c69f1fa64d329a1d3430a0d508e0e680d4a6370f241e38caca5ab0f241e38caa902f56fc69895bf1a761a141a9816d0d324cac935931b0aca159c2a282fd06124f4422292d50db61f7440d81452b82073424380d5032e0dd4084834904a6492ca118816814756dca56845f0a3e007c0a880a2ab6f05b41a984532b6e55daadfd2d52b7e57146a786b317ee206c17f86850db6570c34c835302da49ac98d87dd0ace151418481452b82120c243850b032e345c08485492091571634292d50db6570c35a95bf10361a641a9816d24d64c6c3ee85670a8a0bf418481452b82120c243850b032e042482485491a3151de17f9476a9e30844a7855bfa5aa206c34c86db0d0a0d4c0b6932b24d61f742aa85650ace151498d862927a2111417e8309028a57040e68483090e0354285819706ea04241a482532b7e1acc18790490ef61524409924b1a4556fe187877b0efa204c3fb8d2924961524adf89f4ab8718a49d1534984220bfc9a455c18d3252b428f485990b2413a8d7c053235d56fe2938572aa5f142ca97850caabb5574317862b171d56f61089348ab773b1c826d04d29b51d961088765051556d610795b4a5ab1a141a9816d25aa1a6493585650a8a4c6ca56845f0612007c1db80a30a1604ac0a8851ea5ab05b434283530d324cac93585670a8a4f44229931b2aee410cadb92d4a6374c6caa055b98d221b52a86c6b52a1956de08e8099032d56d6a6d935926994f669ec934cab670e24ad8c7a3061d56be11285b4aaab0f64aaa547989ae51e2155c05f055556b6108936e962f082c58b55ab82da1512a6ac1132b292daea6a8b6aab530b649d24fc78d463f1c36955a78a6232daad2c0cd1205568e2658cb4ab4301440cb52a986964aa41a352c786960b4c963558fab42343aa26cce30a96348c35a87d310aa20cc694958f20b24ffc29785e10c7e5134ac88cb4ab43153c67650438702410aacfc6b30d6a357aacec4bb08bd563e691958f17cd566e2aa8542ab33152c67153718d364dc2acbc3ff0881565617f9048ab27199492754ff8a5a53faac8c3ff0cad563e35a92e4ab1b563431a862d16ed5636670862f16c9028e0cb80e50145330666089beab171494294852d136d3306293852b19815626689852f1971561e17f868f062d3f8e84a8fe293c7278c63d4c6385c60e1a4f1c52f18c526fe4f189bf0a46276aab3c0c32acd4cbe03d80810172031c9974865819a2192010c07d004255f2ac2d5770689560e012820304d20352ac0c07d00565502abfc68b0d1e1a34601557d868e0d2403f9576aaf701f403f8348aaf302e406181e0aaef0c1c1848034aaeb01f403d8196aae7065c07281e08ed70d143b58682aae30edc22f556f8d164d7aab6c78709d14c062a592e88c1b162c320860d260155ae299852f20a226eaa7ec25329f951463399450a7974f2c369556984160c32ab3c0cf0372410aa3ec2d90bb510a61298428a8a351f42874765a8a21d92ab2c1152a9d4d263768741207e1d9c188828b01064d22ab1c20b29b555863e9838b8f420e2aaafd55303093b2e01a83071d953026345868f181155766a58633173154c6a9886610cda4d7aaadd05927d73f54419867127d5556633393d8aaaf013404f5555823e143aaa9c73b0e7e40fc35f866d061d55469ac92aeaa9f15340bf554d8c665512aa5c211041e2aa2aa4c10f28ad551e81f938caa8b084494f55438422083c558550baa8219fc2ef950b1d760b5c1a4554186960d1c1698270aa7f4b945fe4571899615c27cac2431e4110a61ae8348882f10a421184171f2954f63408344a1fb43f4351514b85fe043c8a58182aa77142c1df9510aa733f4c34f55378a161434a9ac3b72a6701541f25531a49e1bb43339422aa5f0efc084952aaa5b082c585552ba9d23f5aa7cc62b29f154a61df81090a1d549e9ad8312aa4b217c9aa552386ca521c2b5952187124f244125519aa32152c2a68a6caa3f5474637855314a154762a5854d1499546e2a98a06aa3333a42a98a7c94e329c46778553150929c62a5854d14e1545e02b80530a1d42261718fde8c171904305908926015456316862b19b9544e10894f48de31bc435051d386ca474aa88c62b25d64e22a87c60b211254129b1c6330fa5200e9b18802954308441078aa0aa1b400c9c45271822a49c2a85d0ab0bbd542608985029f831dfc7e055078a460f1c28055058c821a44368527385fe20b4939550387924a5aa80c52525d153fe089945aa9fb056c1a454fb8a4a2faaa7cc62f16a553662a894d8a9ef19dc33c85d4a9eb082c5805345a68a1422a79c2ff1d560c32a6bc6ed207e535aa5bd4b7100553c61078ab2a9df152451450f38b0e1a3487954ed85fe1a5433a506586ba4192a75c20f154d) (ReplayFast.packedGroup 6 0x4dae1b08c629dc73cfc9b58ee29e8b3d147a7827d1cb5266e040899aabbf0d941b08b2aabbb0d8419855db82d61502aecc2c9059e1882aebc255065d06be0d795d5820205124cdc3b7006926664cd85251331574e3048258aba31de418655cb9e9e090c79155c785ae08d232fc2db0cbd570625f8404a5171a4c94555bf98c20d7c60755bd86c20e22ad3c16b2b4e56deace8544ab4f14fc2a0845f02d6401aaccd4db21fe4a2aa49c1670a813ad6345933324ed3a3e75a8e8e978b524c5e24ba586c22e929e1c03b00d144be5648ad906be2ba2660c20b286d2ade660912f156d3d667ac93c31dad563e1058250ab13082c87a55838372146aa73cf4f1df609ec7a24b5d96be14945ae51abaafe493a7e3c05123552d8e5b18b870a462dea7acc24929cd138e25a84e29e5b3d641218f2c99830d941b48aca912f033444b49b5998226d42998cb0998314b429289b6983b1a2c7e348ab8d1622aa5e2cc1d06d22f124dfccc1137e569c688556b86423e22ab3cf5104863c9a49bc92d12c6149449b555b806a046c286553f8aaa47a2a93d53f2a4e5622aa2c09d092931ae2928ba893c7278c6358c850a46323a4f1c9e30a521494632553f99b234ac2918d44aa4f14a42928cc29d6b052475a54eb86c20cbaa73d3c31e1d538e1859158a98b304c1b48bbaa9270d941b08bb4a91f059c2a2546d8f0a215aa2ac0ff0d0551360e3946ca857093c1238f0ea84f0c0417f8baaa7db4d3c82c504da09a51ba9c1d58f0a925662948cc0d06be317a905c4cb241549460dc8380a4170f0c2918fa0a3d3509c9ff506f86ea47a2781c6390a0935361ac809105e20ab2013c017004e017c1f4843e99a31a2ca8884f9283d32be8c28b06980f0844a934b9b8be22aba4bccb9b0a5214b44bc4b9b96ba14d44bd4b8d88fe1b325c0c69b0bad2c5e781830c93e7147c8ff851893cb1a2c3478c0c93af18147c449d58422556a307c2530c1d25560c3850c8c1f111430745e58bca355a4a9c5ef0be22bc2492c3ff087d248635986b51a4924761b28386923317c457348c1877e398a1bbc3c906ed22fe10894ea9173028c439c55f24d518f631e947490db072c18f4817a7921b4a3f8c7bd0f9910a634b86d920dd0dde1e38cae814710a46988429102e028c6a683770a4a14cc68b905113c90dde21480a317ee205c21480a31a9a2e3458b94a4814710a43f883770146152c436853310e64144285948f07b22712439c54b0a92247448c8cdd13a605b4adb854490db0ddc3f8842910da0bf41a9816d24d615142b29251021255bca158bfc90db028c2a484291a31028e1bb867f0fe210a4051905110e614cca47850d0a164f54436812307aa55da45bc5251a31028e05183772aba0c2433f87f106a605b493585450aaa559c22288b70a4a14bc29981c9118122de21487f1116e49ac2aa868b21f90dde1bb80a290e710a43f888730d16557494848b79a3a1494439c6b5172618bca9f487185fe57323f8d5c708531fc469d87f12b060c2418382fd085221c4439850d0a16042408f8123077e22fc45b88b912fa00d429a83d516bd21ce43887f110e62e12438c8170fe23502214c871180e1fc4ac183070d020bf41a9816d24d615142aa844508520844490892517c213e427d88be924b1624315868f1faa538c2f185ef1a26342c658938307fe539a214d58302da1514222932b0cfe21c493593d50aaa301c2c4862b0fe21a041a98b33171256f434793830852543cadb90590c7e2e04a569454924318ac35a95c12a8a2f82438cc070fe205b493585450aaa11141a9887110e70844a528bee90e32ccc5c4868f2ba11fc6ac18309060e205c3f88921124a1434285811f0246254cab5853307aa21c4439957692a725544a989f3006a14c41ea8cd0924b24843f89583124a0bf41a9816d24d6151425d9251021230249af49258fe2205c5cd821112a6572c4aa89212b060c24183835302da49ac2a2856524a20424091920b006a152c2298d0092431fc4ac18c0713aa14cc29289d72b7e24945f28d2512422ddc35995450a9605b42a295b719c127563f88c07181227542a48be527da2dda4ead26b0aaa302487e48bf842253147eb47f1ab060c1c33f835302da49ac2a285650fe2494409193d529251fc60b695830a8a111493585650ace155499580a3117e18ac18486810cfe1fc429785330a4a4f5446095b7289923060a289b513ba147ca8789d48fe305b42a2844503920d4c0e695d30fe215cc2a48b7d166225ec2148fdc8fe31fcc3f888151f8a492c129834906ba0dd483488c101a9574e31586b504224b4c2a494a517d21a2cae8c6a3085320cc41888151f8a492c21490688147028cac155cdab9a143245fcc072b060c1c17e881706a649ac0b685450aca494408481232b9e22fca4955cf84220c443bd880124f63f5a928c50f032e121492855cd82124122aacd5590b41572634d86831d87163c76155c18c561ad410886ed207e1ffcae055bd96e214b44be559b87ae143aa1ac68b28690e8e1d185a0ab070ddcac0c35324d605b42b392a8a69b18ac9a6552b8be22ca21bbc3532b020ddaa85c38105b60b5c2ec4c07980e571aa73c63f2a154d26a73929ea05718fc2ec4c07902e350440b8c0717390dde0b6834b2056550475d835302da0d2c100834706ee49ac2b281cd2b05)) (q (ReplayFast.packedGroup 6 0x41dab45c6390b1a1882b44c20f27d956be34a95aea207440cac7476b86861daaa61c35f1f7a0e1c12994c2ad0f154482456858d0e3f6ab41c5451db214fab40c21127d54a5e94b9412abf3098c80d547da8fa1752053c04d014d506616b93a4a663083c9f54f17898657e2485c3690d1e17ac485933120b13bce1e1854f0c6217bca0c490b844a242a76fcedf048608fc7794edf9dbe092478b567f81be093cb1f567d806600ac012801d06a65612921c1f12485592eb25824921812756345863313a959ee286850b00aa4802b3cc68b2a21497e92f85292a7159de286846d80aa142a235c369060a0cba1b1c00701c201ac38187d10e021dcc00684a31da257148a1836308da11ac8af52a1890201349504c9f81fa150260cc07f05aa57fa116c2c304592f0664f8c1906d22f02919c4ad24650f3e01f83af08d20f3cb3ac0d900d543de7de835f21ed3d46b3a8efd1ea208f47935675acea092c1208f0eaceb3ba41228ed6ace70f14732567181da160ab37c5510fa559b620583ad03d612b48695665acd259945935669acce59a458c566b841e082c59a56698bc62c7ab33c5eb0be2351ab32cd510bce355ab31c5f31aa14d969b280d4ac9700f4b255661849e01bab2fc03d00d159761219604acb700bc09256598072021ab2bc5f114195956a2a8124aca73ffc921565182a647fab27d31d04dd430686082e4ac9b16ec341564b8492019ab24c6ff0fc214dab23c3b3094a0fc2b22c03900d155c62589570ac83006cb204331860a0cc2b21c1b302e9420e15d90831da1590601883e4a9c700cc01894e2ac7f0ad4175563d83f20b448555573835255cab1dc00d0026421ab1cc2cf22a23fa2b1bc62f0c9158d61db959c8dd31ba4b11563388ae1512b18c2d9047152fe2b094bf0a7d55661a785410a8a12ec1db906f2af94fae9f586632ab14fae9f586a0ac5f0454b16c55128b54f5e06f93d700d558ae24e84d08437015c10d56298db22072b13c54d25a5589634686410da1588e18b831b034204e2b10c2530c45587e33f851cac3b58744be852512f52e1e5bd8b870a4e260ab0ec5330a5a2dc23f3c55902c21cb43f3561b8c6e4aaab0cc45d0a7d585e2a9941eac2b015c4cd52a789024a9ab09c6d90d55566634995989ec30adc7b05611964618b457c50458d2641144124d018c623402afdd1790966146285ec1a700fa03b485e5581834e05d2ab7c63b05e954868388236aa0b171490654c1834638c2a01c4ab276d481603f82d101a91c6e25283b307dd09ce212846924090806139826f0402187a1ccc03b0e350e3e1cc838f0d994fd60d1813ea79f0eb420584fd079924de30d9144925b24b43d0492b9e460c547b7490381be01aa47fc6ff00d123ce2c6925a91d74a0c198488f82b62452443c54929812206180956e90c71cf4aa748618d32221c0f189331102223c2998525110e2184479905110c521864998881111e14cc29292df0aaa23ac43088d186ca5482430c8d120a22182475c93720a221f2447c88711fe23ac44788dd12c6515c481892a91d7221c47f867f12c64b7c2aa958111ba23ac933cec721fb4f24ade4881910e220447f93d10196032446e896307020d941908f6e91ff1a6447f489186be2452440d403110e23ec44389330d121a8c41d87f710623f1433f906d21fa224446f888106c2560446248919d8e0d7c448958111d943f693386a2a00705b44a6c353068d24fe25681e721a524ee30d845e925b1e2c48a491f822a4d52435d4af10d524561808330922314ccafd490f8c0e1962485c305062d24060ad8826910f221c48089038d32237417f893312c61acc48387870a1a2454084854b128a18c48244901910e1a6c49980cd1206253446b89010d661e1c488854b127618c44384903910e033448187870a1a042428583bf12160bfc48f890f27ea52ca48fd4af127d242e46694af11a5226e8018e64910f4b7c2aa869b0d1224ccb08890b110e253c48f4887a5be1554344805b0046005c44d81c9025a05641ce88869137253c43448878aaa1a2433b83a5129e24b443481c9110e226c2a685eb283e18a4366494f8a92149487e490b9266584496f85550d361a2433b805b0046005c0a3853302563a34351883110764f3c1d28fc50fee15cc36685490a96247c496890b2a0a253ab08c69912ad583e3bb86b70602514433a560d860a0d7c18b525786a2495ab05c1470649582692d82672a79496e31c925aa2d3127c8b442a18d8e0a82768c2bb1da148b604e922ca99b1544a6653898c564e22375c3510dd5010e06d8042a6ff18dc9bf51f1886a47c262dc6b318b51c5603c8714a42b03a490a51c9857a4722869c5b121a61322b03c421007e01a2b02c7490dfe019c002822aa13701d484d560385e20bbc06a5601822a43e21f1c05507c557fe07690eaabfb499c35055fb821e4d7aafcc2cf25f556c6ad895bca70352e46ad4e8d9d1a0524759485190a24e02a1cc091287157de31087690bbd57d603d8081092d57ce28f95c10a3957c618083612ba157be33f81068127024c24a402186a6030c06283810041173e2e78682abdb14fc2a2923103660352af5c1ab24e956feadf8ca6a8bb0d84a2e90f485130954144418b831657a62af8540abcf0c04aee55e584f60e1a62dc6b70d6a316aaf1c667209d578603e807f0695) (q (ReplayFast.packedGroup 6 0x8fc79356df848e093476b5567a03606c41a2542ba856559a599cb3304222faab6ec2050dd55b3e1b0836517553a1699580d49d033a14b6782431d013b7e08281749dab3b5476f4ba586ca2e92b6dcbe9187e0d7c64356d995422b82b6bc35702513eb620f8fac84370f9c019821aad9b007401983e6a97b0454a5e9048915322a4b6656d38a9e493ab43c1152d0d5b364ad96cd018602e42f0881d0db65b4c0ef56d5863e2122b69c6db0d3255e435586af0d8a055caba56d180f601fc36186c5055d5b3e123824f1cf15b362f0962912b5478e31c91e29fb718ec7ed53a9810201fc9d456cb8a9a457aad8c3012b613b56123824f049a3b52b64c5a907ed5b1e03f807d2d855b1603f807d06a20d22b61c34f0691512e2f8820f28964162b60c6b50c5a154c3e955b58c5656d2a16d3892a222014333942cad7f5afc51e854914755afe2a6855118695af601896bb8a8a590c29f56b998f615345275539aa724e2292fc5ef24bd5ace1a88291059a0d2c0d880d4ad4f29e42a48a82ad4b1af4998c5f126615a062a6854914e9552e1a8951304c65612a89c03502e655f29f9c54b0aa628f29dec26706a21bac8bfc2af01ce0282860c3430d05205e1b088172b79042e181810b061d35d611d8d750c41378e2a687d29bbb0d8449695bc9b1b1a1c6e291b51b8d06de0db8e069adf447441b4a61882a10845308dfc836f10546fe4117ad4a042408b81591ade06da2b1c63127d506de0db8563022e19dc34296a70a3d362e1c98ec094cb038406f8dca836f5a945328117028e06dc3428d8b1b9e00ec06f8ddc8ac75ab401d81b72d4a045c342954b0ac629940a38d8b1b1a381c0708ddd80d21be438f950d1bda0e4c1904d8d8cee147428f84bf28b135be34283a10641299608b954b036e19dc203851f0a3a12fc9f9842b28b2381a301d1610bad07b60f381ed0619158e34286051bc9045eb5281b702aa37949f996a502aa00ec0db8de5028e045c6ee80e100d21be437f87af0fc2158c1df84fd0a6e15b46f186031097144c21d46038d0a180c28985a91ebe37622b1d6a502aa051c01d81171bba038403486f90f5e06dc8bf4117ad4a045c0e481b702aa3794aa5856309fa299421b8dd68ac75a9408b81d302aa00ec0a3932b0ac6212c10a95131b2d212e15983850d921b0413c82ef0752370416b80df1b5601a412190c0822f4cacb528155007606dc6f2954b028e045c0e396b927e635bc6ee80e110965aca6b7d6a502aa06dc6f293f32d72071c0d4954b0cf219dc342856301a65aec42580d901be35bc6e082cf22ca4ef4274484b82ee5a940aa803b028e06dc1cc8069002203d437d86ff1b1a1eb43f08189079a0f4429c8d6f0c625a0442556bb8d0a375c21b8604a7e71a149f956b9ad4a071c0aa803b036e3794aa581470d0a13f49f996b39bca5acc6ee80e100d21be43d7917f9bca1a148bf8604ad67375c2b18437224d045eb528155007606dc6f281a92a96051c34281df01ae03940768d6f1bba10ac03486f90df61bfc3d7908d0fc2045c27e8a6522ff45fc6ec849f07ea376e2d485fe822f5a940aa842b028e045c29b8d8d0ada378c29e85131bb61c6c6ec554bad4a051c0db86850ad25acc0aa8de50076552c27e84250a6e1f7c3f087af0dfe01a405780e1276e3774b248dd8ad6f097c1a256b5951e083c50856b38cee5ac62af851cad471a3c86d94daaa973794b5196aca3ab015c8ea83e6aa5b552ca968b7ead5319c41865513aa261a1cb548aa6ad5f1a142ff55138d0e544ab24c4350c0932c6b24806894cb1a14343811514ca2a0c2948cb0ad5b1a1430256ab8f5e1f7ab54c20f16e55a960a796a4ad4f0ffc2ff56a5ad4a1a144fb56a58d0e276429489bd0a4a278427e81b72d47157c33b86c10a325a442c156a1a2e61c6ab4fc48101d212c4272569d8c665a02278c3b1002b13c400a4a619be6015c530569b83ce0adc1154cb19962045452f5699a2e601b2b4bc56909cd5a5624283e8927b10fc220893d2d27122c9225691886210d46f955fd8e0e0222546c685022a2a32a86c1a11c6151f62c3933ca2ff37942198dd699770384b034aed86ca2512575c62b2a19251634795fc8ac7158c4a286772bf60352530c6872351158e33b81ad22fd13662b184d89373044c53c49478a4a14b44f049458cee4f520dbd691036e251c29485250a5a26e44a2897493735a4408a8a0c928b19dc4dc851f00b6298408486c92aea178434289452cc929864a98aec9373072c5758b0b07fe2c324a3c1b70d0a2c9a4a2c6790cee0ffc65d8518836f5a4434281b70be2251408989f6928b17c42f98945128e178434295972cc9251e2f096910be217cc4a286790cee1a144ab966512b60ffc08a85190baa176c54b84b514c125163428cd4836f5a4434281b70a5235420dbd6910bc219e433b8685036e25146648947022604544f48a8d137214649b28cbb8baa176c2618a6185b2513249ec0e9088106deb4885250bd614b40db893d13730ffc9b2493d8d0e26e465d81cb14c106de66386770a32147c0db85e10cf21104b4984b5127a51f49b2c6852cc924f602d86790cee4d9406a85db12795a4e26f8d30a6cb016c9b256918d0e5a4468c86850d0e17c469356918d0e2c1a9e7c049279d420e0719082ad1f2e04a3283ff0c095a3634986b306d2) (ReplayFast.packedGroup 6 0xc549dd90b89dcb10248f0413dae8a5d049dd80c31c2e0c540cc813d0186385c067872721163b94121971d1c353b960618e17062a06640678f8d1dca421406f8e151c32386cba3c28f24415d160d58e1eae7f091c162908e95974c7413b4a9f88fa13924ffc1ad1c5507ee21681fa92df0aec17540c3a776030a141c5c5046907ee25091428383386470a8e1b054e09ec54f40c3819e42ac0d58e1f034e384cb9f80d1019e03240618d6503f607c40fc8e151c320d34196896f038651340e08ad113fe2b2c2a681850e7e1cf435f87a705062a7ca3982a6ae8712b4717574183523842b9fc0bd019e42ac0f88e150492386c17c8e1d04920e8470d573d9ebe3882ac1c1b52b055cee8558e16ae1f1fac3da53bb83524b8a8eed63d00ee38622fcc28f05ed138e02f88a901aa4b3c15982d7059a386470b8e1b00ee07ac271822b01be4eec3a685f9104610b48ee8e270c125c3c7124557858a091c24d84bf096612e43268e2b1c4e389421680e11da2155c26a56998b56106cb4c83f4ae7303ac70d5737ae2e09349dbd0791c294d4e0759182a36f12741d78448a2930b642608658a1e3127c3e790cb276d427e2038427080a0ed471044e3915216bc2d68e23236e38ba269ce2f0946038c2d482b301a60ffc2718e1103423fc470b82d11c324c643f686490c9a18243678e2509a638aa7f8c1a1062a208486890b70e8e003c11748218012002c87844e388022082269c4011fe638bc2d48077056602fc289855f0a7a3844709819b213e386c26984e32b3a389c30380e326a5134e2d4853d1c26427c70d8e2900ee0acc05f846109a63fc4713509f85660b2c1668e171c3e07ac18a909e89a7066c071914909a614c484d509f845e1c9484f4ff39c5e02fc25184ad095e389c7118e2b07fe3fca551c2a704f609245515735856a09ec173573383d20af411f822aac97051470851ad856a09ecb2591ad22315cc63d78fcd0476388c2d485bf07ea106c71650a7868206e4853572fa0f63852b96c60704ed5cae008801302721c9411557298f6a1edc806908b0272003c11542bf80ee0afc868572782aa387295fd159257d5c9686890cb2e261c6ab91d7131c36038c124803d00d61be43d797231c2e21fcb935723ae26386c0718249007a01ac38087730df21ebcb9185a92e4a5c9e71784bd0e363892b92ce1b0492038c15d823b05ce09ec70c5723a29a389425e96ef1c5d5c8696e9713049200f4b8b571f87223872b8ed10f2e370e8470e57198d9e156ab8bc0e100d55c5607184d4ae271044714571190fe385c0f8881f21965bbc2d48236addf1054b1bc4ad07e955c60368247049a385caa0d0d91c294e5616093949f5f01dc7d750e79c3241d695a8e12a06f16c425690cb0e8e0fc400984c890ff038c1628243082a48ca408c47d2ae1191e11e827b105d17e605585ad048a3e643a688230bf21824b1b8e248bf30d742d68245056e477432384af1c5606e42fc800503d63864169806b0e021dcc87383808bf316b412282b704561d3440885f920d2216c3d487470ee20e241754293856e421c87d887f20ea07940f587ed1c2a09e470c864905264acc81b8607067a5502847c5ad211e5bbab1bc245033202ccb1b84c525ba5c3e25c805f0b5a091415b92cf1c323e643a690a510461be43248607295a11f4b86d2391c4158de2d680b303320adc713800d1c46017c25c83bb2e16387cb1b92cf1c323e643a687d11046571432484610c0e117ab85c1a5033a38acb84c53d1c2558de713800d1c4612e402f82b72c6e384c0cd819f2e0f3844b82c5131c5558de2d680b30a7a38ac0d18e11020258dc9818e191f321d343e8882309aa155c3265637817e22a4a268eb8a11f0004005908e9da301e424e870c8e973844971874a9d5314f4709819b101f3844403d58b1c3917de1248e14801b5c14006824f1da1003612797050b56104c15d80e3093e3594173800d07e21edc865880f0fda1f3c2fb85f91d521934b1b95c509aa152c9b1884310aa201c94d90d106ce155c834400d8576038cb8282e70b56104c24f800d07ea1edc865880f0fda1f3c86885f90c9a58dcae284d506ce155c2a5884cae0b16ac209849f0ee25c0e86583f4ae031064714558ba33a05540808e13033a465470f4821858e128c20285130b5238ac71486cf034a19342ad87eb104155a62d883ad095a0fda75ec4331d79274663187a32ad126fe20784151f4126d64df89b52b1614d429789d0adff18cc3188b6eabbf14b42998d08991332242928c7c9e13093c1248f0897832f0462b835f18052ebe5fe8c9b06be314a5adcb5b177e0da460b4b5b86ca0d845d64b4197820d941b08bae965b577c5968b4106d22d6aaefd5df167e0d7c5a5561d8a2241c2adfcbc52b7d31ae7e18bfc977b2f145de83612d9e0d946354bbda98a14945de83691829559e1a89566a5cf321408a8a5a970f58745c34e93a5ce3a4a74dd6ff1d3611a471356ff88de118c712514181c24504b7856fd9b46045c6be56fb83225be2994c0d926515be6026812cadef01443439694adeb1f343de8448ade701540965695876e5a52b78c4632c555bbe16282470e195bb6070842b09aa44e403456eb822e3822b74c1171b094c8611d9321055d5b9e24094acadcb1a141908de4adc70edc1f352d185824b42b70d6df1dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1413883831c360b2c70b81011c260b3470f82c91c320cb40f58103069a0bcc03a83370ba61c3c2e18e230b62132470e806102aa267a2e1c2710706386c1658e1705e604047098075066e151c2e9870f01c2389c1668e1f059238641968103069a034c0188405205210d47158e2d0d9e16b462b45478202384c13883831c360b3470f82c91c320cb417980f10e5a058a1c1c103005e358c2a38e170706388c2e582368707151c70b80df005e040c2e181011c26040c19b802f070608da2e1cd63049e38b411b85c32c99151e12180df0a8e38ac25782f30202384c03a833721a2432c87d908b1d7e388c2d893c109913afe17981011c2601d419b827101a6040c0188d630aba201e20390090f8738b4386c42f1c51157638691432e7e16a401f8e2d241a38822a3c5d301be0bcc0808e1300ea0cdc86885131c465c0481b42f384e2034c05f81011c260cdc01180290156067c0ce8e2b1c3e3fe48df82d71c5e386c70b82430a26388cb80923284e3040470987c31c4609c40cf970484e300a401180c305e6035496e855d1c5e4d4c70d84a30a8e035c1388e1f0b92385c0808e1300ea0a4c3e18e230aba38bc17985c91c2e0404709807502060cdc01885a90b5a10147169029086a38a471585171c4d1f0e2ae8e2f0a8e00a401180c305e603542e48e17066e035c96e971324651576179865d1ac6030c080810304e2387c3e188071c4a16a490e855d1c45201e30d8ebe8f870bcc32d455d8a8e00a401180c305e6035406b85c91c2e0cdc25292dd2e261b822a3c0290046030c17980d504e2387c2e48e170486386c70e839125850bce1388e1f0b92385c080810301821f0c2ae85470486386c70e91f90722406c17945478202201c71184bf0972151a403c8071c4e172470b87c30aba386424d81011c2601d419b92071c5e130c25e8e2b1c4a067cb92520783d6126c0808e13066e13242d8874d1f5e1ee40cf92071c560ecc25d8e24900f1f0c2ae8e19093603041388e1f0b92385c0808e13066e00a4259919f096a388c7178e2b0b62067c7d747c38202038471384b50962151a2e7d2171c391576403849b018209c470f85c91c2e04047098075066e460487d90d10e2e42a484590cb0f86157471785cf097212c47118e270b62481c00984c90486386cb8f82f8a40f126cb8983f08b9f04047098075066e126c2e48e17230242a438b87c30aba38bc86890cb04e2387c078802f1c4a173c13b832b24c238ac25f8e230b620eccb8083f08b9f389424d8075066e1c5c3e190d121ca181c24d80310036113422583b3075e11847118e2107ca101c2198e2d232a091c037455d893603c401784c1098612f47118e2b1c4a49841d985ce84e30404709807502060cdc078802f06ba06742ae8cb3261e42a4138849b0982130c25e87171c4638ac71287c324c20ecc1969207089909c698790a90aba0404709835d020600bc6b196f52e1e09c470c570f833a03c4196816284e309c430c94a0adeb19742ae530f8aba32cc0808e13033a01d419b80230052030c8c0849b01aa4c3c71596f5093e144c71156f58aba0404709819d00ea0cdc65991810052008c061849b25ba0352987c4a125b932ce01180290186035c07080d5096e389a2aec5c91c2e008c01480c31c5e32cc06b80e101aa389c25984b50962388c715855d1c49481e30382711c311576987970f0ab932ce71781011c2606742e48e1700ea0cdc2e9918121a21fac8658cb31c465c049034cb38a261cd62ae8e2a8ba7040c08084af095a38ac8148e2284e309dc9dc82708b97172c2e986828b9f1134195972c8707358c1c18e2f095a16a403a869b0d0616ec716841b100e1b9a19bc3370566172601790aa870717242e743379c2e0b0c70f82b71c3600a419b8023237d0cde70b82c31c3e0acc0618383058a38bc25e8e250982388c1d984c31c56008c15e8e19056e386c1618e1f016a02c40788031003600a4195957706820cdc70992610e5e1cd43e1844d0c0e32cc70a81e7007a1b928cac147232a3872b45c4070ada12843e89714a10344e4b8a4eb98346067c0d28e111c26387c84081471d71420601f8cbd8ada1284b7645178ada128407080b683fb358cb0e8e2b03fa38a471781f91c320b0403b84a301c232f4a828e2120e2145c70892e303464204b035115894613147128e9b222a18241d796f4997b38bc70c84b907f6389431386090ada10ac9138cbc8aaf16b4162824704561d343e888230aad59b625184ad0952389c7118e2501022102ae9c4a3058e4342ab4ce1900ee1be43fc8e1d2777387c0d0958b1c214b261649746a3c3090c481511581c213147128e9b093a133a875c2cf21d543268648e17051e433e1218e1aa19300fc1d684ad081616a41f887b90e06432c88a8e1b01be09240348e1525c641ec70f963d2b160afc70c428f8b520fb431f80ef0186358c70b85d9058a433c11f8e1d1c2a485c7f592fd07420a7414782991c3e034c70c8fe703d607842748155086e38447108315045e4324ab450cf8c7e385c2d48e1d1fd64bf416482792d163864417966d0c1238844088e24a17310248674f8d8582574a77fd0351c2d27fe18a8eff045906662158e28827b581c71040c3827a389c06184a113fd030e09e8e2701c2030c70b81990352069c0d58e111c264b2470f80750586) (ReplayFast.packedGroup 6 0x35c07080d5096a389a09bc1371c2e07040008555005e503411b41378382384409b831506de387a09bc13b1c36000471182f31c5e16c41a681c11c22068c19b80f1026e208485b436f8276386c0008e2305e638bc2d8836f069b070470880f105920b3470c8e1f062a0d349fa45479fe2387c1b7ce1d0722443a179c13b1c36070470881a302c6384c19b80f101860b3c6598271213242dc0a383151c3e0e54075837902d20762138c1631c2600bc03b80791c3209c471242938b62090c119413b81be070470881a30002388c0b18e13066e00bc12182330b6238bc09d807700f2386471282d504e3186c0b98276827707047088337034603c409d4233a49258ec1fb41638382056caf780010a3d04de0008e230382384407880230052030c06b80e101aa389c25a84b11c56213c7124001800216a409b81c11c220cdc01880230052358c0b18e17062a387c70e82330156068c0cd81331c56384c25f8393020a4ad48df8e191c3607ac121822b214a1be4403806e84670704708813702c6385c70e83151c3e09c400085a9066e030c11982931c360e441c042938382384409b8e1d062a387c1c980010526171c2e6833704e216a40e08e11026e0c5470f82330062006c0118029005e030c6b1836e85270cdc06f8271000216a41218faf1c3207047088137062a387c717829305e601d41c2907485e7037c14982eb00164d743b84233859a0b4c70d8e1901be090c7d7416384e2000409b81c11c2200bc2e282332c7a42ac7168e1b1c320b5c06f824f1c3e06840b1931906be1dccb1f427183820bcc971827086df511c1bc42f38936000409b81c11c2200a401780c305e602fc1b78e2d049e091c70d91611c2d0dbe2e285bd1c2e38bc18a82430946387c70d85cf1c4d0bce06190ab1c2e091c1218e2d1c3616f4b368e2e84e309c405780b3000216a40e08e11066e03c40378139201a581470b85c50f8509c605981c11c2203c489a422f9c3e4b3c70c413d83823844011802901860bca000c1c11c2203c4018813d080a08bc71392e3000202cc057813921220dba000c031027a10141178e270862388401f81c125c610d471684071c2203c40118029018609c471581a30272000480680d701be1bfc06a8e1b00da0b2c1238e1684e308bc713813d026e070470880230052030c1388e1b05e7479c0778e1f22c20c5470b4271806204f4202822f1c4e10d471681c11c22008c01480c301be093c00081a11c3e4b747fc84e31c5d08be018813d080a101c0e08e11066e008c01484c501c208bc71592e304e202cc0d0819b1c3e384c8df8e1b214e386417984331c42581c38187d109a214f474d44c9807e45041b9c53d1c490bce71480e1080e35947169661049e1c0438187730fa259fc17384d509a218d42b7915e84e300c409e81c125c6038420284071c2203c409c8001201a128c37f8e2f04e2581c0378e171c42091c75e8e2c845f03840e08e1103461284000c031027a101420381c11c220cdc078822f02724264806800111fd08be0e092e2827b0704708833701e2126c25f84b9096638ac7128e27034601e4070813ba5c6426209bc1c11c220cdc0788137093612fc25c84b31c56389471381a300f2038485b4137826e386c06f8031027a10142d481c1066e38a4971813b201a1bfcb2e8e170b8a38b42179660826f08bc7138031027a10140118029018604dc077884121d63fca117c031027a10142d481c1066e0384714837302764b8c2158e1b0e4e4034179908b0dfe385c0348005045d0dce71481c1066e04ec393900d25c6422c21586ff09920dcc70b413d8382101c09d900d0dfe04f470b82f31c36037c1b78e2725c6132606f96072cc238841c1d5051c590dbe21a843125c638b48498e2084e300bc251827085e700bc061813705960dba09ec13b201a1bfc393908b080e0cdc1b9813d1c3602bc09b413d880e070419b82f3048e38b421a843325c604f471342f385e601aa1b9c24323c20bce00282288277070470880f125c604ea09bc1c11c220cdc078803105e60b3c16582cd059238bc70b8e1f1c32068403b90b521a203847138373086a38b42d68f3921161c9c971813686e710142d49399069b1c9479c42f3804600a4061915a82c7058c70d82f3069a385a1b7d66d25ae38ba1a6c2cb0b910bce0e08e11034201dc19b831505e6126c25f84c1230238ac7178799227d0bce0e08e11062a07ac0b18e1b034201dc19b80f1004600a406190b50eb21e5c868825d06e6190c71782cf22b509c67738e2e82c7058c70981051ac609c470b85cb051d09c60e08e1103420cdc07881eb062a42d43ac879722320dbc17190850e9240349cc4163838238440d080f104e2058a147c02f046d09c60e08e11034201dc19b80310e5e42a48729181093609c470b828f05b238bc2518e2705e610147f084351c4248e471642f385b23fca147c49b004600a401780c301aa08d42e88e2f09464b72138c7330f361d74397874703d60c5412b822905c646920e0c271051e38bc16c8e1705aa38640f5801b059e386c12181011c260b6c70f832d02060d3417980f1005e07040b187330eba455412b428f85e609c40808e1300ea040c19b8d630706386c16482cb1c32385c2a38745099216a47cc82471c5a0a3c2e08e22851f12b438780e11c4e0a3c71444c98a8e)) (q (ReplayFast.packedGroup 6 0x155c0b18e2f095a38b426181c10186358c11f85cf05ea385470e8e1f053a0a647f384e903c210dc0aa8e291c4238441d6831503420fdc80793048c87388c056855702c638bc25681c107665c041f887b121660be417a82c904f238640f58f8c8bf312b4869893f03d638549648e188ba7442c70b45579c46389c24f841501c2130c0e0971b0aae386417c8e1d059a387c9dd9703057d155e06193c50f65145eb1e9079055d130e069971c8737358c1cd8e1c872b1054b8b41c1815a38b4b8d91751c5e070470b85b11c4616a430084070382385c0568e2d2e3645d471782c50186017c21a84331c4e38841ca87b30986386471580770585130e061805f0f66386401f8e2701c2128c261808101aa144c16692e32ad201a2261ce27094603840618e251d3644541d786090ad211243df81e121ca051cb034395897e12e47158e2500f20b0e2198e211c523ae428b42ab807a09c6b50806a838316a481a40ad815a16a477f80ad1152030c2d685af1c5e388c16782aa815b38740e080ad0196448a056c05d1c2e091c02d80ad1c3e0b0c1b741c18382091c12693b71c2d07061ca8e2f1152030c2ab8e1709861ecc06a8e1903823e6485286f90e1a09c22abc557072a38bc4548001018645842018e23083617e471384b11c4a0ecc09e87b90e0641e470a803d0ba601b42b780ac8bf303842e993b68aaf155c77f45d3883600f424d923a8aaf0e5471788a901860b1426187b301aa38640e08f99214a1be42ab8e23095a17322abd09f04e301bc0a3827125c5130e16288a90186034c24d84c30b9a388c42084bf0972389c7158e25085a3b442ab819f034a07ac7098e1f1c320d0497981e71c29173620d86e089870a3c05643959152030c16780d5018622a409b8e27097a38942608e23229a1ee438190cb00f2130c715849b085a038416783951c2e5cdc01e93b6872b030c9838e1f072a0e0220fc035076a0eec7108e25083e5bc22e5ce1b1c2a172616485f88b8f0bdc13c8f8c8b87127c20491c08b83388c70b82b701c2126c43f8e2f097a130c7128e2b00f20eccb8990a30002030c0d18e110e361ee4381806f0adf051c0a2454785be07c4b918e148507386c06f84c1097238bc712823503e207e470a8e1904964b6a0fec1fd05050fd66b1961d046d0dce2128e2886c7090c06f8001018643940378147028a4b8a09ace21007e10ac26282432282389409a8443254504d638187010ee6090c15b80df018612e4951920d1c425a2c71585131c220dbc70f82eb070a0e0401f86f9214a1bec2158243056e037c6b282d305b638647178077210a128c3fc8363026a41fa1b7ce1103421d2a1a6ce290576037c20c8f7d1c2e090c9194337883210947118e2109664832179c03d0576037c919806b1c2e1be402e875501860aec95c92331c32481470b41639c5a38740b18e1b096e030c07682f30486385c16c85bf270d0bce71480ed01be12dc19b836f1c321be43aa834d1c2e0b64179436f896e00041b7806f233a4b8a1b7c4250832388471185bd24190d3600080c3214a3e6484285a9233a384418a8e1f05b60e4c32c860723910cde07684b7018601fc16a8c192306017c0668e2325c601bc8b9871b1c4a3d0430d85a910225cf2179c0c300ba16fc90293170cb2386470a860725710a961da8ebc82c740b470e40ada5c6384445480df1c36038471380c303822104711841b015e02ac05681631c5645ec02e8e17048e16bcb95972907e1058e9718e111152037c70d80e11c4e030c0e088411c46106c05782a502c60fd402e85af1c2d0a9620d87b50f72403438182a5000655c20e0c1c1051f5c9c138c001018605120e0ce1125c6037c70d82cb1c2e0b3470f8247059e38bc2d680ab13fd058e06180d701c2389c45480df1c3643ac717884101aa388c258813d0766389209fc7550c7e030c16b81631c32182409f8e230b8a4e9c70a92b91c3608d401581fd1082389a0b1c4a904761ebc2d485c52186388a09fc2d707661ebc3aa84a90c1204fc95c8e152d924c5a09fc4a907661ebc70d96c9206904f620d92b68277030c02e92051c321c043b986f90f7622a406a916105b20b5c70d8e2f1c3e037c12784a9248e25bc1b392d0826f03bc8754105800200ac00c802d010222a47128e2d094a388c2de8435275900060008e2302c6384c08284ab094a0dcc7154105804600a406181371c5604f409f8e2f0986035496e80011c46041470b97130052008c09f8e2f026e38ac78b8e1b051e3d842d481c11c220cdc09e813b04e2459c0d091cf1c3d0a3e09f8e2f020a385c09b8e2b004600a478b90ce827f04f409b8e2b027e386c0e08e11020a385c09d83370002388c2d88546827f000471181051c2e04dc715813d004600a48bc887f1c4d04f60828e17026e38ac0b18e130382384419b80f10a7a389403c813d027e38bc16d8e1f0342455a09fc13d02c6384c09b8e2b0a7a38940828e170002388c0e08e11066e16c47f893131c3e18241698e18827b034c09b8e2b0382384407880ab01c2037c7138e1b027a0b3c164813f1c5e386439087bd0699041614785a9038238442e482cb1c36037c19b82d11c3201dc16b8e1f0342434486581631c2604140008e231ac60fd434d841b05e50d360b18e130002388c29e8fef1c490bce34185bb1c5904ee01180290186) (q (ReplayFast.packedGroup 6 0x197c1b186070f7e113210bc1a3239e38aa0fdc00d1c2e01dc24f8415015a0adc12180df22cd057e0068e1700ee127c20a80ad056e090c06f916702770684407400d815a037c00682b305b20b4416b8e2f1c32387c03b813b1c4e128c0af8e23082a04fc70a81f12e2207ec2d4864d0c921b3c3048e2b1c4a4b0475490b91c4107ee05680df001a0b4470c813b1c4e057c7118415027e3df470a415f82be07ec0fec5c50c0107ee0af80ad0276389c716824f085a2bc20afc00d05b238bc056813b1c4e128c1688e1900ee0b5c70f82b3018a017406f8407027e38540f8815f042e388c0fe8e2d03f638ac1ff83f483f700040d281fb0ff200dc3e5841e842f085c2d48f7c842f0a6410b415f815a003415982d11c3204ec7138077049e38b40fe8e230506057a0fec5c505860fd4715415f82760fb421d413b801a0b4470c82d91c5e02b406f813b080e04fc70a815f049e38b470e8435086e388c7148e2121920d320afc2b305b238bc1688e1905ae387c0fe840701be00040af829d0df201bc70e881925c50a7603b80df0eaa1eac3dd87f90c9606940ce836b1c56384c12e853d00263fec712415f85660b6471782d11c320b5c70f81fd01be12b425484af1c4638947158435086238b471092390df21c043b982eb070a3a8c0bb815f2e1107f606f840700ee000430386091c4a2044710803f00d61be4380877305ce0bac13c82551c3a0e1440c8e1103421fe42578e2b0afa3a8c0518ad6827f00f4124806b0e021dccb9a413b801a0b4470c82d91c5e02b406f813f1c5a093c09d8e150ede5cd430386090ee2389487288112e1904ee056813f1c5a093c02e800103e204ecb0a8e21084e2bc209dc1f1015a093c00682d11c320b6471782b301a6031402e80011c4a182409d92391c42015c01a83b50772388c313841b15dd04fe00682d11c320b6471780ad027e388c2e2921325460ef471286270c123df470c82df1c2a0a9c12481fc827f00341688e1900ee0b5c70f82d91c5e0acc05680df095a04fc14e8e2510220edc23e860707ca5c2c02b90fb1c2a1d7495c429d801a0b4470c82d91c5e182409f80d3015a0a0c1188e152e020bca141c2491c2a08c60f892c0827f3884207813f001a0b4470c80ad05be3df45518e14827f003416c8e2f095a0b4406980ad01be16a42dd8231050638941fb8e21007e0eb4207813f24790a0e7178e1905be11143048627027e2bbc2078e212582385415381fd84f62ab209fc2491c2a38749608e21219238a2006c05d015a030c0068e27217e38940fe8e23053a04fa0fec00d1c4e017406184b301aa00b44548e2d0b8a10d4909413f801a389c02e80ad018604fc71584b5240a035470c88a902c638bc30481fd080e0bcc70a93172752228a0fed701113104feb8084a500f20034713805d015a037c0fe8e2d02c638bc15d813f0dce450c2d4803d262e385209fc001018606940d18e1f1c2204fc0a286f9028e01ba0fec0ad018622a406a84b71c5e16ac15d901f03830e6c70e400d80ba02b416f80c3038238b445480d5001a0a0c711854704690036716842d015a093c0068e2307fa2bc2006c5a9093610b4056824f01be030c0068e2f097a1944712914d0f6e432c3dc87730f9e1c0cb8a96610ad2051c0f083852cfe0bb470c82791d75070605681c11c4607f42d485bf1c5e0aec14c8217053b0924aa0421781be0e5401b8007007a20fc70a87b703e21dcc899821685331be43d796ee83fb070471180ad018608d42a39386838307f42e280c309824e1a056ce1b015a38b414e81c11c2e171481a41c18532389c70d829d00be030c26181c1094612747178e25059e020406a41c18986386c14e805f0186070471782cf1d09070670d81c10582386415e82991c4e03842ab807721a21d1c79c87170fde130c14e805f01860bdc712808101aa0b3470f83151c22144c71497191c550bde70d81c10582386415e82991c4e03842ab807721a21d1c79c90fb0eba1c5c41181eb05ee1824166864f04ba0da470f45579c3a386c8f693ba89870b0470c81eb057a387414c8e2701c2386c14e80d3093612fc25c84c11c56389471782f70737562c0d18e1085ef01dc87d875d0b8d0b06160823f0b950b0614c8e2701c2386c14e805f0382030c70e82f70f660b0424d84bf0972130470a8e2b1c4a38bc0f38079276a0b1484584c3210d0bde70e82991c4e038470d829d00be07040568e2d0186386403b82bd1f321d1c845839b05ee035424d84bf21f638ac261d58b2742384217bce190102228417b8e248737386403b80e1059e0b347178e1f2776574a17bc5b90b7a189c717860911450b062e48e1a8533386c06180ad1c5a0a7425982f71c2e0b0402f87b31c3207ac21a84e902c638bc8f881c105f20bd4ab782cd04f2387c14c87450e9242cc3f58f8d04ae38947098e2f0a7a1cd214cc2f52e66385414c8e1d28ea0c8217bc2cb0b8a4e1a160c0ad1c5a0a7425984351ac6130c0b18e2f0186017c3d98e19058247c423081c103d60bdc166839b1c3e11fc2448e251c4212a430483af08921efc3e087470eba1fb479c825d06d2193a14ed71b0539130e2728fcf09d10a762e980ad1c5a155c2618e230c8638941fb8e21081e388c0568e2d0986155c3218e2507ee38841d681631c5e0a742fc43f7886e2a7a14ece23015a) (ReplayFast.packedGroup 6 0x41470a81f11c2d001600180d7051e384470f81a1001a43443a38723000a385c18a8135001e4e62002c005015b00f470a81f1000602fc8554005851e384470f81a10006035c00687f90df202b471080bf25ba43640028e14801b387c1478e11000602fc05d800100ee01e40058e191c4a003470a81f32c2a388408280ad0df2429409a90d91c2d04d618a8228820b000c05f82432e7502b6001803725b900361478e111c3e09248ee8e17062a2252002c2490006035c060806b2e42388c21683828007000c711815f000a12fc0e08e2a800b001471380031c46017c056800d1c2e090c06f80c30276387c9678e19020a16a47cc90a50df238a48ca91d0820b04ec70f815f000a389c08280031c46017c056800d1c2e090c06f80c302c638440cd81a31c2638ac03e8ff91c524b8c717842b09c601bc716920d0269058e0028e27020a000c711800d1c2e02b42898e291c5610ac2b683630f9e5c5209dc13b02bf001471381050006388c02f80ad001a385c15b824301be000406181631c32057c710803f084200dc8a186f900f2002c8528e25045212e49678e1f062a38748ce8e1082bf058c70c807f000a389c08280031c46017c056800d1c2e0adc06f80c3076a057c86880791c4a12e496780d51c3e0b5471784d30006388c03c8e250972003470b920d129616b4716415f82c6386403f80051c4e000c711805f015a030c0af81fb080a4b3c06a8e1f05aa134a0fdc0ad01be003470b82b70006388c25c8e25048612fc715930b0eda0bac1c280d3018607ec1c08e1e83f702b40068e17056e037c08280031c4612e471280790e2e1fbc25f8e2b000a389c2608e2f0d9e156c7144163800a389c08280031c4602b40068e17056e090c06f80c300ee07ac7d7931921a216a43ae87ed21ca00dc71083b502be4a8c9d584051c4a38bc069860921060974325838506c2471c70f415f815a003470b840706c500de01f84212e2d001608280031c46017c056800d1c2e0adc12180df018612cc00281631152035416a8e1900ee00dc8688faf21ca16a491c8fe11c4100de00280031c46017c25980c302c622a406a82db03f500160018e230966017c056800d1c2e090c06f80c3000a07ec9678e19045e16a47f08e21007e00dc3df90e50e8e019c1169084806f057c0018e23096608bc2d48405075600dc7128e2f0186017c00281fb259e3864304810522e21122117c0371c4a38bc0018e230966030c02f815f000a07ec9678e190c12003470b8105015a090c7cc87450f7a1394230844a800b00dc71280790006388c259810500be02b40068e17056e090c06f80c304663ebc002822e846702b40068e17056e037c01b8e2500f2041471780031c4612cc121855d046638b42d483371c51001608280ad001a385c15b824301be000406190870e86001418a90af0ade3842119c0371c4a01e471780031c4612cc08280ad001a385c15b824301be030c2d684e31c3e07ec38a92470e860d943b6896e83f7387c0d081a52e0d057e01b8e2500f238bc0018e2309660414056800d1c2e0adc12180df0186101c21a83630aba38b43b8881f0b5a138c4b7864d06ce387a01bce2f020a000c71180ad001a385c15b824301be057c70f80372546101c21a8e2d06de423c28981a51c5500de0018e230b520ffc00680c30006388c02f90bf015a0b7c717815f05ba0eec04084b30002358c809931d006a00dc0af8e1f0006388c08280ad01be003470b82b71fe238442898e2b0d9e069412181fb115e42ba0fdc001018615ba0afc0031c4612cc082805f015a003470b824301864b3c2718e191c5a10d495185a907ee3e6471090a5007e1be41b991e0820b000c711805f015a003470b82b70486037c061849b051e0dbc9718e1f259e38640af8e27020a07ec7178fe109523884712803f2546019c21a86f91c5a42942d68f9882bf057c71580ad001a385c15b80df04860a3c1b78e1f0006388c02f84a3093a38bc71280811ff107ee06180031c46017c0828e2f095238947f990be820b057c71580ad001a385c15b80df04860a3c1b78e1f0006388c02f81051ff1057e056800d1c2e0adc06f8243051e0dbc70f80031c46017c06184a1095e129c7138e2f1c4a0b6c85f400382be02cc001415f801a385c0af8e2703f602b415b824301be5c04370422d8002030c0a381332c95085e25883f683f716c410b40038006016c11684a503f63892116c15f1c4e02b40068e17056e090c06f82330526085e2d781631c5d07ee0af8e27018642fcb80815f1c4e02b40068e17056e090c06f92331c5e058c16a85af1c323e643a690a50f721be41f9800723c1000e0af8e2707da02b40068e17056e090c06f8e1103f616a410b8e2f02c61784454841b0b9a12ac71580031c3e3fe42bb940e8007090c18a822d0e92429480686f92732000c8f04217815a003470b82b701be085a0fdc0ad001a385c15b80df03f638bc10bc4ad052507ee0af8e27015a003470b82b70486037c0b185af0836407c7128f411c323e6485286f925c601ba0afc3ed015a003470b82b70486037c061887f0b82105424f8e2f0dc216a40af8e1900fe0b5406a805b1c2207ec42e916683f7068410b8e1e82bf003470b80ad04860adc24f80df082a1b842d4887f1c5e0fb42e0815f1c3e0b6c0fd82171c2248240408e250766)))) (q (q (ReplayFast.packedGroup 6 0x49fa2bac63106b20d4428681090aea14340848355192e0d44ad88c4e8aeb18c435e8c53151e34d487c877d0e7a1fdc0c284730ae91c96198832f23721c947cc4e2986d2517a713c3691049389608c81210069201e318880690831b9c4204e238a92541a710c6872941387e22996bc851318bc1444e1d8be25a2270dc0df2cc1386625195c4937f00bc4df4e1786ae50e270ac55124c5384e12193089c2312949f74d8b88c646da3f7c6db0fdd359624f8ee48ba317448a44d6380f64592668c0d92c89333601c9674998b12c49534937897a24da659c14b298100660168018883f064420f4c6381d25a4a58bc62b19a12c5635994c695471acc9a44a9f8c564f624ffc68d1ca126fe00d95a6934318cc87147658c661d92010c0df2455006600c8020933f1544a69408f811e50c24b7c5e322dd24fe21890ec91ff039472248a380a64182236c12508da04a2450c27d2cb1226602883b7090a0f921cbc4b1153d0e361c68396912b0b5430d925290ff505c20c89be8fff0b5c11c47f58a960f24292929689d714cc275906c8fb31bb492c87ff0cc61f623f9c52f0aba1fcc3fa87fd106a51a43ec4861ab7a44242e7485da88a1a92427c70d20e5210641f80a28f0b1e1418b483f8c764e8a410c63b0686528cabb481fa4b21a7c3349016902f18fc8f4480f8242202e1ee850e900f153ca8147ef8d2e4a923f6c63b24d11fae2c395ae8e631434398850a8fbb14a477947c38bf63fd23e0d67109ca160a3dfc1150aa205fa3dbc8170f37291461d8bb30f330454a2b47718ee2398a3cbd4f1255d1dc61df94b31066583c418476f8b424d6438b476d9aae19046ad47578d36147a3a6d5ed08b603543a5c56729250a3604285531fa20a323a4c6850d321a0a3a3c10306151d16312861f0e870b5432e473580ee1d5a399c50d0abe489c1db90951ff91cc67f1858283c303ac0f0472f8a3e03ec4f9472d843e40c2393c26d04051c5e18083108e2b53a4957470d8a1a142c02a83e500620ed428c96510a3d1bf682a83168dcf18dc9d146e18d1e441a32cc20f0bed193640595ae8c871acc8af456ba80a15ac9c944d1893e13422fbc7410d7e20043bf85f68c4f2684b1989968bf318cc10887fd0eee17deb5485a08bcb161433193610c41172e2e5883c8ba7143408495b08b9f14cc93b45cd86c21a2c2e490fd209d172e3d495bc8b9315542a0815b1bb9171e35987d30f4256f22e0d34f24ed16ee2a494de8ae34c6c65a83c519c515762a585708ab70c0458b455788ae5a0c28745478bc61a3486e4511810609f477144e38dba1f72269c7b10df60fbc057806887a309342cd806d27c20f42264c0f50731130e029804f032d0de60d581df017e0de2226c6ed0cd2167a225c6392915107e07283fd809a02821fbcbc5181d02b605683f50bde2c521fac5e51aa10ef631b93fc84eb00cc137827505aa3ab21dcc20f069a0c4a1cdc52524b10e0e2ca81fa86e718e41338351055d0dbe3fe8777271a16821b5c36b1e7a08fc785436b848e09347704367879239921b1c6691fa90d369ac85a2866f100428f431580a6056217bc551022249e2179c031003e0492176c113021e29da175c08109764be2161c10f152d0b0626d8498853b3a340a6814f1cd10a662c685fc852718ec272428fa002558a141c46b104e0964398816084bb03e4894423384aa11aa117c36518c508b631c82670c4908ae9bf83d7045300d4113c59504da07ee22b91fa83835a9c2a8854d1a21066631b863b0145057e34386cc827718ecaa2413590c24f52082c4a1034a1fe2061c63b093102b66628ccd19a9003e32a865d097a1892006c0e705224bda002c451000718dc91b40018002000c0758e1b056a386415d8e2f056e385c05a80052e621be2002c00301d6386c0028e2300020ae470f82b71c2e5c84b97400580020ad470c82bb1c5e0adc7e68e1680030a3c00180d70002001496e84a1094600347158e2f1c2e0dbc70e8d8b1c3d00160828e1b0486385c0828e1b000200142fb400d801a388c25084a31c5638bc2e883f4801b000c24f92dc800b07c400180bf046a001470d824f1c5a4e9c2df97431c45001600180bf018603bcb368e271c5e127c2e88e22800300140068e170002000c83d8e1504925ce2000c005232a000c007813b0df21d541478e110336384c002800d1c2e041470d80d7017e000406181351c3202b4b974135a606073495a40ad83d246b2007c005001a385c007800301ae02b4857400f800602fc0618d6300ee01d470c8e1303f20d0495993bf0c720e3c1bc400d800a38741c980c3026a38540f3800301ae02fc002800f02be1be4852822903321d540828e1b235a3864115828f1c22003495a82270336384a0ccc1351c2a079c007815f0df242941148e1d000a000c06b822d0ff20e4c006415f826a385401e800f051e000c06b92e300cd04d614792e3001e000c06b81051c3604d41c286fd001e04ea09ac1051c3600141478e110006003409a81a31c564b740af8e2310fe3b04717415f80060a3c70892dd034638ac0cd8e13001e02ec05c80011ac6057c0cc84c91c41066602b83b5006a058e2888ffe82bf000c0cc92dc8277000c96e80d7033201ba09ac1051c360a3c8638e10820b03ac001400f8006090cb9c400d80ee01d4873400580065ce400282490486) (q (ReplayFast.packedGroup 6 0x199caee4a6b8a1a1acc0e087d30dda210c4158855207e438439e8a6b1892291cab28c3c94d729ac1b095e32bb929ae97390f894d30d641a88e2e94af2a6c6308d2b14871adc67c42c3858627da1fbca43176a0fdc48a4a439486209c4488ca6948731849bc8b5894034ba49728bb68daf0d841af8a328a070d641a885030d3257a42af8e2e8a070d541a8835909d6140c50086c514d21b5c61f835906a21b1453496bf09d61acc35f87a906aa304c9bc8ba88daf1b145348a0114865afc36b81152aa61acc3368c3318960c3caa7877d296206140ad87f708de4db42a046d7822a1afc41596870efe1f6c17f94bd0dae0f24a4b4a43ad7e292451a86b3298e2882500c6c50d6e29a452b93510d7e1ea450083010d6e5a1c5214a5794d6533452b4a698d32142c286881d20e63f34b41870d09720ffc9064a4394862b741078c7c94030c0435b8a5714d64d4435f90490f5229a4500820f1d5129a6ade96b494af29a453d8a4f14e6152c2e34a43ab7a28b6b6d83888a071a6436285030d550bde087855105ee19cc824450386aa0d441ac84eb19024e5c70f86990d921b145d88567145a58cc70f8bb10aea15542814a2da45e3b7c72245038bc2316c2818a2d192e2b9c32c820f2a5e34f2516cc9515ca322c6118a568a0717842818c5b145a313c9338bf8945b2a545168a43147a2c44180820f153d290e5068659041e1524a978a9f060228ea516ca4324ce28b254aca95159a153432c915f06c22b52566cb0f188a083caf84a95952a2c4432c820f0aa254bc54f830118692a562a6915f25a6414c32c8aeb06c2107456645039aa6140c54a8a492d6a0c0454f450398b6140c6af8d3f1626344c107952e9abf153432c8b289847153432c45038aa2045441590490fb619cc18085031846148c6254cf98aa204549964c81a72e1a6436291a3103a15d46408cf90aaa38bc2a04cf9903a17843c38cf89a7b5ae42a8854914a133e662d8e5119f22f0c57395b5194133e667c8a2f1532499c5224cf99a7a045467c4d3d97ce30ec9338d2899f333e4b5f9595176533e618095b1209233be69485491a853206b198457245e320428f4cd39a82149c693496f952e328c6b08c5d12de349a640c6cb241a10d42484c7f98fe19046404c9f8d260da4a1a86a30aaa20cc2a0878b1201319e5248c3f133e3182618c3651765302661d811514892ec6772853e974b15540989044828305042bb49978f524de236bcbdf17722f4c512896f174d15d670f92270abe160c26d8ee489d713ac2ba835906a20d5436286d692df0454ad8479b85fe0d7cad946d78dae32946828c0d0d7a1e6c431cd5d0c56354a3cdd6331a522a6462f815b022a224492e817e8daf1b5c60d8c75178627341b4963324fa056c2aa88272222209236bc6d70aaa150429f815b245e14747fb851b0d121a6c34c83bb097210143cd896f10c650cc679496f86ca18ac4b787751062265ca6d84570b3241646ad496f9f8a438436995e70c7e30bc1de8c588f372f9c5fc8a2f17663004605811512dd1b5e36b885510b61ddc3c587a90f36265c22b9379149b2fe43158c04932f2f746718861923e29ba3cdc54502b6579c3cd46d79d8e2f745fc8bb30c560d84602904f0dae115c348863f00063002275c35906a20d5436486c509d61e1c70f88610d324f44285850d103a3f341ef81092d063b948058457090a155417e80ff2ca6266c187931d0eea1ddc1538fc50f420b7c4cb89cd1d8e444c5d949cd992e269e3158ca0932f3034a218ca49223279c31589f090c30d54190835106aa0d64430814713992186275835506a20d642ba862708ae0dec3c382790a1a142c716949d021212144308b5b0c5624444cb89a7181214bc9af8e9f1761269e5e28d5e932f34fc587944b1a7924466338ba519a521867b78f6d1ca610ac9944627ad06143213bc277054d13ae1a883591f5e1434b4181090d8a38b428583d51ec220742ba835509d63cf42ba835106aa30c43138c331de63042313c57506aa189c63895b119ed189e87c877f107a15d431594b30c4e5674a708cf88c4f43e43ba8fc50aea0d54365859504ca188475c863f0b32341434586d328ba0da45dc44eb8a1a5a0c084846d193e03f42aa959d1862181c43086bd19de1a2c275862721f20c043ba8fc527e229346378911134d189e4cb8533184d13ae35e8cef0d16189ca4a8e9f0b3228e42758c2699df273c6778c330a6615cc9e390f89f5f0d641a895371f5d21864e28c71185233dc4308ce89f5f5a0cb5d96410a1d3d86362835506a20d642ba85e10a16143408496832a6e10cc7e68c311ec23eba7e6c69920e659ec28f4faf98f245bc6084f619d7230cc779d457174d3ae6180916f280231de3478bde986330c463b95b11a0d2736779850c8c4f269c4e786271d72273279ed32b0a1a38b409a8e249dff49141534ef39c5a0772773d6cf19193b962a0922f1ff93b8633f851e9da3157ca5f87c09d7f12bc9ca4ebd9fc215da75cc36128693aa6529811518f93a365458d1929a23542734d3f1175f3474a6c8a8e96b72d6c5d7457586aa0d6431885751ca32a2c64b8d531a320454a2b8bf89c8b402428f48639516313c64b8d531a3234c4af3811510c61e42717d22f0a3915d61a8850d1c5a38bc2aa85749c5f0d4491285409c5b4894af44e2b82b6) (ReplayFast.packedGroup 6 0x1b561b086d491035454691482b8bde502471147bf925a0e223dbc78906611de61af89448e2f053473546d780f60a9a36ac389221241622f4cc2f0c62313a281c0170046140a0e0c155035207022e6c653246d1726107855a8b8f1a7419045bb944204545d4457580ae46d2284c3f722ed140e096815887ef1b5c1fb8a5c89d715f439843f786d2288a0e1c0d926810706b3881d883030604af4855f03820d6436486c50d9659c40d38e7c83830d541a883590a06060428486c5038257a4917815b0abe489c27586cb038615d428e85832ce24b7c7fb851b02ea52b434d90bd00360984aec80a10c420a9c31f820507ee32142e38a5a87ef0fdc2dd8a5521e6294a2ddc5bb0b8f154408a95530f7d16eea648c132d1a2eea2b5c56b021e26e22b5c9db022a25aa284c6c506a206040e083592bd248bc0ad855f244e0d5428184eb0d9615d428e85832ce24b7c7fb851b295a1a2434d90bd2b020984aec801b0c42028431f82a7040a14243db8a568a131edc1fbc3f721e6315c5e0882887ef2d6c4148c52838338b4286418186aa0d441ac850309d609e40c0869b03820fdc2dd86b30b8e172428485d3144229041b2887127e615ac51c85e90f0e28da284c37b0a9a1424a0f8b410bc62d6a2e4c5c70b7609e41aa835106b213ac28181c107ee1acc2e48ba3146a153443845c98b92220451145c98d66327c438852f1495171e2dd827906aa0d441ac84eb0a0606040e083f70d3632342e387791479171e2e38c430a160efc7318c408b8f1c5cad8817b1bb916ee13c835506a20d642758503030207041fb869b0b76312c6488d3917e61c5c1af8a710f0e330c2f489448b770d541ac85bb0b8e29722ddc35506a20d642758503038209e41fb85bb0b8e1b5c52445c783020d541a883590d3613ac28181c104f20fdc2dd8bc10a9a1c5c5db82ff10e219ac28583bf13fe2d6a2ddc5bb14ba307c5e3854d0d6e21c22ddc37b0a12292451986b710e229c43c38a670a5e50a2284d6cb1baa4fe419143f787ee2a6c6a28ca718c2303c2a68a7287ef2f141fb8c49191e2fc4a1392670aaa1504286815b021223aa1fbcbc50d660fdc52d882b16b10fde35996cb12de172452341c183021a6c344850306aa0d441ac84eb04f216ec28483f70b9a070452d85c7148d173635985cd0a9214948d545cd9476173452743f78d6615343e988430f4243844d28a010daa15542a0815b07ee24548d58525182528063598bc5177a46aa4d2c6b30a9a1f4c3d096cb2b7a2f145de8a008b7706041aa850306a20d6427586890d36142435994270b7628f4b438c348b7706041a8942706aa140c1ac84eb0d121a6c28486b30b765a1c541877994fe28a44858a068b7706041aa850306a20d6427586890d3614246888d0b17c2242c57f4509945a295c28486b718cd14262848a5d24e2321a284c5090b7629ea284c54d2356457c29296da8303140c1aa835106b213ac0c085410aaa14243bc8a57134a28b65428c4b1486344a4d2cc670d6e26942a687d30f4249c45168c86934b292452e8a7b0d6e152429285bb0fa64d44882866510aa2a5494e47798a12140c1aa835106b213ac5288a690a1a04245668779134a29aa572c35f17e526962a695310a66518c4d24acd94ba32444d9854d0a6654c2534c35506a20d6427581810a8a1424364850d0232048409a850b0212266c98e8fff14d229746488c1f0a9a518a534c35906a229a43bcca4921f21b5c3bc4a738d6e0d7c8af4a6986a229a4535cc4b0f362fca534c35506b21534aa98185010621141534a519536351463088818a9a1c5e18086b72b9914260c085410a060d541a8835909d609e42848717110228c42e98bb494631554468496f948e499c5184881991e2d643598a5b10571534376903f0faf5214286471786aa0d441ac850312dd1426359835506b213ac41588811a7a1bb481f87d714a250745348c8314b2045428487170b36325a528c35510562204528852519052206415888114d30d441aa8c1a9103217c4404107820e3b0a440ca5110560d541ac88810a5e0c045348a4b8a9a54743c38a4a94d31acc275904894a30d54646882b86a20d644158a510a9a152c2a485cd147628e43c38a370a5e521c5104a51830215042aa8a5121fa4fc2528c351188d20ae1a881810a8213ac2aa884d066b0d84618418186a20d64275815b14d2155476c8a6b030220ac19a8a7325d2143461d8525188d0cd62758a6b06aa0d441ac818114d23b64415833514a24ba4292850d149d0cd61aa835109d6140c1ac922f14d23b64535818102b6155429e882b159a1acc3e9885527fe1a2c365851f0a1a493c31f89e30a4a0ffc6098c7f2c420cd2566c6b3182a0c04b438acc90570d541a8835910552b362868c7a905720ac2868d3c9057173428696be83030d441ac8a691db206044158a850a92143453d482b8a9a15442868d1283030d641a88a691db2140c0c08c4b0a1a319a0c0c35106b229a476c815b06aa13ac35b818114ba20ac39e850d0f7e321a54ac59b1cd1060635b84eb06b24d44102884321c2056c48a833504a61b5c415873d0302558404182df054d29ae1ac835114d23b640ad850309d629ac54d8d4518c2153435b882b0e7a14343df8d2a94d70d441ac8a691db215540ad850306aa13ac5354a7386c21acc42186d521c2))) (q (ReplayFast.packedGroup 6 0x3f1487088250aaa0cc2735c8d11c561eda198d4b506612ae65f88c211ce62ae47358cd69ce7332c5e58e6b86d2416c71594049cd352d44134ab999ae387455c4e658a9e507a72bc6a120b21a3c5e848a5914a331a72ac6510ca60352729c2ad1ffe2a0a2a3c2ff0a8d1dc62c3868d0ee1394618489f29c8b4fa45784e3b817e4312717c0bf1fd905960b28c809c5b38b4717846508c63952717cf7308de395a716ce591f0211a47ba4e25a9b6388e1028e11a8e6009a435c35910d537568c682a89abf06bcab94c3dad4a196200bc0171879292e00b8a4a9847005c6114107802e041a521c0171485228e00b88a29a7b005c7124a37802e28da3a6c0170e99208600b882085d7005c1754d11802e3b0a685c0172b91332600b92be9987005cb0a4137802e04da65bc0172d65329e00b9422993f005caa54c95802e544a647c0171d09322e00b94469833005c60c4c85802e5612640c0172c05319e00b95fe9893005caac499b802e42f24b1c0172bf5257600b8f1692af005ca264949802e266a499c01720dd24b600b955a9257005ca3c4927802e55da484c0171d95241e00b93848f67005c3d948fb802e4bea476c017259d237e00b91be91bb005c8ae48d9802e499246bc01722f1234e00b8ff8919b005c8f348cb802e461a06ac01701a900d600b8034918b18ac66748a58c662d8244dc7ed0dce22e244bc38704a60b7c9bd4803ab264a72344c63b291519962a783c90d12198c33288031cc9222e403941290fb083c2c382ff29da513a43dc11329d121d62c695f690df0d5cb0d486b8c760274157486986a2319a433c6811d821882432c2672a7a08b240bc01706a605b4ad5845d2af908ae00b822b07be4dfa30ac61506911fd63fa83412c651fd631b845703f6188c2c691ce8b8f1acc66b4377996e0ddc6644579802e586401a453b86a64a3a114c01707ca58cc0b982288a07005c8cd44cd8c721b3214ed0630af107660d3818703b1078e1eb850a826b107c0c88787025103360759414802f4f4400b813480b718e43104025821e5002011ce79047e39ca00bc01703c60c9200bc1e310ea009400b805b053a008c06681e383aa0092066c1d1024900962818025063d032e1af95e51f7903262d88eec804b0094ad240bb85fe24b202ec5870771009628181570a1a0094493402786b2009a012c025039604d2013c09d0c760ac2012c5c709e623640a380c90176009c0ef85690196009408a888a804b13cc00b8023025a017401288a5044a092410c8e708197032c05d82f9019a23eca21805d00b613341128ea51e2a03cc01d853b0fbe1f8438f86ff027202ac034405fa3ae3342013c949004e17ec4ab402789e6017c22081e309b6009a344c6310fe9171e2e385028b5f18c42c3889a8a0721944ae88970b5e140c43d88690f0e142c7978867077e21ac4374503826a205c2818865189204240e5805f00b61e1c285851f1e5e146c1df86891d4611042f0940105fe234c46694af11ad205e624895d021223ec4b1945711b916be44b85af0212312443a450380b6140a2d7c95d112e255c96f855500be016c2bb84f3110e24cc281805f00ba008c00b812b10fa3a2473d881710de16c42d791e8912f25744ab80cb0192017402d88c50702225c4958eb2912f032c06488c5070202ec0a381d900b60a740c3819311f6017c28f867f2552053444b48c5819202ec0a381d900b60a740c38193021223ec02f88df2b62231477092a8912f016c82b8eaf06ca23b2281c1cb0a05219606688cb11f6016c44b8865053a04249aa87770f420e241b28908912f0334465805b02b204244ae89070d1e23ec17f94012886093c44b495dab4a032c42485fb11f603241c0805d11b225744a488a506ca4ac240bc05f00ba503ca3285e1102d31fe02a95a098cf099c94083490d0206e489b925a98c31a0c1a1964e98af1a0433f85db2b52195a624c05b02b1311661084cb185d310e35e93e4987b1a1ca2a88a2986743fc18d4c318c123d2a611c07d28412fc65f88c1f92a6331c2fa8b1897e33354b318b26978b02f48dd4bc184f63902206c40d1f592ef67d48fb508123ee25ddc07300f238ea5dbcb9f05c632925d8c35106892e8e1718b9c96bf127423284cf221a022a5acc36918352d061d684ad21992c4e2928b06858318ec1604919992e24646514b0f89461352566d20f01a603ba0e0c6d91ad61a642af81c10a392a6e0d68582952b17343a24a85845a12f492d4a83809e086253fc2df2db929c62a5951a94d7580468c4a698d661adc6304a67933e34a215ec1eb057a096252ec6390b2a09943104a5b829a471252bc35104ce469a52ac551022a501a49dc4bd127529467fb8b80949701fc8ec4a4980ea454a523c1b1067e3b7a284c0bd01a213a21fbc50907ee2922521c5930b2a3892520c34f068928f6294852516bd28ee34c85fe815b02b42fe8f8894730bb408a8968946f0decabb92a8946b116c2a24a3380ee0ad486840ef81de13a2516d4b1061d288e55f8ac70a4a2af23b6c76d1ac12886708916b0e3528062a783c9296e0d9a4ffced90a19276e33f86810bad26e624a8ea109212696319863116d925be10793e90bce55423dfc15b0f7d25ae10295d08dfb1bf41c44945a6aa412c44847b786be1eda496c68f28011f662f786310fb123ae34685eb0d41) (q (ReplayFast.packedGroup 6 0x2d76b628c9e968f55ec642460f90d6183c9164a3d86be2d1a097cb5d147a14bc5b840d1ad06117c068812f1f5d438e34d83ff13e52776294853513b9436604c8058a1a71624a8884f50ce943465f7854917cd430e68c966f151534d668e85491a69427e5f1854917d541ee018840113e541865eb854b17d540ae5f1966f14553fc6598966f14253dce56b85f1189d38462b98d258aaa49aa60fcd4b192e384468c46579a4a30fc643940b16f911ee85c847b0d1e3fc47b98c1f0bc21a7432b9665213e1ad483086290d7a3c4caae907b2aaa027468c90c31f8620c493687810ce60ffc38994e102621554431831b1156087c81550618d1e414432b90c320c2431a866c6c30d8a0aa27f8cf73039611ea7b9cc1f08f6433486990d1219a307c4ca850d1ee63fc408485331d2d434e8438b24a1a3307c86687870abe43440d78540a1a3146ca569226a19f4a6c4a050cda18e42e480f90cc85f70a6c17d50cd92ea17c44f350c997ce14b44c850c79a3217c458350c38cae2c4c29285f11a31195e32b8d30a13f352c2f88b22a0f717c43158b229fe327b42f5897488f759a423d8c1f0bc2565a4c5c55f29c126264c585250a6626227c0c8810a4a52ec69d4eb997de14945f34b2597f2178c600466b8cd6427a2cccbeb0a9a28aa26ecbd70aa628aa23dc9e520f6307c2cc878720f627942cc90b909ba557423d90c3217a33ca23dd07b13ca166485c84dd2aba131435f95950efe0424a6d8eab2172557428790c3077e33cc23d8b8e8b3342e417f84dd2aba16648628f810be255345574599983e136c75c8a770b312a463598b2489d728342f58a9089bb3fc426e86dd09d641ec60f8ff109b63c4c85c82ff218a17c458396871419431668c96871515430e2f88a0d15f242fe2a98870a17b154c54550b997f242de2f88ac49fe3307c7f887871fde1a7487790b72cc93ae675c85f116253fc675c85f114ee3fc285bc3ff0d36178485350b590e22fe253bd0b514ee153468750b58a92154454050a997d62f8ca698a2a95b3345c697899f151116662cc924e89bb1374b3446578be22c4226ec69d0642307c0c083ff2152135c31d84db09ba195c36f837b15b24c9a854cc1f0bc242a47da9226a153307c1ff869b0bc23fbc87790a7a9ee4e942ec46578bc22f8485391310cad429e1a888a90bc2542cb5b80d492cf259c2a989c4a1470bfc5d94eaf829a3aba84fcce30aa629da2ccc69d1d1a166431594a51809424e15b93d6a12306c489b508f87b212624edc67f274a276a83fc68f0d1a2fd2810d0f529b62eb262bc63119c12f8633d8c568caf195c2ec963d2acd29d683f8a749317262c2968be09f5b3b7c7d68ce89f6b52b4408843e9f031a748104a759f0229d2571cfb50bc617c4571508b9a42149469c49dfabbe277a7b9cb0d1ee5421e8288994a10b2dbc2a58b88932b1a6c1ff872f0a19261e4ca898697ab42145ea854f17c142162a5854917a5420e01889f29e032fcc2928be882871a6c1ff8142944b28942a6855317a9289e7808be10a9a289a810cffd0be24082538ca7115ea15345015021a0fe40842a98a74a0ff15442a78a6c932b26bc4bb823313293a867508b350c562ce2750c62f0c662fda574c55529c12b665ad8ea10be22ba456c835f15913a8655b85f116b52b6656c85f118a528a61a78ea0944b28942a58a28a00340045e98553144d40062a8854f14493ff680085511ff93b0eb408ec31a1128b617f8115079228b283dc6b30d6a51c46a750758abe1cc27f1cfe3055141be2a881152689418e17f9686a0c31524927505b995a154c5314e578d3a395a82ac50d05e60f920afc63b02bd412e42f8e96a08b03a415650378d0e342a816c42d08363de2814c50d07ca100439746f38d1e1a8c37988038a02200a335c5510a9e29ba280c66b0a013c062a894ee82df05bc2a24e118d1e1ad47e1962f294a20f454582050f5238446798f012da5407e34782ff022614b49af501b8a6a14a44e9472d85fe0844a6e904d2b7656643ba863f0aaa04c43c0872d14a1405e3bb9562a01f025424a500b8dba3f626aec6b30d6a35724a3c9472b86343a800caf30aa628127fec54f140534de69b8b1396262c4269bc5eb1a6e149468f4ffb9a6e2a444cf8d1e964b1ad45924ff19fe22c1a7fcc2cb24413fce5888549160d3efe7df8aae9fe32c44a698a0c9fdf02fc06984e69e973d2c5834fed817e02827f1d4cb05593f4606080d103bd3b962868ee50a15277e4ef852513a53f361ea892c9f6b324c2f58ae09f03154c66e4d499f0235227b9cf7316153ebe2a084bb2d053eb62a78d089a932c742f58d489f03178c2f88b209ee717ac69642018402188a7b0ca8f1726021467b4f4b8a92153c57a4f3dacee00d2574cae90be2326a797c50d0a160f5c69e458f8b22163c78bcd3d0a193bce1548a8305590f96b3b83e50a153bb60eb80d4851b18d41464ee587aa34f2770d0f50f46444a76fc54b0a923372765c6b320ed353e35986b51a9d3ae668c8ec31d7234c2761d6810aa229f275cc69d0a4a3a32759c3512c113aa609d93f700ae5b8a72bcbf1179e395c4198777198e0bfc186820f15e13a961928f889d4324cc6424e9f8eee5492744c7812b0d3a16286810902fd39e617f830f0aaa1bdc3ba4e738a363ff420092a295732ae466a433186d2) (ReplayFast.packedGroup 6 0x1a84419877702ee31f463d940129b603dc104462f8d6a1a3c3509107106618ac3bb89648b17162c32095ae89f71a3c23d86a110661ddc35a84fb13ea19ac370862d10c113ee27d81cb00490ec65b8940b076113ee27d862f0d6a11ec4fa94cf1f021b8227dc02520a218bc0a3847b0d1e1a8441987770d6a2204a5d86e1008e4d5427d8d0891031ad429295150dc2011c76f462f931e266435a868f08f6412ca67899d24b258bc440862f142d26660129051131e11ec5b589d31389263e4cc868f2096533c4c74999804a41440c089a91f8620f43d488330f1611ec4e289d329765a8c10289990c52530a4ccc6bd1f8620ec3fb8e111331274e44086b50d1e0e6c00a8ce891031ad444049c58d6a54543708015192526a64e2951f0d6a1a3c23d89a8938b009482886b50d1e11ec34f8833138a44343e9839b0a9e31ba4e2c6b518f631b431689ab8a96441a4d4d10d24b113e635a862b09f254424cec47b2b1a441a4ccc62b0c5a30a2440c62d0a9e1b82430c8611101263e35a924f0c5a2204b178a6e930f03840344985a0da38acaa744f989f2441a4bdc47b0d3a00544bd86bd1d1925ee35a847b002a0bfc8624973942a247c5a7496594a6247c63e48c18b1249ec2cf482d8d1e558c8a0460d813a439a104c68f0d3e20cc40a87770d6a18ac87d839b1339012eadb8540804b25cc012804b131e14d42968bcd17ca1e1c285899517b60efc5ff94af17ed012e01289f112e614b401289f51a4500964b9802521920094025847b02162632025c02512e6432402589730a6a009423d850b077e08245e5967917a1082628583bf0f0e2654abf86a12a2220cc51596c117ad012e4b98025219225cc23d80250a6a14cc025850d0212142c1df942d17fa45bc4398bac8297507c5758bfc821714342858109077e50b2025cbeb179218ac4ca850b11822fb2012c6b508f61a3c01289f50296012c3508833021618bc894410b8d1e11ec35088330eee259448f897a809725cc01289f50296042c104868f08f61a84419878b0ffa1ad4306882d0c5e1b8427c938910e6012a416c47b12fe2c5c4c2460d92e627d40a5847b008e274a104c68f08f61a84419878b0d3a2e1c051940b1331042e0a589f512e6042c4d9802508f64164419878b10e6261a0a5c47b12e627d4306814b0411183601289f5041225cc23d868f0d4220c43c088330eee22e451e44f1a6f234721d8c0a3186908264b9852d13ea0094347847b169e1a844198777227d042e4d48525135500961d8897308f600944fa868f0d4220cc3bb9355271e011e34786a110661ddc9aa96a3008e0bfc40a86b50c56162494d9511041203dcb37882d021613c2012c3b112e611ec4fa8025029714b434786a110621e04419877705fe50049ab814b251629ea012c52d0d1e293c17f8024876311ec4b9860d190e344c34786a1107a1ea4419877702ee0bfca6d93551c4a03dc35a89d3138a13ec31686e081ef011c3508833102a1ad42c4929b2a22082441680f70762472c8e64d138d1e11ec35088330eee1ff49aa81090a1e0efc9c489e6990f1a3c23d860d0d4220c43c088330eee25cc4fa8a3d12e61834347847b0d4220cc3bb88310f0227d443985330a5a4d540a5928b1a2528f6296935502964a2c82b8c3e93eb11ec4d7c68f1d3e1a82306c9b10d1e25cc23d852d0c1a0bfc4d78c13190e5004350836902964cca4d7c68f08f654ec64b460d92e614b464189730a6a0d64347847b1cae1e1c88686a12a76142c3068c9a92e7442c602910b226626bc4b9847b0d1e1a7c418878110661ddc8a4836513e9032ea6d847b01964524ab18a3c81972ab40658ad48443088475f4c5798ae345a899c47b0d1e1a7c4198777221651dc8998d22960b345c5829153841e536a47cc6b5220a16648a98abf11f227f2885c47b22162b145fc91538b1218ac10783a2a2931a3ca6d86f1047a561a8a0cadf07362b7289fd56315b944de01380cd10d544d6b1e82a8a26711ec347869f1d3f3a7c419512993b259bc4b4510ba09644a48858d18a25311ec00a50938486424a884d3f7129204ea649cedf1a1123e62a69104802b1a3c34f88330ffa17749c488150eee442400a460d91f220c47e28833102a421c1ea83dd1926249c30651238a160efc9c484dd0f0e1cca599c549166544569c48bf8947328e417689d8a2232d5c6528233183544363168c74a21711ec347869f10661ddca3b89e6a21318ac7e188310d6a1a3c17f90d3249d267663e94dd169d012e4bf940b13390056025929b0b121ad49aa820924e60ec407b8014a0531a6c81450fb8c5643ea401c6350a9e0f0c40150ff97c62cc6b4e8b30a1fb18b45ee50fba69a1624a9c860f840a0efc30750ef8a961b82876ca8b0bf228724b1c0d312c509ce06c8272961f1a7455c46658a4a1992071c0e3161d1fce2f787f29143036445043638cc20d8a530c40714c143ae9958ee490cb0d4443249bf806226fa5ddc0751775439e2a4947e8ed70d043b54faf81ba45f2624d32b18912a8e3158aa2909f1a644274821867220821e8c03d07a10e6e2a4839a996f12b4b4c4c9f80f632da4b1c0c712c509ce02282728fcf067c3f343638d720d8a288c2df0a2113260a784c884574cac1154a61885a298264ad32b1929321631c93bc8733053c1cc4b638d6e4d42097c12f16c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3042440cba706c22ee224bd499092d1846281861100fe22025c1c16d08ba15125b2c0d329191b8637080ca95cb2f246a842758b2609d45294a6f98962b946484785817e030432e46118caa140c30c8611018a29ba20bc6930da61e1442b440d881a105c5e58fa308223e6a206c40d1779104e5c186310c662d92206c40d1f42104c7cb4bcb883a102c7d84bc98c62340a5b5d17f05512d465a88b6b1a352e0e5b9863519b92ddeb6d8b71a98a0d841b28ba884df18dc8fd826f0c3d2dae1e183c719e92d461e283c719c92d3e6a48d6096673abc7b74405880a27da58bc9cb0c62279a202c5ef13cd080620293ab2546034c1004b058b4e4abc1e48cfa959734a42928d4294f733b42928ce294df164c44090070cb9294e22a91fa949f334c4fb4a3f88b648c251ec6b718a528964d28b8f0c6a33ca50dca1b1301288e3198d50943718cc4f34a17854e0ac431c8aca936b18145f889b49417470c2bd49f59a120f0c67449d3878a0f1c66d49c58a160ed41f247338e664dd24dac9b51f1126a6347839a933b12d4272499993ce0f1c4ec497b85964e92430c97b085e21824c7ce9b1d263a424c1c58d1c4125ee430842508563e8a4bcc97916f614ac4c1497380620f9a4b2cb1109962be2430c8610842109c7dc49218c6e125a47ccf23029a3a9a447cf1d082a3c82007c00f0c4109be16a826e9103188431180810a0521867d4842d1f4120d641a823f04863bc241acf1504923b72416c05507cd205676b8e4305023c32399c2431e7e30c47a94657807600e4000462fa05a3e1420a8f7e8c1f132c681460d81a6437a27fc50d0d32142c27dc4330e5d13c66148553147d052e02583b70a89042e63783c918f50096318941e802b00540128c0481ef14a4b1740478aa228aa012c0f70d7a011c35a8015004a11ec0858bfd20b220cc3fe878b029640ac43995e9175a2d6c447414ba0a2448a085c47b004a005402380f70216072c5f38551145d03de00a80f70d6a11ec526814b283e44145f484fd1d3103de00a847b0d6a293442f8e98808f03dc35e8015004a11ec02384fb213e43fc59993ea808f03dc35e8047002a009423d869d09e213ec84f9331144513ee828810b0b3113c635e88f920a21a9441988150ffa1af4513909f0b120e8c307938881ef03dc00a86b508f61a7427880cb0c56196451144f181ee011c00a86b508f61a94419883d0eee1f4c3d486290c563a845df8beb21522f8c30686731c460c3207bc047002a11ec27880f717d649ec57540f78a5e03dc3158787179513c600a86b5004a11ec352883310761ce43fb91050c562fac828850d145604244c24047802a00940238bd520a22892065d4fb17c5011e00a90fd0d6a11ec02380cb220a42a457586591d3213f455e40cb802a1ad487e8741100211ec065911481ef1ad40a580cbaa523a62023c01521fa1ad423d80471d724412023d05100490056347847b0d4220cc3bb80f7002a009417f94010212011c0e584ff05fe11ec347940102121a8441987772d3a286c48f84f0808f005407b804701960bfc23d868f2802042435088330eee028c27d84ff9512247c2868d1689f711ecb4e8b831436267c278c50d16ed032e347847b0d4220cc3bb878b10621e0441e87a9019511363508833106a1ff422643b180fe01ec99d40f7802a0bfc07b868f08f61a84a0088330eee27d41d8811516090ec6544868f08f61a84419877722a6282a160c66f0a0d03de347847b008e1a84419883d0eee1ea47128025039600948288015008e03dc67083b10c5233ac2a485250d1e11ec350883d0f5220ec3fb88330f160d64b51820529860b021d8c01501ee33ac012905119c214941d840f7804a414400a868f08f61a8441987fd106a03dc6978d0d0c620f242a7844c81ef0094023801501ee414462b86310a4a18a42a5868f08f61a8441e87a910761fdc419878b06b25a8c10294c31c22313207bc54b004a4144347847b01ee1494490910681ef152c00a868f01ed0ec667585490d1e11ec350883b0fee4b9435b82c19c2230b207bc47b0d4220ec3fb924f283e316c7088d3e808f328400ac047002a5574347847b0d4220cc35a86e1135e43b486185512d3a2de200ac0f7008e009482881cb0d6a557423d86e10d1e1a84419878b01460054051868f08f61a84419878b0762548c32b4047808e0b04347847b0d4220cc3bb84f1123e4e2a278c68f0d4213cc41986b5220e430c34786a110621ad417f90d2808f0b0427d80f708f6009427f866b0d1e11ec350883d0f52051c4bd804709e113fe34786a110661ddc0a395250d6a4c3427f86e089f301fc03d82ae802b0e6c00a8c4128162dfa00ac68f08f613e400a44ff9d86011c00a40f788f603dc27f862e8cd71e1c399850a8c5f1a3c4d786a110661ddc4b994dd12c913fe07b84ff08f61a3c35088330f1621cc88844ff804a414407b847b29f21ad434786a110661ddc27f839b105a2d4227fc68f0d4220cc3bb94f90d6a20b45a742c189f611ec34786a110661ddca6d8209840a44da07bc47b01ee1a3c35088330eee26bc4b29511190618bc27c84ff1d2d03de27d802508f6414407b809d0d1e320c64b925f2a22395c1df82c081ef13ec012905108f61a3c0a382ff01ee082427c8c8884131a3c23d86a110662054012905109f643ec60f40f78d1e) (ReplayFast.packedGroup 6 0x2fc42a3855d87fe2f844c1454794ea1acc4218fc50d7e1dfc345869d08f616345f885e10d360ffc5ff8be10bb618fcb1e86d306ba290458194972ac656242dd441397362e3a1b1c55d08260d8c4d289f513aa1acc5548aa521de2a721b1c55d0826151c5ed820f2d3a0d8c84285f68a8f1574209905910661ddc42686b31879104e209896713e9104e4ee905910661ddc209854716d1104e82c88330eee1a2c35984130c6a26aca9694db17d5104e5bf854b082515762ae81d513f627d2501d35927cd27765fe89dd172515762ae8d5313df5a745cf455d8aba07444f7905910661ff4501927b26d1280e34381d5140527be82c88330eee28145b48a2503a2585c50c455d8aba275482c88330eee151c31a941f2ac630d22aed05910661ddc5028b7316d2153c209ca25283d029e34e96650826029c2ae89a513ea259c4f789d512da2aa45528533260127d6559969d163927be8288a7119c9259e5858af70a9633922aec0a70aba259c5ed957f154e083c8798d3918062e5c4f7853319ed259e2ae80a7082655fc34e832512ce1a745364967a0b220cc3bb8967144a27d4ab19061283d27d682c88310f022cd45c582ff13ea089418b80a306ba205e2868123102d259e51289668abb55fc2ae8bdb154e083c879969d172d2a9e5fe8ceb1725157682c88330826029c5129331144a1acc82895190fa5151eab18bd689e314bc2ae40a789e2029c58e8b21159253c42a340a783aa13c434e832503a229b45c989eb151e3d84087820b1cea029c7204a6d841e17fc77e44f189e207544fdc1d1134a4164419877712ce17e44b689fb26ae2a72278d05910661ddc209868709e207445028a0289e3416441987770d0e41442788a05909a4cc2278d05910661ddc27884e30c52507c26e9563171d280e27889670c52138a4b3d05910661ddca0f84dd12ce4d5ca7949f5966a242c5a244139c46104c6a48d370d6649dc419877713ea3d2c4d287d293eb17c42f58b8b2ac62fd2209ce232afe104c5b392eb15c21e5e3cb952d041e149466989d5154d1e5e2d392af2116416441989d506de13f45ba412f8d3a275409744139c4655fc34f88330eee104c55d8f4b19ca2acca6e8b1c8827388c2098a250f2e1a742ff81c9064a379c8824797ad4a3eb2209d4cf0f2e352469b927725d220cc4d2877708251e5ea67957f13ea2d9c9758ae1283e1e5c84549f5a99e55fc34f88330eee280c209941d13e9104e2098e91140a21368a9884c940b58bc5364a03aafe1a7c4198b0d140a280c4d28de30d6633a458e49f58ffa334c4fa8807041e4abc67e49f59a262a3a4e9c9d313e9388e0e88e229d27369411f8db69c473a4c512869d2cca388ca0f8b9f1652354c6ac820b0a8d3a4e53a96a51ff92b867d680cb0d4220cc3bb8ae12ac6507c58e4ae195c22dfa5b3c4130d421494419952d16ce1ddca6d80ca94072c34579899f14053a4631884130c6a2dfc4cf8a1892cb25945784e6584163ba25afc0dd16bd14063ea850081a3189c286850b076e034202cc059006938962a5941e9c472f9c5ee8e65181938466b79611220d35be588854b15f134fe3a58e1706b228fc3a68c8104c20aa2697cb7907362e12690c6df2d09344e08a934725fe1a7a686c1152686247a684cb79123e2872680cb07123e283267bc68f20ce558a675d0db2ac532e677d82491e9d32166b781c2819b03341584a29990a01441b949dd84165a8a4dcc457077a1d143c284b71371140628087d284d309a451449c193ba32e429689c099d3222c34f8fd319a521363188633165d1c9635b85e106d241dc31f8bff2cc913c682c88310d161acc2788a25220d1bd635986bf0f261bd4974868b06d22134392907696071acc4218ad306622b02392c5550e4913c6278833109b92aae4ca90288e4b18fc2f08305062e0c6410f85ad02621c94528852d160526964d28aaa99cb1a2c3599059220e20cc55593630c622a92555caab0c6a2bda669cd211a3a2c2486b8b7c9883091c78a4bbd970a15245bc4adb95b62c9a5d1c92b09312bee5118bbd189a22da570c52516e52b7e03f807b0172031499f4add9fde483a558d0bb0579283e5078afb010a2ac256dcba31945165e7ff859685f7013c17d4abb95762b02561cae115b62b7c3328adc957f281c1128abe9413334c58c4a0799f618c46a34a059412281c502866514052afe66d8bf8820f1a040834abd841a529a55dcabd157e2aec6208ac299bb18c467145af879216ba66dc63117b9334e3188af8992708e476a4b0d96162bd457f8b0d111532266448b9c977b2ef46984c7b9ab618ac6a84b5185b631ea1bbcb5106ed32465bd8ce5010a29e2644c6351a05321e642804d06e531f6698863119d90e5601e839497b75bfc5ed4c7b86fe47bc2a04b958c662e5262bc633167531365de86330a4a2de25f6cc4f0c662d22448cbed112131062f18664986b2f8c2a78bd6986315246204c15988e152461d4c13982a15246094c2996ae18cc64b4c1f8c621afa537cee714dd2ffe2c6959096cf18c43198b668127115c049874c97db056cb194be5a97234025edccf70c6a2e4a5eac7d30d7e1e843c994c2979b155493e4bcb879251841b341b1868a0e041a281b106952f2695191c30c3d288e5118b9c977b18cc5c246118b2a184240fc661103d2206440836906ca)) (q (ReplayFast.packedGroup 6 0x1dc648e87710c6e14142dd89fb8d3a07544fac325025228e46c147718ee2163448e87d7877a49f431f953e8ee31acc82c88330fae1f4c48e878b0eee27ec4fa85510ee24d54b4e810902f6209c2868b428ee3416441986b32d3a2cdc7f88771165527ee31b84e30cf226e24fad69d13e91f5e48e86370c6641644198777167634243eb868709c62d224faca131d565a8a4c9c26711e6194c0d843a38c62397c1d1868f0a66264a146c2df05192696b518cda923b26942f8891d15f1269633082052d4619841028cdb27d524764d2891d0aa618c433089c9840a42e42a386b3253d26ae18090a2934b595c48ec661040a158a330c6610bd233ca393c3070e4d1fae42d946e8bd324743f589c90bd22694330951913560604536863917f2313c35b8bd493bb1acc51e49ab8cc254644d58b8f010a217caaf49c98fd617a428681090cc21a744e489dd216a154c913855f2a6e538427549dd8d661adc6298b4f13062aac9139537060e43aa4e4c6610176137433645e98fd6269428681090cc22fe43cd8a2514da17a23f5c7eb123b009400a47eb923a198453a87eb15162fe468c82ff2d0e1acc2a347eb9392507c3f58d1c9393507c547491d934a18d448e492581762faa48ec66114ea1a744e485e11356277468c8bf91d1a0454294891f0f36395c3bb8c4f0f421bac51482df124a24745a749dd8cc22e3a4e4c6611356272408a80bb17f127263308d189357198454549a5804a198464b491983020d6a438d25720ca1baa2cec1150626167497646618cc217c448c868f10e1259e3bb91529233336c9984871a1b6454a426c25329d5198657c80250c6219844ee8867109a2b12433c69d1231213658a8b288cc319847fe8553135e27f2330c631283e113433683bf079204242878b08889b11343318661267920ee2a9863114591f6629787d890571acc37648219042251a3ecc6310fb1208638990e30206260a40fd69d17111f663ec83c5103d1fd63188a7a8fd70454336ce990cc219b4a00476b8bce1faa393c5950e4d1c962c98a5286770cec3b546f5aaea255a370c33d10cd15e69b385788b831fd493e45898a4a20aa2b9c07d10410f4621383d0827f037c09f450381ce327a1b1c6e122090cbe2878b06844314a4689416585fe0c0455a40a784162e3a012c69d014e009423d82210a8e1a2c28185f10bde0d8c0b28ab913ea35bc1974363804a140c2f785f1014e151c345822108f61a741b18a71161e27d4197c32f1ee5140e05380250a8e088423d85e10d3a140c0b2966517e215747d68d310ae62c0450495008ae7431c62790b90a4a0da493b85c11062090474445038442546435985030ae62b0450488708ae7140c34e80a7004a11ec1b185e10bea2c3c2ae96648a071a74053802508f60d8c1109519140a140a1b1c8a90dd6099c17896650b1a23cc5428e55126605c4b614221804a11ec05385bb03a2151c35982210be242e45838a0d1412418a110c0a7004a11ec2dd8a7506c6140c1108a088a0711ec34e8bf10d16313c197c72521710886345847b0b76181c13c85eb189e269485c8d1915160c043ba8369022a3f143c090e120d20cbcac382211c510d8e053802508f6178434e8a292cca24945f8402586c600941b79331165113c69988afc86df18c468243639aa6009682c88330ffa29ac1b180251e2613c41b78e2512cd13c67898d311c4a33ca1b7cc471c3a2c42012c6f5004a029c31c96852da234fa012c36314d61a2c359836f13ea0094426839b13f500964fa868b0d6626ac35990591066210c01296a515fd0dbe05386f50c72250c69f436394d61bd405381651e260d8c1b7868b0d6613c42c491851c2113c682c88330ffa2c8c107927b0b4d0dbe6798d4b20b220ec3fb88311f8a34c469284f12c4a331c8438d4686c7029c37a81651e2629ac82c88330ffa140c0e4836f20b220cc34586b310860d8c2c48cae8a073eb468c905910761fdc6988d250a4a15ca0b2c6390dd60dcc70b807b012e05944998a850d02140c0b4928086df2be410785dd06de27240898ce094d7074437a49fb984e387457a48438a9e27ea37ac6f514d6210c5538aa513eb18c44fa8a08954f416441987772a32507c3eb85e894d71bd482c88330eee029c5358a93154b507c9988a70952728248a98cda94d71a2c359951914d6441c7898a6d9452321c2874a6baa321a2c3599107140b31f4545899f1a31259e57c8e1d041e177461646f5814e1bd43438f031e26259c502933115f128663458a0d28822a4a502d331283e27762a98a0c92cf33cc3438f03217a259a37ac1d513ba1bd451c944a93f718c43e949dd94ea1a2c3599107162e53fc68c484393ba210c37a89f59c3a30ba4eed05910661ddc53a941f134b17a45358a8a8deb282437a49678d161acc7899106909b309470e8af2908718c437ad3311ffa507a369c68f17d116ee3438f0286c734ec67f86651a45059613388652d863acc25e8164819718e469f40a7814e0d8c0658547aa56354a065c0cb0bc211ec34e855d17e1032e35984130196151c2f88f4b2a9a42e22a3c5f121722be4aa6855303a22832065c69d08f62fc42f0855d0a8e3eb434586b30d3a11ec2c68bf10bc21a6c1ff8a2517fe2f842ed863f2c7a41dc97486bf06ba032c3bf8a412ac61bd45694547944a074434e85e108f6) (q (ReplayFast.packedGroup 6 0x5740bd905102d2005431b815d189a04bc995879708ae17343a5892b012505ee0ae905102d21a94419877708d600540ae817b134a08ac1cd446b8c661fd2228c68b0b950e6e927941d0d6e5a745a5422b82d2057400a89a502f61af435d822b08d62dc41cd8a6e87bf576c2bc41698fae05a41ef85f1004a35bc50489c887bf1f5c1ef816908f617c42f7869d1cae59944ba88210f0e17c458890b91fba20cc3ea8777218e3fcc08993dd0b3651ea1efc1c902b90f662f890b929ca2aba1d1c6ed2a8e529a0b4c15d03a205741d184b90d0e17e431d809d06ae26e441987fd037a073440f83bf07b20f5c1ef932f02d246cc1cf937b004e098410280d50b464df42288585096e187a0b4c7fd27121e2c0ae83a309721a1c2fc863b013a0d5c317819702b60e7c9bd802704a607cc92a803502d23162317c109023618bc01a481f82ba0e8c25c85f9245a4fdc258878728b118be3bb8eb7041e43e4102886b04c62b522fcc15d074617e44d288b88bf305740e681d1037a12e434383a306ae1a7440f83bf07b20f5c72b85f90c6e46cc1d2891d0c5e1634460462f8bfa0804317491da34249f22fcc9b910661ff49c485f91731207e28584b982ba0d5c1d181c9269606f440f863b013a1f5c34e8921064a26d44dc883313520e9c1778517190240e448e892b027612e4a1e8fdb0bfe37924d4c09d26f6009c12982051f6e4b640cb815b225a26a24dcd0590d4a1a842e5c68f0b9526a63fe878b0bba3adc92a943b187124861ab81c9269606f419289b512420bbc640892b08a204ea490c63b013a4dec013826504c208641ed8ba2923b44c409b91470275207e48e87d7137108ae115881f135224824dcd55d02ba028c62d89e52d3a34ba490d69d16f91e5eabf92eb0f2d09b675692cd04da00d248ec3a302ba0724490891c90cf1a7443349a588ae56aa490c58d0c6e115cb198189035e4dfc75e8494923b05740e681bd074623061de81fb149649f2433d69d170d1fd662b9153155d198e3028e0887470094102815d0fea074433183a3134a3f543458c768747057482883a28cc7198c33890dc874718c47ea868b0d1e0e8c5f947f590ce009410287d70fea4faa433c025040a1a94419877715264faa413c033287d1fae6a689328faf07440ae4779824631fc287412f8d3a04bca934771842a0092313c4570c4d172e5f98f010a5e1e1c5e844eb8c662af2235cbcd10a105be17f83652ba105762e5815d0bde395c0b7846b002a247422b85570f0e1de42758a99250a1dc2275c2ff0d6613ac001863f28de413442a82110eee3422275c5e309d62e54b438d1e8b9705740b7886688d71de4347815d0bde2c3c0b78015123a172c3eb858d0fd616340fd82531ee63ef4235878d0f0e40fc48f8d288fd7306c6528369077a07ec31f825326291f5e0b785cb0ef205742f18015123a2b8c62a889108ae1e34313903f123e347a3bcd0b702b9172eb2b815c88d722441de87930c7e1faa0aec16f002a24740ae846b0b965a8c10285c113dd172e0ae846b0d1e05bc350969d107a1ea400a891d2d4608142e0937916ad17061a882670dd60dcc392807b0136249c5a38b650a0511ae606816f02ba5a745178bc3002a4164419883d0eee1ea459d846b022a217c5f3446b861e0af618982fd040a21c20aec16f002a170413c85cb0d1e1a8441e87a90fae05743bc937918bd057634786a1106620c43c080bb183632943c5877726ae0bfc347860706d211ac413958706320af40ae90970eb11f5e0b7868f0d4220f43d488330f165a8c102891d002a18dc52c8a450302530a2e5c5cb20b230322e5c7d71766172c60647d782de2f0a2e0c16f02f61a8441e87a92d3a2cb41c48b5687cf026c1f3459f979a3b1a271c58729d906c613381b082f71a2c347822a82df24740bd85ef1cae1e1c34e891d02f617bc23d84e31152395c2e087d70b1a18dc2ab859f08ae387c2e6800303f6099401a816f1caa24ac80747d78bc63fea2e0c3550c6e1b742dd81d513ea1b32271c17b0bde247427185c10f0e395a2e0c17b0be217043b88a108b8305ec2f886b314ee17046268eb90dda40fc680477194ce350a2e0d27725d220cc31987771a122cea271c91d02f64a1423d417b82f63034b51820f165108aeb4e8b3e82f7416441987710b82247431d862b0eee08ac0bd88c10d0e138ca9287d717dd230682c8771106618ac35988c114ee1f4a460c17b0b82247431d89fb09c505ee115868b0ee254441df90590c5620cc3c587770d66507cb37850b18762f9c413817b21f108ae3b8862b045628623ebc54d283d1dc6115905910661ddc602915316451706115955d13aa170459d905910661ddc3fe88c11a1117064ea822b20b220cc3bb8b3922a62ab22cfc09b07b64dfa2c9c63f11e5155e22b85c110c908ae48e863720b220c47e288330f161ddc3458457045614fcb19855502b6413c8f4835d0c7e3acc311825324aa2ecc8a98ad684572474115858d0fad08ae48e84570ee218dc82c88311f8a20cc3fe868b137216142c985952c6649f42aa904f06ba27f4502822b0d7a167c1df85571242143c1a7804d192908ae82c8831066220cc3bb86b3283e2e545f694ed069e05cc64a822b00a25142502d69d167527f64fe8a7720b220cc3bb86b326c634224fed05910661acc51393631675) (ReplayFast.packedGroup 6 0x3fa42b9486186aa18e41338eb310ca12f43fac7851fd23f8a04cc63b12560264884410f8a9a043c3fa935685831f6c16047ef8bfe59947c547b7900a0bfc67846b182b61eda1f5c11318860faa007c65505b208ec007466794162182321c6950d22303a31ec5bf05b24c5a30ac20f14a9177600e965a8ba701dc8f945cd9816171e0b48bf886630a145ce429daa862c6c1058b90851b06e44764085810a395c66a417b8d7e3f0488340858b8e331c042828d197e17744de8667066231a40bd8a630ba60a74b658c210aae23120bdc5dd137a0cc4634866702f6331c48285d30c7a3084102821116c221ac13185cc8663199c66b86850db61854531889b1842190c3ba8331179d18563338689053b17744de810f051a32fc2a68cc70b8e2d8445294d682f7199c2ee89bd051a32fc2e38cb50a4e05ec5318111053a1a2445289ac853b05ec5318cb5010a331c2e3861482f732d41468cbf0bba26f43588c690a4e15243338085198e171c8af829d118a2294262817a8d630a3465f85490cce17744de8cc70d0a171c36d886f11362314089932d1841199e2ee89bd051a32fc656854b198e18c42e38bcf29aa28b4aca46439c8a331a2eec643103631a41468cbf0bba298c8288cb50a92021466385c7195a18c48af46438bba298c5e7881b18d2414465a8af1198e335c8a9820f0eea2a8c7e2859f199d18f666b8085071257443cf866706023f146108d25209d17760428cc70b8e177465a881b0c2b31a42ce92c48bbb2f3c66b881b18d2119e42f9456851b119c634828d063a1fbc30086b0851b26f45e7808505fe0a3453193570eea1e0434c8cd70d260c6409896b088cf2f3c0428cc715e2083c17f95d0851b0a346b596290bc22f3c4368cc710de333cada8af08753489c2af818b171a160a146c6d9010a331c66b8cad0c620744634884f196a153c321408599ae1a145e7836506d231a461086db069e119c042828d0146226c31e428d810a333c6638cd7179e0d94634846716c2084417f8a63051a32fc1d48cb52b9e043c0ea89bc87530454188877b100227d42ee428d998e2f3c2338b610422229417f85c70a9a4dba042ccd7179e0d94634836918420d3c30a961b14c6119c5b08cd7179e0d94634836918420d3c1ae8cc7195a416c042828d137a043c8a594fd0ec90a366638cd7179e0d94634846716c208441b48c21069e1b6c1ae85c7063a0a341d4461599ae2f3c1b48c2106ca31a41a7835d255656ac0b6861488cf119c5318cd7179e0d946348af1198e454c3bf820f06d230841a786db0b8e28f44628a550d7e32d40af905a947b335c5e78365089631a2233ccd7179e0d94634835d0db60da46108685113632b4233816d2d85119e663863119ae2f3c57891530ef6204c400877f041e0da461085c704a6099c6678fd72496119c35f4a338d260c5ca3688248ba7335c18083612b66044c2e98cb4945b217c65a4a2985fe08946199562944f558c1719102943f1ddc3ea8a1e8b3b1f543bb966f0aa21672512c2050049287e18786732a110a26171820b05124664ac44a199042325a0c9c19306b5270628589c08caf195c034474783ea1d1a508cf2d049e091c7884a0581ca532a4fec7092196376c2e149fb8bc221224fac5e12c5127be2d68245163d275e55096d904162d4a4eacf5704863caa4e4d4f516e526e60b48014913b01ec0408494909b2184909889c845b4a04340822c8bcb19c442685e4936b083456349b3842247da4d8c4db211d26b62a686bf0e7e589c715817e9353179c2c385b693130ffc34d872e8fe314547ff44d189a21fc4223497781b628ca268c49d08c64062204c40909a125ce4b9897705c626024becb7905c6320a4b9c2e3136125b613082ae925b2adc89740d381a6454238bce8f029e1c5a0f0c1e1032d2486b1e9035054d247696393b89183006c4b948b992ee26b44ea89b28cbb12dc32e48679e3a12ac792482196320b8c5c740cd819a0aba2bcc78721d600747ff857883c3069c0f0481f896e1d1226cc4d901a9202e54781151a391fd682081848faf35042a48d268f2f2dec08a8a1e874718cc1d1476f991a152464146d78422083c5574497892e138235dc633155d0bce108820f12d908ae179959a824708ac091880a8c5f35142a48d2a8c1f35042a58d028bf3153c2d745cd83c649bc49645cb8b0e1dba2c2cd410c1e33522bcd31d16d50e8e3598211074512e672a85d688d73954966445184ca0f7a1ecc07f00f60ab21cdc2632cf90c8e03f86d684573f342854093812605a4942801481330264a17417b88ae04ea097c1cb02b9024e0b4801502ba1a7404985ef0be2395c11590b92cca05ec097422b8d3a05740b48015012617bc72b85f12cca0f640bdc8212aaa2c4a049c169002a18dc0ae869d01260c8c0bd9137040a0e6c11587872d4626221cdcd21136908ae04e832308ae4dfc09d84371f11082688e8ccc82f705a434e8093064605ec104878713ad08260bd80930f0e143472b850b021214d429783bf1f4e25f20bdc09302f61af4104417b82d21a7404988670d4a20cc191817b0126219c11542098c66286ca7f8b7882f737843e9409382ba414404984510d4220cc3bb8eb922a62c4a049c15d01261a740b48321028e05ec04e827908c2181420393291cb505ee0b4869d2ad504be10494a48127)))) (q (q (ReplayFast.packedGroup 6 0x3c7a044c0371e3603b479080b31e3a030405e80bf11ba390c23780888167144c47c403781da3c8407380b50166128c24f8f291e3a0a942898f231d4e00dc340867f0ea6035c06080bd017e02e46d588dd11f6390c787942b0072296c9eb80f904f209f47628c611e19039e79180e703a723e40a790951cf5039e07380370ea6030405e80bf11ba390c66886f90e3e074c75391b91d8a291c19f81cd06fd074e01b810323fe074c96140e78ea6030405f80b91e32039472188fb1e1e0ae4073819d03423b1475385131e3a214466886f90f5e1c6c29e8f1e81cf00e403980370ea6035c8a18f5903ea4b0201bc76f1e46004c0768f21006e3c6c07388f91d2a18ba073c0371e36039c05c80c1002602fc47d8f0f1e461d4c0768f2119a24ca437c870304f20a1413e87ab0fa23b5c786913b24a63ca4303861b1b163c7a01bc0e70172030400980bf11f63c3c3a98037265209e4142827d1dae3c3402b8212820b127478f403781ce02e40608013017e23ec79180ed1e4236ac47c814f1cf603ec28a851322b2228c01b8f1c81cf02e40608013017e23ec78780730aaa1d4c0768f2101ae1184232847108e611bc78f8f1b2c6a14f43038ec501ce3ca425182bb020a334437c87bb0ff2192c324819d2b710416791814711f2053c5e28e7a81cf118400980ed1e42119478f846f1e360edc29e8ec52c6a181c05c80c1017e23ec787875301ce184c78682b504fa041412d87590eaa43947d78cd11eb2051c47c8bc5245104166d5832b065a3c641c78b50811303b479080d708121f3c8658d64806f3c3c76b8089223a010a009c0ed1e423c9401b8012812b3c9401bc56d1e45004e0768f211e4a12843a980371e3a039472180eb1e1e00e40098f1f08ca0d045af82e12481004e01c80eb1e1e02540768f2109421d4c06b8013099e49043e68f590e0e20dc13c827d0985004e0758f0f00e603b479084a10ea6035c06080bd08c211bc0738f1b1e1a0edc15a845f0c0e004c3ac90b30eba439438793a119a2067c75381472baa3b12009c27d056a096495c81e500263b5c66190a112ee067c0d18ec502023a9a073c46108de24ec1db8f1a812b3ca404a88a481c7432cb1b409580e603b479084a10ea6035c05e82bb01c61f3c3e590e50ff229240d18ec51d4e3344080856e81133d641ca8ed6806f03b47908f25094202243eb8f1f0776224472180e71e1e0aec15a81051e523c343e7893b21ca025424288951e363d6401b48919e4a03b479084a111221c2c3e881051149224679280890fae3c7c0768f21094222941dd875305760ad40828f291e1a1f3c49d90e508c2333417088368faf03b479084a10fae1f3c3e690e50f7a2244452c0eb1e1d22463a980ed1e420aec79480e51c86111c78d82a51c2633323ebc75301da3c8406b84cf08ca390c07397151e1d0226044876f81ca390a082c75301da5c54790408981da3c8479284a101ae01cc0448ea7034602da044c07301da3c8479284a10ea6035c06080bf01724d4c78780390fae29240828ec51e320224840806a8113040401c8f0f0ea603b479080d71c26214466886fb0e061c1c3e8808901c61dba428c147035d1f5e01c875301da3c8406b86f90f9601ac26780e31c261dbe2378f29054a3c6a1a0c0391e1e01cc0768f2109421d4c06b80bf08ca2d7c267924104f209f43e58f591e1a292408292f11d8a0d0478c475381da3c8433ec42b1e4518be2898f1c8c334ca4021827904fa3b5c261c8951e190226045808904fa05dc9818f0c8513361c36642558c5e186412a84c305121dba317ca77098609e430c80a31829186653b9383098609e4465938321a2095426186190ede33bc7f9889120be08ba30cd0d1270609542618c130c5e186411793c90b3d18666258549187d0a2630c82891fe5095612a8169118916563a990d684ab231453b835704aa4aac3eb4255a706130c13c8a77119618dc60a86190986095453b8279119608442ca94370ef6056c4099043249518be5688549159d1656261821121ea53742ca46199a46152469d4595975215245d544c3a7062ef431d8a7709860d5c3178457134a04ec995869f096e165433c948f152a329a2cac45702760d5c4d2932b0d3e12dc04e937f122a18ec366859503f61d14132869b0c320c2c6644619874e009a2cac6810cfa165430c8cc910d51a7e04e937f122a115c31d83bd14ba188c34086790cfa0984b1988a51992285a317c4c313ea1a7c69a81690c5d1a7e4fa84c30d3e05a43eb482585d6235c09d469f93ea26b484f847b0d16282c4ef869f106620c43c58fc510a228b453b8bbd02da130c1ab81cd0a821554412835d069256ac12f82ea945b30c461b485186d221442aa8e689417130c0e48a7693eb2ef49c18689098526f60cb82532905225e0b68896935b346c2a48d3292570d7c3df44c389862ef248ac16b2c65232e4d280a2898729dc9c1932b0986232c9c144c386b205b489b891d104e130c49349058bae176c260914488a318e41ac82b1237a025c22848cb94ee0d643b78c15119615244368d4291970d644368d28918b34642a48d30914b04ec465853e912f21a493547bf8f7e042487c87750eee43843d0889723b51efe04e83590f7e065a436c361013a56f43d087770f1643e4a3589148ae70d5492b82671d6621943928349097a) (ReplayFast.packedGroup 6 0x10940598ec51e4600442b480c123721ca480687e30dfe14dc279804501823344b7c8e428167001c78d80b31e4a068c06e8f210942041206ec045244a001c285832b00de3c7400984b3184604b415980110ad2030402680531c863b5c0398cd101b21be405b8755095e4af407c8f28816714f478f80071e3600442b4857d09a23c82037c06f000e142a037c04500de390c05981271d4d02ce09883ed0022157c28d406f87da00440378f21212a15f428d406f9e46001c78d840b008a00442b4849f0ade037487884ce800f001c008855f2935001e00880071e4210c46b584c2800f001c72180391e4600442b480c12dda12842af8f24800f3c8c02280c10026555c1fe8c63090a11847908f1f093a038421580b30f9e1f3487287bd2cbe01a40378ed7000e435414a844928560a9439940b3808a318c790801307fa3c8c008856901c210ac059419b9e423c9c2599008820b01140088569018215bc65d9139203102d620c8f22816711842428105099d02be78688a11e1d0116022807ba12a3a9a022c1770182061c762819b04b9004606082e1080e004403d8f1b015e02cc0bb80b508c212047218045028909a629e8ec4828b334406c9202816b00441ca80ae816702bc0088013016612041fe40b39c8602cc07e8ec505c2101c0608cd10df21c7c07d84728167004405784b105c2051479b84071c86030466886fb0e0e004c76b84e708c24ca40218279102a3c3c89e87b2815f3c8c0578e43028a02d409380af0165049e07d96f8815f02bc7938145016a01ec1708f1b1e3e0ebc20380c104e60364234817727c6166c76b8053024d02be78f801105c2101c06084351e3a02bc0c8804d028a049c05acf1f00220b8420380c1002609a421a8f231e3a02d40e98e4307fa118451042699e3e01ec78d82e1080e3c9c7918269009a014c7218ed72dc2166c1e742699d4e3c7c03d8f1b05c2101c0a280c1007e02d40ed86f90e3e46e41bf41db818201b4668942b2dc2435472140b580f63c6c060817704e602ce0c88e4280f700441708407018210c478e807b1d4e02cc78f81d30e36390c3da8c63201a063419640b39e3a3c8c16a8394815f074c721407b828a18ba008c14501663c6c02a861b01663c6c17084070182004403d80811152390c78f8f270866074c78e40119d4e3c840ed8f2505c2101c06080111e3a45a480691b91d8a14f478f8a2103a611841a0401185c23c840598f1b002209a420380c1016a02bc251849f093a131c01b8f291e3a3c7c78784331e4e50ac70d86fb0e021c1c3b9861905ce1d6c721401181663c6c79082e1028a18bc7538011093e127478e8f1f0866020401b942b162118be02a861b81f6186a008c0b31e3601540a282691e3a00440cd8ec5030e4eca134c1db1e4a06b40598f1b00aa3c8417080c100260ed421984bf1e4e22a407080d50566426c76280fd030e48949d78269006900467918f2105c2101c060901100221be44c340118f5e1c7c1f780110271076e0a281db1d4e03ec0598f1b00aa186e0a8812a83b73c842508f230ada0b8430d840703b5186e0d187e50ab1076e07084a10ada458a059cf2101663c942508f230ada03040ed8ea7034615643f490e51975184e06091b9201a145637f8cba83b7004c0a881a90a2a076a059c2e1077e212c7538f21018232ec37c871f0f5602ca2b7c01308c211bc1fe8e428a2b03040bb819120ba390a261c60517e23c9a170c2e108c73c6c79183e3884a02121bfd3b31d890b8623182e11e3a05140608f2308320dfc16a8f21093e0f8c3dc870319a25bec72143e385c23c740a283ef075620b216ac0c105a90dfe1708f1d028a03041f183b706fe3c7a231c2e11e3a051406080fb01fa40bc7538ec52372403479186ff018210648b48cd11e42122c72142e180aa05148d4417da6ea26ea0a2c109018213cc1708f211e4605142618ea70856038423189b7023e297c29b87df0fc21c7c37f91b919a2597c9fd817c88c7118c78e850b076a0b8479080e11e4605142618ea7085603040098dab0ada3c9425f81ad2b82404c28a8ec52372403437f8cd12cbe390c76b807b0322058c78b81da8a2b015403e818701fa242476c44c39e460b84790842b1e460b8479084631e3a051406085131e4a15b40a889b688c73c8c1708f210822127c1f680c100264cac84a8ea70a36159c2b280d505660384388909b03423b1478c81871db20dd49d7414588c6101c79182e11e4213cc06084711e3a130c828811b22d240343f085370ada3c940d681871d8a46e40a28ea689870b8423184711e3a1e1c2038f231e4213cc060801307fa390c8b48213201a1f8478f85370ada3c940d6853d03b63b140a88473a3723a9a238c4330a15118e170959710925994793444793ce178c4fb43bb9976118c1d793d30df50b86170850a872b004c1dd42e185c2004c1ca83bb8962139a1cac2e1002624fc78e8f231e3e03041bfc2130683107c721433fad5614e2170c01305c23c74259956c865b46e476242e19e46030428582d5891611f472182131e3d096e84d8ea6842710640e9c3b3094a4f7c66840f985aa3c32073c46107c103060e98f22817310b40424089928e293a01bc4a309423ca44ae8f248027004c0768f21006e3c6c0448cbb0df21ebc38f87ab1aca3c742898ea7016746e4762853d088e)) (q (ReplayFast.packedGroup 6 0x3c8c0018407000e39ec01d807b00223c7c0608dab075e13f41dd8f21096610d479383d11dae00c437d8cd100da076c721942b032a485417d9197091900c60038e7b1e4613f406080111e3e0ebc03d80030076101c1dd8f21086a3c9c1e88ed700261eb484683cd08c211a472194cb02ee062402291cc8007118c03380491e4203840088f1f00f600c41528f2909520ed40038e7b0076030400984611e4610ac03487030fa238642678f0f0ada3c940d68513097e57040ac87b3000605f2033c0070a1a0f82024c07b002612cc272807b002211840248ea70a2614fa024c01300f6021c72184b300223c7c01882a51e5212a406e80d9000e39ec01d80c1034601bc7188ec50e4205e4afe403180f6004c79380311e423f8403e8ea7010e390c02480071cf603cc79388a9002203040098cd10df21c7c09c91b92a1a068c7628f191e4a234c466899d00ce50ac0018aee810f122c97a407d80f63f842598f271152001c73d803b00223c7c03c80c1002606a4289804923063c9442482b3094e01f478c81a5010e04dc787942b01be42ba043cf191e4a3ca45c086cf0b1a33644dc8cca80fb01ec2598f2711520044009919f120e237c5c093752856163457740319e4e001c73d803b00f6004478f80c1093a038421680690e061f440188ea70a26025426a403181823c9c21680071cf600ec07080690df21c7c87284c5115201ec00981311c6246e40d18ec51e4a12fc6118159006101ee78e80b5000e39ec01d807d00f6004478f8f1d076601e40608dab03a61c6c2698e430f7206243818ec500da4f0c07a80df0dc63c3c10392151dae013c6d0407d911e3c8407080111e3e3c7438d87b90e06001c73d80c1278501ee78e80111e3e001c73d80c100f63c84447803b01c202ba03dc0111e3e3c741d980071cf60304009803b1e46084c20c8e430e36134c63187b50f5a3c6c3f093cf09fa118429c94cb0bd1019e009807d11a600448749374809310bc791404581ea3b1201bc1e91f1900c60678f2101c2004c0228f19034200c401b87b3057e3c32018c0c10061011606088df006350ac4ba401180923c9403d8ec5008a390c7918445002600c405980df1e423c3c258848100ce0bec78e8419010e05dcb4b8010810f001c73d80c118c6198478d84fd067e500a024c0071cf601147218f230182004c6d5808708c2120424284871e423c6c024809d19761bec3d693cf1e3a06b473e851302b1012600380451c86021c242850f1e36004c73d807b1d8a03d423084811e42012404f817701823c8c8e6871d0a2901260038e7b1e4613f4024841d0182013c76b8cbb0df61eb445f83d2810f001c73d807b1d8a03d40228e431e46030400980871e36040405580a48203001c73d80871e36012403d8ec501ea01d40228e431e46030400982790202007c027959d1dae181c21282eb0566098478681e904b21d6487286e5197601a41d68f2100ce3c72080c0871e36001c73d807b1d8a03d40228e431e46030400980a1015705dc8e687190e5605840558398810f01140438e42816f006c1849281013d01ee05b807b1e421114059c0e1006101ee0228e43088a004c6d584b1090214f4792807b02ee02847aa8031003e037c22f8f0f0c720e7c14f8fe7275d01ee0d380070a1a004c0228e430a7a3c9424084b11e46111473d807b01423d5463194cb0062006c00f8f1b0cc2037c0ba845f09fa29e478783510c7251d4988407b808a06247214045888a02cc7928f2304d203640038e7b02f21324022807b1e3503e629e851c81bb468479240b78a7a3c92059c0d90061019e79180071cf61204286969f086210d478d8f2709fa037c78782fb1dae5b7c2cd8b0080633c8c78f80071cf600ec0608031197a3c82020cf231e42001c73d80c1007632f2018cf23002612c401884e70962001c73d803b0182004c6d58461090211f423f8e431e36109403481450df21bec0bb81790f2a1c7c3838ec51966308c9d78ea705660e141cf838f245e3c3c78c832b0c3206941b886cf1e5100c6791803109b611f41f18f1a806315a479180071cf600ec060803100ce1be437f871f0fca1f846598ea700824b2c78d40418ad2155404080071cf600ec0608013042e0e5c79384311e3a219c65b85591e5206948cf8f188063004c0598217072e50acb70843105f63c74721804100623b12059c5691e46001c73d803b01823c6c21284fd196102beb508068808b02040608cd10a7a01147624087800e1434028969480f7101c009867d072e3c82037c073000e39ec060801301e6068c84c82b3184501160038e7b02f203d437c86fb0e561c1c0b080071cf605e4009819f033a3c9478c84bb120e237c0574041895612c42b48081000e39ec0608013010601040d38c231e460acc02280ab034a068c78c8ea705a6237c0808f0d1e1e09f4037808702ee05d419584190cae1be43aa87af23be4462037cf0d1e46001c384870521961d54a018f1b076e204423e850d0c0e4ae48fe8ed6808b01cc06c84ab016d00c60038e7b0ad205e4008c0071cf603d425587e6800f01ec0378f1d000e3c6c02280c11b56004401880ff01fa3b14059803f01ba3c8407c91d703b503e625984352011037600880fd1d8a001c3098f1a816703fc018806f1e3a001c78d8f231b56101c20e8423033500460038f1b1e46) (q (ReplayFast.packedGroup 6 0xc5c3b585b710020ae409984ad06ce244c17441b1a6460c7468c89e703622fe21bac393264506c60898d530896250c6a5858b10121ddc0d89496829318c495787fb100a1e043bf831b029251ea00dc02f003640f464543718a1613ec286435f8c7e016a1abcfb725b109ce1399640868b04545154341888e27b2011c0230492090c738433f9cda090c737432f9daa010217bcbf921ae3002170c2ff2b760d949e6823d14650b0635f91b10efe5aa214fc3110ce60b8213fc5c51ef909ce01780291e5e230209cc6850db246cc28681390c4d09a61ac84cc84b3161c8a9820f0bce4d6a068c78701a108362f382e3041a1652119c1150457083c18983b905821df2110c6310a961962109c5310a56343a103cf590081074e294885c82ff2c9c022c0450441010608f8045141a05fc588854d0082042459486b304b208aa08fcb29008204241348ae6808b2b1459486b3008a2824020810902fe35bcaca4111808a05fc6b7804102120c0435b8a0920910116020810902fe2c440888ad7158a047c4ba80450eea1dfc870883d1fba2c9c3cd8ae706ae074c583820706d22ca2103c04102121e6c573961b16461b6c18095d702be2aba0e9c11f12ea05fc5888ac50222010408480450efe20f47ee8b270d0a15240e98ad71fb62abc279877521c25b5cb0d8b2304662ca208fc17f162201040848111023e2c1c4438b2704aa2b1456b86b7008a1dd43bb90e10f42206c573835f12563ef4aca838704fe2aba0e9cac502222b5c35b804102121b6c5738b2912564d54aca87751f7e3f142cf4111808204240888ae716522b149aa87751f8a3494763411182fe06641a992ab164e2ca40e98b13022249da0e9c17f03320d4c9558b2700822c4408f89750b9e044641987770082042410940cd8d860332020c50d02fe2c1c12a8041164e2c4c5628fc31066044457c8b1914120f24280411181262c62020c0411036044402086db165205fc12a8b07162225d40898527103a468c58c85e1163e161c50083a315f21a24557404196522c1c57382730222010458f85fb15ce2ca456282ff06ca074c58c872d053e2aba020cb19160e2b145738b2905fe0d941038041053f25ac89b404195ce0104557420795ce2be4504820684274d5456241118222206c5738b071652084c139ca0d022a09a6a2b8ac484272ca4088881b15ce2b144688555042504464ba8b07022605fc342825516521acc562811115ce1b6c13482ff12ea05fc58880850a46283480a82f7021e41bca2c8629010611d41df849915f109a67ec86292b2905fe134832f02fe2b9c5628b27141a2ca4139879902120a7a197cb2902fe2b9c562869306ca1b641348a0d0f322c1c2868731021239e2037c24900dd0cb631989b2863318e44b642fb9efa2482002c65100090bce294880285db57d45d142e78aa23432170c54f17950b562c68610857f101c4bc421b80ae086a14fc50d160d09ce56282ff26aa02ec3ba8fc50f023b1c139946e84d309a459442738bc2155431f869306ca40c418c821f026216b45288b1e84d305fc5738ac50222072c4ba417f83a205fc0ea897482ff05fc0a3812904bb1b7483a425b8786021212ccb190c5205a435d948b164d08aeaca8ac48443057458c417f958a28342868b0705da15449aa877d0e7a05fc0ad95e88223088458881111cd62b5a088c56902222c1c468855524d61504506815b26f215343d087391d0908862af82132a922832088c3650d2613cc58882550a4e21642aa8213141a04449bc87a10f4e1ce43fb8984842749ac2a086b115ad076e34286d903820ea476841d396522824359836503a62c7c2148d6f22bd074e359838514122be458c81d3040e0c7c0ed8b06840f16a417f83650d261acc2fc854f1fbe1f4c83b89ef0f060c5a0edd051217e28320e9ca0915f22c646b588491ade1784aca85af28fa04241df832e83631d2c935856502da027c65341a986c217920cfc2550442343a0cec35d033715cc430418f86a206c20c6cbb7165105f64b9897482eb4c7c15741658a8a120c0a541619bfa103c6f941598ad605749c740dd81ba2cf20a2d4e32a6504e60c79632826f57648c541278ed64ab47dd4105acd62a741088ac0820353c458e820b1725019e179806681eb0a7477e40f38d9a19ec1a240dd936a2fea060c1e31e7902d62a88d1281673cbc11540af86a20ac4866809b04c600d2055c56524d5029672a88f2813f0d3c12f83750691025600a86df0999021e02680fd031a049203ec225000501ee1ac809d137a21aa037c0df257200f48b6406792fe082c4b8404980ce01240378b19171e082cb518bf880df019c02486d700de5a8c59d406f80925a74033c049042a1784209966517e211ec19090b900ce18cca6e80930be208443bf8af91b321afc2a7855d160d019e17a8a191cca2c62024c2f515b6085414e83211dd101160b2830e808353743bb87a126f100c6018824f04923c2a018cf69049a3bd2009c4c1096e10e2008c68d0c85001e05f82cf0c05000e00180071e49000e0188f1b00f6000c2188040800f001c23080311e3601ec00184311e42004478f84651c86014406080e111fe3b142198f271152127400981ad097e035428982b304b5001e0608003080e001c73d803b00f600c478d84311e42038403487030fa20044b158f1e8063) (ReplayFast.packedGroup 6 0x21c2864187a0fe441a043c0870297142c3c381870295025689282b0810f00ac3c38031012a3542014c787005214341b58375030218e4286850b07ba00c408d82d52656048c1328a5d0c4a12f47f495e9010e469a1bad2270abe52b4a4d436b80521434018850b07ba049407e95e8812b211c330402980560604343809506d600ac28583bf1aae00a43c38ae51aae183cb32947c80531e1c2858ae500620f741ea83bf10be302c35a86b70b0e4d543bd8777005220043d085a5040a328c62e8d5b124e21c21b5c02b0062142c1ee83d50f0e0dac5728c9919ea2fec69982ff0a9629cc628885f2b660d745ae436b9a62279c5fc853320950c8e81189af17ad00ae2858031001a1a64286872f08660c7c3574029805600a41a7423593560dd2018c0310a15034635f91070efe536c59240318a1a00c41ea932b14863c5c018863920a21e1c0c0868704ca2974312845b0af21a6c3fa4031a0a2034401883d5101e2d720dac035124e57e2018d0510f0e00c4ac18235064618340da43238062560c11a850d20a21e1c330832300fe0dac006895a864704641ea880f20a234f44938263206e4094191436ba586486c77f43238aee1ffc10142358d0e08d434d8fff21d508d62868119046a0f54343932b1476228a11ac031266e1e1c2208fb5046a146c46b857d1fdd08d640782190d0e1fc429f403180621e1c40794ad0d0e4cd477281630a7d00c621983ff20a21e1c330803106d600ac06283232da208d41c0881d07225b84456436b8f0e41441fd8031036a0ffc32f8ee507fe1e1c40781810866414433094ad0d0e098c5b586c30a7e2074b0e876d06d605fa0dad07d213a491447682a6806341443c3866107f60ffc32f8433037206d428e86990eda00c459343758c1e41221b8c60110910d9e7d98084869f55e401a433f909a021218ec40501090c461cd80a285f7015c21d42a38b0e179c27542139b061b320d9c69b20f506c6a4880ac835f27f4911419b83e22a0a0a4d67729121432018c36b206a00c2093d63d206a0aa2032c0bf224d018650194dc80bf4d647dd400d8082003402f86db0d2e1aac2fd808500ca4c8c18e89e680bf0034030820f0db61a5c35585fb0bc24c8c18e8685010a01944c8896910f20bfc54f89f100be28e44ec89990aa208aa02fc58d20f614344c196770bba5154493830a80b3083c011c5e70e2900360939323063a1b6c34c881d06e201840d89323063a04a41d086990d0a003410a8058801b01840069323024e1b6c0d8831d02520e840a49581035e066c1ce881d0bc2101c01182051efa0cfc0d980010d12084c73f8e67029a017a109c2252002084c14f83130ef620049578b6317590a7e3188bf884272f5c5d38cdb0b9506ce99186db063a04a41d0839d00461a141514023804608ec11b823905f6464c00e8fec835f05248ce419b8d32147c3429323063a1a6436d881d02520e841ce8393086610d41fc8149033608540d782190616013c2cb8683234e1874249898f138e33f46158bd906d21c5a0d7c6990d0a3ffa0cdc6990d0a01620a4c02f1f6e08dc0114059aa42008a006d32300c20c7409481b1024e1b6c40e86990d0a0d3c109800d00b20524219843507f20fec1c983a12d8e066c011801b233a06bc14f851d0d1214f450281b2853f027c46e80c3295a06ce4c78cfa835f06b40d3961f068d052699183930d324c8c18e86852d8e066c1b34059a646085418e8129029100369918213069e018418e812903621b6c093881d0d321a1414f83752d8e066c188836708660fe41fd8023003632040068349176206bc0d9961e801b098c006805886cf420c00d89f286231a64991831d1f6e27cc0cd86db103a178434c8685086610d441382051ffe165c10c82fd009e0c44061877b1e2652b4400898f255e33ca17bc1af0a3d0a7e991821502930524109c23b20761ffc52041b180c24c8c18e81090a1a28e20a4c3a1004504ce215808482631064042406182620182081d19d02065282098c1d10db61a6435591a30bc24c8c18e8685026221bc42081490a160efc0d8813313cd06c6032808482932104042806513ce2664099c9110b92268a098c6db23460214991831d109e13841f081330262272c90589d88263468c270884f010a14c40a48d1919c6568c0984149810a14c41f0920b19e6083c2b883ea826727846988d0f13a6084c10783ea80c3018436d86990d56180409986db0d321aac2f09323063a13fc60089ed1a8e347c503820f02261edc58241338db61a6435585e110de30046a395b51aa904c68d18461078a213c27083e11f41018603085a9024f1b6c34c86010d550186991831d00c24dcc2f086a7042a13fc0938b3b16f22e3c4c082250226161c36b947b0eea0bfc34a87810f3a0c6c2db81311f91049e99186a70bc20c74342820b0b52049c5f3899110f60bda093c5a90d2a0894ab18a290ef620043a890d72b1e279c16f814d2a4220d2009c0130e850186991831d0db61a141c293730bc213fc0d88fdb041e161c099806106ba049c107869505fe089488f4133841e27645f38ce30d2a0bfc112814880c3083c2c38061024f264466d8bdd02264abc9ac829e80c3083c13c85a900c239dc58b855b024e268c31f8eb313f1018611282ff0d2a083c2c381131d6e51ec3a7878310121dec03082510636))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc03a8077198222ba000c0910002225c018807102da2eec03a807700e638d4131825f001201c429d816d177601d403b80731c6a098c12f89bf00365204ace926a8037255c08e8459200d002629d86850332113c229803124d606b446b8c8f0d3241ac9ce882d003603ec38940018062095400080910012059c0b5863b06b201c403c807300ee115c34f84951832392a0b5c95100f201dca4f400980ea01cc03b8e352bd638dc00488fc8003024403a807300ee23f40008e352bd6002471b400191fa024403c807300ee059c0008e4b24ea3974004c95f06c223a2000c53d03b21a640b5803101220d64342817700e201cc29f845d03261d3418c8261114647f40048000832714fc51f80910c7205ac0188071017e064c0dc82650c3a0c2c3a441b986b20abc15692d903c1064e29f845d0c720d6434286f5023a0f7c04a826514ba3fa41578697114502460c4809d126a23f4489895f03260214265809106ca236a0c9c18912be23f403a8077032623a4949879310b615042aa8e2711b5064e0c4809d12be244c04b807100f2225c93589bf12a215540da862d2a1e252c2a285fb032502460ed809100ea01e403b8ed31d923b3c14a829105a606fc93584bb0372323a0dfc1bf23de11420edccc50a890766a56853d28a506fe2a5807500f201cc03b88fd12be2544474862d252611dc3e48790832752b466283b70871062e0c583590db200c411a418b82ca062a004c0a9001201cc03b8e4d073239220c5c18b0db2157c2c1418b8316076c21484df037e072c2be81d90a1a062c3b081931226153c2be807524d623d44978ddd11c907660ec82a124d6252c03a807300ee38d45dd87691e8238cc71f85b10b5a38e421a8e3c8317062ca3a419383b6072c36c868503261e1c0ff889b05aa21da0ffc1ff1169064e36c81db03961a140399475274650440c9887713620004089892885ab044c0e988b300e601dc089876503a6239a11ac68528ea3f6c3b089290a9e244a0ffc637124607fc48d42298c72099c3f541ff80e601dc94d92871341074e941921082cb00344ac410b82d2024c08580cb02962e140e9816503fe1fcc72b41ff8aaa05740ff926b161d07fe2a585ef0fb1074e0a5809316da042c0d8c09302d2032a0c3c2670c72219411690910c45042e0b2809304aa042c68792d5036232ac63e81868363024c0858d0f02ca4b5412a86311cae061e2f781d2821705940d8818702ca395c0d885250216095404989b902ba05a40a585ef0b120f1c352866f10ba20cc41e86290ffa1e2c3d485a3040a2f745b6889706b2530c61741b182ca024c0d88ca917a614bc7e1883317a6259c57941b183fe17bc0d841ff82ca395a0d8c2550fb1042e0b281690216320c049816918ea061e4a98664821705940b4869d13c609540498c6f0216343c63286310bde21720b2c1650c62061c12a81b1029a507a0d8cc0d1a52095431883c915961bca0c3c18702ca18c40ae814b002e142c843850d077e04247318b9728ae2cda0c3c1650c6205a40ae814b030e005c2859087077e398c5aa418782d232940b48c8304aa059431881692a0232320b2c169012626e40ae814b02ca31e46378b4d177200a4636852524ee20c47e288971822389c2aa94e118e6178c4858ac282cb024c0ae814b02ca005c5b78467165d05960b280930296061c0d88bdf19fa52cc419877722a62bf20d8c16902ba024c5b689b90362337c5e985e329660d9441994050f16155444b8541120230920d8c093137205740b48525036249dc41e87a9112e56f45d341b18a4a521a0c3c093030e0dbc66d8a7b06ca2ba4a1a418784aa024c2788a7b25d105960498cec829b17c4022414b82d2052613c81458d3a0122091c0552a6608a422b9682818f01fc04080c5018e479208dc66b01971434014850b2a6a489c28690950a1600a402580170a363a8c0ee815706cd012e1da9532802f14340189051002e0c940a2401782461a1c4aa803103021de4285804b099a18e408d82d502924cac34d94e3002e032a0a2c145009600a44aa803103021de428581230c72046c16a8bc915720fd405685fd10a505160258687005241444aa80310302142c09184cd023605242dd8169036200a4343869b1306051418581ff07050526af486de8097048c828803100960c9c00a89f706f656fc84a8b328097048c285802900621a1c02581e329c60ed434d8ab90bfa15ec0e884e0809706f40c089550ef2046c99580350a16012c9cb8165013a320404a41238a16046c0c089550ef2414409181cd1891048e0c08019036a0ed44f9867f129a560c95440d1813a125c9fb40318a16414428686990e5e0ed408d800d030225543bc80290d0e00c436c9579069e06d4451931d10d60512043ce53055100c60c0815f0052213a015c14d1f0500a601889950a160f740188787005600a4043816901a21434084812501fe03f409185bb25022b945348234824700ac014808702d200c43b68655064a1fba068c50d00521e1c995812302961d2c0c08639147e32040a440878a160f743c38181010e18e4068850d02364cac16a812304ca297431284bd1fd2052620f809481a300a404385bb005600c43c3850d08da052407f928113ba3544a8c818720fe198410280d0830f0d044f48b17030d03460688c7d0a660c8ca52829e810f) (ReplayFast.packedGroup 6 0xca61748329087d0d3e03386c90d8e0d060f8963d06673bcc10a43298d0a084c1928685042617fc17481550e250ba6b56808505da0ba2191c68517e10c8634383b708fa0fa2109c21305fa375a18cc687086246a217ec05700ce1b2434386c7042a209c10c83e909160252109c0670d0a370401f82fd1bca18142ff8435080e16a46ec8ddf0426000c8f0830d8df21ebc7af421380ce370406f86c90d821b1c31e92431bd2084c256814f24690bf60338dc1049e0102176c42f084a37ca174cdf1084e382216ac03f007a366a0acc1591f8e058420d93da82b335e420d8d708287176cb3240e784222a32054c2ed0049019e03380a9042a0bf407382d50d0a1a1c0ac82cd053a05a434589c9028653840ea8555129e54b2166c2cd1b2d056616a86850bc22fc41868ff92b2d050e34280850c0a2fc42948e0880cf02a410a80e70d0a1a1c1928d97053a019c0b489c90a5a377a054c2e90cee02a417480e726560b543428c8102860c940de86c90d821a1434386c702520562174c0e70d0a18145f882e8861b19e434285e126e22fc217ec0e705fa05a46a942fd8d0a3582166c6851b4a181438981532df9039e18682fd0d8e1b2434282d50cf20b34907918b0a2e5a3c0738ec129c10c3606986c705aa19e418695d9221d0c3634283211ba619e436486c10d8e0054adf80f32c7a4514b4742fda2561a1419082151b2e275c082921b02020d946e940e78d0a012413c8687010a18145f88de51c0e35e4194842114c2051c6f98e9301ce321216ac6850bfe1a14b3282d505d30e846f242d58d0a5994b7242d39a9619046a9415982b2084a150c6cf02010a5613095d9234d0a469bc94a92a9d0a2e3199088850f0d64436428181b60a14172427d85ea3ba2131c99f022a2fac5858f351a59067e0cf8a7c848b01fc04091fa82972de40a58d1882cf14a40b34235a1ea3024189422f840a11420ffc87d0d72096203acee300ea2f0472741e1844a010207ac21501e9076e12a847b2aba0d8a0ecca9b1dd9074e45b8d30816b2a2c05a8d18837f12dc8c841b98a1a406a0d6c69d1d49064e1a88e2f1fa2308c48e418b95623ce20c1d5630f46445a03dc21100f505ae10a866082cf14bc687400180022d020b2c0010dd10506000914282770004371413980020ba2093cc45188d04763c286550cba12dc1cb8a9482233df409340b196b23292054c3fb0aca1462048d37107fe0504688407b8c6617da00dc3130d7a1dec400801a80f3044c50f407780ee0a041428db880ef364413e8d9280eb3b8c28882811dd101c60388243049e3cea038cc411ecd01168d792d88063104404240278a56021200dc5e726ed002e084807a80030004022895f000200c400d883311b61a3c35085f100f223ac4a5858d001621543d0946f045e18fc92d88ba801723a403b803111b63ef43c6903f000243dc00d88330d1e1a843c1960d048a02a400580b1004e52cca6e901c804f01dc000803111b6006c419868f0d4243dc3c1960d048a227a00dc079004e0814088801b000200c41c2807100e7225c330407180f200c41c285c08037009c102801b0f161ddc90888e52a4a231a013c02700e201e40888777000200c41c2835100e6233c18688d505fa158c4c98b2480e71ddca6d407180e21ddc000815d012101c601380790222099c3bb8031070a000434e807300ee027408e81cb064e391a013c78b0eee484409c401b8222006c08887c50f1601e40188385000219840388075004d044608888a7117904463b1807300ee04441458633128104463bb81108273536c463411d8002042c0484027912e4844471401b80f200c41c284570aae006c04e802706b204ec18c920e8223536c458407180f200c41c280010cc2225c0384079800200c41c280148063000401888fc80eb01e403986312529006e3c5873900ea01cc908801a8123536c46a4071a422239a018c1691281006e70a8882801304a434396548003059447e8009000222f2004c00902ca047a004c20b05c601cc03b82870ece1e9488b400191b600040048959006224e436c801a8063493439d903f26aa247c084850d125d006e00d800911de0d4400089590d0a51d43f687610aa6245a000c0010012224a00dc0090002224c00d850d0212074a00dc00900ea01cc49792110f221cf470a400982ca23f400d86b300621534926873f0012244c60f8940801301d403b801b0062493439b90e1252600242ab88e880630004446401b801218e44ac86850002059403a80730036221447b86d924d2238490887910e7a385447a850d0272042447885530305006e00486390d662564000801b06a2155ca3a890d126218c4444855300ea01e403987410d7e1f1c39f847903060efc1e481090a1e343a00dc9590002059400d81c1188d006e03a807725261e4439e800100ea01cc4468e151252143446d8109128900264a8801b00124844474401b8f1e204c867400980122544489800100f201dc4468553293d00264ac83510c7651d4000807900ee223449a89510a9a527a000c95902ca062c00480010146269447e80710062095400d88bc806305b45c18353102e1de43a58a368037257c46d89130c6a2c52004c001117a23a4004895f11fa01d403b83330f161e849b581108013002400d836506d2238200dc8c906c2231a004c0011186)) (q (ReplayFast.packedGroup 6 0x118423e848b1b3e37241048d7280d7011400080550862004c036840711521784033868700fe03a449e96f700a237dc6cf8dc907d200f407883ab0df21ebc09e8e05096e01aa03fc6872312011400080550862004c036840700ce1b2434286c7056201fcb79866101ae364c6b68d811922039c3cb40d7808a198436380670d920ac434280d7053a359a06bc001049e01143308685141d02a6342833080ff0a84033817700de367c6e48d730496487c88e918e80df1b24190899b18fd01b62f086790cee0b642ea936480d72364273405586460002026d3650001004e00085e10cf219dc3428142800319dc4b180d7008a1a140008e091b4610d417e85fe8003035c2038001008a019c026805500de10dc16a806b01b6004c37c806d1b2647846c7406d880e019c0788da9047e01b2009c0670f5e4294054801300fd02a60338d931b1e36441218f9880ff371c6d48dc5075a08fc176401384925a6c0098f5f1b5901ae02280d70002013402a806f086e0b5403581f9215901ae16b8437080e019c36486c7055201ac37c807f0d0a1b1c0d588dd053a02a402440f18492240a035c0670d921b1c1548437080e1ebc078806b1b763d7c6de40f1880e36747af8d9a80d71ebc203806700d6371c7af8dc480d7101c342824901be0ad413d806b0e021dcc1728385009101be20380671b9e369421f8dfd0492037c01e806b0df21ebcb238e031022036c0ac4055809a035c2038001008a019c21a84311b9e369416a824901be01ac37c86fb214a1c1cb4d8db701b636fc03786070ba2015470786091c05036e076890680ab019c21a8dcf1f6a5b9c23080431af1013606b8407008a015421882d5086a36940338dcf0492037c03587010ee61bec38396910b52000433c867b0d921b04363932b07f2045c14480fb01d2013406d87ff1c0636dc1d782b703ce04ec07896e5006a0e14499820305ca0ba413c821c81f736940338dcf0d921a1436382b11af2012414e877108c2010a06dc0671b9e037c12487ff1b6e0adcb72838505ca0a0413c92a11af1015606b8407008a019c36486c10d8e036c6e78da5087e37f412480df007a045c13882891c06015419040db8b525aba06bc0450d0a18146d28e0901ae0afa009c0671b8e5a6c6d74001802616a4022816104ea101c0008da51b3a10dc16a8d9b061a01fe0338d9301be1a140348147064a365a000c275080e058400985a900ce00f40008dc71bfa37ac12480df057201ac37c90a52d3636bc2df8dff027e08046de8dfb00fe0b4446b4001807a004c0b0827505fa101c2d480670cf219dc00084371b9e37b42ed94f70492037c15c82d900d6036c07686f91c1a1ebc17596471c05000601e801302c209d417e84070b52019c21f80011b8a092406f806b0df21ebc852969b1b5a16fcb1b8df481b706940a04001880e16a403383ad0632370c194823f1b8236a42df8dd100020a8406d81570269000616384ad00ce000491a81a1029e36246c080fb10310ca601e84070b52019c03686f90f5e42941f882ed095a36a42df8dd080db101c033806b00da0a840a3814f026a360218cc3ad007a101c2d4824901be01ac37c87af07e50bf620385a900ce38246e68df9086e00f412480df1be201ac1d686f90f5e42941f884ad1c1616fc6da82ed83ce4ec213ac161008a1a1404282750cc6011415fc08500ce1b2434286870d8e109420c8def1b8e0f84245824908c20ac46b88285190a051c15f42759b3a10646d1416180260584342964882c338241ff80d78d921b04363808505da0c6402a81170511004e022806705fa035cb578dcf1b4a37b470680df0572092401e81a50026136c0428e0902820bb47f08dfc80270bf402286c101ae5abc7068ded034a369401e80671b9e092415c80df1c1205046fe84b31fc21f041768275002619540acc1591b7d050620c84ab02810566303806e81e7019c06f82a1083e036e08b8d8081af0bf402280d709c23fbc203865d2d5e09d206bc04500ce1b2434286c701ae0ac4074848b198a0ba406d808509d217f4259816081b70bf432a80450d0a0ca206bc4610d820bf402286c90d0a1b1c06d815901e61d0c06b8329880e17fc13ac0671b9e36946f68e0d1c1e037c124803d057208060d284af0281035e17e804500ce1a1427485fd01ae03a46e78da51bda38346bc8e0f007a0ae40d282852735056606d86790d0a1b1c0ac874504ea11f419480850bfa08040b043298cf2036c36381590e8a3314230804500ce101cb578dcf1b4a35e4104c2490412010a150c06701be03646b6415985fa011434286550bfe36946f68e0f0542383206dc46105fa01140338685093612cc26b80850bfa05646e78da51bda383401c80db050a0ae40d286ee85fb4cac25a804500ce0bf416a96af1be6373c6d280df049203b48d088d70afa139c203846100d61bec38387ad008635e46628e03075e0f3403386c90d821b1c70484fd0512064409a91011c5d0bf634282fd086e17f217ec04500ce373c6d280df049200f48d088d70afa101c7f7806b08c2122c37d8d790e0e010a022c2fd00890ba633c86c7103e187a022c0450d0a599402282e907fe178421f42138b525992022c2e9080e084c03386c90d821a1c3638329086a5a446e7803f06c60a249218db702ae011413c909286c70ba419484352dd5) (q (ReplayFast.packedGroup 6 0x320c1e385290216022c0ae85ef01260f844458c7910e60dec4408f9081530c9c439837b11023daa045c68b0d1e2f1a03cc9c507ca420c34d80ac80e714d445c406d97f201cc023803d00da005c5c74073808e0522037d6a314fe1bc2036c047010a01b401e8a2b01ee2f8a036c01502ee01bc6418bbf193614a417f80a91d2e20cc418810d0eee1e2c3ea878100da2d6c60b9587286a307475a82c503da15540d1807280db14a405488330faa00540368b5305e6269463840738c0e0a0c93e82f318e101be0a280150c720d640368b5b011602a4419883d0eee1e2c3d49021070e081416f82a904a6476c5d6899718a501b644b8014808f0214037807301b605a40238bfd13d6407c68e404782d2406c05488330eee011c359868b00da286c92781d104a901b60b4901b02d202a44198777008e074403c4047a71e01b49aa804728b501e60b480a91066095403c814a81b701cc0b4869d010a036c29a81b9131a042418e80ba81b7412c2e340a9a4ee31aa039c1d502d2036c054932b00e601bc0e4850d0a1604241eb8e9702462ff4750859908f6353ca0d40db81524cac0b481c900e6021429781e30a161434084812308f619ac49240a9810a02a40ea8166815302a4347816903921a8c419877701af346448f8a8a815305a40e48a2b17c6004cb16408b8a52346203fcbfd02025a8a039c77100df01cc0b4806f010a01fc0548bfd01162c72054c085015201bc039807f0d3a1734042852f1d3e49da054c08500de01cc03f816916162fac045c5f5135d01fe0b4807f161617d40cf407f82ce05a403f8b010bea02d203fc169133e2a2a039c1c900de05a434e949117e218140d6406f83a20004037835500e605a46a7847b0cc20814b518bf709ba43f40bd407780023f3a039c63b1fc901be0008f0280db4d545f1406b8a620212033c9d10081015631995ac809b0f1c042404580021fb2021c6dd03b100f60ae8c97007a151c05d810902ba00f4286880a807b234457685550d3a5994a708bf0804300542e08072803b2d6c00a8c4f135605245c7863917f2325c00a801d0b5259a200ec68b0c0e351c2c6801d00421e248ed40218c0e094c310863f28ba191c20b401d8d164f2c77090f7279a12bc0f4939480270d145f140018d0a05fc010803d0026000402180450d8e019c36482151de6007415688271f6e1a143438a65049e090c6d98db70c0a01340a383571afe053c6da404d880e36dc2d4804d1b5a32ec37c87af0b860ffc6d7404d8d0e15d4b7b91fd1b5e36c404e914d025a1ee402a8d7e808b008436380670d92004c02182151de6007415688271f6e00f42d480010d0a1a1c6e58da91b8229941238dcf0c0a101c0268dc51b1a5bdc8fe8dcd1b920274022914d025a1ee46c080558e064f0a026c5a900ce1a141ff8dc7093e582c91a404580ce1a1c0a3814f06ae3602010c00100ce011410a81f3224209e410c805700a600846e58d6d1b8a360423784212652053c6e64021804201140f9821900a6015c10a8279224200f400980010d0a093c1218db31ad236b46bf8db7244611bc210870b13fa4ca43e88daf029e38642de8e0a808b1a14009817f0087010c12482431b1d010e0338d93047e36a201ec01300ce1a142ff96651b9e36dc121817e8027019c36486850d8e004c2ff96650476373c01e80431b4a0aa41248aae8087019c36486c703e20cca01ec279042a019c6e78da504f636fa01dc041006f1b5c0534013802600f401d8037042a1a1402082491b2e0b34192403d806e004c2e2804104920d3c6d2403b806e00ec0208249069e367201dc037002616a400080670d921b1c02185bf1c0e06dc042843d04620ac46d296f7007a03c401d8e028087000433c86770d0a1754302843b00ce1b243638231226900ee8b9914c806f004c00080670d921b1c6e78dcb0b8a371c01d913500ce00042d480131b9e17146e385bf1ba2372c0218d6d0076364c33c86850d8e012414e802508c201140268dc52dee372430f914d1d761ec46dc90b3006d013607085c321961f3c20440458002019c6e58dc7082a021421d8dcd2dee37241d9820b0651010e0338dcf1b96038401d8d93007a105436486850d8e020c1588049053a009423080432c7a01da021c08b01c61c2201dc0670d0a08c40cd82151b8a35b413c81ae8027019c36486c70682019c00986851b2609340bf4013849e0082000c055002600042f0843f07fe0132010c68502fd004e02a8001008a10c4009806d0076010c0108e008087019c6e68da30d921b1cb7b847d00de0ac46bb86610151008602a803b00ce37340228da3007a10c46fc8001004216a4026403b80aa10c40358043007603cc03f403b808a036c00085e100aa10c449e806b007600f406b81912dd100ee2188d9d01ae00ec0c88d7c81b7010c03580450002015421882a100fe036c6ce8d670072035a06dc6c700ce1b2415886872312101c342803d01e21bec38380d71ae20a148c781772de619843cb8d8481af1a14109802080ff011400080670d0a371c6c9824d007a084c91f404380d6011400080550862004c036840700ce118426b848b0542010c6e38d93049a0aaa021c2a1049e010c6ce8d67007209c2021c03d01e21be437d87ab0e0e010c6b88021094a0ecc2d485ab0892243c6bd406b80aa101c022806700d6) (ReplayFast.packedGroup 6 0x4c6ab41ed8026550a0f4c0132849079e009858483c7004c5f241db802632220e9c01315c906c60098a22835f004c53441ad80260b0a0d4c0130ed9067600995be82d7004cacf4169802631ea0aec01312b5053600985388293004c65141458026340a09bc013152d048e0098ba08227004c6a040f18026358205dc0131a0d02d60098c0e8157004c695409380263172043c013176901fe0098d2680db004c9c040478226518a01ec0131ab500960098c0a803b004c5ce401585a6351a009c03d004a0054009801d008e1a74b328d530156313a01ec047002a007434e96651aa6313c36a8c96804b007402380251a9201fa012c01d008e351c0128087008223ac80b8832804b005400e8041008e2eb40828bf50bd64fb2010c22518190056010803d05ea08540098015004a0e9c0a4403d803a004c036869d0bfe008400a8041007a08540498149074a3d42036d63d046e1ffcb3e403d8d3a0124010c0150c72004c06381ac8027008400e80150082011c83f801300da00f45df8bf517fa02d42f5916f106620f4a008bad0eee1ea415e40b5803a010402388eb17e901b600a80210c72011c036802901e2004c00e869d2cca02ec3368a2b17c60a7c131807717ad004e023802100da00a4009803d003a010405a80770cc20814b3396a2816b011c010806d0052004c01e869d003a005431c8181022201040ce8263150e29f42f582250a4a17fc79d4021803a010402382150042021c1058123016a17ac5fa8a871a2a00f40ea82628247011c34e8129271e0c9473a40b58082021c1058021042a0074023869d0bfe01245458d19016a369c0ea8afb14a9021e0238b8e80430854010866080870b8c5e1401d808600740494043810e011c0368015000a18dc2c68245003a1a7434d83ff10ea194c09184db00860122091c04700da1e1c0e98087002a18dc00e869b008e01b41ff88750c7e354c5e688aa81af163412280bf019e09ac2354087802a00742c68457077a07ec2a2869b024501e61a882f1190224cc0b88348803b005400e82670b1a2a141a88639008e01b434d83ff01ae01e4183808713164c4409b82fb043104de00a802500dd035e00a8557003b011c03683ff0d36007400a80d700ee1e1c2c68d531a6204dc68c8fcb0a4a58f41af8c1c826f313c1b48bf881af005400e8025008e01b42c6869d0d360ffc054807901ae2f84b4785e10c7e04dc2aa91e91aa504de2c6869b00f20ffc3a38520823f18e42c682612bb2194c16e40d78b1a58f4855865300b500760238b5b01ae18fc09b801d06f9035e34d80150b1a016cb1e804700da0ffc2ef40938d3a1dc40244015812600540b580d700431e1c01040d788f6011c06b811f028a507c6a94145802a011c2a88a8a823f011c68c40d7aaba024e09b8015008e353c23d90591066035c04980471512011c68b8777123e2934b3740d7802a011c036847b20b220cc5fc804715161ddcb6080d70f0e33ca055d05910661e2c3bb93ed0016289200ac01503a2011c03680151a9e02ac3b8878703b502ae0238d4b008e01b423d813720b220e4406801500821a7499585cd023e162c6278d47039a05140558932828b05b404f90032b560c44b618681126e42acb474137808e354a08fc04717f20da4182890b035e351a049c029004101be31c82a9026e0aba023c04703620512023c169023e011c0a289b902d2024c4f28bdd1a0a31d43508365107a1ea403795bd185d011e0ae8145137218e406381ad029a078c0b48b77023e05a46418047106620c441e878b1f8a1ea41c382df1a5205740a289b90c721a2c0d493f11cbe155411741e39876053631883c90a9e053422640f181e209520ecc63b092a0f9c24841b9a66e2b7a0a2c1690289047e2f8811e833b2c045d7868b1a2a23ac2f5890b107220c4b518c37101a1e044e4858b208e067456c41b780420dda0d7d4e1174a1c4a0d6c16d04ce225cb6181cd146a24ca0d5c1810115069608a8b788347090c020413b90fe10ec042413982761ec2081c693041e179c112876b208e094415d864506da037c09c400ba1ea43e4102800a8003000408140878002021a0cfc0012181066e00082688323000480441638002058a0bfc0010b2d05ee00091b282ef00044bd41678002276a0b0c00129410566000900a8297000444d414980021b9a0a1c00110810506000883e827f00041c6413d8002342a09ac001199104be0009652825b0004a71412380020cea08bc001283104360008fda82170004a0840fb8002548207bc001121103ce000926881e3000428240e9800241c2073c0012749038e000931c81b7000490c40a980023ffa045c0010d9901e6000868280e712cca2c4047a0b21b4c350402180da042c042815d008e1a7403c808b01260f8406d8021078e1f740544021810a01b42f780db20b220c47e288330f161ff4049804700f201cc00a80e316622f4c31c96730ac606a410280211751038e042806d0bde036c576807281b701e4036808b01260f840238073010a17bc0ae801513821a94419883d0f161ea406d8be919ce5a742b18b7d040a18e41ac8897298630fa06dc777100e2f7ca3b89ce811701b4097810a80f301b4049810b0a1a142ca9a922680e701b404285ef02ba011c34e808b20a20c9c049807320a201e2039c01700e5022e042806d008e)))) (q (q (ReplayFast.packedGroup 6 0x240f4821d03620224aca400f85fe1a4c37e4009801200645f88009005e0c94004802d0052006401781fb002e003c009850b077e14340898061204e01ac01e8983015900be286800f0032209c99b80090052181400b80131a7a07dc0fa81f31c420cfc1df953300c218ec01e8621023a05fa016c029001e0024286811b00b21a6c0974029842a003e007802d002e060401481d50dba057c0624029801200b400b821d00be131400c81e70c7600bc0fd81ad004a03c401482ff0d66020c824849508ae05a2030c21d15d500be004801900be079c262802d0c76227400b821d0302004c285808b0a1900b6004801d002600bc1df850f021200b2017c01d00c20092016c0090032017c009824f1f4d003e0048013003249ec0519051043a2bac01e80cb0362003c2868109005a1acc9428122805b087400986bf200a1dfc9aa80dc801f0024828805f098a00640f3850b005a18dc286967704e6227452180c1001e00ba065c0090196060408d86df02bd028e051801702360772051c009064e49ec009801901ae0874575803d01460774b3b8269024a17f414c80ff02c1028e0048013035a028a06bc009036249ec009800503da156c04940a383da39d2045cf2f077e035c109405f80be028c00c850b08fa468429f405f81460064270825d0012032c28583bf0a1a042400c83e50116004c06d9051000a06cc13a805f03f1036e10e92991056048a06bc63b09f2099452182af090a1892007c637124e08bc3939037001d00be10e801315d600bc01e40a38012028c13780408147006400480a2818b006482a408b8012074a037c14f1f05012e72c8ecd02f23a2a014c0250226043c09b40198a1a00644c4811902420ffc01485e111522f8409e40298052002401d80130032421c00480290a1a262408c8121043a1a6c3c381db0a164cac1df83d501ee06bc8024019801200a43c381db03f2004c2ff96650b0e0024009803b042a00642d08da720a2200410e874080130024286403182663bba004c69900621cbc06b800d2cee0c7c424812f0c0216e42e28009002e0bd410340318062060408c812120a2035c34c800d009606e4037875724024c94361812f0a16022c2a28949113205d2045cd1103021a64917819f01ee00b45b5406f801a00c402581b90232048482886990802054428e806f13fe03dc285406f8d320034018804b0372100469e8119024234440c080d7025e038c0378545295a142c31d8899055d012e090905101ae1a64025802d2be648041b8404b81ae1a6438683708063010401881571ad500c6084804b001a414401889d72a5a0404755966b052238ac468404b801a0bd2018c2150232035c34c803101e6012c07380e9018a030471d404b81ae1a6476a8f5902a61aa428e851f097e036c285905101ae0034025847d0912022c2a2833906b500c610a803102ae3d62018c12120a2035c34c80fb01ce03a40628d3d048a10049008ef7006232e2079c0d70d323be47828eef02a60924121851f1e0e07f476d40d78d32035c0799073103a054c238851e81e700a434c8215001a0bd407987c301f6081a079c0290d32035c10a800d05ea1aa40a9871301f60cba06bc699001a1cbc28584332da9028e3028f0681131acc0784049804a0a3c02040058092072404080052cca17fc00cc32501e900160a080810112066400c80a301ae00140794089864a02040ac81b3011226541f240898102050410a803b01123bea0acd6650bfe03d20a0c1d1009104ae040801c803300640ac80c7014503ce0de8ca680930124040c16d0a8202040e880190256073c079412b86a60d2412f88d90ac21502079c08103a203cc0e988690ac20a340cd80f081e70504040c353010218ec0a186df074e0f64142408182da0734040816d06a6006436f80f303c60d241a3825f052e0c240cb85450a82567425d801f12ae005c09541e3802602040f1816d01e2066c19e823e83370d7401e816d06a60d2c33f86810a8a150422294ad05023b0430582d70bbe07e2040c16d06a6099c116819b0692020422d82290dbd0a562c981f8839b027c0e6828984f61502142c1bd02da027c0e6882501aa113c2a142838a8a1114944428186a649441a4427b8ace15946474141828205b42bf854084131efc0a4405980b201dcb3281f9002609c40d8820880b3004c0e9804103f209c402c42098b0e301c00e4123824602ec1048fa684eb021c187427190be074400681e884df083c009426d980209ae02085e717f10936600824d008109a6134857d0b021cc2134cf8502663e22017c45704de151429f802f2c8501a62038068829b101c0a64263880e0fba042c40f0109093e210808480c7018c042424d8bda0212125c5f30109092621780848323148c04240db81b60642003c0cf000d091e31c829480671a54823402d805a00ca052d1e30149091634d8336800f0314003423f86a2247211bc351132508be122826c80f3099c3758a8500f1087610e81370aa6051210ec22f0cd60872117c07f0aa204da10ec1130a9a04da109caeb007908261e28084840710e420680848403311ca968b6282ff199c04240fd904e3edc0bf80a90615021e18082ff010d02dea658a6c8167089c040809b090a00d428780fd016d00ce01980b28027004c6a840f5802603d20fdc01313ed037600980dc83f3) (q (ReplayFast.packedGroup 6 0x2b641a8040808701f40218fa11f1e02b40c880c6808701f402183e31f25010e056804d016500360068042822700346ea402f801a00ba088c00d032502c600680b0821f003499c4109801a061a002d1a30009033600680cc81ff00340be40f7801a486a069c00d01a503d6006910e81e700344be40f1801a24b2075c00d225503a60068acc81cf00342e040e3801a08da06ec00d1231036e00689a681b300341d840d7801a2b7206ac00d226d032e0068c28818f003453740c5801a3f42060c00d1c5d02fe0068d5e817700344e640b7801a0fda05ac00d06f102ce0068b5a815f00344eb40ad801a2dda055c00d2c7102a6b098004814b514c00240a3a8ea0012050d3250009027e7fa80048137003442240938d560012046c6d90009022e34c800481131a5c0024087801a320a042c00d18e902060068a1480ff003452c407d801a0dea03cc00d03bd01de0068c9680df0034650406d801a3272035c5fb000901a60068bc280c3003417a405f801a0c7a02dc6ad000901660068b5680a700346464051801a3292027c00d05ea0854777404b903a001201fc00d143100e63658498805758a40024015800a1b645188582802300ac77c80410022083c6a94011808200ac77c820f000a00340208051006a17ec0158ef900723e1c00a820b192e2e3c52e803f1e9a1bac11e801100060d84ae38f6c807f0014028803500563be41058b8f0c7217ec6a38d7500fa2fe201cc005001a010402880350bf600ac77c96391e9a08f4b188002806b2124002402b800a00e47c2803528a60014028869900723e142198f75009600fc0288f830056013c0298e591d16036427e806925c2053201ac00500a24c943618f830d32002401a802b0a7a0164219851302c63dd42488219025e013c18a8e8b1c5a270a02cc05105f6012e0548218807327ec0024035801a00d477c803905ea275c7a686d7104100e601a804100723a740014039800a01443e180390302044201cc005006a3be402887c30c7219547c3820f002900d699b88271f6e085402581b5006a07940f981f11e860104006827900a23b340158f951e9a44ac14d911b1cb23db406c803904ae453c034404b9f063b3402b804f00a63dd472c804b1d16036426440518012001402c8ff51f0604c47bc85c500060f8c7ba82a51f0e16a4015857523523be474e8051276a396485286f9038501661b88004809300248ea4047891e042a015c02b1d6242540378e8a806300340c6827c804b003410a8101031a0bd40188024807b003410a8101031a0bd46ca4025801a0854080818d05ea3bc200fc01f004a095200fc01f1a310096002800d0381007e694800d19062f9c4688b150aaa3374986927d1a45007600681dc8033013411540179ad60012006c00d0009004e34982ff06ca05bc12086fc802301041078c4e80173ddc0428f7a800b0024078800b002e00940088255007a1acc35f877f000a057400f820503d251ea005c09300fe002c09b86b7007a33e2005c0930d6e004412a801d007a1afc3bf879300160044009809304aa00f40f68b62802300440e8821d002201fc00c8093007a075402381fa803b0074008827900fe05142a7803d01e21acc024812b0126011c02f4049807a016200ec07f028a153c01e80f10d66012400e401180b6018410e803d03d2518c008405b80c207a410e803d28c6016a033c45709290186002807f033a021c030814900ce0072030c149033a024c01e8209028a153c35b915e807b00f40e9405f839207ea01ec0f1004a1a4c02081b1002618ac01e863322a61dec3ba8751101a3f143c0927d0aaa0b8471386d102060a5404940118022024a02dc017012500b677981f12199007e00f8171017a033c144401f802202041a8801f017e0bbc12f86eb23260a9c0b5806d248a0ff42878058803f0204008802d0cfe1a0400f805f00f2039c02d8061011201aa030c6810cfe0bc40bb806b00b7004c01e821d088a451ca5685df03524e4200fc077003e00b4040806101120354050845900b60a9a044c6eb007a004c04480e5054d0226040821d04a60d0c141407780220bc4640845900d709ec29f4061805a004402f84530a8a14fc1a192bb04f5017e022863b06120d4449380af01363204157844f00b70d0c2a24059843a00940f49594805b0044078802d0026020409b803d0d6618ac004807f0c2a0102016c3510c72099c92b813f2379004601686390102016402d801103f208dc52386e10a81016e02f80592586020401682670c72031c1a8805b0dd63f8c02782270e4a249c01a81732501016e02f805916ca0d74040802d005e099c009821d0a06435434085c100b6074c31f81371d9602ac05a883b0175017e02c92c3005a47ac52b4059810200b44328eb30c2e016452b80eb14ae0d4412382f880b3099c1a883490c72031c02c817104ce3acc43284bd06a218e40528fe908ae3f8a02cc26717620184432402f84ce18e406380590d02189402f802f00c3023422e892680bf0c1c1b99517043100be01780b680b3099c31c8351031e495cab380bf24360b6c7f18a570c4600be22a80b2805b05a4040821d029203c458a80248053157c739853e8033075400b8081001204a402c869b04e21b7403b8181064a075c0e2801907fe394417b809f2bc2136200cc3e1036e3a1a00bc005004a) (ReplayFast.packedGroup 6 0x12648ea96cd04ed002e0018009000e398400580450023001c12a806b0bc2004400f8a1d0082069400c8b8e8023001c013806b004a095403585e10d66007c0208037002a00fc02692ee8017000c003806b0012009c73085e10b060114012855500ea002c0084015842a018400b804e80171acc020801f0016013431985a7100a20043bf801522a628ba00ac5510e8100460018e610b0615542f08011003e154402081a50032002a008ca13002a0202000c00300be000c0038e610002011c004810d077e009c0e5825500d6178401286b3008200dc0189005002100c631480672ab9005e0998ef08003000c02f8003000e01ac013813b0b720004730810d001202240ab801721b200c49cf80f9092500c60018157004e00c401c81968063000c0038e61004e072c0a18009021a01ac00b813b032a042c0bd862904aa1714030806b18b608040638030804f002401340298ae233cc12d8d18804f000c076800700d6398402184b3004e0a4c0d540278006001c97e806b004e00a410a803b07c63bc2014c003004e4bf410a80490052029c0204029800e01ac07691a1005101260018007004e085403592fd01da468436b80299dd6085c29f40278086012410a8003000e01ac97e84b328b2171401380ff02aa00a2013c0270159010e003806b2342519a018c08700925582003c08901261b1404680a1000e026c06280c10062010c52b826729562372021c0030112024c0468035014200840048031000e0304062809b0d8a1b0c06c81550cb6059c2eb81110b22039407682b1040a3edc09a844301863c4c7fb8555003e010c6a186b314aa2a02021c043032201c2021c2551522027a018c031000e01f40448093011a026c0508021023500c600180890126023400380350136055c05080f1016e008474081150a1a007a003c0030142022404986c50d8600d406c815702aa02340e381bb00ca0b7c06991f501ea45841648007059e047c340858f0b2217645d88255012a056c0c480cd040a086402b80310166010c04b80a517662c5405840a5949a474c06d409796c60da4526404398be218c5b1403197620224049808d0d8a1b0c41483ff006203440938042812b065c04b810680cb022404980a10042000c01a81570142022404986c50d8603640aa80650312025c083809d0376071c05285db295a1512032c0350376022404986c5038e028436180d9055a58f405289050b1e00d404480930d8a028436182ad2c7a0ac404a81bb01b2023410c80570152080c21f85d900ca319a054c003006a0554389808901261b1436180a10562025401a821900ae0ab4b1e80d9038e06ec0528205011a034424b8f130806255c12f811900850296044858d097102860048089012602840528713011a007436280be8093021c0248b78814b000c0aa871301430224049808d0142516403284b70966429a050c0890126023403080a1008203cc05281910082085478440a5970a0104029818317dd0286050813304923d92050cf6301723d9a04fc96520a5026603585bd037e04ea047ce83048639fa017c0690082083c01795f1176500be526808f145e01a431486b3005e0d44133822717ce3bcc2ce82df0715023e03482870aae2eca03cc63107921acc1604073809a0b9c0208073046501d608288d1015d01ce2f0824d011202a202dc049006e05bc59d404985c6010201ac05f000500c6077904509d100b6248812d03b1008636286c32c7a00b416590790225005e7548214801700fc5fc93cd00ed000e05086c30d8a000c018963d001600b40698d630a2d002e001963d006a005c00480610092016c010819100e607f400580751709002e0058133024501ce13f821b0241008600180612c7a00847a290b129cd008602c80030116008459d8365022e3dba02dc00916f200240438003043e00d42f08041144e2f9a024c003011604bc07d4031819e000c01a8017001208e4855806b0b8a5b34284813a8007000c06780bd034e0a22001c0350bc2005c00482550042010400186b30cb2004603b8b1517f1000e008803100823d64001804901421b0c36280d9025e022c55f805b1f6e02749bd80950132098412f80fc80b704bc05086c50d86005c06080c500f2237404a8219011e2afa024c0310239004602481250022005c039800b8242002a024c009006247541034031802e002401880e9002204948ea83e100c2035400b809a806300d42f080170012095401086b3006201040018225009219645fc4049808200c4001822500d2016c01880210d22027c16f803500420cac1b09113213a3dbc3cf80490ded027e02080310006089409780ab00c203dc5268eb31765016e02080310006089400b8bee809315542b68011086a0292018c041025e351c09782df004201b410791d3180100860208031009204bc07580d300c202840c086c300b6000c0108d5880b7358c9904049808204c40048d291aa6083c0268efb00923dda018c031013e01ac044805b011a00240208d53025234a4026812b1eed00c66ac8041020208ec05086c50d8600b401841318012005c09441018042000a018c215020200c2097c06b013d04aeae58231197104a66a181911a510496099824f1eed048e7e38010824304c41f18f70817f425405f411984aa046208ec215040d046e508804082332d8c09340c78322))) (q (ReplayFast.packedGroup 5 0x24014800300221acc020801d00d2454c12585e70efe40fc036898b04aa307c37680850176039c0654029800600441b2800d84d6003200fc03501220ffc21f84411daa0f6c06b40038056000c5fc800900060104014825500221acc32c807b19b6035459d4003803e004401a804100060b8200fc009008200a412a80110d6601dc32c80cb01aa007a014c0410002026c0608c928007155404580030a390046008803d0d6e1ae43348c0d0082354c6ae8c5f041e454c12c877b1ab2200407185a117c20ffc1254011801234a4004802b04aa303417f8035008201446a9896122a6083c02a877d0eee4a7c5cf873d0f42218c1b78029153202744958c5f0212004452b84bd059e255a014c00904aa512408a8389030a0b7c00e808314ad009e0048d28803b007419a9290804b00ac5f740198496006200fc0850c6201da00ec0b100d10056107816e801b0004600400b80162fe43208c0500d2010400a863f041e005c5d980111676018410a800d01920832008ca5d0c720d4413380111d65005e107896f1dc2336c017805a802b16a400a86010c82002c00a85e1086a10cc6028bf90d6600245f385f920662f7200ac041002e179c00a401780162fe200ac02b0012010400586b304aa0a8c5f78b3b044219640178bdc802347d4779400b83c2002a007c34d29b5002e0058011001e0bfc32086910d6618fc004808700de005418b8a33179a1e0c4218084802b0d7403780591d6602c2008c00f05fe1acca6e863304221dec3ba903f10021e04271832d255e0efc2d690310dda13d42858086801f0104112807700170d94007400382aa000a003ce610005000600480030002009c003806b0b520f8404c813b0b8a002c00880150346005c0308feb021e034c46f82c904f20acc08f94ad02663e947c78f471f3a07ac7c6860909521d7c417818b1046018c327836d0e69005e0998f5a802b04cc79840118016001c035802700020f8409d85c51e66004402082431eb90046001800700d600041f0809900163eac013813b0b8a3ccc1628fa101c2128c2d482df00c23fac08780d311be3d2413c811f1f2207aca568f9f1f1a18243af818b0e6a208c1b6864e8017001c03580290003000c00380090002002c00880271cc2160c2aa801d003e01ac2f0802500ea005c01f8014803b18ec06e80a2802f013411a877b0efa20043ed85a30b4e19bc35e850700e6302403f95f1153100460018001001600240138007003a026c0608157016a004400f806b0112005c0c8802d0276171402089d5011e045405b402da3aa5b3485580ac802f18ec12a8c471502580408a877d0e7a00b40c284570106) (q (ReplayFast.packedGroup 4 0xe00380770012001c00185e1008200345fc40099aa6001e0048007010e002c02085e7001a2f9a005c027000f002c08a800f145e01042f3800f0006001c0348c0d002e1acc2fc8bb302962f72005c041001e083c01180130bce083c75b85870d72017400c831307820f2c3ba8c0d0d22002c18184ef0ce9004e107801a80172154404800b0da216cc2da84ab044604e4131400f806a051c02085870bce083c00781ff09da13bc112820f0bce1a5417f8587079613dca3d8eb70eea1d3c3c1880904a200ccb11831b02ca1dac4d480df0e4606840f784ad0ba500360058225001900463008002801b0d94a37841710ae19c4326400580d6000e0048005008200440018087002a2f9a001c003004a00140208011002a00ac0294003803a15240028003040a0044006807917b9003600985490022000c00282050d6600bc00685f6803b004c002804b00421524008827900821acc349801522a61dec3ba877f0ea220347e28781183e1afc081808501b601b42c68bcd251a2e02009c21500050016001820500222fe40b7807680070024009801d000622a400886b30082092c01480051316095400f8021005a01a402c80cb051d00b602080110d660a2c00a8b3a805301042f3801104da005403640138082000c0088bf9002601da00ec02900ee) (ReplayFast.packedGroup 1 0x80050006002400380411a8e0054600400980063562000c0010021001e001800100d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36275 : (runProg 6 (evenMask 217) (s36275,get4 s36275 0) p36275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h109 h110 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4908 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6658 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4062 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5039 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1954,Z5613,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z7105,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5151 u84 84) u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2157 u58 58),Z5748,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3357,Z7547,Z3357,Z3357⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4781 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5293,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u80 Z2500 80),Z6126,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3572,(R Z7754 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,(R Z4952 u91 91),Z919,Z919⟩,⟨(R u4 Z1831 4),(R (R Z5529 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2767 u125 125),Z6893,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z295,(R Z4172 u84 84),Z295,Z295⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7167 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4574,Z481,Z481⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5186 u84 84) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z5782 u127 127),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4822,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1649 80),(R Z5312 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2582 u58 58),Z6379,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3615,(R Z7808 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,Z4974,Z974,Z974⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5566 u114 114),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2836,(R Z6949 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R Z4250 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z5691,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z7308,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1487,Z5222,Z1487,Z1487⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z5850 u56 56) u120 120),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3477,Z7636,Z3477,Z3477⟩⟩,⟨⟨(R u80 Z790 80),(R Z4848 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1720,(R Z5438 u91 91),Z1720,Z1720⟩,⟨Z2647,(R Z6494 u28 28),Z2647,Z2647⟩,Z3668⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3990 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1053,(R Z4996 u114 114),Z1053,Z1053⟩,⟨Z1924,(R Z5586 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4371,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1183,(R (R Z5121 u84 84) u114 114),Z1183,Z1183⟩,⟨(R Z2077 u120 120),Z5713,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3318,Z7500,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,(R (R Z5255 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u109 Z2429 109),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3527,(R Z7714 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4886 u56 56) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1759 u114 114),(R Z5466 u91 91),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2666,(R (R Z6555 u28 28) u108 108),Z2666,Z2666⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),(R (R Z4915 u84 84) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1819,(R (R Z5505 u91 91) u127 127),Z1819,Z1819⟩,⟨Z2735,(R Z6694 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z269,Z4095,Z269,Z269⟩,⟨(R Z1098 u30 30),(R Z5043 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1962,(R Z5632 u114 114),Z1962,Z1962⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4510 u127 127),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5156 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u58 58),(R Z5768 u114 114),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3375,(R Z7562 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z680 80),(R Z4803 u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5297 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6190,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R (R Z7764 u28 28) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u3 3),(R Z4959 u91 91),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1835,(R Z5536 u114 114),Z1835,Z1835⟩,⟨Z2772,(R Z6897 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5066 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z5653,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,Z7220,Z3115,Z3115⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4579 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2256,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2256,Z2256⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4828,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1654,(R Z5421 u91 91),Z1654,Z1654⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3619,(R Z7813 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z982 4),(R Z4978 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1894,Z5570,Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6974,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4319 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,(R Z5696 u114 114),Z2035,Z2035⟩,⟨(R u126 Z3206 126),Z7338,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4698 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u125 125),(R (R Z5232 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2360 62),(R (R Z5856 u114 114) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z7663 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z796 80),Z4855,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1729,(R Z5447 u91 91),Z1729,Z1729⟩,⟨Z2652,Z6510,Z2652,Z2652⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4010,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1060,Z5002,Z1060,Z1060⟩,⟨Z1931,(R (R Z5595 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4411 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R (R Z5126 u84 84) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2081 u120 120),(R Z5732 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z631,(R (R Z4748 u56 56) u120 120),Z631,Z631⟩,⟨Z1566,(R Z5262 u114 114),Z1566,Z1566⟩,⟨Z2454,Z6050,Z2454,Z2454⟩,⟨Z3533,Z7732,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z817 1),(R Z4892 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),(R (R Z5472 u91 91) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2674,(R Z6566 u28 28),Z2674,Z2674⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),(R (R Z4920 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1823,Z5510,Z1823,Z1823⟩,⟨Z2746,Z6884,Z2746,Z2746⟩⟩,⟨⟨Z287,(R Z4118 u127 127),Z287,Z287⟩,⟨Z1105,(R (R Z5048 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5637 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3029 57),Z7146,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,Z4534,Z453,Z453⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2232 107),Z5772,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,(R Z5301 u114 114),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7772 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R Z4964 u91 91),Z956,Z956⟩,⟨Z1845,Z5540,Z1845,Z1845⟩,⟨(R u62 Z2789 62),Z6910,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4195 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,(R Z5071 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2007 71),Z5665,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3123 u108 108),(R Z7252 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z493,(R Z4651 u114 114),Z493,Z493⟩,⟨(R Z1470 u30 30),(R Z5212 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2260,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2260,Z2260⟩,⟨Z3446,Z7607,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4835 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5427 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z6426,Z2632,Z2632⟩,⟨Z3644,Z7825,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),Z4984,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1900,(R Z5575 u114 114),Z1900,Z1900⟩,⟨Z2863,Z6985,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R Z4330 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5108 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z5703,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3232 u64 64),Z7370,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4711 u56 56) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u126 Z1535 126),Z5240,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2367 62),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3512,(R Z7695 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z800 80),Z4861,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1736,(R (R Z5453 u91 91) u127 127),Z1736,Z1736⟩,⟨Z2658,Z6530,Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,⟨Z1072,(R Z5011 u127 127),Z1072,Z1072⟩,⟨Z1939,(R Z5602 u114 114),Z1939,Z1939⟩,⟨(R u57 Z2946 57),Z7082,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4427,Z387,Z387⟩,⟨Z1222,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨(R (R Z2105 u43 43) u45 45),(R Z5739 u114 114),(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,⟨Z3333,(R Z7518 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4762 u84 84) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1577,Z5270,Z1577,Z1577⟩,⟨(R Z2475 u64 64),Z6074,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,(R Z7741 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4898 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u3 3),(R Z5492 u91 91),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2681,(R Z6614 u108 108),Z2681,Z2681⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4931 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1827 4),Z5516,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2758,Z6889,Z2758,Z2758⟩⟩,⟨⟨Z291,(R Z4144 u84 84),Z291,Z291⟩,⟨Z1113,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1113,Z1113⟩,⟨(R Z1976 u110 110),(R Z5641 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7155,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z470,(R Z4566 u114 114),Z470,Z470⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R (R Z5776 u56 56) u114 114) u120 120),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z705,Z4816,Z705,Z705⟩,⟨(R u80 Z1642 80),(R (R Z5307 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2573,(R Z6363 u28 28),Z2573,Z2573⟩,⟨Z3610,Z7800,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z968 u84 84) u91 91),Z4968,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1865 u108 108),Z5547,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4228,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5090 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5671 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),Z7273,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4671 u127 127),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1479,(R Z5218 u91 91),Z1479,Z1479⟩,⟨(R Z2266 u43 43),(R Z5846 u127 127),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3452,(R Z7623 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R Z4843 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5432 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6450,Z2642,Z2642⟩,⟨Z3651,(R Z7844 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3885,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1046,(R (R Z4988 u56 56) u120 120),Z1046,Z1046⟩,⟨(R u109 Z1908 109),(R (R Z5581 u56 56) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2874 u120 120),(R Z6996 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R Z5707 u127 127),Z2061,Z2061⟩,⟨(R u126 Z3302 126),Z7494,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R (R Z4723 u56 56) u120 120),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u126 Z1546 126),Z5245,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2423 u43 43) u45 45),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3521,Z7703,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4865 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1749,(R Z5459 u91 91),Z1749,Z1749⟩,⟨Z2662,(R Z6542 u28 28),Z2662,Z2662⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4040 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5019,Z1076,Z1076⟩,⟨Z1949,(R Z5607 u127 127),Z1949,Z1949⟩,⟨(R u121 Z2951 121),Z7096,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4448 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2147,Z5743,Z2147,Z2147⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z657,Z4772,Z657,Z657⟩,⟨(R Z1600 u91 91),(R (R Z5274 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6094,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3566,(R Z7749 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2691 u56 56),(R Z6638 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4910 u84 84),Z859,Z859⟩,⟨(R u107 Z1808 107),(R (R Z5502 u91 91) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6666,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z247,Z4067,Z247,Z247⟩,⟨Z1083,Z5040,Z1083,Z1083⟩,⟨Z1956,(R (R Z5614 u56 56) u120 120),Z1956,Z1956⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7124 u108 108),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4502 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5152 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2159 u58 58),(R (R Z5750 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3359,(R Z7548 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z677 u30 30),Z4782,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5294,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6130 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3574,(R (R Z7759 u28 28) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z4953 u91 91),Z921,Z921⟩,⟨Z1832,(R Z5531 u127 127),Z1832,Z1832⟩,⟨(R Z2769 u125 125),Z6894,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z296,(R Z4176 u84 84),Z296,Z296⟩,⟨Z1119,(R Z5061 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7208,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4575,Z484,Z484⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2253,(R (R Z5783 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3425,(R (R Z7593 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z5418 u91 91),Z1650,Z1650⟩,⟨(R Z2584 u58 58),(R Z6386 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z976 4),Z4975,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5567,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2839,(R Z6961 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5692 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),Z7313,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1490,Z5225,Z1490,Z1490⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3498,(R Z7647 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z791 80),Z4849,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1723,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1723,Z1723⟩,⟨Z2648,Z6498,Z2648,Z2648⟩,Z3670⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3998,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1054,(R (R Z4999 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1925,Z5588,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z7018 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4379,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R Z5122 u84 84),Z1193,Z1193⟩,⟨Z2078,(R (R Z5714 u56 56) u120 120),Z2078,Z2078⟩,⟨Z3319,(R Z7502 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z625 u45 45),(R Z4730 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1559,Z5256,Z1559,Z1559⟩,⟨(R u107 Z2432 107),Z6030,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3528,(R Z7723 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z810 80),Z4887,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1760,(R (R Z5467 u91 91) u114 114),Z1760,Z1760⟩,⟨Z2668,(R Z6558 u28 28),Z2668,Z2668⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z875 26),(R Z4917 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1820,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1820,Z1820⟩,⟨Z2740,(R Z6698 u108 108),Z2740,Z2740⟩⟩,⟨⟨Z270,(R (R Z4110 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1101 u30 30),(R (R (R Z5044 u56 56) u114 114) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,Z5634,Z1963,Z1963⟩,⟨(R u57 Z3019 57),(R Z7132 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4514,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5172 u84 84) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z5769,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3380,Z7566,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z681 80),(R Z4806 u91 91),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5298 u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6226,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z7768 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u3 3),(R (R Z4960 u91 91) u114 114),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1836 4),Z5537,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z5067 u84 84) u114 114),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5656,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u108 108),Z7241,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z490 u90 90),Z4582,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨Z2257,(R Z5788 u127 127),Z2257,Z2257⟩,⟨Z3441,(R Z7601 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4831,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R Z5424 u91 91),Z1659,Z1659⟩,⟨Z2619,(R Z6410 u28 28),Z2619,Z2619⟩,⟨Z3620,(R Z7814 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,Z4979,Z983,Z983⟩,⟨(R Z1895 u45 45),(R Z5571 u127 127),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2849 u56 56),Z6976,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4322 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5102 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z5697 u114 114) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z7346,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z550,(R (R Z4699 u56 56) u120 120),Z550,Z550⟩,⟨(R Z1498 u125 125),(R Z5234 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2362 62),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z7691 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4856 u56 56) u120 120),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1732,(R (R Z5448 u91 91) u114 114),Z1732,Z1732⟩,⟨Z2655,Z6514,Z2655,Z2655⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4026 u114 114),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1064,Z5005,Z1064,Z1064⟩,⟨Z1935,Z5596,Z1935,Z1935⟩,⟨(R u57 Z2943 57),Z7044,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4414,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1207 u56 56),(R Z5131 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2082 u120 120),Z5734,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3326,Z7514,Z3326,Z3326⟩⟩,⟨⟨(R u109 Z632 109),Z4749,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1569,Z5264,Z1569,Z1569⟩,⟨Z2455,Z6055,Z2455,Z2455⟩,⟨Z3534,(R Z7733 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4893 u114 114) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u114 114),(R (R Z5488 u91 91) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2675,Z6574,Z2675,Z2675⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4922 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨Z2748,Z6885,Z2748,Z2748⟩⟩,⟨⟨Z288,(R Z4119 u127 127),Z288,Z288⟩,⟨Z1107,(R (R Z5051 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1972 u110 110),(R Z5638 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3031 57),Z7147,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4543 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5177 u84 84) u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z5773 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4812 u91 91) u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1638 80),(R (R Z5302 u114 114) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2550 121),Z6358,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z7787 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4965 u91 91) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1847,(R Z5541 u127 127),Z1847,Z1847⟩,⟨(R u62 Z2790 62),Z6919,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4199,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R (R Z5072 u84 84) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5666 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z499,(R (R Z4662 u56 56) u120 120),Z499,Z499⟩,⟨(R Z1471 u30 30),(R Z5215 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2261,(R Z5841 u114 114),Z2261,Z2261⟩,⟨Z3447,(R Z7608 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R Z4837 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6430,Z2634,Z2634⟩,⟨Z3645,(R Z7827 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z4985 u114 114),Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R (R Z5576 u114 114) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2864,(R Z6992 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4346 u91 91) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5109 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),(R Z5704 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3233 u64 64),Z7383,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z575,Z4714,Z575,Z575⟩,⟨(R u126 Z1536 126),(R Z5241 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2368 62),(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3515,(R Z7696 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z801 80),(R Z4862 u114 114),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1738,(R Z5454 u91 91),Z1738,Z1738⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4036,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,Z5014,Z1073,Z1073⟩,⟨Z1940,Z5603,Z1940,Z1940⟩,⟨(R u57 Z2947 57),Z7084,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5138 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2136,Z2136⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩,⟨⟨(R u109 Z644 109),(R Z4764 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1579,(R Z5271 u114 114),Z1579,Z1579⟩,⟨(R (R Z2477 u16 16) u64 64),Z6078,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),Z4899,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5493 u91 91) u127 127),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2682,Z6622,Z2682,Z2682⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4933,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1828 4),(R (R Z5518 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2761,Z6890,Z2761,Z2761⟩⟩,⟨⟨Z292,(R Z4150 u84 84),Z292,Z292⟩,⟨Z1114,(R Z5056 u127 127),Z1114,Z1114⟩,⟨Z1977,(R (R Z5642 u114 114) u127 127),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7158,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z473,(R Z4567 u114 114),Z473,Z473⟩,⟨(R Z1365 u28 28),(R (R Z5181 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z5777 u114 114),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4819,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,Z5308,Z1643,Z1643⟩,⟨Z2576,Z6370,Z2576,Z2576⟩,⟨Z3611,Z7801,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3863,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),Z4969,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5548 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u126 Z2818 126),Z6926,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4231 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5687 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3182 62),(R Z7274 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z4674 u114 114),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1481,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1481,Z1481⟩,⟨(R Z2267 u43 43),(R (R Z5847 u56 56) u120 120),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3454,(R Z7628 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z785 80),Z4845,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1698 65),(R Z5433 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6462,Z2643,Z2643⟩,⟨Z3661,(R Z7845 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z4989,Z1047,Z1047⟩,⟨(R u109 Z1911 109),(R Z5583 u127 127),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6997 u28 28) u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5116 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨(R u126 Z3303 126),Z7496,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R (R Z4724 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1547 u90 90),(R Z5246 u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2426 u43 43),(R (R Z5869 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3522,Z7707,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z806 80),Z4866,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1751,(R Z5460 u91 91),Z1751,Z1751⟩,⟨Z2663,(R Z6546 u28 28),Z2663,Z2663⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4042,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5020 u127 127),Z1077,Z1077⟩,⟨Z1950,Z5610,Z1950,Z1950⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4458 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2149,(R (R Z5744 u56 56) u120 120),Z2149,Z2149⟩,⟨Z3352,(R (R Z7527 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z659,Z4774,Z659,Z659⟩,⟨(R (R Z1601 u91 91) u127 127),Z5275,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2488,Z6098,Z2488,Z2488⟩,⟨Z3568,(R (R Z7750 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1796 107),(R (R Z5497 u91 91) u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2700,Z6642,Z2700,Z2700⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4911 u84 84),Z864,Z864⟩,⟨Z1814,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1814,Z1814⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6670,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z267,Z4071,Z267,Z267⟩,⟨Z1088,(R Z5041 u127 127),Z1088,Z1088⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7126,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4504 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5153 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3372,(R Z7557 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4783 u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1606,(R (R Z5295 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2507,Z6142,Z2507,Z2507⟩,⟨Z3575,(R Z7761 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z4955 u91 91),Z926,Z926⟩,⟨(R u4 Z1833 4),Z5532,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2770 u125 125),Z6895,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z297,(R (R (R Z4178 u56 56) u84 84) u120 120),Z297,Z297⟩,⟨Z1121,(R Z5062 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7216,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4576,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5189 u84 84) u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2254,(R Z5785 u127 127),Z2254,Z2254⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4825 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1651 80),(R Z5419 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2585 u58 58),Z6394,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3617,Z7811,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R (R Z4976 u56 56) u120 120),Z977,Z977⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨Z2842,Z6964,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),(R Z4314 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5693 u114 114),Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4686 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1495 u125 125),(R Z5229 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5852 u127 127),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3500,(R (R Z7648 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z794 80),(R Z4853 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1724,(R Z5441 u91 91),Z1724,Z1724⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4002,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1056,Z5000,Z1056,Z1056⟩,⟨Z1928,Z5591,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7019,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4383,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1203,(R Z5123 u84 84),Z1203,Z1203⟩,⟨(R Z2079 u120 120),Z5715,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z7505,Z3321,Z3321⟩⟩,⟨⟨Z628,Z4734,Z628,Z628⟩,⟨Z1560,Z5258,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6031,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,⟨Z3530,Z7725,Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z4890 u114 114),Z811,Z811⟩,⟨(R Z1761 u114 114),(R Z5469 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2669,(R Z6562 u28 28),Z2669,Z2669⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R (R Z4918 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1821,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1821,Z1821⟩,⟨Z2741,Z6702,Z2741,Z2741⟩⟩,⟨⟨Z285,(R (R Z4111 u56 56) u120 120),Z285,Z285⟩,⟨(R Z1102 u30 30),(R Z5045 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1966,(R (R Z5635 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4527,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5173 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),Z5770,(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R Z4807 u91 91) u114 114),Z683,Z683⟩,⟨Z1634,(R Z5299 u114 114),Z1634,Z1634⟩,⟨(R u121 Z2544 121),(R Z6254 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u3 3),(R Z4962 u91 91),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1837 4),Z5538,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u62 Z2780 62),Z6899,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4184 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5069 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u108 108),(R Z7244 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4586 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R Z5209 u91 91),Z1461,Z1461⟩,⟨Z2258,(R Z5838 u114 114),Z2258,Z2258⟩,⟨Z3443,Z7603,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4832 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5425 u91 91) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6418,Z2620,Z2620⟩,⟨Z3633,(R Z7823 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z986 4),Z4980,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1897 u45 45),(R Z5573 u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2850 u56 56),(R Z6978 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4326 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5103 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R (R Z5699 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7357 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4706 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),Z5236,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),(R Z5858 u114 114),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,(R Z7692 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z798 80),Z4857,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1734,(R Z5450 u91 91),Z1734,Z1734⟩,⟨Z2656,(R Z6518 u108 108),Z2656,Z2656⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4028 u114 114),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1067,(R Z5006 u114 114),Z1067,Z1067⟩,⟨Z1936,Z5598,Z1936,Z1936⟩,⟨(R u57 Z2944 57),Z7055,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4418 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1208 u56 56),(R (R Z5132 u84 84) u114 114),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2091 57),(R (R Z5735 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,Z7515,Z3327,Z3327⟩⟩,⟨⟨(R u109 Z635 109),(R Z4751 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1572,(R (R Z5265 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2459,Z6058,Z2459,Z2459⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4895 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5489 u91 91),Z1765,Z1765⟩,⟨Z2676,Z6594,Z2676,Z2676⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3803,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4924,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1825 4),Z5514,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2755,Z6887,Z2755,Z2755⟩⟩,⟨⟨Z289,(R (R Z4131 u84 84) u91 91),Z289,Z289⟩,⟨Z1108,(R Z5053 u127 127),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R Z5639 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3033 57),Z7153,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4546,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1358,(R (R Z5178 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R Z5774 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3388,(R Z7584 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z692 80),Z4813,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1640 80),(R (R Z5304 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2551 121),Z6359,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,Z7798,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4966,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1850,Z5544,Z1850,Z1850⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4215,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5669 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7261 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z505,(R (R Z4663 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1472 u30 30),(R (R Z5216 u91 91) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2262,(R (R Z5842 u114 114) u127 127),Z2262,Z2262⟩,⟨Z3449,Z7613,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5429 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6434 u108 108),Z2635,Z2635⟩,⟨Z3647,(R Z7828 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨Z1903,(R (R Z5578 u56 56) u120 120),Z1903,Z1903⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6993 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4347 u91 91) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5111 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),(R (R Z5705 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3234 u64 64),Z7490,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4716,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u126 Z1541 126),Z5242,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R (R Z5863 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3517,Z7698,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z803 80),Z4863,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1740,(R Z5457 u91 91),Z1740,Z1740⟩,⟨Z2660,(R Z6535 u28 28),Z2660,Z2660⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4038 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R Z5015 u114 114),Z1074,Z1074⟩,⟨Z1943,(R (R Z5605 u56 56) u120 120),Z1943,Z1943⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7085 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5141 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2141,(R Z5741 u114 114),Z2141,Z2141⟩,⟨Z3339,Z7521,Z3339,Z3339⟩⟩,⟨⟨Z646,(R (R (R Z4765 u56 56) u84 84) u120 120),Z646,Z646⟩,⟨Z1581,Z5272,Z1581,Z1581⟩,⟨(R (R Z2478 u16 16) u64 64),Z6079,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3563,(R Z7743 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z4900 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5494 u91 91) u114 114),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2686,Z6626,Z2686,Z2686⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4934 u56 56) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1829,Z5519,Z1829,Z1829⟩,⟨Z2764,(R Z6891 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z293,(R Z4162 u84 84),Z293,Z293⟩,⟨Z1115,(R (R Z5058 u84 84) u91 91),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z7163 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z477,(R Z4568 u114 114),Z477,Z477⟩,⟨Z1439,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1439,Z1439⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R Z5778 u114 114) u127 127),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3417,(R Z7590 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),(R Z4820 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1644 80),(R (R Z5310 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2579,Z6374,Z2579,Z2579⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3864,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z971,Z4972,Z971,Z971⟩,⟨(R Z1867 u68 68),Z5549,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6930,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4243 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5689,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),(R Z7283 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4676 u114 114),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1484,(R Z5220 u91 91),Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z5848,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3456,Z7632,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4846 u56 56) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1701 65),(R Z5436 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6466,Z2645,Z2645⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z4990 u127 127),Z1049,Z1049⟩,⟨(R u109 Z1914 109),(R (R Z5584 u56 56) u120 120),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7003,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4362 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5117 u84 84),Z1177,Z1177⟩,⟨Z2069,(R Z5711 u114 114),Z2069,Z2069⟩,⟨(R u126 Z3306 126),(R Z7497 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z602,(R (R (R Z4726 u56 56) u120 120) u127 127),Z602,Z602⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R (R Z2427 u43 43) u45 45),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3524,(R Z7708 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z807 80),(R Z4867 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1753,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1753,Z1753⟩,⟨Z2664,(R Z6550 u28 28),Z2664,Z2664⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5036 u114 114),Z1079,Z1079⟩,⟨Z1951,(R Z5611 u114 114),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4459 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5147 u84 84) u127 127),Z1235,Z1235⟩,⟨Z2151,(R Z5746 u127 127),Z2151,Z2151⟩,⟨Z3353,(R Z7529 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4777,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5276 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u80 Z2489 80),Z6114,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3569,(R Z7751 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4906 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1797,Z1797⟩,⟨(R (R Z2713 u114 114) u120 120),Z6646,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z866 26),(R Z4914 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1818,(R Z5504 u91 91),Z1818,Z1818⟩,⟨Z2719,Z6682,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4082,Z268,Z268⟩,⟨(R Z1097 u30 30),(R Z5042 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1960,(R Z5616 u127 127),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z436 u105 105),Z4506,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u121 Z1279 121),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u58 58),(R Z5752 u127 127),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3373,Z7559,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z679 80),(R Z4800 u91 91),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6162,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7762 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z4956 u91 91),Z935,Z935⟩,⟨(R u4 Z1834 4),Z5535,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2771 u125 125),Z6896,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,(R (R (R Z4179 u56 56) u84 84) u120 120),Z298,Z298⟩,⟨Z1123,(R Z5063 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5652 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,(R Z7217 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z488,(R (R Z4578 u56 56) u120 120),Z488,Z488⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2255,(R (R Z5786 u56 56) u120 120),Z2255,Z2255⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4827,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1652 80),(R Z5420 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2586 u58 58),Z6395,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3618,(R Z7812 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z980 4),Z4977,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1893 u45 45),(R (R Z5569 u56 56) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2847 u56 56),(R Z6972 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4315 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2032,Z2032⟩,⟨(R u126 Z3204 126),Z7337,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4688 u114 114),Z546,Z546⟩,⟨(R Z1496 u125 125),Z5231,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R (R Z5854 u56 56) u114 114) u120 120),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z795 80),Z4854,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1726,(R (R Z5442 u91 91) u127 127),Z1726,Z1726⟩,⟨Z2651,Z6506,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4006,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1058,(R Z5001 u127 127),Z1058,Z1058⟩,⟨Z1929,Z5594,Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z7040,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4399 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2080 u120 120),(R Z5716 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,Z7506,Z3322,Z3322⟩⟩,⟨⟨(R u109 Z629 109),(R Z4745 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1563,Z5261,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6046,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,⟨Z3531,(R Z7728 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u114 114),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2670,(R Z6563 u28 28),Z2670,Z2670⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R Z4919 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1822 4),(R (R Z5508 u91 91) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2744,Z6710,Z2744,Z2744⟩⟩,⟨⟨Z286,Z4114,Z286,Z286⟩,⟨Z1103,(R (R Z5046 u114 114) u127 127),Z1103,Z1103⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7141 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4530 u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5174 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2187 u105 105) u110 110),(R (R Z5771 u56 56) u120 120),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z684,(R Z4809 u91 91),Z684,Z684⟩,⟨(R u80 Z1635 80),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2547 121),Z6350,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7771,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u3 3),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1838 4),(R (R Z5539 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u62 Z2781 62),Z6900,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z5661,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u108 108),(R Z7248 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4587 u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1469 u30 30),(R Z5211 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2259,(R Z5839 u114 114),Z2259,Z2259⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z4834,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5426 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩,⟨Z3642,Z7824,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z989 4),Z4981,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u109 Z1899 109),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2851,(R Z6982 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R Z4327 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5105 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R (R Z5702 u56 56) u120 120),Z2052,Z2052⟩,⟨Z3231,Z7365,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4710 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u126 Z1530 126),Z5237,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2365 62),(R (R Z5859 u114 114) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3509,(R (R Z7693 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z799 80),(R Z4858 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1735,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1735,Z1735⟩,⟨Z2657,Z6526,Z2657,Z2657⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4030,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1070,(R (R Z5009 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1937,Z5601,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7057,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4419 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R Z5134 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2093 57),(R Z5737 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,Z7517,Z3328,Z3328⟩⟩,⟨⟨(R u109 Z638 109),(R Z4754 u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1574,(R Z5267 u127 127),Z1574,Z1574⟩,⟨Z2465,(R Z6062 u28 28),Z2465,Z2465⟩,⟨Z3546,(R (R Z7737 u28 28) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z833,(R Z4897 u127 127),Z833,Z833⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2680,Z6602,Z2680,Z2680⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4926,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1826,(R Z5515 u114 114),Z1826,Z1826⟩,⟨Z2757,Z6888,Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z4142 u84 84),Z290,Z290⟩,⟨Z1112,(R (R Z5054 u56 56) u120 120),Z1112,Z1112⟩,⟨(R Z1975 u110 110),(R (R (R Z5640 u56 56) u114 114) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),(R Z7154 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z462,(R Z4551 u127 127),Z462,Z462⟩,⟨(R Z1363 u28 28),(R (R Z5179 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2235 107),(R Z5775 u114 114),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3390,Z7586,Z3390,Z3390⟩⟩,⟨⟨(R Z703 u110 110),Z4815,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1641,(R Z5306 u127 127),Z1641,Z1641⟩,⟨(R Z2556 u114 114),(R Z6362 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3609,(R Z7799 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R (R Z967 u84 84) u91 91),Z4967,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1856,(R Z5545 u114 114),Z1856,Z1856⟩,⟨(R u126 Z2806 126),Z6923,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4226,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z5670,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7265,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4670 u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1475,(R Z5217 u91 91),Z1475,Z1475⟩,⟨(R Z2264 u43 43),(R (R Z5844 u56 56) u120 120),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3451,(R Z7614 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4842,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R (R Z5430 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6442,Z2637,Z2637⟩,⟨Z3649,(R Z7843 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z4987,Z1044,Z1044⟩,⟨(R u109 Z1905 109),(R Z5580 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6995 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4350 u91 91),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2057,Z2057⟩,⟨(R Z3235 u64 64),(R Z7491 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4722 u56 56) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u126 Z1542 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2411,(R (R Z5866 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3519,(R Z7701 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z804 80),Z4864,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1743,(R (R Z5458 u91 91) u114 114),Z1743,Z1743⟩,⟨Z2661,(R Z6538 u28 28),Z2661,Z2661⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4039 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R Z5018 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1948,Z5606,Z1948,Z1948⟩,⟨(R u121 Z2949 121),Z7090,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4443,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5142 u84 84) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2145,(R (R Z5742 u114 114) u127 127),Z2145,Z2145⟩,⟨Z3341,(R Z7524 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z652,Z4771,Z652,Z652⟩,⟨Z1582,Z5273,Z1582,Z1582⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6086 u108 108),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3564,(R (R Z7744 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4901 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5495 u91 91) u114 114),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2689 u56 56),Z6630,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z4935,Z917,Z917⟩,⟨Z1830,(R Z5520 u127 127),Z1830,Z1830⟩,⟨(R Z2766 u125 125),Z6892,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4167 u84 84) u114 114),Z294,Z294⟩,⟨Z1116,(R Z5059 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z5646 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7165,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z479,Z4570,Z479,Z479⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z5780 u56 56) u120 120),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z4821,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1646 80),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2581 u58 58),Z6378,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R Z7804 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4973 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5550 u127 127),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2825,Z6931,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4246,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5690 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7287 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R (R Z4682 u56 56) u114 114) u120 120),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1485,(R (R Z5221 u91 91) u127 127),Z1485,Z1485⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5849 u127 127),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3458,(R Z7633 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z788 80),Z4847,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,(R (R Z5437 u91 91) u114 114),Z1712,Z1712⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z4995,Z1051,Z1051⟩,⟨Z1920,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1920,Z1920⟩,⟨(R Z2877 u127 127),Z7016,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4366 u91 91) u127 127),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z2074,Z5712,Z2074,Z2074⟩,⟨(R (R Z3315 u120 120) u127 127),Z7499,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,(R (R (R Z4727 u56 56) u120 120) u127 127),Z620,Z620⟩,⟨Z1554,Z5251,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z5871 u127 127),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,⟨Z3525,Z7713,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z808 80),(R Z4883 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1756,(R (R Z5463 u91 91) u127 127),Z1756,Z1756⟩,⟨Z2665,(R (R Z6554 u28 28) u108 108),Z2665,Z2665⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1080,Z5037,Z1080,Z1080⟩,⟨Z1953,Z5612,Z1953,Z1953⟩,⟨(R u121 Z2957 121),(R Z7103 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5150 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2154,(R (R Z5747 u56 56) u120 120),Z2154,Z2154⟩,⟨Z3355,Z7532,Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4778 u114 114),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1603 u127 127),(R Z5292 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2490 80),Z6118,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3570,(R Z7752 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R Z4907 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),(R Z5499 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6650,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36275 ok36275)
