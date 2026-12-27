import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 7231871355800711905300) (lf 90117)) (node (lf 30239321546787) (lf 1008889885857595416) (lf 127556906319946) (lf 30239321546787)) (node (lf 4899528713) (lf 981890277923356724) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 747674512212148236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1663115) (lf 83571943850008) (lf 909823886718533654) (lf 1663115)) (node (lf 95119165653132) (lf 102258474139676) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 1026932871938015286) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 114354578178056) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235077) (lf 119856096297012) (lf 828753601639006240) (lf 117108257235077)) (node (lf 136352328261784) (lf 116553870114856) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120967253) (lf 128655343566906) (lf 8120967253) (lf 8120967253)) (node (lf 3211529) (lf 936857579513495560) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1144030862041055243) (lf 7453277330577507614758) (lf 4228112411)) (node (lf 14161584323) (lf 1116987273641361452) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 126457528238156) (lf 15101206689) (lf 15101206689)) (node (lf 3506477) (lf 7453277316283856453644) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7453340371076686266388) (lf 1204359)) (node (lf 22542605918217) (lf 8265096191712208519192) (lf 8191291225207982391364) (lf 22542605918217)) (node (lf 50033081294923) (lf 981901273039798324) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 909820591069544490) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 9060122652) (lf 828750302701420570) (lf 385041)) (node (lf 16040468655) (lf 1116998268757737500) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1035951066443415606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 891800691847462920) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 123154362794038) (lf 127555698163744) (lf 13745439023113)) (node (lf 102816283967642) (lf 139646432886824) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844703002698) (lf 8634085138372831739968) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 15033491552) (lf 7453376409769309945894) (lf 53330676293661)) (node (lf 55530236715013) (lf 8412580083304722071596) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442787) (lf 125358553464916) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 1044949472155140108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 8781650059574266019860) (lf 2483134469)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 1117018059967332404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503516619794991923246) (lf 792710503452475400) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837191354269830) (lf 229387) (lf 7231871359099246788634) (lf 927837191354269830)) (node (lf 106114751783085) (lf 1117012562409111580) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1144050653250650166) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 855775192826560520) (lf 1007675) (lf 1007675))) (node (node (lf 101165808427156) (lf 12886007872) (lf 6272640672762163413028) (lf 101165808427156)) (node (lf 106115691405487) (lf 13690830888) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794253) (lf 8412670170690432434248) (lf 1794253) (lf 1794253)) (node (lf 3391773) (lf 936825693675896844) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 1117021359777448042) (lf 7674755355251759988778) (lf 2885984291)) (node (lf 125907840311429) (lf 119858310889516) (lf 125907840311429) (lf 125907840311429)) (node (lf 127558718603428) (lf 9150639022727563657306) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3506557) (lf 765702099425329174) (lf 1630343)) (node (lf 59926403964941) (lf 94561624227868) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 900825483422728246) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 891794094777597960) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 128652189450280) (lf 7453376403172240179226) (lf 10403094675)) (node (lf 29140480991253) (lf 94561624227880) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 116560715481146) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148553160883421374) (lf 107764488110088) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 981886983751221386) (lf 1053954472319729740) (lf 855785095276511268) (lf 981886983751221386)) (node (lf 1441187619047604256) (lf 15033172008) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 136352864600136) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7231844329804901122060) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 774702701744554008) (lf 8191264192615101841456) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 116553870131252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777063) (lf 128658162139236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 7453205263087864905748) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3211615) (lf 1044926382947483668) (lf 155659)) (node (lf 56628540203047) (lf 102264782405656) (lf 130857454469230) (lf 56628540203047)) (node (lf 5436416009) (lf 1116998268757737524) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 765696606900404250) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42333143932933) (lf 954846692946640920) (lf 999903577189629974) (lf 42333143932933)) (node (lf 3288719399) (lf 125351036895260) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1008922871206674486) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 747682203089190920) (lf 991349) (lf 991349))) (node (node (lf 954846693886673028) (lf 425995) (lf 7674593220167616217120) (lf 954846693886673028)) (node (lf 32439015923739) (lf 136347495333928) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120868889) (lf 9372062984415078187066) (lf 8120868889) (lf 8120868889)) (node (lf 3326217) (lf 999910174259494920) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1053962168901124186) (lf 891813892429758502) (lf 6375858207)) (node (lf 15235342531) (lf 900814488306368556) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 136353133035596) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 882806691430170636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3424615) (lf 7674728321559367811092) (lf 1335435)) (node (lf 1333088032240467976) (lf 8412697165899917639704) (lf 8191291226307494019142) (lf 1333088032240467976)) (node (lf 99740291179273090748661770) (lf 14227767348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 909823890007081008) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647199) (lf 102263909990428) (lf 7453205266386399789082) (lf 647199)) (node (lf 12819226791) (lf 1026932871938015260) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 1144037459110920246) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 747687700647411720) (lf 2023655) (lf 2023655))) (node (node (lf 1677910025) (lf 126453166161974) (lf 8191210140623480274976) (lf 1677910025)) (node (lf 69823350956091) (lf 12482723880) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 8634103152771341254720) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 7305577262904345001996) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919787536) (lf 1144037459110920203) (lf 1044946175365038118) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 8633977040986658373676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 55531981545509) (lf 128657088397396) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 738671705165316116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 765696601867108374) (lf 11074117765)) (node (lf 129205167038635) (lf 94560953106460) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 15704342580) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485287) (lf 936825693675814920) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957261) (lf 9060122664) (lf 828755800259641370) (lf 5435957261)) (node (lf 12886352046) (lf 1117015860944044060) (lf 12886352046) (lf 12886352046)) (node (lf 6107586627) (lf 105565599039546) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 936839987327189000) (lf 2089087) (lf 2089087))) (node (node (lf 50029725442067) (lf 954873081225707592) (lf 7674593222366639472676) (lf 50029725442067)) (node (lf 140200686117023) (lf 1008922871206674472) (lf 140200686117023) (lf 140200686117023)) (node (lf 123159933780172) (lf 8634058121173113978952) (lf 123159933780172) (lf 123159933780172)) (node (lf 3522845) (lf 6493947545257412608012) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 16644137080) (lf 909828291610361904) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9150593961442522431532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 9372063002007264231514) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 7453178241490100633620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 891802890870751254) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 1026915279751708700) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 1026926274868150326) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 127553281097736) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 136348770959400) (lf 8191291202118238208026) (lf 14161240211)) (node (lf 1387172460461588500) (lf 954857684640038952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112149942421) (lf 8412697184591615311930) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 15570763784) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1117004867103031372) (lf 7453340379872779288612) (lf 15944730714125)) (node (lf 106115691323553) (lf 1117018059967332392) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587343) (lf 9150539935839179931724) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 6272631652368769122316) (lf 3408169) (lf 3408169))) (node (node (lf 55528088969221) (lf 1053925882802274328) (lf 1071984266475061296) (lf 55528088969221)) (node (lf 13893181639) (lf 442420) (lf 13893181639) (lf 13893181639)) (node (lf 127008828350631) (lf 139653278580836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260753) (lf 6272631656766815633428) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 7453277320681902964756) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8412616101106624823320) (lf 1044943977952362558) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 1008916274136809524) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 101166076616740) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1008889885857349643) (lf 936857579513495574) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 918836583665713180) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1117009263874179126) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 891797393312530440) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 102263909990454) (lf 7453250305681208459296) (lf 30238650343447)) (node (lf 11585104749883086422042) (lf 112155286749224) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120770585) (lf 8633995066380284166208) (lf 8120770585) (lf 8120770585)) (node (lf 3293453) (lf 127557308121096) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 127555698212902) (lf 12819095707)) (node (lf 1613893) (lf 1008900880973873196) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 8634058127770183745620) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7453340366678639755276) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3441003) (lf 8191246162823429537812) (lf 1597603)) (node (lf 32438613270563) (lf 123155503644696) (lf 1071984268219891786) (lf 32438613270563)) (node (lf 129206375243971) (lf 1026940568519524404) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742765) (lf 15570763899) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 116553869918219) (lf 6493992588950267789338) (lf 1433739)) (node (lf 1450033) (lf 1117004865827602460) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1117018059967332406) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712122600) (lf 882795691481792520) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214797321) (lf 1138742) (lf 8191237162221244547104) (lf 2214797321)) (node (lf 34638576148527) (lf 1116998268757737512) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698504347) (lf 126456722931776) (lf 14698504347) (lf 14698504347)) (node (lf 3326231) (lf 1044916486805815308) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454617) (lf 15301927012) (lf 7305703380186586021930) (lf 123708011454617)) (node (lf 125907571876035) (lf 8486421102795223040044) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604253569890156580) (lf 8634085152666482901082) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277119) (lf 101165002047508) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 999883785980035094) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 105557411561500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1144050653250650164) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 720657306387382280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 109960491499560) (lf 855785094605422618) (lf 3288604689)) (node (lf 3959857203) (lf 1117018059967332380) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 8043699252721969889338) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 882798990016725000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590831888008332066826) (lf 13422878792) (lf 7453250307880231714852) (lf 85232590831888008332066826)) (node (lf 1144019871287689390) (lf 1117009263874179112) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701903) (lf 123158724870216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 7305604284502109274124) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 83566373601304) (lf 7674701315354766327856) (lf 12013854883)) (node (lf 1630279) (lf 126455380754476) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 9150612004428334268512) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 6051252713483388846100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3539327) (lf 101166210138134) (lf 1138699)) (node (lf 11068532859376786243596) (lf 3624304668) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 918844280247222326) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 91262015422472) (lf 1007667) (lf 1007667))) (node (node (lf 29139004497941) (lf 9328574516) (lf 6493992592248802672672) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 1053936877918584872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 9371927876426256826426) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 127556100014088) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 1026937272601968724) (lf 7674755351953225105444) (lf 1279038238836817932)) (node (lf 106115624206496) (lf 1117021358502264872) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510338129) (lf 8412724216084984234060) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 7674584201973245181964) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565667) (lf 8412490000317058220056) (lf 891820490707484740) (lf 125905692565667)) (node (lf 15503843527) (lf 918836583665713204) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394278) (lf 139653412798566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 7305649324896429572116) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 909828289731313684) (lf 1138821)) (node (lf 126455045701766) (lf 8486421091800106762264) (lf 1044949475510583358) (lf 126455045701766)) (node (lf 127556839325892) (lf 1035940071326974004) (lf 127556839325892) (lf 127556839325892)) (node (lf 109412288167125515646877738) (lf 101166210834470) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828891447050372) (lf 1143997877296545816) (lf 127557308121110) (lf 918828891447050372)) (node (lf 7449600047) (lf 1116994970222805020) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1035947767908483126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 765699900402040840) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856673923078) (lf 116553870131211) (lf 882806692772347936) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 126450682740776) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 116561118134336) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 5903624713299868942348) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749213) (lf 1026943867054456843) (lf 1044939578295173158) (lf 35736342749213)) (node (lf 55531042021443) (lf 1144008871808253996) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 123159530176596) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 8191246158425383026700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8191291198819703324692) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9150611964845915668504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1026943867054456884) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 693631310173929480) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 123154631229468) (lf 7453223280784909303834) (lf 1695879)) (node (lf 35737416572945) (lf 1117009263874179100) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912791199944) (lf 15704342582) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712007864) (lf 1071946878649925640) (lf 16712007864) (lf 16712007864))) (node (node (lf 10738671764) (lf 12482723851) (lf 7674755349754201849888) (lf 10738671764)) (node (lf 69823216672815) (lf 1144024264971190312) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410684874907) (lf 9372062987713613070400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 765688905285681164) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079192) (lf 15436177510) (lf 7453340383171314171946) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 8634031084182186917932) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425509) (lf 9150612001129799385178) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 6051225691885624573972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3391869) (lf 909815090625380374) (lf 188423)) (node (lf 26941055131661) (lf 128649974317084) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1008908577555300406) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 792714901499052040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 119856096297000) (lf 7453340374375221149722) (lf 1543675923)) (node (lf 3691405331) (lf 1117021358502264860) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 8043735281518988918842) (lf 14698569923) (lf 14698569923)) (node (lf 140204243271902) (lf 891809487940616200) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073868947) (lf 981896878281670732) (lf 7231916400593078714404) (lf 120409073868947)) (node (lf 1581121) (lf 14630469672) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 9150611991234194735176) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 6125039685380314759180) (lf 3227941) (lf 3227941))) (node (node (lf 8338730055520019054755) (lf 1035911484024258584) (lf 7453376415266868084784) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 102258474139700) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643271) (lf 128657893703776) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 828750302298767380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 83572212072472) (lf 792726996127137814) (lf 614411)) (node (lf 97318390243469) (lf 123151745187868) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 13422362678) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 104457765568520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 116557292929076) (lf 7305649331493499338784) (lf 46732801187861)) (node (lf 136902151184537) (lf 3624304680) (lf 136902151184537) (lf 136902151184537)) (node (lf 16510501062) (lf 125356808634426) (lf 16510501062) (lf 16510501062)) (node (lf 3514795) (lf 999906875724562440) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 14228185172) (lf 828755801064947750) (lf 2214846487)) (node (lf 5033730115) (lf 864785690750517292) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 9371954907919625748556) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 1044926382410612748) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 10200973336) (lf 909835988728627270) (lf 1026915284114751620)) (node (lf 4899528773) (lf 12482723892) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 139654620758136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 6272640663966070390804) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 7305658332095684329492) (lf 155653)) (node (lf 56627600613411) (lf 1026904284635512856) (lf 127557308973136) (lf 56627600613411)) (node (lf 5436416069) (lf 1026926274868150324) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425608) (lf 792710508485935116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 83572212285464) (lf 111063023042582) (lf 1155085)) (node (lf 96768634421388) (lf 116553870131228) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 1035940071326974006) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 15569436680) (lf 1859763) (lf 1859763))) (node (node (lf 83572884127876) (lf 126452897726516) (lf 7231871362397781671968) (lf 83572884127876)) (node (lf 136352328261784) (lf 119852807651368) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510256153) (lf 9150639005135377612858) (lf 6510256153) (lf 6510256153)) (node (lf 3227913) (lf 999907975236206600) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1144030862913814612) (lf 7674638259462424887334) (lf 6375596059)) (node (lf 15235326147) (lf 1144008871808237612) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 9371981929517390020684) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522861) (lf 7674638245168773726220) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7674701299961603538964) (lf 1335431)) (node (lf 26940786663433) (lf 8486457120597125791768) (lf 1044949475913236548) (lf 26940786663433)) (node (lf 50032947060803) (lf 1008922871206674484) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857656139978) (lf 909820591472197674) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647185) (lf 3489890315) (lf 7010483408616565243930) (lf 647185)) (node (lf 11745452199) (lf 918844280247222300) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 1053965465221333046) (lf 53331750395921) (lf 53331750395921)) (node (lf 2040055) (lf 909815090625380360) (lf 2040055) (lf 2040055))) (node (node (lf 1677910037) (lf 123151745204235) (lf 7305766425083811184672) (lf 1677910037)) (node (lf 855786745484361882) (lf 864793387331960872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844703002650) (lf 123158187999296) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293657) (lf 15033171979) (lf 7674737338654227218470) (lf 53330676293657)) (node (lf 55531042086981) (lf 8633941012189639344172) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 9150611997831264501844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 1071984264059142156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 1071984264596013076) (lf 4630618117)) (node (lf 129204361732267) (lf 9150638986443679940632) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 1144039658134208564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538449985582) (lf 882782497342062600) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1140957193) (lf 1138716) (lf 7453232287984164061210) (lf 1140957193)) (node (lf 105564995961004) (lf 1026943867054456860) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 7379562422871689527354) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 882796790993436680) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 12885426187) (lf 828753601907441700) (lf 1269787)) (node (lf 106115691405471) (lf 1117004865827602472) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843413) (lf 8486457146985404858440) (lf 1843413) (lf 1843413)) (node (lf 3440925) (lf 6051225687487578062860) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 16643981319) (lf 8191264189316566958122) (lf 2886000675)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 1044961022799544484) (lf 9371999951612480929882) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 7010456383720266088468) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 792723697592205334) (lf 22541666164741)) (node (lf 26941055082509) (lf 900814488306286620) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 918839882200645686) (lf 13758980237) (lf 13758980237)) (node (lf 958563) (lf 909808493555515400) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 1105960) (lf 7674737332057157451802) (lf 12013707411)) (node (lf 1387172460461703204) (lf 837764092583575592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5704818709) (lf 9150539925943575281722) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 108863999754248) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 13690830859) (lf 909828290805055524) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 1117015860944044072) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 139651399532616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 83566373699608) (lf 1044946176036126768) (lf 29140078370853)) (node (lf 113812943986883) (lf 123151745204276) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 9150639028225121796196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7674566191972782178324) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 8781397857995132813332) (lf 286731)) (node (lf 88858040197222780681601030) (lf 9150449835259330035736) (lf 7453367415764194721854) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 1144019866924613684) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080077512) (lf 909811794976522266) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217805837) (lf 954846693215076376) (lf 909834881834975254) (lf 42334217805837)) (node (lf 4228259887) (lf 126450682740764) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1026937269984591926) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 765696601867108360) (lf 958565) (lf 958565))) (node (node (lf 116558232961156) (lf 1138740) (lf 1044926383752790048) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 139646432870440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967241) (lf 8633977051981774651456) (lf 8120967241) (lf 8120967241)) (node (lf 3178765) (lf 127556905418760) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 14630838362) (lf 909828290939273254) (lf 10805829787)) (node (lf 14161633475) (lf 918828887084285996) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 139651667968076) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8781532965983954173972) (lf 1597579)) (node (lf 1333091880732508168) (lf 8486484142194890063896) (lf 1044949476047454278) (lf 1333091880732508168)) (node (lf 99740291233317385855918090) (lf 1117009263874179124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 111063023394890) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 105557411463179) (lf 7674566195271317061658) (lf 647215)) (node (lf 16040452263) (lf 1035940071326973980) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 1035953265466703926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 765702099425329160) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 128652189450294) (lf 7305793446681575456800) (lf 18143619751945)) (node (lf 35738356211759) (lf 954868679756480552) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070923) (lf 125357211287616) (lf 14967070923) (lf 14967070923)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910169) (lf 1144037459983581280) (lf 8781559997477323096102) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 136353669906516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 747678904554274836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 101165404733462) (lf 13221601413)) (node (lf 129205167055019) (lf 3489988636) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1144042956669141044) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 127552744161288) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 9328574504) (lf 7010528444612839030810) (lf 2214731785)) (node (lf 12886352044) (lf 1035953265466703900) (lf 12886352044) (lf 12886352044)) (node (lf 6107586579) (lf 9150449853951027707962) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 127554489204744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 1008916276754251848) (lf 6494019616045590200356) (lf 50031738724379)) (node (lf 140200551866543) (lf 1026937269984591912) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 119860189937736) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 828747003226963980) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 17046757502) (lf 127555698294832) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 125355869110316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 8486529217773582450784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7674539170375017906196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 909817289648668694) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 1053936877918584860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758931085) (lf 12885426230) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 1071938082556772360) (lf 974899) (lf 974899))) (node (node (lf 945853788618653843) (lf 11543085067) (lf 1044949473094664218) (lf 945853788618653843)) (node (lf 30239992635415) (lf 981879282806915112) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 8634058113476532584506) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 891817184522125320) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 981901276328181844) (lf 7674701308757696561188) (lf 18143888187405)) (node (lf 106115288670369) (lf 1144039658134208552) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587295) (lf 8486484170782192386124) (lf 17114587295) (lf 17114587295)) (node (lf 3424553) (lf 7010501415318493364236) (lf 3424553) (lf 3424553))) (node (node (lf 55528894341157) (lf 10200875032) (lf 909831590682116158) (lf 55528894341157)) (node (lf 15503794375) (lf 136347495350324) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941383) (lf 9372063007504822370404) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 6493992585651732906004) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 1044931880505704468) (lf 548899)) (node (lf 127005338427555) (lf 109961363914776) (lf 7674755366246876266558) (lf 127005338427555)) (node (lf 1044949476249747652) (lf 13422362676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133265261609034) (lf 909817292534661156) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 1035911486239457304) (lf 936859778536783894) (lf 112711552835717)) (node (lf 7449468971) (lf 1026922976333217820) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1144030862041055286) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 909811792090447880) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 109960223064118) (lf 7305703374689027883040) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 116553870131240) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549291054011318296) (lf 112163071557696) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3326221) (lf 130857453862920) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 1071957877524906022) (lf 14966579355)) (node (lf 42336097181763) (lf 1026915279751790636) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772459235) (lf 119860995244116) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 7453367388276404027404) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7674755343157132083220) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 9150593950447406153752) (lf 1044957173300052048) (lf 58827831877675)) (node (lf 129207314784459) (lf 1053962166686400564) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 909831586185822270) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695883) (lf 116557561364508) (lf 7010501423015074758682) (lf 1695883)) (node (lf 26941189365801) (lf 1026937269984591900) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573321) (lf 1144039658134208566) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708339384) (lf 891802890870751240) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10330320810210796666888) (lf 136348502523958) (lf 7453376406470775062560) (lf 10330320810210796666888)) (node (lf 34638576148511) (lf 1053952271081603112) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 128655746220096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 8781316788803793485836) (lf 3490073) (lf 3490073))) (node (node (lf 105563922088088) (lf 15301640203) (lf 7453277332776530870314) (lf 105563922088088)) (node (lf 125907840311491) (lf 112161729380396) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 123159932829786) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 855765297221779476) (lf 3309887) (lf 3309887)))) (node (node (node (lf 882795696851353733) (lf 3187075) (lf 747685501624123414) (lf 882795696851353733)) (node (lf 8633913991695749628042) (lf 116553870016540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124497688531386436) (lf 900822184887795766) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773452495) (lf 738671705165299720) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 112159514787880) (lf 909828290133966874) (lf 5436088337)) (node (lf 3557187603) (lf 15435874332) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 8486421110491804434490) (lf 1794259) (lf 1794259)) (node (lf 140204310388959) (lf 909820588183601160) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 13422362635) (lf 7674611236765148987428) (lf 85232590957989897410068490)) (node (lf 1144019871287689374) (lf 1144030862041055272) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825364451359) (lf 9150593976835685220424) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326241) (lf 7453178237092054122508) (lf 3326241) (lf 3326241))) (node (node (lf 15235080355) (lf 83566507819032) (lf 7305793455477668479024) (lf 15235080355)) (node (lf 43435608825923) (lf 128654404042796) (lf 43435608825923) (lf 43435608825923)) (node (lf 13208400242012120989734) (lf 9371972933313251541088) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293511) (lf 6125039689778361270292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 9060024331) (lf 891803990382395414) (lf 106507)) (node (lf 97318390292645) (lf 105557411659804) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 954873077803057206) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 93461307113480) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 102263909990452) (lf 828752502127362080) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 11543085096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104774) (lf 123157785346106) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326211) (lf 891820483057057800) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305586188) (lf 1035944471588290644) (lf 1044949473765752868) (lf 1279039888305586188)) (node (lf 106115221553312) (lf 16643981352) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510338081) (lf 8634085144969901506636) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565637) (lf 8486276976612030644248) (lf 909834889216999492) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 954865381221548084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 136355146301546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 7453223277486374420500) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 936849887495585812) (lf 1204357)) (node (lf 126455515504774) (lf 112160387203096) (lf 7674737355146901635140) (lf 126455515504774)) (node (lf 127557309112518) (lf 13690830900) (lf 127557309112518) (lf 127557309112518)) (node (lf 131407411962059) (lf 882796794684669990) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112161729912970) (lf 1143997877564981272) (lf 6051252716781923729434) (lf 112161729912970)) (node (lf 11879702699) (lf 1026926274868150300) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1053962166686400566) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 792721498568917000) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 116557561364534) (lf 891813892027105312) (lf 10256632915856606773254)) (node (lf 104466155454634) (lf 128649974431784) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909905947) (lf 9371900858127027437632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 1026943869671735392) (lf 7305793449980110340134) (lf 35736342732825)) (node (lf 46734412161093) (lf 7527109346167288709164) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 9150593983432754987092) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7674755338759085572108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 1044949472692011028) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9371972893730832941080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 15033172020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 720652908340805640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 125353654517788) (lf 7674584209669826576410) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1144030862041055260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123159329751244) (lf 1117021358502264886) (lf 123159329751244) (lf 123159329751244)) (node (lf 1040507) (lf 765703198936973320) (lf 1040507) (lf 1040507))) (node (node (lf 101165808427156) (lf 12483387450) (lf 8191291205416773091360) (lf 101165808427156)) (node (lf 96111964126363120197550110) (lf 954875276826345512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 8633995070778330677320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 792710503452557324) (lf 3277083) (lf 3277083))) (node (node (lf 123158188531864) (lf 15704342535) (lf 7453367404769078444074) (lf 123158188531864)) (node (lf 117111478853765) (lf 116559775957036) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 126458467762266) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 6125012668180596998164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3416479) (lf 936836688792256534) (lf 319495)) (node (lf 59926672416811) (lf 327708) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432139) (lf 1026922976333217846) (lf 14027432139) (lf 14027432139)) (node (lf 1076488969238724782) (lf 101165002031112) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812111379) (lf 123154362794024) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 12550824099) (lf 16643981340) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8265096210403906191418) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271870) (lf 909823886718533640) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 837756402512576650) (lf 1008918473160097803) (lf 7305703376888051138596) (lf 837756402512576650)) (node (lf 35738356162593) (lf 1117012562409111592) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 126457259802696) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 6272613637970259607564) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 10200776728) (lf 7674737344151785357360) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 105557411676212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 136354475212896) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 7010483405318030360596) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 83571943735320) (lf 101166478606358) (lf 1155211)) (node (lf 96768634470564) (lf 125351036878876) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 1117002666804314166) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 107756703105032) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 116553870114827) (lf 7453223284083444187168) (lf 83417800140907063963435012)) (node (lf 12886417560) (lf 102258474123304) (lf 12886417560) (lf 12886417560)) (node (lf 16510599366) (lf 9150611983537613340730) (lf 16510599366) (lf 16510599366)) (node (lf 3547567) (lf 127556502716424) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 14227767307) (lf 7453250308979743342630) (lf 4228128799)) (node (lf 5033746499) (lf 918828887084269612) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 125358016593996) (lf 15101321425) (lf 15101321425)) (node (lf 3326251) (lf 828755799320117260) (lf 3326251) (lf 3326251))) (node (node (lf 125355399856260) (lf 1116976278525083672) (lf 936857586492899398) (lf 125355399856260)) (node (lf 40136939708425) (lf 1116994970222805044) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 12349038600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342681) (lf 6494001592850987663380) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 7453232284685629177876) (lf 286725)) (node (lf 56628003282983) (lf 1035911484024471576) (lf 1071971072872398928) (lf 56628003282983)) (node (lf 44535120437257) (lf 1035933474257109044) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 101164466003980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 24740957921293) (lf 837753102903230488) (lf 114361557975062) (lf 24740957921293)) (node (lf 1433647) (lf 119852807667740) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 13690830902) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 720660604922314760) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 128652189450292) (lf 7305658338692754096160) (lf 954846693886673028)) (node (lf 1531963) (lf 123151745187880) (lf 1531963) (lf 1531963)) (node (lf 8120868937) (lf 136351925076026) (lf 8120868937) (lf 8120868937)) (node (lf 3260681) (lf 127556636950536) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1008926172627337306) (lf 855785095410728998) (lf 4228112407)) (node (lf 13624729795) (lf 837764092583657516) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 128656551526476) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1044931879968833548) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3359079) (lf 7305793440084505690132) (lf 1597575)) (node (lf 26940786647049) (lf 116558433779736) (lf 1071984267817238596) (lf 26940786647049)) (node (lf 58829979623499) (lf 1026937269984591924) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139946) (lf 101166881923120) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385035) (lf 9328558108) (lf 7231844337501482516506) (lf 385035)) (node (lf 12819226795) (lf 13422362652) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 15033172022) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 936836688792256520) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 125353386082358) (lf 7453340377673756033056) (lf 18143619768329)) (node (lf 1564735) (lf 1026922976333217832) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 9150593972437638709312) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 87045020344130017658339344) (lf 15033524320) (lf 1044943976341749798) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 105564659515436) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 9371972926716181774420) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 693635708220522516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 720660604922314774) (lf 4630683653)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 15435874356) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 891789696731021320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 136348502523932) (lf 7674593216869081333786) (lf 2214731789)) (node (lf 11879694508) (lf 1053965465221333020) (lf 11879694508) (lf 11879694508)) (node (lf 5704933443) (lf 7822284280641524072506) (lf 5704933443) (lf 5704933443)) (node (lf 958573) (lf 891803990382395400) (lf 958573) (lf 958573))) (node (node (lf 32437673631771) (lf 1144019866924613643) (lf 7305658340891777351716) (lf 32437673631771)) (node (lf 140200686117051) (lf 1144026463994478632) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843405) (lf 116561655005256) (lf 1843405) (lf 1843405)) (node (lf 3473693) (lf 6125012663782550487052) (lf 3473693) (lf 3473693))) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 1044946175633473578) (lf 87650737709102135901454371)) (node (lf 8412670172896167502018) (lf 8634085127377715462188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 136354072559706) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195205) (lf 7231817312605183361044) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 855774093314916374) (lf 40134926082057)) (node (lf 59926672416805) (lf 918828887084204060) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432133) (lf 954868679756480566) (lf 14027432133) (lf 14027432133)) (node (lf 1007735) (lf 936830091722391560) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 327691) (lf 7674755346455666966554) (lf 14161191059)) (node (lf 1387172460461703188) (lf 864785690750451752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 9371900854828492554298) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 111063023042568) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 13691347020) (lf 127555698196516) (lf 18143888236565)) (node (lf 106115691389105) (lf 1053967664244621352) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 8486457149184428113996) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 837753097467265048) (lf 8781560002974881234992) (lf 55528357437477)) (node (lf 13490512067) (lf 125351036895284) (lf 13490512067) (lf 13490512067)) (node (lf 128108608413863) (lf 9371999957110039068772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 8191075026037589147668) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 6494019607249497178132) (lf 548875)) (node (lf 88859811084653856798556166) (lf 7822320290746845429784) (lf 7674728344649111994430) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 918844280247222324) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 909811795379175450) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 981868290979348504) (lf 936856480001851414) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 442396) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1035944469373550646) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 792718200033984520) (lf 958549) (lf 958549))) (node (node (lf 116558434312324) (lf 136348502523956) (lf 8781397864592202580000) (lf 116558434312324)) (node (lf 11585104751532957909018) (lf 102258474139688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510157849) (lf 109964048269376) (lf 6510157849) (lf 6510157849)) (node (lf 3195149) (lf 1071967769371164680) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 14630469643) (lf 936849888703545382) (lf 12819112095)) (node (lf 15235375299) (lf 954857684640120876) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 9372062994310682837068) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 936849886958714892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3539303) (lf 7453376399873705295892) (lf 1335443)) (node (lf 1333091880732491784) (lf 9150566928849641881624) (lf 1044957172628963398) (lf 1333091880732491784)) (node (lf 99740291233317385788735498) (lf 1144030862041055284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 111063023444042) (lf 7315742821) (lf 7315742821))) (node (node (lf 81605370723245044590002182) (lf 112159514787868) (lf 6125057707475405668378) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1053954470104891420) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632368042000) (lf 1053967664244621366) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161204) (lf 792723697592205320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214797333) (lf 1105974) (lf 7453367399271520305184) (lf 2214797333)) (node (lf 35738356211743) (lf 1026926274868150312) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070875) (lf 9150611986836148224064) (lf 14967070875) (lf 14967070875)) (node (lf 3277079) (lf 7674512144379207122956) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954585) (lf 1035953267681312868) (lf 1044949473899970598) (lf 123705863954585)) (node (lf 97926681115943860034904068) (lf 8043699245025388494892) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134604257418382426180) (lf 139652204838996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211583) (lf 765693303332192276) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 855768595756695574) (lf 11074183301)) (node (lf 129205167022243) (lf 3624206364) (lf 129205167022243) (lf 129205167022243)) (node (lf 59928551710733) (lf 16643981364) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411994799) (lf 81365337014280) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 102263909990440) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 1466419) (lf 1053967664244621340) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 109963645616186) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529118) (lf 792726996127137800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 1035937874518523976) (lf 7010528450110397169700) (lf 50031738740763)) (node (lf 140200551866527) (lf 1053958868151468072) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034767) (lf 8412724213885960978504) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 7010456379322219577356) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 17046790270) (lf 7305766433879904206896) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 9150611975841031946284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 8634103170363527299168) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 1044919785877618708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 936838887815544854) (lf 79791760605869319544422404)) (node (lf 11068532859376786292772) (lf 11543085084) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 1116998268757737526) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007715) (lf 87963077885960) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 11543863340) (lf 6125057710773940551712) (lf 1220629)) (node (lf 34638307581975) (lf 1008900880973791272) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 119859250413626) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260675) (lf 909831583300042760) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 1008922873824018516) (lf 7674728330355460833316) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 15435874344) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918371161129118) (lf 119860458373196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457321) (lf 7231862344203410636812) (lf 3457321) (lf 3457321))) (node (node (lf 55528894275589) (lf 774702702281457688) (lf 936853188446388286) (lf 55528894275589)) (node (lf 13893165251) (lf 139646432886836) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 128658296356966) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 828752501322055700) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 855785094202769428) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 9150485864056349065240) (lf 1044946176975650878) (lf 95668720124038)) (node (lf 114362699792580) (lf 1117002666804314164) (lf 114362699792580) (lf 114362699792580)) (node (lf 109412288176133265261609002) (lf 909817292937314340) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 94567463469188) (lf 10201653272) (lf 999910174259494934) (lf 94567463469188)) (node (lf 4228243495) (lf 1035930175722176540) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1008926169741606966) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 738678302235164680) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 112159514787894) (lf 7453277327278972731424) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 123151745204264) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248150851608) (lf 9150503900445091135552) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3162383) (lf 666609712141336588) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1144034160575987723) (lf 7453340380972290916390) (lf 14966841503)) (node (lf 46734143692867) (lf 11543167020) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 8412724220483030745172) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 7453376395475658784780) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1044946174157078548) (lf 1089541)) (node (lf 58827831894059) (lf 8486529178191163850776) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 14630469684) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693613) (lf 909831586588475454) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 119852807454731) (lf 7231862351899992031258) (lf 1302663)) (node (lf 35737416622121) (lf 1053958868151468060) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556937) (lf 15435874358) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712122552) (lf 909817289648668680) (lf 16712122552) (lf 16712122552))) (node (node (lf 101715631349909) (lf 136348770959414) (lf 7674737335355692335136) (lf 101715631349909)) (node (lf 69823216705591) (lf 13422362664) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 136352327729216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 693631310174011404) (lf 3162395) (lf 3162395))) (node (node (lf 123156108132504) (lf 15301959780) (lf 909828291207708714) (lf 123156108132504)) (node (lf 125908377182403) (lf 9371864818334892130348) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382180388) (lf 8634103167064992415834) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3350935) (lf 891794094777614356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3219847) (lf 101165807435798) (lf 1105927)) (node (lf 1417261) (lf 119852807553052) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 918836583665713206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 747678904554258440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 116557292929064) (lf 936849887898239002) (lf 5436219409)) (node (lf 3959873587) (lf 1144040757645852700) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 112162668904506) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 101166881308680) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008776339) (lf 13422911560) (lf 828759099465662500) (lf 102815008776339)) (node (lf 1144019871287591070) (lf 1008926169741606952) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913153249393756454942) (lf 8486529204579442917448) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359011) (lf 7674539165976971395084) (lf 3359011) (lf 3359011))) (node (node (lf 12013887651) (lf 864774695634042904) (lf 7453367408067613327408) (lf 12013887651)) (node (lf 56629748359235) (lf 136350985551916) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563297027211302) (lf 126458870415456) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 6272613642368306118676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 112159246352395) (lf 909818389160312854) (lf 221195)) (node (lf 97318390292621) (lf 112155286732828) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 981894675969933366) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 96760244649992) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 105557411659787) (lf 7010501426313609642016) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 1116987273641295912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14899888326) (lf 9371954898024021098554) (lf 14899888326) (lf 14899888326)) (node (lf 3350935) (lf 909834881834975240) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1053958870097805396) (lf 1071984265669754916) (lf 1302559)) (node (lf 1597507) (lf 17046683688) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 123158993305676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 7305658327697637818380) (lf 3244331) (lf 3244331))) (node (node (lf 94569074278532) (lf 1008889885857579032) (lf 936856486981271620) (lf 94569074278532)) (node (lf 1646665) (lf 981886979388424244) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 139653681234026) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178841) (lf 7674584206371291693076) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 999900282278887444) (lf 1335429)) (node (lf 1035923583015338118) (lf 9150503878454858579992) (lf 8191246189211708604484) (lf 1035923583015338118)) (node (lf 127557309112516) (lf 1117004865827602484) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407411962027) (lf 909818392046288934) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 9060024348) (lf 6125039693076896153626) (lf 139275)) (node (lf 11879702695) (lf 1053947873035026460) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 14630469686) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 101165807435784) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 119852807667723) (lf 909828290536620064) (lf 1253401)) (node (lf 104466155454618) (lf 442408) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 8634058116775067467840) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1035951068658057312) (lf 7453367402570055188518) (lf 53328528777241)) (node (lf 55530505183301) (lf 7822257251347178405932) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 8486529211176512684116) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 1044946173620207628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 8781587009179482718228) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 126454038577176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 1117015860944044084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 738667307118723080) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 128652189450268) (lf 6272640667264605274138) (lf 1695903)) (node (lf 11215841098488869093392) (lf 1026940568519524380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159329751240) (lf 16643981366) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007723) (lf 792724797103849480) (lf 1007723) (lf 1007723))) (node (node (lf 12349284500) (lf 954868679756480523) (lf 1044949473497317408) (lf 12349284500)) (node (lf 96114251527134608856825886) (lf 1008918473160097832) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843419) (lf 112163608428616) (lf 1843419) (lf 1843419)) (node (lf 3326235) (lf 882782497342144524) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 15704342539) (lf 7453376411968333201450) (lf 1335331)) (node (lf 125907571875973) (lf 8265123224305089069100) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 9371981937213971415130) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 6272586620770541846548) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3441021) (lf 999887084514967574) (lf 581639)) (node (lf 24741897609229) (lf 136347495235612) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 12482723894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696787118) (lf 855765297221763080) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5570207763) (lf 123154631229480) (lf 7453367395972985421850) (lf 5570207763)) (node (lf 12550824083) (lf 17046683676) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 8412670162993851039802) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 936845484885409800) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981871590588432522) (lf 1008918476045942860) (lf 7453277329477995986980) (lf 981871590588432522)) (node (lf 175926223028272) (lf 1026943867054456872) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 128656283091016) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 828750301761896460) (lf 3162407) (lf 3162407))) (node (node (lf 29139809902627) (lf 1116976278524887064) (lf 1044943977012838448) (lf 29139809902627)) (node (lf 12027736542807803314182) (lf 109955995058228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726957799) (lf 139653010145376) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342667) (lf 7231844334202947633172) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1269899) (lf 83571943833624) (lf 909820588183601174) (lf 1269899)) (node (lf 792728653582860428) (lf 426012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1144024264971190326) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 108856348950536) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 116557561364532) (lf 7674584212968361459744) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 105557411659816) (lf 16644571321) (lf 16644571321)) (node (lf 135254830104774) (lf 9371972912422530613306) (lf 135254830104774) (lf 135254830104774)) (node (lf 3383707) (lf 1071964470836232200) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 828759099599880230) (lf 6375612447)) (node (lf 13356277955) (lf 1008900880973856812) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 9150611993433217990732) (lf 15101321377) (lf 15101321377)) (node (lf 3375405) (lf 7453250294686092181516) (lf 3375405) (lf 3375405))) (node (node (lf 1026915284114751620) (lf 918817891968008216) (lf 127556637884486) (lf 1026915284114751620)) (node (lf 5436416071) (lf 1144016568389681204) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 666609718516678668) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 828753600833699860) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 7674593213570546450452) (lf 548869)) (node (lf 56628540153895) (lf 10200989720) (lf 127558248497246) (lf 56628540153895)) (node (lf 4899512329) (lf 12885426228) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542600) (lf 101165002874900) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 900803497418096664) (lf 909831583300042774) (lf 42333143965709)) (node (lf 3288719403) (lf 123151745204252) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1117004865827602486) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 738675003700232200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 116558434312338) (lf 1105972) (lf 7453232291282698944544) (lf 116558434312338)) (node (lf 34638576050203) (lf 426024) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704851481) (lf 139650460008506) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 936859778536783880) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 882806693175001126) (lf 6375596055)) (node (lf 14161600707) (lf 864785690750533676) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150639015030982262860) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 855785093665898508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7453367392674450538516) (lf 1204363)) (node (lf 1333091880732508196) (lf 9150539907251877609496) (lf 1044946177512521798) (lf 1333091880732508196)) (node (lf 99739700883462732043010058) (lf 1035944469373550644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857655943338) (lf 909823889604427824) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385031) (lf 9328574492) (lf 7305631313796454940698) (lf 385031)) (node (lf 16040452267) (lf 1008918473160097820) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 1117015860944044086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 127554086502408) (lf 2089207) (lf 2089207))) (node (node (lf 2214797335) (lf 125353654517814) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 35738356244535) (lf 1053944574500093992) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388194831515674) (lf 9371954901322555981888) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 1117015861950873696) (lf 7674755353052736733222) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 7527172396562072010796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 126458065109076) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 720657306387398676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 738675003700232214) (lf 10000375941)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 1144040757645852724) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 909804095508938760) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 139646432673803) (lf 6494019610548032061466) (lf 3288473613)) (node (lf 105564995961004) (lf 15033171996) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 8412580091001303466042) (lf 5704933395) (lf 5704933395)) (node (lf 208915397509228) (lf 909818389160312840) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 50029859676187) (lf 918844284475113544) (lf 7453232293481722200100) (lf 50029859676187)) (node (lf 140200686117039) (lf 981901273039798312) (lf 140200686117039) (lf 140200686117039)) (node (lf 1745101) (lf 9150539933640156676168) (lf 1745101) (lf 1745101)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 16643981323) (lf 8781559999676346351658) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 123156845821996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127558718357668) (lf 139652607492186) (lf 127558718357668) (lf 127558718357668)) (node (lf 3227973) (lf 7305604288900155785236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 882795691481792534) (lf 79790579942186610048679940)) (node (lf 59926672416781) (lf 954857684640038940) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 1008911876090232886) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 999880487445102600) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1138728) (lf 1044946174559731738) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 900814488306286632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916741) (lf 8265123232001670463546) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 114361557975048) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 7305766427282834440228) (lf 18143888236557)) (node (lf 106115691389089) (lf 15301640232) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587355) (lf 116561923440716) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 7674566187574735667212) (lf 3326247) (lf 3326247))) (node (node (lf 55528894308389) (lf 1026904284635398168) (lf 1044949474571059248) (lf 55528894308389)) (node (lf 127007083520195) (lf 126450682740788) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 136354743648356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 6125057704176870785044) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 7453250299084138692628) (lf 286739)) (node (lf 88859811120685952419553286) (lf 8265042148516679974936) (lf 7674737351848366751806) (lf 88859811120685952419553286)) (node (lf 128107132035271) (lf 954873077803057204) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930565173323) (lf 792723702625468452) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81000833945388945089052676) (lf 1008889888475185176) (lf 909835981346619414) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 136347495350300) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 14227767350) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 882790193923571720) (lf 958517) (lf 958517))) (node (node (lf 30238247673875) (lf 139646432870411) (lf 7305676353091263610912) (lf 30238247673875)) (node (lf 11585104751532957843482) (lf 105557411676200) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967193) (lf 9371846814931498893376) (lf 8120967193) (lf 8120967193)) (node (lf 3244301) (lf 999913472794427400) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 14630871130) (lf 999900283486847014) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 981879282806997036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024035) (lf 8412697198885266473044) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 127555697999884) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7674737328758622568468) (lf 1597587)) (node (lf 1400875) (lf 8412724187497681911832) (lf 1044949476315889738) (lf 1400875)) (node (lf 129206509478091) (lf 1008926169741606964) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 114361558327376) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 116557292929052) (lf 6272631660065350516762) (lf 1302667)) (node (lf 8781505959783715651750) (lf 13690830876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 15301640246) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456441) (lf 101166075904008) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677893641) (lf 442379) (lf 7674728328156437577760) (lf 1677893641)) (node (lf 69823350956087) (lf 12885426216) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698569883) (lf 9371972915721065496640) (lf 14698569883) (lf 14698569883)) (node (lf 3293463) (lf 8191020978444014092300) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454623) (lf 15301640199) (lf 1071984265803972646) (lf 123708011454623)) (node (lf 117111478853827) (lf 8265060173910305767468) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382426148) (lf 9372062998708729348180) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244351) (lf 792714901499068436) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 909811792090447894) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 102258474024988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 17046683700) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 693635708220506120) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 109960223064104) (lf 7453277323980437848090) (lf 5435957257)) (node (lf 3691421747) (lf 15301640220) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 9371846811632964010042) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 855777391849848840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 13422362631) (lf 7305676355290286866468) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 14227767336) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701915) (lf 8634085142770878251080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 7231817308207136849932) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 774702701744455704) (lf 7453340386469849055280) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 9371972904725949218860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 125359358771296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 8781343814799604269076) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 792724797103849494) (lf 79791760605869320014209030)) (node (lf 11068532859376786292748) (lf 1116987273641295900) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1144019866924613686) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 90162369576968) (lf 1007699) (lf 1007699))) (node (node (lf 29139004465171) (lf 9060139060) (lf 6272631663363885400096) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 1026915279751708712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967005383) (lf 9150566947541339553850) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 936853181466918920) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635340) (lf 1008922874092453972) (lf 7674737337554715590692) (lf 1279039888305635340)) (node (lf 106115624272032) (lf 15704342568) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 9150566957436944203852) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 7453223273088327909388) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 8043555118842196099096) (lf 127556101013566) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 864793387331960884) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 136354877866086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 7010501419716539875348) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 891813891221798932) (lf 1106053)) (node (lf 1035923583015338118) (lf 8412634115505134338072) (lf 8191291221909447508030) (lf 1035923583015338118)) (node (lf 1044949476249747652) (lf 1008918473160097844) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133265261412394) (lf 127554355683364) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112159649513604) (lf 1116976279532273688) (lf 999913472794427414) (lf 112159649513604)) (node (lf 7449468967) (lf 12482723868) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1026940568519524406) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 747685501624123400) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 116557292929078) (lf 1044931881311010848) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 125351036895272) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549304248956157976) (lf 8634031095177303195712) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1144034161448697946) (lf 7674701309857208188966) (lf 1318945)) (node (lf 55530505150531) (lf 1116987273641377836) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 8634085149367948017748) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 7674737324360576057356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3244399) (lf 8781559987581718446100) (lf 872488965)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 1117012562409111604) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 666609712007053320) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433735) (lf 119856096296988) (lf 7305649328194964455450) (lf 1433735)) (node (lf 35737416605737) (lf 14227767324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 1144040757645852726) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905708339384) (lf 936838887815544840) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 101165808427156) (lf 954865384912748602) (lf 1044943975939096608) (lf 101165808427156)) (node (lf 69823216705567) (lf 1117002666804314152) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245001371) (lf 139650862661696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 738667307118805004) (lf 3195163) (lf 3195163))) (node (node (lf 123158188531870) (lf 15436144742) (lf 127555698245674) (lf 123158188531870)) (node (lf 125907840344261) (lf 8412670155297269645356) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425541) (lf 125358956118106) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 909808493555531796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3375485) (lf 891800691847462934) (lf 73735)) (node (lf 26941055131685) (lf 125351036780572) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531337228) (lf 954865381221548086) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144045712696983758) (lf 765693303332175880) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 116557561364520) (lf 127555698114586) (lf 1204243)) (node (lf 3691405347) (lf 15704342556) (lf 3691405347) (lf 3691405347)) (node (lf 1728659) (lf 9150503897146556252218) (lf 1728659) (lf 1728659)) (node (lf 140203773386943) (lf 882802288551657480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073901723) (lf 954875280517398604) (lf 7010555471708161441828) (lf 120409073901723)) (node (lf 1144019321196232862) (lf 1053962166686400552) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357932668928030) (lf 125357748158536) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195173) (lf 6051252709085342334988) (lf 3195173) (lf 3195173))) (node (node (lf 15235113123) (lf 1026904284635299864) (lf 7674728336952530599984) (lf 15235113123)) (node (lf 56630151028807) (lf 139649520484396) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 9150621011627589025888) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162443) (lf 6493974571253223391252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 83571943637016) (lf 936839987327189014) (lf 352267)) (node (lf 95119232770189) (lf 116553870114844) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1008916274136809526) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 12348211208) (lf 679987) (lf 679987))) (node (node (lf 29139004465157) (lf 112159514787892) (lf 7231862355198526914592) (lf 29139004465157)) (node (lf 11437512784544503480342) (lf 1144008871808172072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16510599378) (lf 8634103149472806371386) (lf 16510599378) (lf 16510599378)) (node (lf 3449251) (lf 936856480001851400) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 1053958870366240852) (lf 6494019617145101828134) (lf 2214846491)) (node (lf 4765294659) (lf 94561624293420) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 9150593979034708475980) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 7453232280287582666764) (lf 3260715) (lf 3260715))) (node (node (lf 125355869642914) (lf 1026904284635496472) (lf 127556503666756) (lf 125355869642914)) (node (lf 44535120453701) (lf 1053944574500094004) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 9372063010803357253738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227993) (lf 8781388850795878055956) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1071957876316946452) (lf 1597573)) (node (lf 26940786663461) (lf 8043735262827291246616) (lf 1044943978355015748) (lf 26940786663461)) (node (lf 1663051) (lf 1144026463994478644) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 909818392448942118) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 9328459804) (lf 6272613645666841002010) (lf 253969)) (node (lf 12819243183) (lf 12885426204) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1026943867054456886) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 882793492458504200) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768341) (lf 119856096297014) (lf 936849888300892192) (lf 18143619768341)) (node (lf 104466155389082) (lf 136347495350312) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 119859653066816) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732817) (lf 1053965467436007520) (lf 7674728331454972461094) (lf 35736342732817)) (node (lf 55531042054213) (lf 8043618180232095678508) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 8634103163766457532500) (lf 15772442819) (lf 15772442819)) (node (lf 3473719) (lf 8191291194421656813580) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1044957169273520148) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 9371981900930087698456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 15301640244) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291503) (lf 765688905285599240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 1105948) (lf 828753601236353050) (lf 1695919)) (node (lf 11215908654132681310224) (lf 14630469660) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159329734856) (lf 17046683702) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007707) (lf 101166210138120) (lf 1007707) (lf 1007707))) (node (node (lf 12349341849) (lf 1008911876090232843) (lf 1044957170078826528) (lf 12349341849)) (node (lf 96114251527134608588390430) (lf 1026932871938015272) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1794261) (lf 8265096218100487585864) (lf 1794261) (lf 1794261)) (node (lf 3375389) (lf 909804095509020684) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 15704612970) (lf 7674737340853250474026) (lf 2617548835)) (node (lf 125908377247941) (lf 8634058105779951190060) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603460) (lf 128657491050586) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522881) (lf 6493947549655459119124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3473789) (lf 747687700647411734) (lf 1368199)) (node (lf 59926403964965) (lf 94561490010140) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980293) (lf 1116994970222805046) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712428351662) (lf 882786895388639240) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812127763) (lf 126453166161960) (lf 1044942876024799258) (lf 1812127763)) (node (lf 102266595197074) (lf 94561490010152) (lf 102266595197074) (lf 102266595197074)) (node (lf 5704933397) (lf 8486457139288823463994) (lf 5704933397) (lf 5704933397)) (node (lf 140203706269886) (lf 104465953177608) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 981886983952621706) (lf 1026932874555457612) (lf 7674638258362913259556) (lf 981886983952621706)) (node (lf 175926223028256) (lf 1053965465221333032) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 9371999941716876279880) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 7010483400919983849484) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338083) (lf 1143997876691763224) (lf 7674755358550294872112) (lf 29140078338083)) (node (lf 12027736546106405347334) (lf 112155286749236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777095) (lf 126459138850916) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 7305631310497920057364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 83572212269080) (lf 891809487940616214) (lf 1400971)) (node (lf 96768634470540) (lf 136347495333916) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 1008918473160097846) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 111055640641544) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 119852807651339) (lf 6494001599448057430048) (lf 117108257235091)) (node (lf 16644513944) (lf 112155286732840) (lf 16644513944) (lf 16644513944)) (node (lf 6510256201) (lf 126456320278586) (lf 6510256201) (lf 6510256201)) (node (lf 3178761) (lf 909835981346619400) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1144030862645379156) (lf 7305703377987562766374) (lf 2080595991)) (node (lf 13624713411) (lf 11543150636) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 9371972922318135263308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 7010555458514021908492) (lf 3457325) (lf 3457325))) (node (node (lf 125355869642884) (lf 981868287690719256) (lf 936859785516154954) (lf 125355869642884)) (node (lf 44535120453641) (lf 918839882200645684) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 666609718919331852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 7010510426915794632724) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be2999c35b057d4cae2ba84aaa5f3015c995880f0eca082c007800525f14cae02b87070e5e4cca107d32b041d1ec641c87b0a78302ec16453bf84aa0b0a9dec36b277709e416553b9a65a1ce2982c015015a4c143734779901e1de2984c07f26111f1e42287c6a76f072413f47d58f6a1f529dac36505914d169a280ac84ef012413b93b3839207d29d8c71701594ebe9b181a4a75b015c061808d00d24eae9b0870ea753037c0894239860e08e2972c05f25c94e9e03b8238a6f31a249bc53a5853e09ea9d1c2b706c54b16962876aa7430dac9c8539f86520d723d2c85b0f494e7602b80cb02f20694089939ba65a1d3a9ccc8390eed4e5e3f587b50e254e563bc880f0e214e4e13c82c2a7230a74164538f80f609e49a8538d90961eea378c6f10fd54e2e2b6849309f14e2640786eea70f09e416253858d5a4e0e363884910b621629c0c22726ff1e4c3b6c83f0ed94df609a8370a6f70fac27e52e5853a4b929bcc6930d594bee97d87748fff216c3ff52cd8a9613da3d1d2cd0f45212e426884a8e3b1c7405647ed90b61fb29bbc68f05a20b92949c77125260aea9a6c1c3269a4bb23dbc35d0f6e1e8a9bac2d105c54b6616a833506192196433886525b11c8e39188550e014dce34482d1061a1e8c43388470d594dc624580c0a6df06441ab535d8d1e0b449ae536d80b61c6c3b180ad0c7a08429b5c23b26d302b49828772a6cf214c3b85365908a1d829b1c74f26c32114381535580b6088c9aa535f80b20452993c059264d4d7617192c106194d6e43387a2a6b302f41ab53578d1e0b8c96b86aca6631dcc99882bca6ab00e4033470d90aa1c32926d2eb05791bf633c86c7249a2102368c6fd0da14d4e34486fd25b14bc633c92f110314d460248094a69f01dc02d81c326764d3611d875f269721543b9532ba6561d829a4c05b26754d1e0bb8167015a023c9a2c71510a61c2a991c0c704c60af237ac7d50de302b437a871e8dcb1d743b286e50de21bfc3e99322a6871c6405646eb815a1c5438c86e50dd61bfc3e79323a64601aa9a0c377015a0f6c38c933f908a1f3a99ec765101e1f4a99dc1c304194ce62e58a4786f60f8251eca3d148e18ec520533781be4ca299ac18d06ad4cce033800302254cc642a8786a65f020424280c0a6534ca4056532d908a1caa995c8450e314ca638d928902254c9e0568719264b1bac395811a8f171bc43c55323800e0f6a990c04903e94b9e03d92e6a63f214c393531d83ce2dfa97fc05925fd4c6e02c803b0196049498cc06725d302b497486fea62f0aa410ac05f04294c5641c873aa627102c1e4531182fe044a987c6e50e4e0452986c8530eb94c2e42a8736a613072412947cb90a61f2a983c0ad0e321bac3e783d8a60b215438b53038e96069a0afc07d02bd4c061ab829f06e54bfe06f92fd815a1c6497dc6eb0e560452396c72d10721d8a97cc11300ce4bde39388530dfd4bd63a692f390aa1c8a978c867108149e60409278a5df1bc43b241ff8eca02b4378871c83ef07dc00e81fea5db070c10552eb815a1e14974c8530e294b9e0238094a5cb071c10a52e3853e4982970c01f006207d291fc6cf0dfb219437e885790ae1b1a0b1c07d02c51e861e884f886a71a4c91f435186a602ec1a846fb8df61e82960d2c10f454b7e0e881d30d0d4b762ff86b0a5b7052c0b652d98d264b1a96bc8490f1f216c3c746f790961bdc3dd835ca5ab0ac41ae48138d8e15e44098858a5a749ec01947b78dfa1eda968c69b0da14b3e0d1835ea59b1bf43db835ea5971edc3ccc8670f31204e42d8812a59306841af52c78d761b423c8c79106be4b1637b87baa5872194960c8670f194afe172927d8d8e49f43c852bd859e081c17852bb8e861fbe42687ee8ffb1ff4433873e8e671a7c36d46f98df21cca95cc04d03f14ade40188170f514ad643387fca5670c7418f82db04a14ac63a192af909a1e42956c02d005e168a955c1d7054e0942954c2a5049d4a9e1d380150f86214c37152a58d360cbc17852a3803600bc1e352a183960724190529f863a0c8403f81c9054a094294ec34506394a6e2a181bb036a06341b6529981c6040a27dc38509f54a5e040848d070a110a94ac103005a07ea949c8530f091ade35186b6a52302f40da528f87fa3c12942d28509f14a3603086a907e54a2e3e8928990721cb2943c3f30bc717642f18686a50b063c353856ca50702cc05c8032a5031a2c2da927f8d8e207493ec84d10b949ee0e581cd0d0d49e62478442a4ef1a8c3585275892e0302939c67b0d0213da938c6a10d6d49be2a78578900f214c403526d816a06da935c69f0d6949a62bf9267891212f2932c2c924c702ec0db526186d60b2292fc4a50f96214c3f1525d8542197a27dc081091a10ea27ac4fb0cfa13d292dc18f0afa06d292ac08106fe495292cc48700c2102c1be83f2a4af063c2bf84890ad9495622c84850875494e363835d10b2216c3dc52518d7e1094317924f8a421b1c3fe924d90ce215a925c1cf049d185e35f862f084a185a924c6890d5a16bc424881b90b6206a923c6c70efe20fc42f52458d7e1094293524389660302920c6890d261aec2fc8639247f1ab43678847247b219c432523b81d20572268c4cf09a200ca91cc63116dd48de36082d5064e0c2a10ec1cf0546087291ac207044d) (ReplayFast.packedGroup 6 0x164089442780f2109a215c0790855023e039808e85cf1a3c17342e58d1e0b92174c68f05d1139634684e485c71a3c171423f80ee08fa216c07908591ab634486ac8d9b1aec366430b8d820c2a293c6bf0a4d148e35f852286231b04188430f8d820c3a186c6c106191b3e35d86ce8b6b1a2c2da45ad8d1616b22d7c68b0b5d20a642688288f3b21343ce476b909a1daa40ec84d103920d642d88408e83216c3a046e9908a1ba23fbc8450fed1d6642287588e4b2114392481790a64f3a371c8530dc51f5e42988348f83214c3eb47bf8f821efa3d5c7c10f551e5e3e087968f071f043c1476f8f821dba3a4c7c10e91205640b88149007205c40147f1902e1fc23f0c8170fc11d1e40b8746906720fc419482b907e20aa3efc83f0fbd207e41f881e8cf3219c33c41c590ce0712417c867105d209643388248f6b1ed441e48118f6a20423fdc7b50ff51fae3da87ea8f931ed43e4480f901e20ea3adc80f0eb5203641c880c8ff320e43fc475190721d42373c8550dcd1f1642a87c48eaf21543ab46c790c61b1a42cc8610d8d210642c86c68eab217c36346f390ba1b1a33cc8410cf107163aa81c4802b1bcc00a46ef8dde0052376c6ed00291ba637480148dcf1b9c00a46e38dc600529bac0cb00ae4eba9aac30703020a4419d533b80b6500a988c0df00b24c42976c17727514b763479374a5571a8496e52a98d461ad294cc07f25554a4e03f92a8a497013494c443b810210ea04cc07b013110f6040843c88830204220421980be086210bc05f042d086e02f821a84a701fc129424f80fe093a128c07f04a148ee03f924a87e701841f9409780f6025a04ac07b0129026e03d809a8ee301f491d415d80fa05720adc07d02b5058603e8160843b017c10e475da52608ea39ac22301a205dc0e180750512016c06d812b02ca00e49aa86ff10a61b8c39a875d0ee200549d4815126764bb411d858d09920c2434e825b0df94ebe9d78066a7d7398c0b48e46a75301d406d8165029d4e662cf8032a6a3119c25c534d8f261dfe41f877ea64b04ac0b293218e6e0692987c0cd26a94bee03d80970a8a06d28e7d1cf02ce059479551cf9eca05a47f04787851603441ad82ba8ee708ec3b988550f0e0aec1ac81b2a12b01dc0c083072852053a39bc0770ea21d3441c88550eee1cdc9f5508f86b20bea3b0c2fb22391cae0c0805b05da4ea208ac05925f502b699280ad232a473c86c91b91dda03340e1807504460a2408a47278b7a0f2238bc0df02fe1bfc429872727ad1c0e06f817f047b033402d930f26a90456a15807b04aa095c9a89168815b4c94056918122f63b1c8619075060e060406f8057051608f43ba88450e56045211ec077047e08f40de81c104aa4c848a340ada64a016c14a934d28460bb482790811cfe41f403a81810446033418381c3047e1dd43b9884510aa1c0c3b087170f0e08342e480ad212a423c9999058a11f03340c7908f06b206cc08e813526aa3eda847c0cd04460a5415d825525ce3edc0979354815b0334056941508fe424c8479259211600f4203806aa69b0a5402d93991d26433c866904f019a088c03b81c3030a4bb497c8761024221147e4877525ce095411d5325a85a4c949a6918122f63b1c86190751eee0a2c03b83070302037c12c823d0eea21143958057022b04a408a534d85da509c8275325a85a4d34a16807503024e648c0917b1d8e41d47bb828b060e015c06f8259264a08f29ccc18100ea016c14a93992366420418381c301be08fc992d3250ee94e6614a805b030201d49cc8307038608fc3ba88450e561d8497682231cfe037c08d5399852a060483e8ed304464e62a16d195239e43648dc8eed1f220a2403a81c30446033412c942ba66208ea9a6d0c31d26433c7a990cd00b60a54111807304b24d32a14c73b047d4e66066812925f11cee9cc873aa84f01d414a82ed210239fc83e8f3f0446033418381c304b24cc411f47b3901e1eca9e4c29500b606049e492ed0ec221143d75425a392088c7725423a316508617690828fbb1ed43ee538990a61cd23b2c01527121d92a0fc02f079950760e3941b85560852a0cc0310799505e1f584f88e3702b438d8839101a15529b4d369047d505606a84750159504e38d80aca823121c060540f891203029a2d3450121503615082c8a8170d6c0d247cf80ee4c9a38cc0ad0e3221143e793dea8131f2c37f46f580ae01e437a93e2a80f111425c539ba73606a2a02c37b27a5083e10780aca8070a3c97654018f9a1f6642a87d8a7ff01fc14d80c0887f020421f471580ae02b438a88530dfe01ac00281fea7fb0a7c1ab44438102110a9fdc7e309554fe602f829d01814fde20284a4a7eb4d8c0d453ef830201d49f753f3817e0b129f8c2ed25f14fbe06f93ed85da4c9a9f5c23f001e053a99cc0ad0e3221143e79338a7d300dc04853e7a6c21dd29f1c47100ae0dec9f153e580ae4f8e1ff83daa7b74f6c05653e18fc6129a9efc05707fe0f7a9eec2a70cb94f6e38c936100d51c7e38f80aca7b3095416253d780ae049408a53d581760b129e9c61108594f469b087e68dd7015c375539d824a4e729e7c71501594f3612a82bc83ff07fc106484390b6210c33c53cb80ae088401d8066a7930c1c19d53c7a6c21e229e2c05700d24c3e98786fea787049406582230512)) (q (ReplayFast.packedGroup 6 0x33415d87031eca09648d44e1f80ce00dc7c5477383864d9c3aec23f060a0d3a381c2bb0ec2033411881c3050e02b4381875d023a04d47c58259006e387a3aec1c3031a1d74a2c470385761d841188773023a40b412c8f2b0e063cfa816c1c3050e211411d85c90eea4d8481647738462070c3b080ad031a1d7415d94588ebb0334143807704b21dca15dc2bb0ec21d74896c12920b11d7615d87610462385487d8049019a0a1c82c817f01be1d7412a90590132037c0bf94612272119c896803d27c9518606f817f28b710249eb806e8ebb070c08a473b829e1cec11f42bb8ec2033411881c300ee02b40c682bb023a516ca3092e704aa06cc1ac875ca8c304bc80c545fa4f607f2a2dc11d28214ea69b0806aa5f712541be83f28577063406681c3050e4beca2d93a925ce095415d823b06b21dd49b0806f28a3515420491fea7534beca2d93a90092070c143901928be4c3a07dc0fb28a203f2a2dd3a9009203340e18287026a51843af92ef26961c1c11d930f00de516c12a84090132119c819546183860a1c9a485c9205a517e37f936728bb515c11d502d819a4c3c037945b08121004819925920594ea670a91631c2a04d47f9870320d54bee0c692fb2751516e066930f00ce00f481352fb80924bea9d4d41122c63856066828704ae50a2709c1c300b60a1c03b93a904ae3fcc7098e1501b64c3c01c86ff0e024c349b386e325e6082c9a4823f0b1a03ec07e869d0612514696e84c5288b19e43c653a9819a070c143942904763fcc3ba9361261d1d8611881c300ee02b4a22811d275251447b28259018e1d741ac8760a8a30474a2880c728b350447c55451823a070c03b8e4704b251429d4d3a91d45514e15686d8a75302b40c69445023a4ea473181231cfd51463ae835905f63b92a22d445018e391ca228ea3046202b4a29804928a2515e12a8094a8a302b4118809f03860a1c11d8775265a514477254558b0206daa28c18d27ee51447315453831a070ca298e6327ee3b92a29c2871d6a095c11d8775265a027ca28c0db289f4d7c73f544d8d4e1b62a22c231288a070c1438e4704b208ec3ba932d1cfe512e0bf80df26bd4fae72393eb1cc600fc046544983ea0734314533183860a1c12b9330a88b5114118544786fa10341e55445a64a50de12a82571d6a012404a5433a5124d7a9f4c6d7055a0d52992c1c323530a1c998519da4fe16ca70ec2ad018108c69f491071c3a3b1ca1b8ec701a208c47bb825902ce00dc04690750e1e037ca2242319d8e46a4112914701a20a1c024943304aa0adc1189005107a00b40858547013108c602b817700ee059406d8039264a0694118874f0e961b8c9b0872506ea01a407e83f5072a13748ce94418b7a0f2aa19d14720ea037ca1986ff2882001411d8775288b4cb442d5443881a4a1aa20d43d00d250fe20491a6a87b0124a1dc469012d50e642f924b020616e407286870d5e0bfa70ed3e9220e03447638e1d1eee09640b38037011a1c3c9b08067286f049483a42bb850e01dc15d875d0f1200149b08066a34305dc0b2803926e9387606882871c3a40140239075024a468412a8257228e1c5c033803d233a46a42de81f6a3430494a14914728661bfc033806f007a0fd42048401233a46a48d391a1286b16f4233837d079150ce06f9431a63e216aa17c467013150b61be83caa11f423c3ae542b8ef208eaa14c1c10076387e11d93e700cd387602b80d102ee387c70e828700ee059409580db0072019c37f87010e0a1c1c9c4881725e61d443c5815101fa069c261854d0a424ad442b825b0579509e02081c1272b02349ca823a822b045411d53e9815a4fa47bb8259018e3b1c01b918b2822047409a9075200a05fc06f8169011a1c3ca0ad32d26bd50461b382faa6634cc411d54058d8e1efc1af438387060e0434353e9815a3b1c9f48225228e462ca01c3670092063404b8545036d4fa68c58ec7019a02b40c693e9200a4fde09a93a8a7d34fa483a53ef8d4e157c36c53e98072036c0bf812127cb019c9ebc6ff27a74c7c9af53cf85e24f0e3cc878ca6db05a49b653af8ec64a2408d5311824a4c429d6c58109794ea602392fa8f5b08fc9a587aca6e74cb408d536d81b642529aed33d07b54d4e06f811aa64b05dc992475d850e1d729a2c073268907fe02d81fe841f016c10746d18d761b429a7c69726e54d1e14b936ca66703149a3528780c24a1a37ac4790de91b9602e86e4a63705e498d50958522425211cc07704714cae06793f6a5b311d499552d185164cca94ac07927a54a3e03c9404948f0a549f7486788f6291a431c6bb26a5218603993ac86a71aec1a9485f809a4a5242ec0612821216e0bc93d690ab05e49e1485388e64f92426c07327d12116147934e90831b049ae483f8d824b6241ec04d03e920ee35d92d090731024947406b80ae01aa033c05700cd01b602b806c80d3015c034406f80ae01ba30cc6bd0c31185635e86148c271af430945298d7e14a2292c6bf0a49148635f85208b631a2c2d845b38d1616ca0a7c075029d082e02d820a812301cc048423b80ee08ea0a8c07502a1054e03a815287bb01741ee43db80ba0f6a046c073011910a603c842887b301741ec43e180ba0f821efc05d07bd084602d8210841b016c106411b80b2046a08bc059022d046602c81188227) (q (ReplayFast.packedGroup 6 0x6040a7501187ea0dac16480bf27593e761b28f93853e0b227c0c34301813b6e14f8195281d1c0e0ca87028cbb197c32e8e2d8b3218a2714c177264108c61bb83d8815b02b411891c89c4f17241f94e238e1a1d32118c0ad046246d2705c38307951cd601b816726e9045624b81148e070ab493a42eb8b2618a212dc7250e1d08c605690d30462070c144825b04b202b438181671c423b9212dc0ad21a602b47c58703046202b4772825b0446070c023933084b738ac71687352031045636b9436815b02b4192811504b6460486791b31c4e38a47c0828f0386382c88a817702ce0314711915d1db60bac01b8e2104aa09840fb91e30b7a475420380691dff0314382875124a60692711c25d284d382e8d990cf1f023b6c06180371c164044840817f1c4604a477f4e23826a08848ae91e3009a50e2705c12f051e070c02d91e3210205a406d807502fe00dc06194150e1e4d0c047846f088a388c8ef8e0b0971388e20493c49c4300dc06193949c2705a406d80370186070c03a828f00b6019c37f8701261a4d9c37192f326764d2411d823f0d3a163412e830901f5096e08a82310512096c0688e13219a3d4c0e1825904761dd49b0904f1d26088c01b812500cd384e8168e131efa3884092907c9c4300dc0b38e211c46088c0bb80d126ea019c37f870127121c3404682670d8e1eac83e80df10aa48dc0a74e1585a20c2a709c2890386385401b8e129c2b088c0688f3f01be049470a8f6f23b200f47c98f9d0b7a07dc12a9324a3c3172430351d9824a5094033502da05a3b4a8d4c44f011d40b681681271cfd40b673f81c30512037c723825927a608ea709c0d102ce09649ca425b8462045412d90cd1ea6070c12c80c71d26088c8d4425b846204543818f7d1da6096c094907c84b73b4c11180c720fa00dc033823d8dfe4c7ca254231a18608c48bd4115815a08f48c090cf23663b6c02d81c304b64454175811523be384c110915d23c647648169080a3b3012401e91d508ce16f420883c9238700c40fd502d81be0bac0658177278a01d40bb80df05d6382c816915ca37b0b8c3c787b906b940b6203840123aa476402494349c270bac065817700ea384c8408eff81be4f92709c28f0386016c01a803d23aa119c04c8255047621143ba934b0b924d849d8925900de0f5c8ec42eb824a420208ac0cb02ee420414781c301be0bac110915d23c610249e2803d23aa16f40fb82550229383693d81fa85d7037ca2d425ba19e01d48d9818d06ce0bac840901102fe048401c945504b5382e207841123b247541bb935f13d34a2437642bb890e12da12dc28f00b601ec8ef80cf04b601a437f881723c211cc03091d884b710248ef423d815a096c8bd8ed300b60a2411180cd047a403c02382eb22220aeca1d91c08e2f4f5c9e542bba0fa43340bf807500f60aec09288170dfe518a175c18d27ed08f686680db20fa05fc090823c8577470c23980612379096e8f2871704b6087c111943d1d69096e38b91e503860a1c0568325057603447098e0b1c1a3a4c4f48fc9008e413c092885502f20bac816825504b6026423390dd007a019c37f936728ba08fa709c7170576479477f8e130262011c0bb9457205b03440e1805b050e01dc11d877526964d8499693b100ce01bc2378003007a0fd425c846710b6422a709c1311c260124816825528922dba15dc2bb260551761869431a6b6215aa12d4310dfd3c2601883c89c3b205c38f86ff0faa518238bd1e50386016c14380ad0e2e087c1118eb51d263c1c024870302ee035478447178e2e47940e182bb01a2509474989e91f92011c70e54258e2e0aec08e91e51dfe509402380491c25513e06f885aa84b03440e18e1da8ae46a215dc11d23ca0aec74990a91c2a04d485c902d0092515a38bd1e50386016c143807700f602b438b821f04463ad47498f0700921c0c0bb80d51c391c5e8f281c32606034438b8e9313d23f24023904f024a38548d490b904aa50924f4c1c3050e04ac9878e150dfe42e49b3804928b91c5e98191e51dfe1c5c02380491c2604ac0928fb68e2f04c438b89e9289e4c9238bce1501a245c4835871728c71024037546180d6001c1ec544f84aa5122709ce151c2605947f95303815a0aeca0890a8a3cb08c486151e188ea47940ca91e0a3cb11bc23b80c1055a47928e3c8172605470e23a91c7032a470a9f0c81727c1471e237847701820ab48e35437855a197a9f5c4e301f94c960689324a663515c847c0d123513c3695081f49dff02b41188703266205dc77f811d1cfe037c023945703860a1c08a4f0980f601dc70ece1d0e3a1de4a2e4eff815a08c438193310386011c0688077012a09548474e1d88de11d423984771e123bfc786819500c23872998d3eb023a03440e182871cc6036c9988eb5009251749e9c1770eea4cb4a274721a7a61c829f5d43727d5514ea29834ea86f04b473153eb83860a1c9f5943704755096a2489e8a7d703440bb805b050e01dc3bb934b262a1d449d88e6302ca036c97681a702a20694182854d06b20d4478486d70c4e27a2381c231015a0aec11187031d46088c0e193eb284a0d9ca2cc13505f54fae143945904761de438893eb018e391aa2cc2591c8d1c0e1118ea30e065092a01c13503651d8601181f48e07087c11194031d690aee11881c30ec2) (ReplayFast.packedGroup 6 0x4d94374806d26920dd41fa83d50b921c5c8fc4e218142033c2a68e1f86d6460238bc48707e515360e19213060e08fc3ba932d2009127e0c69402893b011ca1d43ad86d64f040d940fb815a03ec1d68f9d23690f4e2618520875b03ec8da80fb219a46e40c08737052a0f4c03a805b015a127c1109151238a4e3c7be854d0e2e0eb401b872925121c343829413011e01a4237844507ea127425c91c08e2f059c8ea91108a9b45449c78f7d219a403c06d8169075a00dc39492890e1a4bcc382808d011e03f40348255073607dc2de91ba893f43348dc8181052a4fc483e43d381f63b4a1d6c72b20f903ee39b80ad205a0eb414f91e5053e03ec0bb83d3236644721e9c0fb02ee05fc1e98221093e0a7c14781c306ca387c7b2854d0e2d387e1b280fb02ee05fc1e98221093e0a7c161825503860a3c79f8e351c4205a47db449f9c3e458c840911c87a703ec8ec83d31c5603ec0ba829f051e0da424f43d39c5603ec77f83d323b13bfe0bb8175053e0a3c9e586ff0ee60da488e4e2b81f605fc0ba829f051e0d943b986ff2796019c01b8f3f1c3f0d9414f939320d503ee14781c301f63e7470f8f8a9c4f10341f94e1f853e0b2414f8369223a059c9ec8e208e2f4efc710449f8ee61bfc70f40fb853e472407d8221093d03ee14787170dfe070c9b3823b04aa08fc3608e27223a4b9c80c8e2b01f5389e38b86ff051e070c9b3823b04aa0a7c1b282c28e2f0a7c9e5849f85920d949c3916287a742048b143ad893e43641d68185209d0eb6816849f015a1cdc82c90d907a642a481090e7044242e47a98037051e070c71380690dfe1c0438293670f8a1d4411d82550e2e05ac0458fc9009a20f40fb802d0b4a16f408590dd09ba0eb2713d02121ce088485c828f0386413c17691a7047609540fb85bd080e43721e9d0d921a63d4c01b828f03860dac8ea83d300d21bfc9b38eff04750f4e7a980371f92413c1fa828f038601dc02d82ed01b2044c394872f25121b9c977941306ea0f4c108846f1c4e438282cd0d9210e05ec8549059044242e49de90d2a0b3430c37f93cb20b1430e14781c3261a4d9c99d8333047d421e86c90212107088482cd38f2171408614793f1209d1d36353855f0db91d2e034873ba756023a2a6cf3f02ce416224fd0c3205a1cdc2a68221051e070c03b805b015a1cec24f9169242a47ac7c88037204244940b38e2104aa07dc2de920b0e2e1d3c3a6874b26c21c3440b8069011e11bc1fa8405088a12e4909502186d640840b48e211dff0954165449f815a1cdc816854d04421cec14781c300ee016c183823f0eea1ddc9a5877926c24cb43a893b10e221cac77f846f1e7e416401b8167034e01a4047856f093e0fd422284b721253bfe39b828f03860c1c11f8775265a1cac3bb87b1015a40b42a682210e7638cc8a38e35a8b2420a719cf3f26da3eda39dc73b1c274e3c8b4473b851e1cd60e18307047e1dd4996872b271e41aa38bc1a506b20b2a2a6d02d0e6e1c5c0564309a5960d7207dc28f038601dc02d80db00720594033873b0dfe1c04382830927124c3437192f30ea2054499d93490b1a069c264869d0a9a03ea38bc28f03861c5c8438307047e1dd49b093cb00ce41ac01b91e28e2f430c14781c305624be41768e331c6a384c89287171f2200dc0b380671c42098477f4717851e430c97c82ed01be1c5c8b487352775384e14790c325f20bb48f580df0e2e45a471a8e330e6a4eec7c88e1320435164810473586b20a3c0e191a1210e0c1c9e4823f28421dd41b5936120b24f2c39a906b23c74e3c79f51a186b20a3c97c82ed23d60dac89291a120421cd47c892e704aa09e4a149168a05b02b48f1902ca49f193c36c51e585920d9486951e39f3a3b928efc5930b7d47660bb817f20b11d7614781c300ee016c38e87790eb940b68168e92a34f1dd49968118a32b4494183823f0eea4cb43959058a2f70a8416150cf85420b12861c18102fe421a816c737051e070c7768307047e1dd4996872b1cfd404690990058e56424a7bbc307047e3cfc3ba932d0e551cde05690cf0e6d38a614993428e6f3b1c8088f77018600dc8bd90c3015a465414883070302401481687370e161bfc046808f00d2095422283f50812469c8ec91071c52069c1ac856f058602fc25b51d99d8e45ec8ca829120223ddc0619005006e430c81686ff00d21c2c047808d04aa10248d383f5088a060402b8075015a12e405f846f0586504c3d89146a00b430c8088f77015a059c0b49107200a462c8eac36b026a06cc05d9260a2bb15fc0db514786b20daca119354a02302b480890cf853e4ed48c55011a2ba45ec8619195219e430c8bd9011220e4654148915d1d8e032c1838e2906b205dc39b81a7205a1bfc056807500d247549dd9146a3ab0fd42b78057038208fc9a593b108de127c25e91a6a3930a7c8d9c36905914576056918b1f3a02b48619011220e05948028047012a0954763938f228e45ec0e09195052208e43ba932d22b9404676380ad231645ec861836b2302469c067901125c64652808d38f228e07041488307047e1dd49b09010a30316049325011a71e451c01d8069202250fa8aed44f20e944560ca834e8a9b015c40b94290a9a097c92750cf8006001484a502d860e0a449c49367205a003c11f508186d20a7c9c9502d860e)))) (q (q (ReplayFast.packedGroup 6 0x51b405880af06ae52144d5489b816202bc281946d06ae226ca42c3351ebd1fce3cb87f2a90701ec03f807d1e8642bc12c90b0a863006401481f4a08f42b41769046a08b50c41768fa5208a05ac79a5481859209f22ebc5d70d0d51fe0a5898ea86301ec03e909d1f7605ac7a24e098d8201fc03e83111c1250c2a3ec2f92551427e3aa881f0b593ef603d807f00fa3d1c84f816b1f7951ee4198614a8f3020403e90a90aee43924cbc997066a247aa3bc0b100fe01ec164827ea8eb01fc03d828128e70064a38c02903f551be4b082eb12bd26260a58988a8db020403e84d30ace14eaa24c6c1106950d636094349f8726d431689be9ebf01ec03e8fc328923f6c0b48f5ea1471e943cd4fc39f86428aa27c797289d51ae45c8501116551a637d8850a8bb009c00c810aa8b71a2436085011166052ca2e492b810201fc318863528b624aaa33c2d1257d218e2a5833510c551962a78522a8c300dc03493ab1099516e1758926a8b325ac2808984a8af25dc280899e9eab05ac0b28f54a8ab1afc41a5451903620d433685aea89f21443564fc39f8605ac7a6544982ca059c792543f80960262a1cc68f0f1e20d413482e8a86b18c4119885726b60c2aa14c1d503ae1a1aa13c077050e1c72a11c1c7042d508623c837b07c2500421646e380b606fc3714e2786fa389aa01c36b05854fde23e837b0b960f829f5c43d0a82110a9f3c07908f6205a9ecc29503124d0a9ebc0c701a238ea9e9c12902314f262b88556a26315c42bb9130a78b064418b815aa77b1a6436753bb831a03029ccc36b05954e560c780c0a7270a6c1625375890e12e29b7c29b04e64db60e4824ea6d3063414f8369069d219643288469c1701447055355a42a030403e8320a66311242238f269c6b38d41ec532582523c52990c6a305f61ad2981c06109e90bde24a86d885df0bbc33582f6a5fb17b410b414f82fe037c0a752f9853e0d3a973d3ab01194b8e02293eaa42b01fc15280c0a427189494b4723880e138c3918068a417036406f8f168e471c8c07e51f981ce058a8f2c67f0d0a13dc1b3818d23c715f40db51d980b24bf28ead3e7274d471612c91c183864e9a8ddc0510b7a07ea8dcc17f282a1ce40a751b3838209749d351a7850e070412b823a879f12341e751a183220c5c152834ea32b0c5c9495181a55e1eea8b8c49724b945a61039184a2c7161c2d75151904a2062083c10d0036041a8a3c60124ed44b63468754a24b0be435a43cf870a0fca1e2c3c5003e0f3a888c37f078d439e167879705c543863f88858861f0ca418750dd8772436e26684eca1b30b3c19782f287031a042e085bf00a20e041e350d3877e1712866c7a7255e4dda861c249064142562c98622a1130ee42df50878a9e1492841c5970b2a00ca840d38d06bd41f6156865aa0eb03e40b8506b8d4e1b7282cc32506bd41469ad873ea09f0924312504d90ae0b449ad8310a05b159c36e502184920c6a808c2d10621403e03a8073200b06840b74fe18986149a7dbc2a5062e4dba7c8c05b0fa64cfc9779343001608327c1c07b01813df600d81f49c470694711808c9eef012c04b4eff809a07ea776ceff02fe3bb277fceff209a061c86d4eff830a06040c490509ddb060c0c090889dcb033c06180cd1f053b4e1ed940900d53b1e0c7940e90cf0164433928b02351c2e98f870a9d2705ac0464e7f8b32188a71ad40900d138ce29a87709c571a9c36d4e21830a0bb40894e1f81c21cae0c5815a815b0324021844f0121027604e80ad20fa04a4769449f831e127a1d6c369036502b6056809d0e560eb2709c5a127311eb62f385eb0d0d1cae098912c893f0a8406040ad875a02740568129209d02b6056809d093e1cac9e08777823a06ca395c28f03860da439547378b461a1a395c36b0e5647aa39ac0bb03650eb624f809d015a0eb47518ee51d261cdc39a8e7e8e6f3e74776473583860a3c183823f0eee1ec406f82ed212a066c9aa472b860e1eb48a343ad815a0274772811d07590e1e1c483870d0d15363ea83d8893f0274763812920e903ee03b8291060e4da204ec0ad0e6e03ec050809d1da6032c06191111efa433424f938f22a1127e8e48221037e46e483e82ed0e561cb4105409d81f6027c0508737015a40b406580cf0186027485490e51ea6127c24e8fc8893f420c03d8039093e0a7c1b4818d10ba1dcc87086ff080201b224fd0d9209e0bb406c933b0e5a044a04ec0fb205a030c06580a10e6e02b404e8f65093e15347c88f8b031a0da4a01454d83863dda24fc49f23923e4224fc1c3060e08fc3ba932d0e5638ca04ec0fb205a033c06580a10e6e02b404e8e130e6a153414f8369031a4b9c24f877304f2458c37f803b28a201b2709c2211c264b9c13c91631c3e45c239ac09d01f640b406780cb0e6e070c05080ad232a070c973825504761dd499693652676404439a942323d51cd61b581350b0206ea04ec0fb205a02b439a809c9c274e3c87d4735819647242a6cf9d2239027607d902d019e032c39b81c3013a028402d80ad0a9a44947f09139060e036c01c823f0eea4d849b286e9271e0dd487d822100da4d241fa83d50b921c5c899454da05a1cdc07d80a1015a153411087351c25153607d902d019e02740508737015a1534710901901b600e48f581c300b60c1c11f877526c2) (ReplayFast.packedGroup 6 0x1b1c3d5830d05da085485f4071826623b4038808100fe0ccc29e8545013a08cc04288b704de22b2042c2d50d1208cc31886c1286a1b1c70483250f0602147a4409d91da01c409983330a8a14f416a86970d121b0404e808100fe04ec45988b7117a130c31485850df9027616a86c100f601f404e896111160cc204ec6970d1202c4040807b00fe00a403e86290b0a166410b809d10c618dc04586fd1e96147c4c74863910a255c37e84c312b10cce16a86970d121b04040807f117225bc1998541130a130c0a58863133e0bac314899b0b0a18d437e486385aa18c44794333826622e44ae808b12de020403d802b003201fc03e8f7b1e9608cc4c482eb13360f341d18f8884df10948da407180e2230a09dc08100fe18c431a88bd05d622ea038c8ed0d121b04099850100e224ac48d86c70a7e1d2448f814b0a1e220c2a38915011605c40b780ed032e04ea038c5010ade23b434486c102660b5403886350d8e1eac137887910c651640a5945b107e0c94199898290c7020403e946d09a6260c431853a90f304cc47685010d121b0403886350d8e1eac16a8879061a052c45448798a7e51fc09988ed0a0209bc03883250a7e15bc05980b1015e020403f84cd066615b427b92730d52197c315433391da0b5431a8e090b4a02c403d8019005201f435386db0c92085c0fc88fc84df1a2403882d50ade09bc29f88790d8218d442b882f05aa08cc2c494351c121854192814b0c7238ac4cb426f8d8218d4363878312ee08cca1a8e09064a052c4b5854112ae02161b6808b056209ba038c56f0d121b04040807b00e201fc03e891110b22054287808510f20bac4b8853f130e151c0a5895f0663022c7a5408585aa08cca1a90c920f63dec8da8333066202140b392ff08e211ec2bc487980f601f4a2b853f1116151c43c8f4a9223020403f86370c6222144da82eb0a8e25da466c6390d9d226e7ec8fc102ce3c8a099c133127623b446e80b1005208541b58365010201fc498889b119a0bac4df88c30166517429f898f0296150c2a384bb134a25942129478919b0d941b5889b00f601fc0148eff0501226e46188cd1ebe0c1c44d48dd80f601fc13f48d98b5e235e40f879291a70b3c07882e491970b3c1724133826624ea453c6a9282d227e407871c90f3022c4b046d79fa2059c78d41338266272403d807f00fa1b5c43c889f114e2334a2e853f0a8e2364469814b01163d1a453c89f06d60d9c465814b11b214fc29e88d70a02237243cc02904aa00640fa88a7016200a410a825500fe450443c8911229521e603e807f215e02c4014821506ca500c43c48a7816200a410a825500fe24dc4538ebb044a0b148bb48a7816201ec03f82211efe39cc71f836528063b3c74c82ed02ce229a49bc255016201ec03f807d126e3d1a488c2231d551b5e0588255058a1b5a47ec8fd04ba411c85948fd9e6a3d141768f4c913701ec03e90451ebd1b5e1198133139202c40148255015e020400c807f11fa0dc41ab86d712223da4a4146d791fa0dc41198255010201fc03e94311312189c31486d70d0214ec44d8f490a8e151474549298d2e1a544944e8ba8b2052ca354989911614fc29e945691fb095403d801900520d9c4c483071ed607d447e498984aa00640148988919702c4014821500fe01f482490bd218e432c74582ed11953dfe110821f1d99232e11188ca9ed7097412b8f7e9ed307e417589be9eb749f496e48a98a7e263a43cc8791152229a7a4c8ad029625624d5c8490f1e4b724c4c91103ea520a49bc263058a431a488c07b00fa097412b8f4891fb3dac12c915691e708cc70448f18b1216ba466c07f1f7a23340b381691fa923367de807b00fe3c7c0b28f5a915301ec03f8f6902ce43ba44dc98f118601ec03f807d0296022ca418f4904ae3d1a445c98911792216040807f0c6218d4a37487f884a184a43cd14d20c20bb48a046f982523ea2099c029004e0b7c17c8133004e006408180b30056133435190db09f2510c3584133804e0be400c810300f601fc03e86f90266244444188a711e20b4417287950e8e21e444d88a7015e065c0da816d029614f448f487993563e941b38fb28df31be443c887f01f2222a43cc0f301e223f237cc879114a03d445941338266009c17c8019020602c40148215015e24dc45986f9036a14f47d646f991ae0be4445807b00fa3e9409386f88267009c17c8019020602c40148215110a22a443c889f02661be4098888d824e393237ccfd31ca23e9c17682231fb60d947eb413385aa229417287950df20be443c80270032040c03f807d032e0d9c09981292909221601382f90032040c0588029042a223444288f3119a0b3c17287950df2521c0cb836b06ce04cca44c1291f56088c7d74133826639741768e54a90f01ec03e8fa51137049c0948e50911b009c17c8019020602c40148215015e01ec03e889b111a3eb40da8fa5290e052c2818984a90f01f40948e4e9f4b3e9478a81671f4d3eb60588029042a0be444686a3016600ac3588fad0e9a4fbc2af836709ea160c2ef840f07e53eb605880af00fe01f41ab8fad290b26ac7d94fad80fa52141768fad132d52160948e5c9f5b052c7dd49ab9f5a0c1c7d2488d85aa01f443f888d05ca052c3c68fa51f764d6c176830c91370be40138019020602bc29e81b51136)) (q (ReplayFast.packedGroup 6 0x39ce204922a9ccf399c0308e611ce610248174e7380c2399c730903107ea432c203902500c239847da81290afe04e47ef8025002e150c2ac83c7211a119c7e38e731e51399e2008e669ce7059c43b4e679cb6399c73988db0d461ac41fe83f9250639948ab8e5e9ce7444473392bb237a0fd473991b4a37b46f409c52bb9cb60ff41fc8e651cd2397c9419157111e14444d3515787ea015401280170ab2150c8de9255214e0f1c7288e631ca61114233908d00f211e471b91571c9d4a0e02f8e55016e0a541448e5d276a39628dec57f236b0ff473251118ade44428bfc7930eda08a28bbc5910b81455e0209332a29b1a0433d84f8a297182c30485910b8945062c385aca22f0a549f8511191b6142c4e2510b8d523f522fbc78f05d117ce2fb867b0be543be1fd91f4a1970fd473950a7804a005ca204e8b8b7a3a2a12dc16b04b53d467a890a702d23d8a7a8c16b02ca3d42864c06120ae04847ef4e998d523a62863c6930d9942f6219862292cf128446d850b09fe259c2a3897ca1670dec21350af82fe4bfa846c0b50042057283dc6a71fa9412e3c782e29e7b079c96e4e399362394471b81671c9d26c64d88e3b02d23a124d8c16b02ca38e24cec1eb0c6a16d212dc08f04b603f24a6c9131dc5252e00980051da51ace34f86b292930ffc2029024924b39841fb8e5e922f267446a491387fe10148f848ef8dfe1f2c1ec48db91c6236c477849b00c2245c489841b0bfe2492490c2cf2379244e48b88ef016e018400b8023122607ec4a883fd08123acc10f82c91db1244e03089211072244c103894d0d423a62490c5fb1249245e47780b700c2017c01280171316248426e8949122e462417d86a30d623cf44a58577220a04d480184e323360f2c2de89b09e7b02dc00b80230c0207ec4d8c2c91f49245e24d86ab00c2245c20d8601016e0b2400b802303f63cf417d811d016e0b2423980cf1316017c71687f90a2e15dc4d8822524da43b24d8c05f24da43fa4a4c6a30d62252430089169293017c00b802303f63aa448381e713612486477849b016e018400b80231292106c30081fb05923cf435789209f5b1c143fc85149f4b018402f8ec51d774514112917e929323bc4c58fd91291262e030805f07fa102476248efa606236c47786a312433f544bc48ef8d46018427c88ef122f254427f89a091df1a8c7bf88e30d6223bc49085ff125a26dc2b389169243018402f8fad0c023b248d1840112a1245e34e84c10d1a241c4d8898b059e079c2c386bf288a0b8a477cebb122e23bc49084ff1faa25ca477c5fb11dd245e2e48207124213fc7ea89169d773aec477c017004607ec05b82c911de08841118fa522bd4126103892c9d7717ec3008eba91df02dc1648017004607ec4778eb71f4b3e94492c92d040e26da477c21f1dba3e9447781e7124a081c4d648ef91de081c481504791ae0b8a822d3c705793dfe05c80b500c23dfc2b64fdb844604bc7f54e759cea048c72c4fd98d463f5246dc6a325520be446d8fd89f5b02e47d64fd98042005c7ea8109112a3f5e02f8fd71ce204bc7d54fd780be04a40918e5491b71a8c35892a905f2236c7eac0611f7b133427c48db91b617fc7de888f111213fc4434fbd9f7a141c281894a9f7b25b4286894891b7220446d89210a0626764b98207122d248649082071339236e46d850311a93eb630084bc9f4b02e42ff84bc9e8f1f141d3488190f63d1c4404f7f89a613e27bdc1271ced3dae08f8e769ed33da4092812b1f613da67ec812120a93d7e9d782109eb70cbc41d8f4d86ba3d263df88709e8f081c4494f41816e0b22450c34506e121f6450887c9e7b017c75f917d044a450a79ac22304424552767c8cf1d77244c103894c9d33018402f85910be93a2e00b802303f539ce05c84bc9c5b1c143e883ff07b2001c0344e09851207fa372c6e5041926e61bb83f907b126960df899f852e08324cdd3a90fcd265e2388447084e0e9c3e3c7c70fb5263e94183f2931312541f949878b3218aa4c2d1170446442a4c1c46112ef0dfc21d45358a6a058a4b8d2df042925be28e815292d705fc9a9496180b2061c38e495f89aa0e3434349598a6e13ea4abc28f042124de0c2811a8ef708ec3bd87b50c81227e44f864092571a5c34a93ef126e14f49f786390d2e1a2464e892b0a8a321249bccb50c9232e2495c6650cce109431787551066184a400c833100122be0d8813890fb21dc44480f910f9228649588a101ea22ba495c0f301e223e248fc05f042e00a4060491b8ffa05ba48ac6a50db1244630386b091fb19d417348f38b1216b2476c18d242902162c88084918717042df8051222122f62c982430c4922ee31b808b08af1d543ef84569173153c29048b787620ef401948b382e64aec27248ad8036507a454c63503ca0adc138488b865e0d7a442c08100fe38b228fc93b0a3e01c2441c68f1eb521e675f918707f64622431c8230ede089a28fc93111ce26e4103807b00fe09fc140890b0562076c9c092dc866745e48c5861123250cc62c883eb0be909be37992af05c501c6038893a810b17f42df407180e202144e4426184c23d042238f3c84c31124225908c82770dec982409d80520852042c133255101c6498813311da01c446188a90d1202c403d807f005201f40a582d50d8243247a5904b04c2) (q (ReplayFast.packedGroup 6 0x184012801709ea0f5c1e387278a7e41ec2b6446580aa0fe41fe839508ca3bda1cace6700aa1c9c1ca43d78a8e236c4b684ff0a0a269a1cac12307f2036407683f500c204e427a888f0ab20e5474f817926be1ca4398932d0e1a1f543a783d70ead0e561ca908d10e9223e44788db0a16225a43ac9b110ed1d5e03084f507f203b41fa80b9016e017c86d8ec3111213fc447855f0eae224c2e5865f1df91d5e05c85c907c212e4003837b088a39f477a845d1c850f5e03084f507f20fd405a805f004a005c05183d71126442c354888909f213fc2828681034e225c2fa81650bf638cc1e58e8e8e4303448ec446587ea4eba1cac0b926a10e4e23284b8867705e4161c0d926bd04860c3935e80ab1c84030805505860fd443a934880ab0b0c39083f500c20cec02a840910ea476a02ac3950586399c390805508d60e4a02ac96701b2048406683f5016a018402f80550eae39cc4c591a5244e0a2498786ff263e3884908836722ba3d8c916498b804a005c22c92550ec314fc1e3475792ce0484066833b00720fd40308f751316088c98786ff0e024c7c38687571d163ed43b084091f2d1d860df8025002e1d84131844503de16941e44f758172009400b8f75096e150c1e34f759eea3a2c7d24f7588b2111409080cd0072019c37f8701263e1c347458f7505121d849348f948ec30184011808f012205a4a1a825504b21d8485b9195229d3e5603080551f323e547b1c18727cd259e03083f50812424443ac0b927591d86030906922ce0364710439585861c8403083950e4f432c2bf93028e23088c14494168dc7487c202922a872b1024203921a86770dac7a042c38e42399c030896722360e5488982c306760e4e00b809686770184234846b06750b0e030905701b2017c88280ed219200e41fa8055004a005c7b1807301860b0c371870f011a023c12a84450ec243e49e581bf0e021b9c979839301fa44ac26e83c68dc7018482b80d900be441407690c9265a38847ce9122867744ac2029134858701847b180c320ae036402f910501da432401c80b7016a00847a8815b060a1c448918185052a0bb471093f10e5e08843d990f906760d64161825504e61b8c8874711804202d40ad8305016e01841b293c5221e4efc371c05f00c244140e1828f018601cc1fa8055004a005c9d387750ef24d8437487112796213487c8445072644dc393912a872b399c030896720ae036402f910501da1c8486480b500424c3c14486ff26ce4c7c7109123072a1b8c7b18f51278a056c887830523891b8e733872112ce018407690c900be441498787070f160a2411180cd002e4f3404a439580c2415c06c80ed2192017c882930f0dfe1c04979870d019a00e41fa805501fa1374812913520e644ac1cd8395011e3a447b1910f04ee43e4371807910ea1174899507380c2009400b83c7088a119c0478f62a04b018406683f5004a005c24d840522ae0f1c222808f08d63d8a4b3c72100c24d4c871902512ce05e4204909092cf1c84733812b00c2017c4b391a32122476c06c91cc92cf1c84733812b019600e41fa806100be10144b381a70e9e4d8439280671f4a41fc98790732336429c8d2507f80c2474c8ee907f214f429c06c84dd01f94096a0f902492cf15bc4b35025a1c64d4c3908e6700c2017c8fd91a3212203647a0835906ca40949ce50e3a6a61c84733812b019602d4030805f0042005c0b58165283e468c8488f9721c605e404a815b04aa0c148d8938f04ea45bc8df93cb037e0a3c8ea51b1804202d40ad830500c2424402f91a323b646c4987822327e21bfc9079367278a47048df541f88121c828e6d425261d46c6030802105120a5414791cd278a46c27d2d41f00c23e9497fc22122b53a8606c94148ec3005c3b0472180c2399c3908ee29cfb05ac73e4e9180ee070c3734e7d818a023a390c06107ea02d401280170e42137427f84e30a0a3bcc1e38e7d0a8a06dc0da82f9134d39f60308e7d024603b405a802102723a844478e9125fe13d2390c0611cfa048ca2c87211c8a005c04b806108d211ac78084031de53a860308e7d024603b4750813902ca21da390c0611cfa03648468e9102fe1c84a2b545980c214fc27a855911b625b64b6850b12f9515e01f816901f94ebe01280170a864eba12dc03f018a096aa21ce9f1d4a0fdc750485585da2152a20c6a909f950d61318090a8071bc425453c78f2e0ba28f8d3c71dc6101c8f853c788020fe47704e679cce152c98152d78d5a4b5c17253ab819a088c144881723b21bfc0018066a693100420491faa36b101c90f4e67a80610047335111838607fa2dac8d70b69399e733911128060fd403091b5080e10249e3921aa36b399c88894030af646d28a2c28f26913dd6a0f80cd00c2017c8a28f750076098c42693ab00cd507e15882231f4946d61fa8061080e102490e91b52451505e0c293f0a807444473383f500c24d4ca018f0108064f1c779540387ea0ff41fc93c71ded21964329378a78f009400b84eb275f15141e353a99e0a0fe477d5381a6ca0832704c21f1c114d4e88893338af64c0a97fc55902b94aee34f86b0a507513c46551bd8c921b6a8dac025002e119427583c69e0f3c1c2258e48a2af44ac1ff912ea22344444d050318cd60b92812c2ed241d262e030805f1316468a7dac40922dd) (ReplayFast.packedGroup 6 0xa9c36d507f863641fc34352f581fa4bd40d35521868a1b72a8fc857256a4912a8ec37f0879546e16d85970d0d2f4e5e9862f0c622eca99bc059266d54666f9863117a93d367a686ceaa2f078c17155158c622f1aa89d46d065e3d32a88d27b03e95436347950c9b871aec35f8dc2aa1f078ca5c550d906a542e3dc8362aa130684a83d50302e5361613182e897a7361431b8bd2a9a70dfc22053d7899a4f5a8e2d1c529a548a66f0863517a5412e92488490cea412a910c66b208d3c3e910922907f63c3aa82c19d02d9540e34787430e924abc36395018ce20b92a7fc8d722c553f60f581e715d923f695788fca9f707ac87354f983d6079c57a54f786420c741528250a5ff068497f54f58d060c6aa79c04f079153c607688caa9df078c5ae4831906220a42e750e78d1e439aa76c32f24a51bde37b86ac92430cbc49054eb8c6a20d2a74c1eb03ce2b92a73c38b09e5539693f88f2a9bf1e5ca6f54e3832e160aa70c63b0d321b32a6fc66b05c553760d093e8a9b705a422a54d9811605caa6bc02d04a109be347826ea9ab078c5a554d3868a3ed2a68c1e715ed533e4128846a99b161c34e941ea9970b3c34e8678a9931a545f352d5864a4b52a63c8d705d14f160ed93c48a7314e434354c58d761b1aa61c08302e55306354937a93eb06840cd89f4a97f1a7c36c54bd8d2a1ab2a5dc1eb29730b3c17153c7a78e1b1aa5bc755106652d26e9c5011ba552d62c5863b0c25439e87386c6a967022c42c87e108a952c60248096a95f0684a0254ab865e5012410c82110461e5c3f894ab05cd52b6158827aa7d30cbc9f443618e921efc0d083210636050c192900506c2020c158827ea95719dc27254a98c5e18b46be54a78d2a4a0aa52c1db05c5528e0f39162a94319fc94e466f8f2a1e5c3f886c70cde1392826d04d09c9527e1c2848d08793ed67da86dca93b0c84a4dc31b03220572a4cc6bd0b1218b4a4bd27f0b5d5256049827ea9271644a48c6a90d0d523e35085f8942328446a68511145d2846285850f1421523605e8354a9171a9c34354879062207447954858d121a2c620514ba296171aa41c29b04a551fe16782e6a8f31354019546f85620d8aa36c69b065e1b3aa35c6970d59519e35485f8a8bb4b0470a545b8d8251663479466a8af1fc441054458d4a17e21c6c38d06fe16faa1ac1d70392170294ad29510d5509628085051aa1507e16794451195505e1db8084a7d31e4446551c5868a471290fc6bb243d40c641a86f310924abc81886aca7c303e49ecc1a102e5438687084e4a7af1a8c27953c995ae03e46d453c5a55e0ba29dcc78d05c54ebe31d8d5aa75b18ec6d3539d8bee212245cc4c311714d3e07c934ea71b00cc16e935389ae1a1a9a8c4d701d54d3e0d09333919646041b1530f81aa4f8297fc363271a1ab2973c01f03f54b660c58370a5a30edc2e2529f87824a660f985c4a52b212c9bc528f95b603e46d552698d121a34615523b83160302916d2af1195489e0288282a43f20d44249378a4230ca4420520f89fe14046ac51e38d461a1a8eec29b0591475695882e8a39b06840b649d1834627428e2c6df0dba1a944a551c18d3e1b728dfc0e1021546e60d08d34a36b07240fd51b18c5a2b3a898c62d1b4144be31d8c4ea09b19dc17250398d8241327f2d0390ae215dc89884e31fc940e681c92210ae644ba8d4c6930d2e2fb25fbc6c10d7a2fda8d2c4ff0a023052625c6bb0d7a312a81cc4e3207215cc7f1516f987e18b462440fb830203ea8b3c6c1269d38b60678e2c932f0de44cb515d81aa0afa8a7c05b27b144de23a93c890cf061c43346f5819e1bd2371c49b0dc53a4602d8e90a26710048da496f830625ba895c0c92351448e0c791e2a2370a7c9dd511381be46e2749c03f1d2508e61488238a21f034c96c510b81a24b42882c47d252943e623c928e90c300dc43043538d120d4a871c1d10431109e23884269363064c4d84875832621d2865c54308c943261509260a16f03349eb50a7865e20ea848c19527d142360c7915c909b030c4264535832614d2719c1931c6541fe30e9298a0f70a8c91d50738b961b92834c07500ee404282bc497204b0a9c0604fb58cfe0c6a7d2c5fb0d613e660e382149f2f079431a91629f2b0a7410d4f75805a006c0fd4f6386d606da77ec1c704313aee2c985c09d174bdc03443dd86ee0f723c3c2570f0d252e24882a70c3e196a372c94b0dc9255e0e189569d031a9c73ec4d30ace13ca73dc04d021539ce7398de10c663612739c62f0c5a35ea371c3ff0dc5399e1908273253d20e673388391e21399e2008e7294bf00dc52f453581d214d2711c1bf052a082a710c247050116762ce8032884f0de422384269c13177c4c44a5f81864b9c0334a499d76088c97f49b1891e14dc2b649a7934e26c452f81e714d126c60f181e514f5269e5248a5703d6292a32cc6a90bdd195e32b80bf0cb1267e124827a93174ee40a9496d80ea037c0bf930492cf0ddc23980ad0e1e235699f83d88dfb18cc2d643d7859e1bf21cac5cb133d01561ca805508020ff41fc8e811cf64ccc1eb489d87ee3c3a447c1bf1c1121d629b815c8e4305e4390475782d60314711472791aa227407c88c8872b0e54200805488cb018427a80b9016a1c9a1cac05507fa0fe41ca8ef708ca0f5e1fa80b9016a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1403456098b32413ab03c1a10af1581607c88caa9e353c4276560185a20c329b1c2d505e149fe06581a526c601a24bfc3fb244525ce865897292eb14fc2b6490da4fe1bf247cc90d0a0223e24b9c0b90d4e02d4981856d0d522684b0289750a0225ca4bad3030d4e152c33d850112fe4a5431c863b2c0225d2b02c6a3138939f635380611cf9580e16a832705e117d62c8806100be17d2b00c52b0c4557fe827824929e952161dc80848ecb06fc3b28e229c5b11cc716515d851a457219dc11f067523ce31688f29d2703147494cf18d7633c2a0ac68f29090f5e34783d6a6bb048ca0a532980b24ca23b9c28f0ee53f6e1108fda872b172c9ae83949c6b101401e80688ec71d8c3828067000a0832001c1251c5a0ffc944885b0022000c71a543980ea42ba6c2cd8504cf1b0c13394392a15361641a86f30f724abc6c28362a9d71a2ca7554518d165142afec2c1018157ee2af8582abf31a9432a86daabef03e49bb55f5809e0f1a96dd2db2be74ac49bb55238db60a9ca91831f01ce0572840d0810d5957c61a4834701815616ac295baabdf37cc3178d88abdb0a0c14082c104a557ae2a7883aabd309cc1b2831eabcf574416255e585a20ca43c855e38cfa19fc07555e1a6161c0263dc4c309c9311e63d8c469a73165c0f885c09a13342469c55dfa30a088476f4f6b865e1bda136c23304d93da67b48e9d1ed6396aaeec2d12ba556e60f195b8abb7095c1ae4cf18d7e1b04678466b8cd64b1aaecc6370c6234429a9c6a926a5575e03e807f0641572604095c8abab065418e55d386520c32ae8c29b054218926cdc5930b82366cae7c0510b7d573615b822ca257010c89555cb8322058a7bec02d1ef957261bf8032ab8f10ec24784f4ab8b4d7c0048816ab870a9412955418c2208ea1c5c38b087531eeaa0850b18f5570619287918f220b8a934c68f24d13dfe7bf9302ab7f0aa410b4661855a1982adec49307e5436634d90d89a1334241938cc0ab770ca41af55b99822460496e55b7860e27928edcedd23ae0fec8ed4c7b98e631dc2808c7a968b18dc5a24ccbab6e332a629c32918a53cd631b82709d5f03640bc91d8998b33147578f35228555d60f18226a85f078c96e53ab832a13d26cdc5930c524ecc2e04d3f809650ba662d5b9198912de24484b6919f01544674a0f8556085a506ca0f141a143c69f4a0f8a1214045074d5380b64eaa665cccb066a31b250acd53142a55d46cd55b9844a087c75f51cb9dd2472c1119190a0731a3c81c4c47988e324276ac329061533168be8f351da90e0e16f838298cb331419a8c64ab6f0cbc1948c5eab6b1e7443555b381c6039434345f58bf61a842fa438f89aa0e3aad8d2dd065251724d5c9ab26f14b0e961946cab5f081c95255ad997e0c9c6834dd796c6081c6eb4c158d5a4de460a55ab985213fc60955a9983612846095295a52a431aad3c6d50d0d3e061a08f80804b005c0128061079a1062ad2c6a90be1568e3498697197d56861318a5eab3f0a7c1aa559d8d26371aacdc32f06b956661a2874c8f071e0c13855978fb21f92a91c34b2a460c6a258c4b1018156562808da0a9f71aeca7d552faaca54baa8fc6bd2a3d488691085ae8b3b1aa4343859b8b361672ac9c6770a45517e028945eab2303542535545a56a5512a43c5690db11626a4385888fe71fcc2725561aac21e32ac7c3a3073e34f2a68c1eb29a22e0a914d2290c6218b45e5558da14e4b0e96194b88b13162430a558b83ce23c2a72c6bd29c91e0e3c1882293c707944f148f1a972235c4784bbf8d7e1af45df5047a08e23c26dac6bf0d7a36d2ac4c2a70e6551ee3aa858928f5561e35f86bd1b7d4b3e9679585a3020b92ac1c2070b9d56063998497238155fe1f1838eaafb15a41f484f490032004309557b87d2196a928c8d905c5114e21292510ae2114aa4cc68b29314e2e9c584f6aaf316fc02881f4aaef180495d55758a1a351aab9c0bd096d55c61538e2aaadf1a9436d556d817a12eaab5c4d5291555a602a8950aacf13541f2838eaacb123c21f5563a5e61f32ab0d2b50a45557e281947d1425557645b85beaab70b34a524fa58d463e92a92c3452a49556635d86bd1bed10f6247843caaaf1af441a5555909e20ac2e755538a0230a2aa6c5912a991966a0d8658aaa30b3c95f55278392549aaa7c5910b8555361f58658aa97152c36e55498d4e5482aa3c29b06e154de29095370a4d55162618522a8cb007401883c69b631afc35e8db09b871af46e14d73898651925d7cd730c5e18c45d74d739ae618dc5e24d539aa62852aa1c5010a0a142450751a59b5218c45dd4d918d7e1af46c84d538a06141c6a94c47994e13fc63d4c3d859e1a5c1784c158d2a311a608c2b706b9303e6078c15187a13fc6154c0f982246942858c0e982330442828c22aa8332242828c76942b28cc50a84ff144d54fe02a8886aa7b54c418d553b8d2632de34b8695196d54e634b8be8aa6f050ca504c338d7e1af46195535863a0c7c03f9530a943152ca50553380fa01fc18f5217899a522a894d533242e15dc89455338ae615c4893553185b60b740195525863e0c7403f867f2a494afe34792beaa5f4a5c27e54a1a9425482a96c34506dd54ae35f86bd1b8154a635f86bd1a39326e35f86bd1935549e14d8250aa4b0d14959831f2a47) (ReplayFast.packedGroup 6 0x3cbc29b8f16a7e33c5499293f0ab2311ccb7188370fae4cfc3f183db2b220ddc222964f1e4d5b8e247808100be05d414680d508e61904322860d0d925b8c1ed933f0fce12ac2b789b11e2e060479282a901815b8e1ba843d0a8249e2b27d64f0a6e3c5c0bf8f14adc34cfc1ef5543880238daa67c5cb06ee12041f050cda19a58022ebc5dd0bad34be2068e0888af18dc22b4ceb98224604a8b4a218d7a33aa50aca15141b2834aa185110a1628825dac6350c662ed2584d4bd299e3e9a44dcb09113533f66598d2f064e33f2663d6d118d20cd466356d1865e0ca462d505d89de13c496f5055a0b615c482e4d099d3a04a482a4ccb999634227d3c5870ba13cee094812f02623e9a79bcf3704ba095c79d4f379e6e09648314ceb8d7e1b046755331a66240a2819d6d12066112c79656d1889e111c795499b819e266cb6856dfa65a0ceab6ec4730aee0ff425556db82f20462b6cc051079951860619460adaf011c08556d5888e5b4430887e58fca1f6421456d3809e042ab68c4472c6d5b3e067840909564f4403455e980220f62a8fd165232208847744f858642064418d41ad835a160a7bccf851ef2392a753c1930a5a057a4c2c9851d4d404e23484b6a0131a1c189862898b30ca41978c589cd3404c73482232011346e073815a98a70cbc6294ce5992633941938d1a965b2bf4a748b2ca9230ffc1fb8efaa39f117c295964e9f9318bca8f4905899a5242480c07d2bd204ca47bc0f9257d229648088a511ee2414212808100f601f48e78fc9215205ac7a94fc9810201ec03e91cf1f915b364428fc29e933d248534801884a18bc4008520ad97097412c8feaa56f4adc2935585865248fa4c3c08100fe261a32ec65d0c4d3ee616895848daf1b5c7dc4fc79eae426c0b48fd0827711e409d4f5182d23d62720cf511f8d38fe71f96cb1c7a095c72056cb84b209747564ecd82ce069a71fce3f1d56098c76645ef8d4a16642f7517fa2fe0b9ab64c1e7273a4de2b63c031005e0b7ab45c5912d155b1607f813cad871af43178834ab1718b4ac556c184ea0a7c190819101815afeb5f82452a795afe01981592a695af62c9802f04920b7482782eb064212440ac843aad7701fc04082eaa5330f0c94c56b984925ade04b8280ad6b159ca2656b385a603bc17256b1874623cab57c491286d5ab61f484f896fb1a5ca2794b8960b2c1461c81e516f9470e02891c307955aae2e896a705dd53bea7e94ef17855aa633a82e2ad4f1bec41656a5ac8a01a2b51c7cb0fe95a86a049614ad3f117424284b8a7074e0ca5e56898c6a5a22b4ec3d109e51d4e3fd8752a4bf497cb0a569b88ce3ddab4cc587213d5a5e0678e34a9cb18b4a72520f8d2e42026d1cda3241e37426cac5051b2935366a6920f1a8136562858d94ad2b2ae407a8a7ea2bb03548ae55a5ab4a519c1f5860aad27166431249ab83ce26aaac1c69d2b054dfe9bf9574ad230b3c34e82072a2e173c412878cad1f16643248624ad1b038443a54ad864e48dc1ae822f29595a2eb1d85f8ad1307ac8255687acfe17e2b42c245064117be32485ee9e1300747845683808e0262b40c14b108159fe1548970acfb079c825449f892e127ab3dc649297d59e6353856b0db959de19a869726c651a49bc55d5832657522f8c6a50c9217c2b3ac4d307154d8e1039362a18f153c86352f581b205e497a56738a7a05723e3c37908521f1c1d45671866a0b5418545398a720c82b36c04f02053d2e124831f06361a0c07388750c512c26b368b091e9559be03f82a726e159b60b58f4a9e8b05ac0b28f44a0e71204839566b8cae196c24b86dcacd30a9c12956038d3a081cb0147b7a46e0c9c3db5667abe21b727a4cf491115429634688349e9f3d3c0b481651ec13d3e7a7816b21493f1e7e38f28accb3f4c78e50a19f8a059c7ee4fc79fbe059c7e34fd39f76059c7e94f4b9eba05947a5439587f20ddc0e1848107292c260b490a095eb2da458481eb15e9598e0f181e518815986b308be503c62e4ab30c1e703ca2dda04ec09d01813de61118f78acbf00ec0344f7b82623deab2ec2230ec5596e0168102acb300ac1e45657806e0232b2ad5b30205594e93d8efeaca350a4127564f891e25da93fc179024a49fab26c51902b9592ea149292ac931aac3055645ac8a1c12b23c295102d59163fc8512ac8700dc034551d890a5472b1ac2d506194bae0288033076a58d28aec28d25d645721c1c031005e0e0a9cdc1792736044ab20c11f1e4558fe0df820c8e271f24389563d8b2217ec2e0563b839e0a8c10a400d801a004c0ff563980b2016c17a49e985ea58cc02c89e8a4430aac10d504ba096199c910504ba0961ab2a0cc051283207f2b1bc471094d58d602881fcac670bc417a818526bd58c620f8639045e189ab17c6a70db2159cb16c48f087558ae342867f09ed20262aa815126162022436c82b10d958a626b84f8ac4f1a2490f4523a56e148aa3dc68b28f558963178b40ac47378c6c3c6331b0d588627884ef28514f6e02b93daac3f4b7c10c561d8bca389aaf0c03901b6059406581512bc201a2b0dc1870585586623f89b8ac2f01fc15180c0ac2b11e41bd83d88e97101c225874a8e4700e43915613830e046a9eec61f27b95846242845d012e007c21d560f8b261892aa5c3252a955836066806aac17)) (q (ReplayFast.packedGroup 6 0x3cac81984710949354e15693b4908b0a849b8439586ee12041fc85c907b61f54384803d0be63c644228f1d072a5b9c7904845807a0ddc24083f90b920f6c3ea8709108a3c84066932500d121161fc803d0be64e8478c45f3819604c403443958b920f4431c8e371e3a17cc14b839504423c8c78d8f9d24c24e641398f25017e3c7c2c081c3097a104478a8f2705da084499e94ce872b18e478e85c91e4649849cc829b04aa5a4c78f8845072a184479392931e551c6638c8189148f3c943d7d6f71f251c66240829300ee291c38c85cb0f5d1c6603b8293090201741028718948f0174102871f0faa4f7a4f2c3f726811ec6149954081f7172407d87af9f2a3c7207dce370b9211cc102805d0012172c79984970542196c92e81150c1a1b2479285e927fe030478f807d038603ec78b45e9852a3c540c282ed1e4643247a08f1906b2049419f87af0f624cb42f4941290b750e478e4323a5de255a004ce370012216c2048f2c841338d4793400986463c7442d8f2d001211d479781951e4a3c54176818f1e32064c90582050aee049c523939a8013216c796817504123c640048f250322065478a920b1e5e049c9af87310fd6443a004c85b1e5a081400489e51e29291e05d835906b60b2479049e586463c7442d8f2d040a0a54007420990b63cb410283231e3a05d40c5818d1c6e3c5478b920b1e4a01d414a82ed264a4ca2102c0cf1c6d002671b800906463c7414a8209040a3c94b8692f713c900262e48a471e5202f40048a4f9e4e044e7138f3080134c9442d8f2d06463c7402d8175007a38d498886ff040e4c7c40b800902263c52523cf1510b63cb423983231e3a293c78c818b031a38dc78b8f25019e291a527c85b1e5a034c909812706463c74b6d8a4f1bfd216e71b8e231e4a06340c88f191e2a482c6a9928910b5354e7988e231e4a0654797970d1e2a0644905818d1e32032c7458d531e524d1c78b807506463c7402d81750e0a4f2c78d90af28254d1e241847b1e66445c79550af86463c7405d828f05125c3a6a9ce231e4a064478b8075031a3c6406581951e5e3c54905970d06463c740ba80bb08fe04846a990af25123c8414787051e3e4f2cb6e8f1a9d170fd42088f27007a3a2c0904e239c463c5288bc3851c11388e99283231e3a0bb40ba811906463c74176829502ea02f405d872f25121ecc9778e230442088c78d8f211e460b14164926104e60d6478c8f1f067e032c03b81c312ae1b249a385c924ba3cca711c3231e3a0bb40ba80bb222e388c99d80cd1e365c3e78f96dd1e414bde97b806eae1b0634b828f18a6234c941918f1d00b605d498c80751e2e0644988570ba852094aadbc459097151be37f931ba64a01ba988d3f11e4937fe1768f249bfb033471b4a4f82ea0644b858f1493cb06340c88f1926223c52191d5b71e2a0c8c7998e37264a4c6c4f247878bca085a191c0bb042a0c8c71b8f15032e049409c87868647071c0e78f1f03a256dc78c818b031a3c5c1918f251e460c1c8648f1f1e363c8413e825715c5279605d82151e320634792818b1e2e56dc6fe8dff03a2071c0e78f1b1e3e0c8c18389e50356293c59181730e921d1c36387bd04be2b8ca37827cae17482c9af55b7ab6e597e9928e36ab6f38dc05d8215038e3c6c1128f21059238dc79182251e420dac1b2965f1e314f961ee8f268f0f38dc0ba81c71e3600ecb8687871e4a06340c88f191e2a482c06593e48f0f38dc0e3970d039e3c7c0e883250f0e3c640c58f17064656da3c3c1cf1e3e38dc0e3970d1e3600ec06580670e0e1e2c3c3970aae1b3c6c112970b9e625c2c790531bac763c7c1498077017608540e38f1b043638dc98d8f3109021794794565f9e6238dc0658f2502ea02ec02b8f992c76086c78d8f1f0bca17847948f3309025c049b084012cbd5c2e2f090cf2e1308741405311a6223c5ab6ec273058950e62f28f30a7bf17249ef5267891e3cba909d6dd0fd61cc27afc4730fce4cfc4dc45e98012044a25bcf3308ee03542e4828507d63c5402c8185001e3c7415185e91e3e509c40786410c8a18443658f2b1e5e12dc909400f830a01641768f5f26864c9c9b2800f04213d7e004800b1ebd227e15496e51e3912de1f7822f2e0e3ccc2e48077050a156429b8f151e2e01640bf97091e42499c25b843d1e5a183406a889ea4cf172429b8f172e123c8403b8285088a50e49338f2cae130a1414e829f1e3a3c940e182ed2e1150e60bf805901aa4c3ca01850d28715c26108872d12d55c1e79984770902120c23e8f2d1e523cbc795969307d64a5c2ac9266ac7f0884b1f4ae784fa095c1128ae6857b0a1c12b82bcae0b049478a55c58fce1f8c99695c4ae0705ec1458816ae0301dc1489342adff0a241478f2127fe3c7ab7ed33f07fa5852b7dc3fd2c2a4cfc0ff9342adf33c8411280d5051a087415e82571e3d5bde1b28f22adeb0dac79156f38d9644dab78c0cf00d55bbe06a84aa906f5b9478e81c7106e4cfc1ef85c904310f7e1ff848107bd5bb67cc8f1a8ef70a4c3bd511180ee4442b75d1a11e2d5ba603b80791e3e3cac2429214adcf088c71b56e59c6e5b8e06a8297044654761ff9072a5271164a8e51958a6e4a5a0ffc1871e2906f6144805b03fe1c7492681bd0386203c12a8f1f0c824654949860d062653dab27c1890302) (q (ReplayFast.packedGroup 6 0x83478b80051e5e14dc795851904223c740008f291e2a02942e5800f28423c9430882a51e3d10b605f80051e5e3c5406b809f040a37f47968f2101460a8414d811b1e663c7c39487d908590846527820d1e2e03a407386a9042110b61068f1700023ca428c853721f23caa108c6870bb63cc2055c021004e002410280c109123cb2002c0051e3a00042a5820d1e2e03a40169441043100161088f2100023ca40558f330b96001478a80d705360a7c78f8f2505da1cb4b0940059e2a10b400282ed148d10b60008f2901563ccc2e582111e423c5405283ad801e10b479240ab84223c8478a8187014a035c00482a10156129c8ec93270bda04741768f19075a3c92253c20d1e2e00bc016807700f23c7c2538f2a8bdb084479082a101563c540c380a501ae4764993964105da354c7924211842238da2f3c5cb2dce0032108cdfd1e2a061c0008f29041a3c5c052802f005a088c00685cb1e66084403b80791e3e3cac15384a78922187c12981590885084678a80a5030e035c99291d8801b3e4400683e0841b050caf180012c5106f69f18f2a800b00047948f1501ae00840138009040a03047968489090a3cbc4338f2a800338dc00085c9000a3c54052802f0042009c2f68f1d05da3c9479181bd013e061c0bc817f02223cbc78c8f1709260d9c07380e92342446c78f8f210386088c106930d0dfe1cf403741bd9e2a00142f68f1d1e460bb47928e37094e00042e48059014a00bc00d8021004e002442281bd1e4221741b28f2d06aa0d3c10286c90d4a54c410882211e623c6c2ec85df0d0e3ccc0748f1700ea1c7440786470c1a399a108c02f004e008400d8f15000a0bb479280a5000217242538e37108a002479181bd1e420d941a7953110ba3cb410291111e3e46849a841bd9e2a001479182ed1e4a38dc00085c9014a035c6fe8223037a0d9c78c812528661d8a0dec001037a179c2f580a5094e172471b8f15000a0bb47928845005e006c0108027005a002410841bd814a37f425380010b9238dc11191111e3e3c5400282ed1e4a3ccc0de878900ea0d64b7547899bfa06f415f800b27021e22422c29f054a3c8478f8dfd044644422f6d4390001129e2f684a71e4917b600080051e2a0bb478e85ed2c765c1a253c46f00020084013800901824854156970684234e341a741179e4a485478f40a39e2a00840138009022d000601780a307e600046ff8f2c822f3b6c79293f905da3c72000c02f01460fcc1fa8f150936081408b8f2f1c6e4c9400080a902fe3c5c798840d1e4e38d438487eb094e11144ac9032841300f4102899b094e3cac2228958800300bc71b9325040a3c5406b935f00024a2423b87051e6638d47938d2f1e61045e1028f15030e11d471b8001805e028c1f983f51e2a029406b932526be476494480012c15028e78a80a501ae11bc249848d090e3cbc7958f2d030e01e4102965f23b1001678a80a501ae00142378493091a121c7978f2b1e5a061c03c8205264d001671b80051e4237f401780a307e617240529325022e4a24b2e885a800b0014796802f01460fcc0108027001224dc42293ff2e0d001601780a307e6172405282051c6e25bc08b932508123c84397928904124bbc3828f1d00d20014108496f814a045c3979289264a4bbc20487051abe484c78e40a392de4a243828e3701463c741048f211bfe3cb49928d5f9bfa38d4793961d1e6108260168009126e0a746af40a39c6e25bc94487050e5e4bbc1fa80a52426082479080a3126d0826798840f081a4c941048f2ca427088c7118005041525be71b81179e2a035c9928116926f3c5402c80a501ae00bc4b7829d053e0a6c78e8f251e3e061403b93732686081479689371bff103c798493787e6172449b872d8e5a255a6afd21325fa3cca527c02d043125be0108027001203023eed10b1e491cf61fa92871e611c5638a93db0b9200f4527442dadee0b22055c021004e002410280c109163cb2053c31d04a502960528285005a0852052c2850042009c00480c11e3a0a547928285001237fc1ab82971e66124479584951e520dec24b8f2f00420a3c78f82891e420a5479280ab014e029406b802f0036009c1829531062e3c5c28e896f0e721cf43ee842d0c1a399c78d81bf1abd37fe14b8f3309223cac24a8f2906f6125c797828f1e3e0a2479082951e4a029c052828501ae00b4327825104a609cc18283171e363c5c0df896f0e72357e374803b1c6d353e14b8f330012122cb7f46d58daa18743434d49823a04c479194111e311f961fa857108ea1facb7747e38ae211d4b6746f180ae15c423a8205102e1f8c9958dff088a13ec28c871a8957417479781d31e66073c78f829300ee11dc10284ab2c3a3c9c71b80571e2a4c940c392e91c69154e23b849b1e5640cc6ff861106f21f92255cf331e3e0a4c03b8205091a0fa4795862b0c2238dc2b8847700ae10246a793ef0a7a357c6a484ab0aa61bc2930c6051e61484e23b848108fa3cb47948f2b01022172887c47705324d0a857c05b1e3e01dc37f88171d233c9411cc1851e29056e37f87cb0e020fd47ce840f08223c947948f27052a0ddc7458f1f03863a4406b815b05423ccc24085cb07b5056e7458f1f1f3a3c9437f936700120b1412a93a704720c140ad8f169d170a6cb6e4e23844658326ffc2050936) (ReplayFast.packedGroup 6 0x3a44176970126ca255a0dec4731c6e0ffc10280fb00ae0a5c3b982211e363c8c1b583651e323c940bd8e8b1e3e42bcb80933f07b6001cb82806881733ca405f82c927e611bc07d8e370ec63c74b7a8f19019602e479685ed1e66125c24881bd1e5e3cac99f8079229e1c66b7b8f248bdb38dc14b877304423c6c791827306ca3c7c74887190dea17b205cce372dea3c64065846f017e02e405980570012003ca0784851a9e3ccc7978f2b02fa01e499c47739c6e0814a8e41bd9c6e003c24881bd1e591d8e9f9873dac764b94140455387fe5bc20dcc73d1e4903ee3b18f1d01f6503479985cb1e5206e42a98f2d0ecf121c074455381f6477479880fb281a3ccc3b18f1d0b963ca42e481b9079e3cac71b8f1f067e3c9c71380bf05910cfe308849b08fa00f420290330f8e169430341b987ea1d8c78e8f3101f650347998297081e10347968f27067e002403093ff1e3e38dc01e8f2d040a1d8c78e847703720204060829f264a42bc03441b99e5a11dc1028e3700123cac819855306f218442b7857708523c643ed81b926c2047471a433f892612347978f2b00f21bc207dc7631e3a17247988e3701f6433c1628f33017e0a1414f829b0b963c7c7948e271e4e00f419f83f3079e0dd4795876701d23cb23b3c47d1c6e081420296d4867f3cc471b83f5081e3cb41028477215e02962f980a481f71d8c78e8f311c6e015c00482c10ee63cb4102833f01f63ca4030840d1e4e00f43b38f1f00ee0a3c0e186f11e5e124c060807d01023c5c795847106f225b478a46f1881a3c9c1fa8e3703fe1bc23b3c06100120fa49ff40fb867e0fd43b18f1d05821dcc796820504aa172471b85cb08e603ec7998f2f0ece49843c38f1f129609cc7958f1b044200ecb50806a8f0f3cbc1028e3700ae01dc14781c32dee3c948e081890cae1c74306942a8ecf3cb423983f5040a09547988e370b4a1d6c78d85bd04e63c9c78f837700ee5bdc79288d5229d0cfe3b18f1d05821dcc79682550b923cc471b86090c0e169419f8f290b960ffc07d8f330eb63c6c13996f72382497432b849105d51d6e11081bf00765bc40f7875b0e0d0cfe79885c90c121d8c78e87731e5a00241e7876709260cfc24a8f32867f3cbc795847100f208141ac8e3700ae18e414b94bf2dee3c9436581890e3a1ecc19f820716e91d9e030876701811dce2e48f310012003c79985cb1e52121c42e840f0ecf00ac1f947638b923e5239ec3691e311cbe7908e8b1e351cb614693428da70b1412a87b08bdb499c79544b185da3c52143cf291e3a0a2402e820508de5b947998491092e3cac79780792df5073e79984911e56125c79783fd06f601e402e820508de073c78f828703fe4c1a255c4ab0f0d129e82e8218885b088c6fe936126350826793803d0812126c111899b1e56082420e83ce84131c243f586ff263e10241118001091a0f3c7138f270fca3cbc78a932504124d7c43a920a841302a40bf82091e2d0eb678a818527e10d6e1468dfd08023bf478e96e720e50c8e20084071e523c9c2438e268423164c2e2411b80760a346fe907300d63c7437f805f26ce046a106cf1f02f65c0208dc009051a469c8398f1f2c2e3c72007c48b1e6200241918f311e46046c79082111c6e0a2402d820d1e3237f4245800902620d6c03787050e0e1d443c5800f08223c9c01e83ad22163c9425380c1085a01f40bb8f16894f04e443d442d8916002406096e9000a4c621d6c2ad0fb9003e6fe848b001212f446888cf0ade03041568f2502f6003a108c48b00120844b738f1c841b122c0048e37041a088c191cf1d04230aac2f0891e841b37f42458211075a3c7c37f936706463c74155820c875b38dc245931b06b7101c2008f271e52177c713432380124c348a2933b0b923c541768f25055a0d9c32d860d0ee5084671b80092cde018402a8f29264a01bca0496151e56252c30f85c925264f92106c00900be1784b0b94230cb63c7c78d860d234d056e1be8d2e82373cc4245811b01d2178478e8e370b920fd42088f27007a3c8c8648f9d1e323c942f982950dfe056c986963f1e35046e1508f310916002448f8f1d1e4643247ce8f191e4a05ec14a80e907ea104471b8f27019604c401e806902b63c6c11093f081d312e4055c54509790296b7a8f188147058c78b400f86b606a2006c45b097500160008029003200ac0408f2b1e6211e479485df081e263a000c009004e00840178f1500023ca41068f1701ce03a4002846f090211fc23c84731e663cbc7958f2d0a6e110c21d861b0d0e1b4c92b89b11e3212c415582a1055a3c747908f2510aa38da002c021004e00240028f2f001e003493a8f32801b003c0028f2f001a3c8478a82111e3a02ac05280011e52172c1d6400d80023ca41088f1d0b960014797800f01563c540528021004e5b9c00681791e323b1c71b96e31e59003e1088f1d00023ca478a80a5085a028c2538f330b96003c792829f054a3c8478f96e7113e451479687670faa4fdca678f2b24aa3c9a051c0bf04223c740028f2f00023ca478a80d7013e08146fe8f2d1e42028c150829b02363ccc78f872f0b960c8a253c2111e3a3c5405280d7055a0a9c7928f1f030a0bb43e7442d84223c740028f2f041a3c5c78a80a501ae14dc7958079085a129c79982ad1e4a06149f644a7885a)))) (q (q (ReplayFast.packedGroup 6 0x4e1e8809d000e3c741448e37044637f400496e3050e0ffc2398f330dca17240098f1f00fe0a9c0608f15014a21cc03540a5830a03ec7924013800e3c7471b809d04460a242398dfd07fe1b942e496e31e66004c79280a51e2a03ee0c381151e5d02e6296815c814b001c78e807708e638dc1ff809d0512088c6fe806b80ae3872009c0071e3a01dc2398e3707fe027414482231bfa015c11c8e1c800f02746fe8e3700ae029414282ab05460aa47998f1f1e4a01dc0098f2d08ee001c79483ff02363cc478d81c7106e01ac2e486450c821b2c3088f2f1e5646ecac889e51e4d01ae71b809d1bfa02941518f1f00263cb40038f2907fe046c77e8f1a800f001c0098f2d014a0a8c78f82ab1e6602fc71b8f312c3a179479383cf067e3caa003c0a505563ccc04e80131e5a0a8c78f8077050a37f471b83f502363c6c03580071e5202e47984007800e172477e40079e6203ec003406b813a029414282a31e3e004c79680771e6202e479481cf00d502e62f286f1094e3cba035c01307a21052009c0a505463c7c1558f33013a37f471b80b907ea046c78d80131e623c8c20784111e523c9c1ca835a80270a141558f3305463c7c1548f2500d60fd405f8dfd1c6e06f4a3780771bfa38dc02b800926ce1f043eb88172e06190c0c481811e321b2419b8f2f1e2e15fc2b6823f1362146400991051e5506f61558f33090206e66ff8f2880d738dc6fe83f500ee015c30686111e564a4c793803d00d61bfc383878b22160afc78c83591e2a061440b8483211a3cba08dc03b044a01ac383878b057902e679880a505463c7c1558f33013a02e479485e50e2e0f3c1c48f2b0c56184477e8f1f056238dc78d827d044a06e205cc0a505463c7c03b82a91e4a0aac7998285013a37f471b8057090202e408d8f2b25260dfc22c92550c1a583c1e4964f00a21c7478d8779234d046e05282a31e3e0aac7998611017202fc04e8e37039e06f478d95430235073e71b82251e3606f60e391ba817338dc79383fb017202941518f1f013a0ac477e8ae71e3502e605282ab1e66120415180bf013a37f471b85c90bb6084c0de8f2b053a3c9c01e837707f602e476941bd9e663c7c1588e37083e184431580b916660fec79391bb1e3609f40dcc25715e102e671b82251e363c8c8dd83951e4d029602f809d1c6e00240528f2d265e3cac0de8f29037202e20dec0a51e5a017c0048487018200ac79885e5081e1c5a05cc0a51e5a017c04e8e37001202e479784892c2e030478f800f1e6618440de83f502363c6ca11898711c106f671b840111a102e671b840108f201e40528f2d013a37f471b800f1e660a340ff86eb27b6172401d94231e350296798809d1c6e029479480b90b921784799828d01f6001c0dcc2252dd9001e6fe8e370aa600d4003803d0076214c7938f1b0fa616f40e3878b279a07e207dce370dfe1f2c1ef40b9814a3ca404e82b11c6e0024a118f1b007608942a987070f165be410b81cf123d029625585e50012125448f409d9e423cc404e80a51e3a17947ca40a5814a3cb4790809d00c200240de80b908ee11c47998f2b0542020406040b9837a3c8c790809d00c2002405c8f3305425034060813306ca54ca05ccf2101f602e478f828f014a3cb41028e3700ae083403b934326ca255c0de809d00c200240dc8f2b0102030414f829789623c920dccf2101f602e478f828f014a3cb41028e3700ae083403b934326ca255c38e87790e3e1ed40e181b90c220a7c323823f066a3c92106cf231e423e7474841bd81723c7c0e1828f1c6e029479682051e42027402b80bf08de124c24684951e5e3cac79981ff037301dc38e87790da502e671b80b904421cba05cc0a51e5a0814790809d00c203ec00481b927fe02e42378493091a125478d8f2f1e563ccc03c89a5052e4bbc10641b9814a3cb41028f21013a018407d8f3100123c7c03b828f228a4d9497781bd0372030423784931e5e08364b08f1483733c7c04088df03723caa0decf1f00ee081471b805705420a7c7998f251d22443a0dcc5d90bbe18ac799861111c102e67458f20814b3c84798809d090e103c074409d81f63cc479480b9013a003c79981b901d2104479383771c6e1044793803d07ea12041ed87d50e1202920dcc7731e62027405c8f291c6e06e4795829d1e4e0fec7948f31017202740dc8f2b053a3c9c1bb800f1e66120407d8e3700ae0f6c99f87af037a0b247928f190536032c106429d882256da0decf29013a003c79984811e6202e407d8e370f5e3c942c084bd08223c9c78a837705da06141f0928b27a506e6794809d001e3ccc24080fb06f6550c1ed87cd26960b24165829b04aa3c7c0e187b0813b02e479480fb00123cb40de8f2b013a3c7c03f93f91e3a17a478a8e3703721bd414a8718837305e40c281b8813b3ca407d8f2d0ec6027478e85ed1e29027605c800900be0a7404e4763837a3cac7948f2d0ec61dce9c88f1c8ec703ec71b93e30f9a4d2c0e1828f0dea50347998e910f620a7c9df41bd9e523cb42398e3707fe081405c80fb00ae06f42f48f1f05920a7c7928e912dc25c022f4c0091e824ffa0dec0b9001202049fc8f1d1e5211cc10280fb1c6e015c0de8f33054203040118f150bda3c7c30f93dd04a61b241a285e91e4917b62398e37040a015c79183651e4a) (q (ReplayFast.packedGroup 6 0x1a9c36e94c109e60d1cabd48738d3a4d8a18cc319292a54c2433c639252921760d08f4890b704041dd84ec90ab38cc27c48538b22434a422c5872b0520de0e685b91dfd20c6adf821d063520a607c816c8b5f16bc46b8784902f371c0a58adc902337bc31d8df28fcb1aa427c42718116491c13847dd83c6079461f47db8c9239fa3ebc68b0d1a35023e9c63710691f3e31486230f8f0a9c32f47b180ee4daa321c6431e6e3ce23d7cf7d1cf51e26b6383868f0f086c154831a83b309340ec478585a20b9a3c1d4c722c51de634f91248dcb1b9436e4773a5960bc23b1c6970ebf1a249c2475d868a1b94a90472f83b648d2396c1e70e310a5e7158625064a0a5a391c6c105aa210a389c8292b05023e02183a70e26023a38cc68f0eaa1b1c40f87970e311c7631a81eb10361e3c38cd6a90b5d16162c28667119a189238ad27705f91c1eac78d45073a359a001c47300051bf60bc81a68deb04acaf045e18bc24882378c6a50ac61bae32986d88dcb0dbc1b6849f0db51b4e43487a50ffe564c18646479dee112477a464584c2422a321c0831e6e41841319078808300dc02080431d6117b62a0844308d917a635286dc8bcf514c36e45db89f6154c20a4557864e0cd46874553890a10ea25bc0db0e4504ee03c813a896306340db44ab8de619b42d644a781ca51e2216c2492d7a5272214d3632d4e560a1f0d13921ca059c7cd43df81c2062c0ae43db808e025a1d6c629050212444c1439583ce0a1c174435b86b60e5474d822121fd0e56112821f1d2d0d6e8788e95044643b219fc7830b5d0cde1248280864718b4a3d42bf8d1e494a15ed1af22ea088478942ab868a5602151c3a30df90a763369248852f08bc185428791ae16c212bc4d507de13e211cc2392b3908fe8f791b7060e435a11cc92b1b65084e017801f0205083e10780f301ea29f2107cab701e230a2106c081091e4e52105cd6d0c6636da104c2091f6204bc73b42098252048c72d4205941e18920ffd4b50b1620c20fcc5990b26180a0e7cf7b1a1106f631b94b2837309ac9a682e2829b19ec844411ba4fa543a08bc32f182104561248628822710cc31440a99d1e430411090b4814b25cc7bf40a3855a4eea04ec0e102b901ae068872c802711b42a09296801f195c32f84910c51002e13a93928013117404d400782720bea002c5750aad00060098f29000a000424981ff1e5d00060008f2d00263ca40308e37013a001c78e82231bfa00240058f25242a3c7c00785c9228a4c3437f8d4928c5003e0008f2d00263ca471b809d000e3c741118dfd264a10240378f311c4e0822005c239000b0004796800500263ca4030809d000e3c741448e37044637f400480a31e3e01ac793803d080a003c9ed86ff00f2002c9868f2b0416123490a829680d7028c78f807f00023cb400280131e52018404e80071e3a0a2471b8dfd00ae00241be806b268601e4795848d242a030479282a7096e004c79480791e561234089406b81463c7c03f80011e5a004c7948061013a002403580a507e648540608f25054e12da052ce3700ae02746fe80071e3a0a240098f29091a3cac11184931e5e4f9c3c282bf06b202fc00480a51e4a02a43648354815302740038f1d051237f471b8057000a004c794848d1e5601e438f881100023cb424991371e5d029604e80071e3a0a246fe8e3700ae00140098f29091a3cac03c871f1022124c79780011e5a1254b798f3281470004796800500263ca404e80071e3a0a2471b82231bfa015c004807703864444a1393430b921de44079361001e3c9c1be806b079e26241f98f2b1e6602fc308915d047e190c1ac83290eba3c92035ce37013a001c78e83f50859003e01e84052de1000600780131e52121c0308e37013a001c78e82231bfa00240548e91242a3c7c00085c924b23c9c01e806b0fb64d849b28067022a4cea035c0a500263ca424380010b920fcc1ba806b1e563ccc004806101523a4490a8f1f0c220014a038428800301ac7958f3300263ca4243800900c202940548e91242a3c7c30880071e3a070c002809d051238dc1118001228a1d7c9a587d9047e0c1425c8445085614640a680a2815301ac795807900263ca4243800500c202740038f1d051238dc1118dfd0012046c88880a9022d046e04e80071e3a0a246fe806b1e5601e471b800500263ca424382230e2a3cc42e483228153001404e80071e3a0a2471b82231bfa12c410740a5802606e2035c09d000e3c741448e37044637f403583ad1e4901ae0098f29090e018471b809d000e3c741118009242a3c7c798840f079e172414e91451e4e4c3401e86ff080e388a002c0131e5201ac7968005014a3ccc23e8f2b1bfe0f3a035c06b1e5e02740038f1d051237f471b8223075a3c940098f2900c211dc2388f331e56020438140a58012004c7948061000a11bc04e80071e3a0a246fe8e3704460eb479292152e0d00160358f2f013a001c78e82891bfa38dc11183ad1e4a004c7948061000a1c0a035c09d000e3c741448dfd1c6e088c1d68f2500263ca4030800908ea120c23d8f2d1e663cac156932e8027004c054806a8027001c78e80131e5a029404e82891c6e088c6fe84010dc904560888f1481f7121414e40a58b96003c799406b813a001c78e82891bfa01ac79984810bcd01ae009800f1e59) (ReplayFast.packedGroup 6 0x847ea89ca9113241c4b989a11faa3b344448501112d24b62808978920f241c49649c59ff639641108fea920f3af401282ff115e03b44e2946b10921e3c46589069d7b226444a80170412008444c81029d330fec89a49859ce2087c7374941825e04a47d74465930a05ac7bc402588ca009417d490d8a3210ea464c3272bb648da45fc5cb22b50096012956890df1afc3794777859e21ba393c021002e243205bc5870729009686589790eee1374496811d016a008400b8025138a042c09c8197036e15bc39380b7117e03e448340b789ba005c010810b016e0b2402f802311c6081c7348e550c0208940fd8fe68e4f005c010810b016e0b2402a894100be1c9c7fd820726662322393c05f0e4e081c8378ebd01b200e428b87f50ff24c7c382935f013f027c03449b7847a2bc2012c9b7004a17fc4e2402589ba018420d8ef5096a3a640124ef589ba008400b926d121b042c09c47779dea119235bc6330b0e2432232c7770d6e45a444485430eee1adc8b48465111145a644c80b5036e04fa44cc5431d99224e03085810835219e193835e8d6f1ddc35b80ed027a225235bc6b70eee2714981854b00c2453426e85011342157c766806100be008400b81091132405c7fe88671126172c94a4777839e02d43bb49cb8212082235bd56924d602dc35b85ff128202d41aa805f125a272c4db88e3065e45a2919c5872aa948b62cc922b8c925112433c06100be219ca33521b849a0c823aec3452a661d724bfd5f10dc91b8e3718f1112fe48aa909c6950d2e2c62782c6230c520a9cb284d41854a3502371c6e329223c12870c66f05ca19c433b90e0a417180435845c38c021ac433d85c2a3f7546c9c644e9ab6613a44a651efa7860bd28dcc597038e17027a1c32726c651a4a5e4b05a9de2c1236bcf430dad46de8db816902ce3f8a8dbc00102ca3d9a7e3c07d24753d0e7e3816b02ca3d0a89fd13f0aee48ca8d3cddb284a36628d0c08b000145de36c83569ea701cc03c8f52a2bb01d499b50938d0e14ce299848f0715415615b8bd49e7f0cd466446459a1e13b21d5c4e3008a0eaa26dc54b0ae6415226cc68709b61364019426184c2191479f844f2125454e56b862f155d453e2c98f159e2a1f3a8a2ce7b2da6171289cc46b1eed44de08a8491209d444602481fa851f57dc6d041c383860a3c11d510f8b42091c312510b849209fa82bc68f01f24f1a68dc07f20ad0c560c883151a35441624580e8a1ff454c7b8825922bd43e62c381e70b6143c686484cd0c5250a4ab38d0ea193167c2d08d0e9e2f3c5c93950c18ae615c489e50b5a9a22c2c5c1c1e503ce2e0a859c20f13b603e44fc50af88ee4c3a846d6cb0001127e36d849f0db904ae01c80cb0256019a845c66f05c9422658a8b1f0a022c4a83cc8111bf1304660894012c2941ce124960e867f18d415b81e5067d2ece31a8633176541860f394ff1e7941760ed8790a08f3aec1db8608a08b1a642a792c6a0630c9c3b9c77306bd30060a588292bee15ccaa2878c97eb1afc3608bf486130c9c184960297df3004539814b17dd409634594e4a027064c0af4fb391964b0471b47a3864e1e8c71b4fb1864e32727cdd5d105913e46353837d05ee0fca7bfc68920613dee1be95bc999f314c6674c2f831a59e2610cc2f0a0230827a0c0192cb13ce607c8c8e9e6f17f48bb4f339b5218bc6b34f318c123aea74ac0c91d293cbe1c882109e5b162cac14f2b876e0842794c49108753c9e16a886f85ca1e5c428946a8cd7201440187ab10de19aa792c327241d3c8e72e81291f653c8603d827c9e3f0a2406a96970446411278ec62f18353c6e017801f02153c6666a863319f13b3600b80211d9908e611c92d69e2f56f48a64829829603e44144f158c9a39fa780cd392ab93bde0a5956126ed3b1e763874e8a47148cb1a4ef58d560bf276dc4fb071613e2540cbd9150203e462b4ed380a216f4a234ecd821604f2763d32d28953a6e95196d29d2b112423893449857052c07895f302d9289e2a5906a93f727ecb4a80f301e230aa4fdca2713ba03e44fd4e9197de20fc5ed419f89060a340be819f249932a61938ca89d1f1b0419394049c470ca4711466b8cd6574a73bc4d309ed2c2634a8b089ccf1e941884e37864e58d271ac1a12b75266e0f3899a987303e4a2c4a7b987229ec0d08c02905357cc4144e23865e317270ecce11bff2a5c07c8bf89bfb171420685c09ba748b43a14d5f995e18b465c4a41946e18b45204291852a0a448bc4c5998b2348a6a9cddb23722b6a6a7c1652b75352641f8be899fb374c6d24cc7998e33f26a0c67f0d0a5c2a17bc56905ed34be19a883a9a1f03fc08080329a1354cc959494b82ee252a37ac1770de909b6318826c982311e48594b338af6404a2f8c5990be12bc6061964295cf048cb0d4a4f8d7652aa523c6bb21cd27961a5952292cf0fdc4b349a581b24d724cdc62d208d263e1c294e68cdf1a3433748f18c5a23c24b7c3472ae11626316858892db188c3148495204925660fb93b703f50aee20582ba92af14fc0ae494d809a4b4a4a5c0c51d9924de29f8106923f0964b2b48e1890a56da05cc19301c202e246fc53724f1235646a840107fa0fe477b48d591aa101c2018f0091ab486c2048ef291a325348fd48cf8552086a466c37d2625227e3ce82f090f7))) (q (ReplayFast.packedGroup 6 0x6c49988f9048205540604f518d4e03042b584f69e8b59947a28f5121392c9e36086bd164d3a4634b94c897df2fbc7484c8d99421404646524389aa13e291dce3309e948e600f809486631aa4198508b899a229a69dc2cf01f20e8c8454ba9a09209ea5d3cd3b174e18bc5d44d3b8c6218dc69d521590ae48f4853832f0ae650128fdc92b2b45205e40b8d069c27064c70951f98a8a34f28fac107000147ce3c687992549469eb0782eb0c9e10ea8b4cf1d1891456e6f6862f1b0144d61df85bea2371aec35e8df4a22f306c6248425186943e659a8505169d437e86f8b4ea1e348e457950df8a022d825a2cb4515ed432e6fa862f1b15432628591a6a10709cc1754a6381f2298a83fc1950ad9081610e8204941f085c50788bca0df56cc09e4a6394c618dc5515049a96209fa816c5951e2d402605e81b69ff718bc21294b69fd718cc41a4cf78d8233da7f2c2b11fb309ec888827e84e318dc1384fd7a5ba46049cf46558caa194c0604fd58d7648fa6f2c6bb0d7a379267bc6bd19ed3f4e1f585ee9f8f36842808dce9f6713542ce410581c2041263ecc790a6631f4424878f1aae304c16782e303ce2cd27d7c90712653e2e08f92f48da70cd4af5854f02961b4a7c4c54f0da13e0e2a78f48999f052c6674f8181f24b5a667c85726b620fa661d449109131f635693790d2e31f2629c64b0c9a03022abcc5318c2314c2ab8cc298a7333c1938c5318f93de6345909e9e0f0e4407690da9237246c2934f018d4e40b2449d66b0db514ce29980f51aae304c59a88930e593bd61c890da9de713342ce48938a8e224a370c6a50c921b820d9c0bd03653b3e2b480c09d9b14746084ebd86d2127a723cebd1c8e11242238f889c8f47cc2278f8a804300847838447089e391a75ecf8d23fe112c8fa46df8aca196c36f46eb8d4e15a43754163ab9659e40b1438387060f22740c2c904f539f635382ff0eb9384e719815d05ba41fa6acc8d721f135560f28f97056e208c3b792349a8f18e4ac14017802e43c2274c01709d1346e00b8d1a9a87005c7e344d9802e13623aec0170eb9191600b86449a1f005c86449cb802e47ea4a6c0171299127e00b849e935b005c687496d802e25b24d0c0171e011b9600b86e48633005c18c420d802e0832253c017094d166e00b859a8b3b005c2ce40a3802e028a4c8c0172d8125fe00b96be92fb005c8414979802e4e324b9c0172ccd254600b92ea9267005ca9e492d802e57f248bc0172be1245600b95c8920f005c7c04903802e54c247cc0172a6922de00b88b691db005c47648e3802e4ffa46dc0172729231600b92149133005c9aa4897802e446a443c0171f051c0e00b87028faf005ca0740c1802e03022f3c017248500ce00b803289a3005c26845339a8a14cc3eb80f51aae2a9460980f9112e179c44388930a821ae46a58d5b0986533463c489781f203d437992af119631e244ac59f2ad5224e3198d3c910f18b46ae45e78c6a2eaa299c5330a8235142998567112649ac44985e728fa470444384bf078a0d9c0838fe51aa1179e44985330ace4704b5a84d30d3e179c0c8853b09fa445c95d48939a8a221ca128d60910f14f4299488183ce161c16794cb2771180e1299669054a1b6a299cd451102180c29985452abe3542440cd45199a352c6868c13154a03e40a58fb318f1180e6a28d610a661514a124535802e25fa299cd3d1a8a14cc3eb8d571aba0e8ca7245338a662204012869f2cf6166429a819323f21a1a299c6030a661f6c01288819102182c2f784fb0fb5220669e88811126221a33ec14b011605c2299c67d071614cc927489391021f5c6ab83a301ea5a646ad46038c06224c2cc87db09f6225a449cd3d112a3512301c6030d4a166432487db0db613ecb4346039a7a220430188879a86351c34a88868c07180c1e288930746437c6a58ccd02962a92449c8811125225e34f8649291e59fc39948959a961f5c2618ccd1aae356c2c380f518f20a8c16a869d25e1224e07a8d591aaa222634a875e910f03d43af48818c66355a43fc6832122189243ec24929ea045243bc099287e012410840f58d76358c07a86bd1ab90c2e30488c281eb0c2c2b3830b01ea082426986a71d025ad436e83cf13120e2480446f9802e384a35cc6492c11191e1a586510db517d62af820886171afc6a542098c922452084c567238103d63608ccc80c3159c27b40558d4a17a436c83250c720c2c33a8614804b181c95d4023862e057a010c6471c85005e471805512a21ae42fa8209002e0094030947d00423f6408480232556451c48b8903135a03d40f386f91ca51ae682485f58412005c012806128fa00847ec81091fad0826030802528fa225205acec30b963bca02fc3fb233d008e03088db004a018405a805f0042005c011820905f201540fd85f50a861514b39810310fa025c00086b910ee21fc443888111263f4a35cc0610bea01547eb91471d9d082603086b91132008400b8103041221fe0308017004607ec300953e8e4f18cc437406180c255a2052c62f10fd018648380a51cfa241c4b989a11faa23e448388891342225c4be8991125a1e543f8881500c203e4462406192fa130c03084e526060e442a58415093615e40cb8726925b225c499897d2c0a231244bc907125a2682444c2ff120e25cc444811d002e) (q (ReplayFast.packedGroup 6 0x18bc42c875f15461f8433490dd21b60e442298a87192a1094a6d8fc888a71af4344862f10b21f84285845318e92ab635e80ed264a2a8e3af8f7f0d2a2f8c5f3850b0cb22f7254ec6bd18ce318c5ed850b0c5e3dfc63080ed21b929ae0d094d891e705bc53586bd11e6493c96590250e5a3dfc2718b1291e705bc35e8a6b0d121d5440f88f30722436c0768f7f17d129ae316862f190105be0b78c4916fa29ac0f18697059e4b5c54e8a5994b203e45a64a9d8a862a8a535c16f18920b3c34b8a9d25ae2a8c53580f91a512a8e0b78a9d1546312434b86ad10960b3c96b80ed10921e3ca5c81db17462efc5d3950f0c6e0994556854714b2581497f8d96955b2ebc97f8aac974f2f142808bb90a8e342c2858ba6977f05bc54e8c490d2e1ab4424878f0ec62efca878d171a3a05bc54e8c490d2e1ab4424878f0ec62efca878a589a3b58145a64d178d2e05bc35688490f1e312454e8763177e543c35f8b578a7e2d5a5dfcbc5177e140429f8bb897471a245d18d210a02345c2a395d910de14fc68e4d9183423c92551c6970d5a21243c78a9d02de31245518d91159a58142a18d9e9b231a5c35688490f1e5a2453596051a53150c5dc4aa382de2a7462486970d5a21243c78aa31a522b34b0285471b3d34a6b448bc50a02151c5dc4d118d5a12ae424884b103612aa54eca9d02de1a5c62482cf0a8e4f2496b4ac58a96538a030c4d30d4e018255ac6c10ec52a7634b86ad10921e3c0b78c49153a2ad456296051e661a5c35688490f1e3124b0287630a7a364255ac543153b05bc62486970d5a21243c78ab5153a2b14b028f32953b05bc62486970d5a21243c788cb01da436c5628dd90d2e2a740b78c4916fa076c97f82b127212b160b78ad6956b05bc62486970d5a21243c78d11158a05bc55a4d1195461a5c35688490f1e05bc62488cb01da2df40ed8d0b0a7e1d8c07a850b1b61342e1dc85c50d0213b2551c16f1ce61a5c35688490f1e312446580ed15462ad4562d6051b512ad6562850115692a8e34b86ad1092206c425853f21b60e443b184ab1b692a76551816f153a1a5c62482cf25ae03e42a18d16954705bc6908aa30d2e3124167850125ae345c07690dd0a16342a611c67309c92a8e0b78d111a5205bc3198a9d0d2e312416792d70ebe03e4a94853f1a2d219e360875e82df2a8c2a28aa302de219c0b786970d7a4a4c3af48678a8e1a5c35e91a50ebd05be9949131154615142a3816f10ce492434b86ad10a21efc42487a50f1e2df446581db295a37fa433c6970d5a21443df8c23156e219c670416f82de151c8d8d2490d2e1ab4424878f2c0a4aca0b7c5470d2e1ab442887bf10921d046cc8ab7185206845be92c925fe076c19282b10506020c049816f02860c7447c868307661712898d1310d2e1ab4424878f269646c4b02916ea2632a8c2a386bd22621d8a433c1a110cd308e34b86ad10a21efc42487a51846336c9c18b7ca70301fc03d8280a6c7076c5be53299546151c34b86ad10921e3c9b153278b1618ecac14aa38d2e1ab4424878f15461af42a187630c5e4e0478e52d38a0a304a7c0c2cf1f01303640e96b095471af45518bd30ec52a8e35e8aa325a61d8a551c6bd0ec618bc6ba86bd26521a5c35688490f1e1d8c317850b264e4e346068aa316fa232c97f81db01da0ac486d93919eee0a0a9c6d0dd01da232c78e53298d2e4ca26a3c58b1a8d4c9e35e9326a70b1af47998762a707076ca5653819e66581455753738d561822318c63116fd4dc678e875ea6d7575c9ae89aca6cb0c9c71b8165241d4d8e54f8c072c0a3462994c6bd26521d7a9aec2db048a4d561908f8501394d4645b85c4a6971a5c35e875ea68f4c0c50953418d7a18b43b1533d848a24ca99dc1e729714ce62c88904a66f268c80788c08cb317f432c532f8502520c1414c05840e30125bcd4e9165a07945bc48f391e632ba859d2ad2915083e859820f14494ca63178d12a64f39cc3b14ecf8ad63b3a992c62f19092e2e318862f171527d62c58a7893a327d44e8474b81861d2a0aac02702a940b62c8902ca6371a3cb614f438d2a3d0a48fc0c3123d0a76332829c800b11d400240038196000a98cc5fd2a990cc62fe83308047064401141ad8ac206b20a6c60102994c4e35382f69ea701d47a94d4186263502988c68f270536163478d84875b0eb431244ab8d1612aa214c69d08514c3e02b93188ecb016c3b2413b80ba04ea0ffc63b03fd4c3602c95c4a15f0a34857499180f626424f2c0bb13c91d2e021874a9013060c40453078c6a53ea191c6bd06450a76361829c896f04bc25b400582fa001253cc68f2995220e3608882931f1a8c4c7497faa6625fa499d533126527464e88a788a6b194c29a50c98d564322981c5050a22289297ec763193d22661a6834b11314bde7158569122d09e61a28892813309e404c52f58a8e39ca978cc8f0a12281a977c0f91c0e23da975c3450bd14b4e79985011bb218bc6ba52cb97c614045f052c18966498483e52b38a022b1a949c5012a294a2e0d88140a4f3329493ac501191d49b61f484baa2ef12242459176a4cf122425d507d8e9a41f49f7526187d6495e2af84f4a49f327c2808c8aa493554c61d4dcd9b3e14046e6465987d634e42c886590661491e1678c5ca13b58146524cab8d2e1a546554155805e) (ReplayFast.packedGroup 6 0x142c6ba4e05876e15145384dfb82de0844a1f8ebb0b4a1aac1fa841105fa37041658e5d275a484c3af8e251c22381470c8dfb1c5e098c3ad4f318d563cc40b74cd982de3aec10886ab19b10c46808831105aa2fa2632c5df09f642525d7cedf230a47b48b08baf0eb5155e632855697674d1c98185091a89076675d8dc103b12bbe5d98aee968b2c845a287629cbb0b2c6624b3f9ffe39741108fee95df2bbc31b8b3e8f5b577c8b046e38bae1eb420bc6e3082e14ca91fc2470759378e6f18b729d5748fc7558ca92b2917662ec914c8537166432495a4814f570c14d80a699df335c2128ceea82701fc03d80b12901504603f96b6a80350042e0540f8c92583aa04d6bb27f14156516842514393bc63b884f69b2f365c7784ec594923b1410f8ed89bc7415469a4d7d9afa36e42128de2a80f166432485f10bc65112a00d2d10c1131f627d85530dc6105c63e4737a4f61cda9ffd68f2c961b829fcc6510c9e03029fbcecf12e502660248098a7e316649f6c6a50c924f743ed84fb0bf14f9ea549622a76b4ed45b34603a852180a9f2c3472bf14f8e646875ea7bf166432495a527bb19249e9d63b2d254f3611793cb883e0baa9e4cb950c6e32129dfc21f05e14ea6352864927521f6a9dec1e52261359e3198d66a08f411c10846b787461ada9ddc63319091e8e0d087a2a77306843b953b58c662d029d7c2191b8246e29d6caf30c6e2d0266cc3b90c112e7e35f86c1173d3346356875f10921afc33686c119d2206c66c82a319a14ea629586d88827104c9d3c48509754e8648b83708dbf02ec05e83490dbd47de9a48bd4a3b725bc9b6434f8c925a4c104956f04860d3a849c6a50b32082484987da9d5747dc6e74bdda3b63aac5ee539f84924d529cdcdf30c5a379a9ccc3c10b894676345919ca72b18a4311865126d942ce8d3837f05d5428626b90b29e9f3d3c8508000869f15941a75391874640929c6c6250c4e167c21d535982be06440c986dca69318dc6c444a7894e13da998d6b9008e0cda936d26d08394ca66e786331ae935fe8468fe8976b2ed46bf530fa4e618a28f1c6672261455e24b87ce9b9318d45e84d25a3c618d40a58bc0995347dc31a85011775323634a86971919316631986c6959331646544a0b9a4a282c0d18ac89b0f52a46c34d7f9afe18dc5e742518d761afc6e441d7a6aa075c1284aa18d165a62128d4f704a20272505ca0b1a4a2a8274cd44322ae101474c4251817609447c252b390e24ef275cc55d1d714a4e41a86c70f721eaca56527586363e141aa5271879e4bec311523f9fba2f52519ca3313b9488e31b8aa8a3ef18d45e342c7aba20b1a8f1c63514d9475e05f948c9b4713548f14d279b5a4eb46d44cf58ec6493a672cce51bcd32a667a8ca91a4d3656333923e913f1a6c367889f10d535366a68d951b450f8e1c283e30f9d33963198d8898cb332c2828c5799ca3194194832f18ad34960ce819b1a4928ce51981a11415468e50d8633146d44ceade962aa2631a2ca4b50ef8d4e193ca434ce98d7e1b0467450c98d7e1b0467650339b5a14046ee502f8cfe1a140ca84fca05310c43145027a0fe13d27efcbb3179618dc6bd4fdd8c6a379a7e4c38709f1251e040807b1c8e251a7e2d2fb10713ece21882ea9e8b221477c4ccf999e32ea4fec9fd040e286276ecedd080e10248eb4edd9dba100c76b4f35946e0e7c5124f25832613d2781c08b1e69277e19a89de9bef37dc71c4b5b96b62dc277dd3ef091641f277cc5991d9511962328e689dc7101c71c4ee1840e2762724ce411c720fec7a780011c92059c7e24ecba6a63ecc0194ec9879e262484a4eb992ee1f3a4a4c94920520fec8174eab880a0ffc8e94925924a3992741d0332662409a724cfdd07f63f7a722ce53043e39526ffcdff080e100c7884dff9df610249114b3996c212845a04b37966e589c59c4df78dae08847a24d979d060bb47654a319b2e28c26e0d63b0bc2583a667ca211bee378c56c8d03199e37026d8c0510791333e3458cce97172e2c6ae4d978942286a6a7c12920e134a676283f91d8534866908ec9080e467a690c40908063b0a007c00f0c49227677c889d1e053476153824e9a2f189431380810df132561038f448797013c1e543f78b0206d212ed1431ee609748bc405f80be0fda63ac0bb0369319e227946098c309cca9346119d6a3ae43088eaa87ef0fdc7644aad9aa22ab455243f79d860fdc762405f80be10141ff919a80bf017c8d14be7807200dc0004be39c8639241fb8e4497bb3b5c1fb8ed8977f032c0d44bb9a2664ea2489d2031dd210148fb48d191a2244c8778ee6975f4d2477383fd1dc52e9e774920307fe47f25adcb43084a2d6a5d1c5fb24e12e2e9d78d6296ef12846c44aad999a358c63c86d31a95244e48983f71dc12a8e05f9358953b0a8432d4a878ed208b2538d42521923512535cacf029636da479c225261d1f86aee8d4f26ed114e319962682df05bc65c816f08a6151435e932523f61d7a334d67d2111114e0b78ca502de49d42a3845302de49e2229c16f11e61af43f08b8b0ebe19a454e8a6b01da14fc86e90db0722114c638850b18fd114e35e868908a62a1c5c88c95084a06f2535c68910b21d1c7bf8be317be29c45358b768fc305bc4798aad0fc231fc28590dd18e11f8629f86bd0d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ca478c853f041629ac86390112c62421a4afc50926f221243c78af712be075c4d58c7d2c4d328608a9137087531f69da933b277526ae34986bb03ae26ac3af81d71ce62bfe531933121b526ae34986bb0ebe565499445098a8626ac57b81d70a12328c10796c88a13075c34986bb0ebe468c2848da093572bdc0eb8aff0a860a3e147845388a6328c4d58cd4851f4de4424878f2c4e3c641478ace95ff257c0eb8ca31942075c355899f2d72298c99882c1003a007c10a8aff0c1631f2651d3b52c4d31f64cf81d72a3e14f41b28c7d10f9328634986bb193739cc3af4c938d2e324a57bcaf7189d13f62a584fc969b2d7c2808b4c9617229c3024af796162bda62bcbe9066a2fe25dacc1b18921a24b614b0b88a6306a57fd28b0a7a176c1b2887c95ef075c61f4aef853a478c3af43118a7e0c424afc1d70d12257c577921f15ed235e46b899c92bf257c57f8b8303ae2ed414e94eb10922c2a5dacb83053a2ed43b18b9895ff257c0eb8c4319662bfc5e74b0b8d5a5a248d44af795ee2dacb448b0a98670a34a01495fac4e075c7ef4947ad8e257a468c8d1128d2fce2668644971329247628eb296af1ab49bc8cb696a703e48a94aadab664512502cecb00661a141f784fc915f18242e0481780a600ca3f9d32519710c460ec886f186907fe3178df483b32dfc31b8c1a83af075c0ec831103fe323c65c93250a02589c6528cbf191e14149788a0518f107fe0eb831103fe4e146d441ff8d2e0c440ff86ad10921e3c8a9960522d107fe0eb87f3102e1fcc5838311189222bc34b81d90a7a3cdc88b8c45040e07fc6278509140a27e23f9c3110fe62ab259bc1b10b052ab69a58ad6940b06c445bd2c12bf522be0eb91b08fe71a5c7c0466f8ace55221d6c0f91efd0c46188821103ae2fa46478ebb075a17f465a8695151a03e41c8866f109a298c9e4466f9efe19bca80455781f21fccb0243118d2e084475d83ad081a0ef4b5d81d70d5a21243c787a50622492416787592a2e222453196b7109a387411782472ce222dc2ab960509ae2b722abc4d71b590c4634b86ad10921e3c10881d703b20c4416787592a2e2224531884d01da22bc10743118d2e1ab442487a51d760eb42fe8211077a37046228b0714fa081c2ab8a632d6e14f45fc822f186a052c1884557983629f443b8b7f0c6e022c700875e89b351245f943ad875a075c63c8505191d0eb60eb8a710d2e1ab442487a50d563aec304821103ae4a8ca32859309b22814531853d05be0eb4849822f109a155c70e4a0589b21a5c35688490f1e075c3ac950f11132eecb028a6c8eb32d3cb028a5a89b3205c0ebc4d907722ab4108854316a61d6428781d70b8a1a042ca8597166e281a0ebc54309b20ee41088b53155a14fc3ac850f193607645e98889077208442e28d0b0d0616542cb81d700e226b2444c88914092d4e34b84d907721ab4424878f16a61a5c1dc853f04223124619937096a7171434094f0966f216ca088644955b17f4aa747ad8d7e1af45ab47598d1231fc5c48ca30eb21ab226cc5430f5a150c7088b370d56452c1e196b716a6150c26c8aad0a1603d43b14aad8d2e1ab442486ab18ad136634b86ad10922cdc355914b07865adc5a985430c5e315c285853f1aba3aec12484cd0c122ab463284d898af1e9498d822f1bb23aec124860919e659c470a8ddd064a2ef63248e2a96a7150c3ad47598c5e1d625a2c54316c12cde2a18b370a1631e428580f50d121a5c356884917561f4c7084b378a862cdc3ad8ca50d2e1ab4424878f2a1e2d145a94baf8d5a21243c795170ce21d7a5c4c6950d2e32825a9cb530a1603d43b18b8896a72e443b186bf0a7e2ef25a2d3c92a1e2f1a59bc54316c2142c59a484da5ae4a0c1688c5c902f4b4c61447ad994a142c63c475b9876142c6094759aaae21222abd671102e0c421d9c1ab281107be0a58c3483b31694355816f0b26084475d81d904aa0ecc22283bf076e0bf46e08b370a822b241a8855722c2461476f87ad037e00ec0f787590e1e21347c3969b23da10243ad4b3784223aec1db85930a820eb412186090fb6118456fc2c905052b2612483ac94bf159406043b383b209540b78ebb0422164cb5d85a50d56298c1d9835115be0bf46e08a5f1e6e10342088baf18ae140456484f50ab23ae252fc2fd14c60d4412a94651d364a8c2ab82df0c121aa477c86870096134c3d68161202a3e1c8688edf02d204bc52f4adf82de084475d86ab077214fc266860918ca1f921d9c06102de084475d83b3081a0764b5d90b3048e22dc26bc4d709b10ece03083b302dd298eb5c804b066d136635384f887673aec35586090b264fb20ecc16f04223aec2c98cd9166e298c1d983c1086642f42ee81d909a63c120ecc5932d76240c0ec84d894c705bc66c8ebb1b822cdc5a282cb0d560bf42fe821107222d4c66293ad14c6199456f4b538a7e2cda5a2d40f0d4a134c2b394070dc20c4c9ff4b3799b205bc75d82cb1b821aac17e85fd166e214c66290f896771aa44bc4b3799b205bc75d82cb1b821aac17e859318ca48ac66293ad2c4e2dd20ecc2db03b12bfe0f18b7c94c71aac35688490f1e1fb45319627166e14145a94adfac4e2d12531cb3b15be1414531904c95bf2bfc31b8ade96772ba431b8b3a99b333640b782111c0a37ec7984e119a7a) (ReplayFast.packedGroup 6 0x115e2a080ee88a715140774423849258243269274884300bc0ae40ef81de00540ed8b7d002a076c9dd904a865b26d457740ef81de306a195c53f16b1077e168924681df18cc00a81db15dd005600a80ef03ae35ea0dec84910a21e3c3d287bf0fc103be2d584530bea18dc3c5870b002a075c34480ef15fe32bc67c86c1252503be385801503ae1d940de80ef179506f63b2801503ae03de0d08dce81df022c344950701da03dc0778caf0116373c4d789b30a7e436c6db83910d7e21bc0de8457295e4abc211842109460cb419594b903be4c123c5c70b0bea114c00a81d70f163f7c57f9329195e364467c478b802a075c544946b10a21efc42487a51512220457f94ad152518de0eb8015187d17d62a1845388a616ae147816e88a7114c2d581d7002a18dc3c585f50a7a32ac356875f10921afc3c78c31192e58146c7478bac4e36944338c428c6f2a243b186bf0a7a2af22d5c6370b56114e00a84528b5700540eb87650f1626d46d08caf01f23c9c67c853d0b551e2e00a81d717951d9600a81d7159d16ae2d596b90d06007c650470b851e075c00a8d2a8ddb0f6c997466787461392048c0910e1625aa2d5d6b92186408400d81912ce516a681092d5133d0c4607c82e90b564132170c08b1151005618882e1002a0a3c0b785a90d2e1ab442488510f1e1efc99d86670dda267c158940d0f160d72376cb7b10fe2c32333c1d70d1226d45f845a997be4eecb3e43978a3213ea188c2e1002a0a3c631869717fe513c99d42e18c66005433383a315de589cb3e828f02de075c35582fd05c21a5c3b186ad1c620e5c302876506220d3e35c834e872f18cc147816f15d62e0c57f8c2c85c3589c147816f03ae1aac5f6966117c22bfc5ec86c10ebe4f7c74841ed845e3b5200acb41150618cc528904b03c207b4b138667103a0e8c1ce83970b520b8452680150d2e1d8c35686bf0d82211c3cc96390dda294c29f854316a9294e5a4853d168d00560f6828f02de2c84589853f0a864fc400a8b18949b294c526853f0ec61afc52a4a51851e2a0c0b78b0f051e294431996890ec6212c57286c116562bfc5914a838c66199c1d18af916021d8c35f853f16051e2e19295fe8ddb1a5c35688510f7e21243c787412d664bfc80792c90dde1bb4196832b0f164c540a9932320091d9635f92490a9b14fc61a401583c25a24147816f0d2a52f49888849109e214435f874110561efc5718a8301de403c96487651612173c02e84810a9a0052541ca830a7e2a12571c6c10d7e2e446448aff15c5199e3448d110cce199484f484b8c6634ea188c84b0d120c446144aeb8d122ff48d48cc30d592b8e673853f19b526d65d78c3e92bf3ddc20a4881a44629a243fc6350c662dea433c0f9103b3dfc332867125ad1eb62d28d868b5b167c814414d829a482a29ac6bb2429142635e8ffa89b31a3ca0f4017802e436a255c6a50a690c4e189887e86331a3c440429d82fe457214dc0bf229d0a5e03e8318851f257c14786ab03ae1a242848297276a0a6c583829d15d612ac37987630ebe4afc40e8667211203b477a85ac89571b04594429d8d560d1455a829d162a2c6c280902516260e44433429da76a1a5c3568849053a1eb43b1429d8d12555c5a6429b83ae2d7458b85010ec62d2c36086bd164a2bfc5b24297851e257c28482970536079c14e84ab27761c62255c28f12be142414b829b03ce2df214dcbe9051e257c2848297053626d45fb8baf0ec50a6e4da828f12be142414b86ab03ae1364576910f262e12ac14d8e9089b312ac34891bd1d2112ae5d786890d5a212425584d90a7e2fd43af44ab8a02305c1d184aa936b075c147895f068a2ad47398509052e59f40eb828f12be0d1455a8c490d7a39cc3b18be890cf0d14a9986a72a921334b3c8e2b0eba125c276892d26fa0bfa14bc1d710ce3f1c14b8e7319ee1d7c3b186911956327c285850f27ca13342998a032e16216cb5b429783ae30fc4338fc70d1214fc67489b519f21d7c36382d119561eac3248599052d26d60eb8c3f10ce3f1c29f89b494d724b413d49b5936a32bc78c8a6b22ce0c94b3c93f91c55219e1a28ab51ce632bc9a58de08a130a3c0eb8509276a219cacc8ae3164e150c34487630de632e45888c0d16252b8e9da95990a862bec2fa921290cf4ed458b95990d2e219c5924509851e075c57b850915c624ac356884903ce1e3c96e8f192cf92b8e57b850915c62fdc624854318f92fc6a248bf098fb31f434b8bdf27222f8263ecbaf0ebd2b8e1478ae30a122bb43a64baf8c66306a57dc53d19a12bde57181d7051e30fcacc85430e9a2bb47398cf719f21d8c1688a8911ee322a576c6490c9e147c48b4ae3a7de0a3a55ac2491e963ed24d5d68915e5257e4af81d7156a3f7c571967d2d122bb457086970a0226ac29f8ae895c72ebc5834ab592be075c2848fdf15f62bdcb448ae3156a2b8257dc1d71fbe142463e8afb156a2be263ec1d71fbe257c5d7cb7f161b07945774af783ae3f7cb3e895e95d70b3c1688b0c93575a243af86bf15d5257e0eb895f0d2e32ba4afcb67187e3f7c5d78bca8ef732ac3af4509ab320a3a100c2010ef50a3e284828f15ee257cb3e8b7492bf18cc6c54509851e075c6f4445383ae3f1a147caf703ae14244af828f08a64de4423923d10921ffc3d296271ce6)) (q (ReplayFast.packedGroup 6 0x1e943dd8bab169b4e0c96e47ed8a661fb43c9878d10561e6443983250db61b7431c856b1e5a50246ae47eda6ee03c455243118fda1e3c18890a4969303c40ce92da968f0cd4439426d83c609b49a6942e94c329846954b2d97820adc5ac47e18f7e1e5c3d587e0965707cc0f880328c4f189c5968c0303c62e82593c28123ba0a0a07bcd2b01ee2b3a592cbb729aa3092591c6930ebd2c866ff8717177116168618683022907b633a81ed0b092c6e175829b26d92c661dc8210895f0edc1088593282e1f3c17584af04ee11b24e5c4cd076a0f0c4e54b159ab23cf2334c5410b2641cc124929f0b5a24cc48182ad21863e1433487712b4d2c4e0ed888296231a3c9e34b0f9f320cc2278c4f109de49ea586cb032b2e109a584cf0923752c0e238844726552c062a38f7695f74c7c3e5847f2bd2048257bc18d031e4702577c12f1fb622360948faa825b3cec4468123025a39b2446cf3b111a3942576cbbb056e3462575c24305012ba697c873295cb3b844e94ae39e4604bc0918e78957b0e2c3e74a97853e1cca52ac8cf24421cca1ffce3914aa0ffc72045c78916197a1dfc3bf0b8d2a162a381d695074a6c1b949bfa31211fc8c7496592ca18bc4df4a6196ce0adc5e54a598c96583a52ad1b7215646dc7aa8fca94a708449974405880a3c3a44ec36917510f0600e81f30782024c10895ec880b22741ff8405243929462cb81f10b891346340929909a1293624a895e93db49ec37b49e38a822b22400c58b1001003e2c9800e92db12344b641c7838e0812335c68b1fd5067e194854f033e052c33549e1a56205ca31ac2491fb1114e31a845292930adc5bf4925924a4c74579492583ca07ac58348fd8c6a2bca44cc001211a098c80646378c6e27840f389ec9113052c61b4881829658023c2c8810f0a076c141827b010608bc0b990511c2922063c6879526b61d1c70a8173045e020c13f48679292249221ac435075e55fa35bc68b0d6d0f262a383c909d921362c3919c907f18d441f45af8b0e16ba41fc1eb22611e2e2cf8f168eb3376c5bb8d608def50a4b5b44538d76114a31bc1eb13c5114e0f5868b08a5189e2d28b788be3063c9c545aba9323122251c07f1e41115e8ab8622886310c401944538de623f489843e7a6020dba1f1c19309ed0eb61f383e286c307844a641ef83ce31220f0c03125cd070e16e831c837b18d49de419f829635ca0a2d68f2c7617c2077c0ef08a605bc0a281c3037a067c5be81db085e1a5c35688490f1e5a242a388888387067c34b86ad10921e940e181bd0eee03e422980ef03c24d942a38e1c83c3151c68c41c3837a114cb44816f0c1a067c5be81e703c21a5c35688490f4a1a5c54f8a97246e0c9c907908f0ded06f60cf869708a61ab4428884901de05bc34581bd14fa15040e194551869070e3df85a50c6a301c5bf82490a8a0d8461d41bd88a6067c0778a7d0d2e1ab442487a5180e2fe42a081ef1c6d067e2298be92d1205140b780ef033e2a340de904b03b6115c2178b8f0d7e0eb40e1442f84920cdc04985ad00f6240c4998f8511324fe4217862683875a242a38b8c837b114cb448a8d01de05bc5ca86b9196a52f4424878f0fda0c440e1419f97d203bc0cf91fb194a14040e1419f951a077c07784a325ad0516229816f01de05140de85ab033e2df40ed870b10cd067e229816f028a06f42d5869708a61ab44238799059e58e4b4488510f7e48f4424878f02de03bc5be933b03b61c2c31b8ba511d6429cacd946d033e222a385c249133e0cdc2d6807b0126240c49991d7132118deb448a6c8b57313c34b86ad10a21efc423923d0b4a16ac603959b28da0ac431c899f2216443c88845ab8d2e1ab442486bb29d62dfa0deccbf01de114c0a28be92d122a34635816f26f22124428878f0f7e2e540de84a381f2070e2a38c8e837b0b941748199859a076c2d4414588a605bc25182550b5606f434b82cf16fa1ddc35681e71092211c42887a5247a1e643df8637028a4d9468386972c72566ca36888b214e4a9406882890906066449c924c828b1a5c3568849108e1e643bb8cc91a6e1e943c788d3059e1a5c30683352ce220fc61e82f30386051475087748c6f114c34b86ad10a21efc42487a516fa076c54f94ad152d06f62d581bd26f232fa0dec637151a31740de8cbe8c6f114c63545ab88a603bc8d486ad10921e945f485ab0a822fe471b81ef14f916ae2a0870a8947114c25186ad109221443c787a50f7e18dcb4487590eee2e94536960526ca16ac5ce4759973229845c387e1170918de22984a30d5a21243d280ef17d215043858bf91c6e349431b436183420d841b182db1fc91c2e5f78c0a8cd3092493a44a38d261a5c38591a888a703bc2a384a32682220422984a30c5a1aac33444a38b561e2c44084a319721a5c5be928303ce2962251c4a312d6114c3ac869724f11d6622986ad109a212470e878f25ba079c3ac92788947128c0778545206525ae1a28ab49103114c924487f8b321924b4783eb2c7651123c5c5ab0f15219e38594d116f91e2e229878b2d1232a4b3e904b29fa1404574478b96fe114c077863525961a5c3af86bf0a8230823b2c63516fd1c2eb448b988c6f1a2c41a945117ea07ac5cf45f5a04244dc48344a3894616ae2a380ee8947114c9bc88490f1e49e4924933b0eb1) (q (ReplayFast.packedGroup 6 0x15c42a58005230e013c0a983f50f922e74069817d20e2016419c8891020a13d485f840d00de512a19cc197027d00168c6815307ea109c8c784ad220200148384119ad2e1c243f58375265500160be80d308ea15c45ce87c1000a155428c8119217e512c39887eb0e5104665ce80e106ea057425281910fce4c348c2932d067204623e0c0d3101a1fa4394c375094912b68c68427231e11d42b88b9d20e212b40c390bf07be14642aa880b1d7e4d84b4b44ada31a41c45ce944b25121c14b4b8ebe884f12b48809071231a2e7475f96970dfe4c7c3e08427176d12b675f918d0aee034c0a983f5173a5a5c38487eb095a0dd6222844f179901be75f8b9d265a4a249a18705050a2bc40378f7323964e1ca8f4333859e47cc465415382a6461c75f8253880e018a0a9c33302a646243e48b9d1d7e1004394825325121f648c6847306ea1f5438483cb95e25b5c7b943758666054c8c4804f0f922e74b0a83d923160dd448a83cb0b2e2fc45f647d9973a119c22c8f7311de462a394c15323121f245ce95f506fe462c477842b9eee3dca199c15323121f245ce80e1254641c485f944b25123afc129c705173a10047168af1231a119c7b94153809e1f24a16837d078e11145fb90bf2da600b406b80e320e2054c2c8935282a705fc1be8b9d079e0fccade92fb1d92462c05f846f231e512c28e872926161f640a9842b060a094c1994bf78f92013ca16807d01c225f48a24bf181c245123e4c4eb1d7e1f248c6907117ea13745ce91870a7e5a5c37f931f17ee15dc5f84bf7973a5914b4b4bf588123afa001cb9d1c5a000c9448bf1a202512c1ef90be97db42fca25907097b35a5c22383791e8e1c023e4c547097e2f645f6918b07ea461c1bc84dd173a12747b9804308960e9c3e4870917df2bc475f4bed8a8e4e9a5ecc547274e3afc2a382bb2312462c5ce88ef179b0f6c7b94bb9ad4614525dbd44b217d23be200837b86f611e44778af0854f0a9c8bc4bab88923b325cfc44924bd0d86a398360973b353c75f4b99889e023a213c3df0a3214dc213918a972315dc09893f50be52e3e238918a971b101c20091872322056c8c44b8ba372506a431c69f297e445436d473590c63e5a0d9c1b30e6a350c0754b879b5634d46268cbd15b64d3c6ed4b85a51e31325c1c65f2812196a5c0d5f70f1a4ad49ad8fe1279a404226cc4c301f213625bcd5d117512dde34690e096d336547bc4297a0420924aff887d1e9616b433f831f092225cc92e8296966b0924aff887d1e964714248925d17511546124800e84030bc4b38855104012bd634d83351f11278607888d3033a2782410c2e710421e542d98ac98fe2308a293c22f2796149a552c6052411284e35d94ec92a713d44a9927693c74aec4a984f4931f3f146ff49558d3a1a6466049539c121a8c26a84f6929f0fe4b0c87d10ff2145a44cc5372c5920ee34a923329791fb644c8d7e8f670074b2d46ef80ee38a2359ccbd0beb03bc657458f95ea163cb3194f9170117569ea92d88b1f2da4b318bcc80c7018c60945358d8e537c3af406380c6358429a801503b62df463c453580c635842a38d450a0215146a8410fa8ba4dda07ac593253e092482781151f6624cc48196af0bea108a031c58f0a8e018c50980f51aa2140c6a240638baa31e4a3e8d0d01ea35440318d63021e355c3458d3d0c6614d22eacc7928fa343459a8c1301ea35440878d5700c6358c0f3958d0a9e15046a540f5821e355c07a8b3518261cb431991f88b1f34f40878d570c6631e459a8c1326761e5c34580f50d8d16362c9824904222b240898a6285671a6c17895b51075043e9548fa51ab631e459a820705662eac0318d630b1e07cc0f8810f0f1a1e645a38ccd0b1a18e48398b8a8b1b31e40318d630d36304c167878d0f320bc4192923d05662eac3518fa51ab6255407a85d50d9a35742a5859310fa263c4bc410f8b1a284c63c810f1825163e2c68fa51ab631e459a820714260acc5d586a31826018c6b180f50b1e35745c5810f0bab162c34d87930f1a20ac91e8a790baa538426083d109f9163e2c98211021e1e343cc8b47199a278c531458d85662eac7d28d5b182631e416780631ac60be459a8d0d2b5e1e6c37d879d0f1e1e9443887bb05c651b40ed8639171652b48398ccc856731e460980631ac60acc50982f9166a343415b833d83c62482159cc1318f2043c3c9876d1f4a356c0318d630d362cd40f182b31ab631e459a8207025208a2159c2cf040e47bca8740639826018c93b4111868a2ad436d9521153a496c1b840638d3e1fb466686b31a1a0d1436d86390eba0be45098b3518f20b3c29986c912a6253c2fd8d5b00c62eac5bb810f91a62a92031c2070d3a0b3ca8781e32d221e4c3c6858d0b1e1db43cc957504520bd417882b300c60444087833d0f661bba359cc790a661acc5d592bb0bf6356c59a8b65840e2d52359c35916ca1c543594b658fda33342998b651a8a31e4167869f0bf6356c59a8b772c0a2a925bbc69d040e1e4c3c6882b0f320bc419286db156a18e47968d5c96cb31e416787ed199a1a7c29992bb166a17ec6ad82070d3a2d545d58aa50a7e27945ae8543064a4ee46a84b5d956a224a5aad50f056e4dfa3f6cc790a664aec2fd8d5b166a304c34f87ed142651f46869603064e1e6c3ce95b90f1e) (ReplayFast.packedGroup 6 0x3b6a0a8c1192202000c7fe816b02ee004208cc08100063ff45ce8ebf0186054c8c4840115e2046485f8169096e05440088231230d046675f8b9d02a646242008af10e0a1fe438087c50dfe1f2c20f8119231e000c7fe8537030e49548c384e306ee26e41ee85150756120441d4187883e04648c785371d7e054c8c48401031e123c061918d0ee24a140c3907082a7107c08c918f031e08342478ebf0102000c1c28153217e14dc8ca877102ba057c00d80e7049604f47d781b282a70e1406180031ffa05a425b82a702a6461a0c3cb9d0ade061c2be918e830f11cc57d93fa8307107c08ccebf0186003207ed69f00cf103c8c8400da316000c7fe8ebf00722e7400687e323190036242800d1d7e019c25a845901f7094c8c3406780063ff475f8039173a03ec03386ff263e2b9c83840fb9d7e03f407d88e12396547c205809923123dcc0c38119217d03f62b780031ffa00e45ce9187080e138cb52401180063ff400880d920e10046008918d00063ff401f8b9d05760dfc1d48ebf06722bc443084450e02095497980fd09ba09640c1805128320f1c2de841a84b3000c7fe803f173a463400882bb07523afc578870125e603f426e886104aa0ce4222949f03060144a0c85bb2bce45f412c93b322f1060e12a808303064e4c12e43cb86fe1d8427d43a987fa054c8c442bba31a000c7fe803f173a462c2248ebf08120ce2008d18d230e100c8c69187173a000c7fe912b0e1e1c9406484e325c600445cc42a78102000c7fe803f173a2bc419c844509f6226428c8151217d060e75f9143173a45f466295a0830311847bb415387ea060422c815283030f3c1bf84fb0a7a14fc15d83c7078a4634028963d03ae1d620a8c0031ffa05a406d86ff0e024e24386815100063ff40b481830302463c8c2848f11da225c2aa423d867641c20bbc17700063ff406d90711d7e032c4d284b70e72461c0a882318a3249520d3c0d12815061e242856f034e44046a182850462061c838423180e608c40618ebe846311fc02e93430e364cfc28c961924aa461a0d3c0031ffa2e740be80c502d6069c3a7932d058641c208cc0031ffa15bc0b480031ffa036c23f8b9d1012146492a91872c32558c97140e5888a11241e3804b1ee5035e0018ffd173a063c0c99071220242fc0b286fc813b5a5c9e88b028007000c838406d8a8a0052001c2312312035c8c38b9d000600bc07180e501c242fc04e8ebf007a04648c682a7047a01b2153c487081e4a1a08ccebf0006038485f80d7230e2e7411e9696813b0394071802f0462462406b918707ea100c39d400381ae461c00184071d7d000e04e90bf000615bc5ce944b0e624a243fd87050a26137475f8b9d0795027602c80d7230e02748c7818707523afc153918d08ea0462153ce1f07be14fc75f83050a3208c48c484871a86042c14280030ade2e74023804d1ee6450c0398af101861bfc38d9367090646cc15391928753035c8c380030ade2e748808ebf027e0dd438287f90a261374083409d8006064c43a809d2316150c28c8107027e035c8c380030ade15fc8c68b0d1d7d0dd601e85f28463000c2a182310a8a000a118c375231611e41ed8f7301ae461c225804306ee0fe4001856f173a08c43e687d10f8a1fe41d480ef0a2d0dd61ed8f7306ea46341e880030ade2e74838849b137e15fc88084ad2d1a42fa256cec71295126e06b918707f2000c2b78b9d04621f4494487f92896145c85f801501c239ea1bac0d7230e0fe4001856f08e60dd40648f5f0949035e06b91891d7e100424d918d1d7e5a6c7b9804f173a2bc437f8705263e1fe425684dd021603845f644ad800615bc5ce85128937035c8c48b9d07fa126c3f393612dfa462c2568bef1ee512b623083da8937035c8c48559095a0ff4239849b009e000c2b78b9d1d7e033c39484a51ee6111457895f5079a1c1420d87f90b7a005428b44ad87fa11cc1bf918b2dfa1f9c75f80030ade033c39484ad094915668c483fd08e6000c2b7855906fe151c8c58f771ee603245cf455989ba46241fe8473000615bc5ce85130fea1fdc3e587e72c2a462c27a8559091e58b44c184451ee6032425240d781ae5b4c2a1800281af2e7406b80e120e242fc0bf87c11ee64d7c39887eb1d7e1ca6b4d918d07b6000c2b780cf08121ca23e0d07101c242fc1be8b9d0f820fd44db8ebe8f8341c407090bf02fe039407180d7173a4d7c94487051d7e2bc4204873ba31a464424392868233000c2b78b9d02311ca62228461171e12922aad179123e45f21bdc40b26e9054e5fa918c800b13ec27940038006001422d815286732bc4061873a82a7000c9d38005a31600148c3800302a60fd45ce90712322103c8c48ebf007a0decb0a8f730fa21f541ed92890e121114a2585f3182242fc19c910080db3afc5ce806d15e2472ca8f938f1ee501beb4d8f72800b000c0028459274d00168c581530006102c8c48ebf07ea2e74b4d837b1ee5000e838918d00de463c0a983f5173a00148c48ebf000638b428c9289289642fc29b918b18220dec2228bcc895b11247b94005800a461c0a9840d2321109e164917c820b1f2c98f83d900224d7a037d18d08ea15c40a9806f220241c42138ebf07ea0412213c187173a4c7c403944b0aaa42fc19cc51907bd041606784750ae24fea037d18d08ea)))) (q (q (ReplayFast.packedGroup 6 0x7060c1800d038e0464614850500c6076458d841f0381071e6278b07030600345fc8119185214140318be90cb259dc62241c1989e00345fc81b3186a04646148a7d02963f8440287ab1a9100360d98183121607046248593038e045489b904f0c72003462780f5085a0e2c27d867f09fa4a52006c1c703060704624858d160e07c42c981150d561ae4622820517d2081c006896b05f9071e0d481c11892242c0e3823b8e9a43bc1a6834b0181076679581d6838f313c34981a9036630d435f875f0a8a07620e0c119249218340b7860d0366151488b8f1d023230a461a84c30d7e1a2442b92b52a6e2c8c62741b38a7a06a608c9248834b164c08a81f103e65af421c8032830f09041a0831e830703bc61f41198a8e00540ed8119065a30fa08cc54d034a164c2a380150306061c0319485038e2c1c2a18c45297a21243a083b903e229f461d86ab1216437407681a9189e1a9c90b81a72496301c00b93d917d20bf410381188353061c03181a503062c1c2a19485188a52f44238799247a30ec863863920e62fe45a38be8834f1a9c90b95b305be0d1459a41a58a8e061c0319485188a52f45da8848830f150c2858c3a8307150c3ad81830d7e15320c1c547002a4b847be8b7f18361a2448587d31092133486e894d290a1a9c60a41818a8a30ea0bbc949160d054e1038002800b59d4002411b8d1e046a0a8c1291d2d04ae15b832f1e9903f64f889f703c6279a07dc0fd01f62d9c61f8bcb03c62df465740fb81fa249407d8b7f020b2df45ca40fb81fa041449281f7059604ac603894901f504aeb4480fc820b26ac58340fd8596378c0fb858f01f70bf48aa40e58e3216aa06dd5151bb10366338925081af3a1c85682232161034e10d86a512e103168f48f13044a45d2050c18b1de1027e04082fd02de48044c989c1084a25a204ed0c1227d026e05886a704f2147a046d2f7289901a69e48b7d03b1019e34a8954807346bc9128fa32462081c2258c868023454c53a88831521000e001844500ce461c046801108164634006809b2315000e5ce8ebf00220fd40018ffd0072023403391870816463406780690e121fac00696372315019e0018ffd09c62e7475f800d23160234008803907ea2f64033918c80233afc07d809f231a00348c5808d2322056c8c9847d1d7e1024008918f0ae20272008c0a100224404001818f027a06d2050c545013e4634046919106fa00348c585432552039476983c503ae362204fc08d090e0e4a04ec00d2316000c7fe8b9d0072033c04e8069230e1c243f584a5088a026e224842a81330c5cae1408da0e24624006918b00063ff45ce8ebf00720264046961481333afc2009188811b1f443ea92890e12027c161406f880201a408286fe802301bc0088f730132461c04684451eed023683880031ffa0234037918d0aea034c006918b08f612a4b6f87e6813301bc046918d0aea00348c58b9d013a3afa037c09b001a462c0379187011a11ec0be80790131026e83880031ffa0cec75f92890e0a4cb43a780a1050a000c7fe806f230e0114046817d173a01a4095887907ea121c25e856f018a06a2037c08d02fa000c7fe8b9d00de41c419d932d25121d3c38280d7050a02840d283591d7e026c09540d7811a41c40018ffd01b200348c5847b02fa01e45ce91d901963afa062c35901370ad4213406f80063ff40b5806e811b00348c580031ffa023423e9193018a3afc01c85f30dfe4c7c11e408d8136464c04680c5971a3afa046c09b232602348c2817b231e00348c5807900063ff475f8039019617cc06287010e0a0a2c148870d0ea245f468d80db01ae064c7b98577217e09d48c68165096e34fc8c340db82f6000c7fe8b9d02d63a4c0d381a504aa45f41ac917a818b015c06d409b80063ff404d8f73018a02348c2829902f600348c580791d7e015c9a189a520e1026e04d918701fa3afc2048401231a4624233837a81fb02348c2829902f600348c5807900063ff475f80570072032c06dd2e90be5026e006918b00f202348c2817b0532026675f8057080e032c9748374811b463c006918b00063ff40ca8099091223148bc808d230e011427183791d7e015c20380cb06ea1c049b087c5074e112c7b9807b0e06464c377817920e1023675f918f032a026424488c522f200348c5807900063ff45ce80cb011a2e348c982931d5e41c2046c0cb00063ff401c918f032a026424488c522f217cc380870d2d363dcc0b5808d123e09548be829f058902660018ffd173a46342bb8ebf00725b3a008c0031ffa05ac008400d8136463c08c8f73083e3afc0068153019a46348be845d01fa02648c4840100063ff45ce969b002a461c2718bb92c31026e08c8f7308c604647b9809b00063ff40bb9187008a123c0a890bf01b601d408c8f73173a09540c0801f009210ec21e8ebf228614643068057080e1bd4880820d050a090c8bc81c104761dd49b086e92d2e0ddc8c680fd2311060608c80971ee505de08c81811ee5054608c8f73010205448c7848f0a6e064c060887502be00b400d802f01ce025446f902104821c0c14f88bd1fb1054620f8151231a054e75f80cf0019054629881192c223dca08cc0031ffa2e7401f8119220203140b581830022463c2428151217e14dc92a918709c641c406c8f8b04b615bc22289b10d4e) (ReplayFast.packedGroup 6 0x50c04184730f1e1ee41b1835f05620c94141831d0a8e1322289cb07055603b43a192af0aa9099619b86c3160e2cbc13289eb087a2d8452d81a1055603b447385231a1e144c57993ad11fa36145b3817321a64f143a1451388ea0cdc21e8b6114b62cbc0d08b07055603b4289939f059a2c7417293330f2a0ac43a394c32215148e23a82ab087a148c2a68b750ab24e7c2a484c9085d15665a7852316b2130c19b86c3087a2d8452d8b2f03422c1c15580ed15e61ebc47e8d8516ce3cbc459454d887a2d8458382ab01da296c59794dd1639148e23a83370a2615049d645138a820f749da4475960e2cbc21e8b6114b6068415580ed16524ddc3c787b906be0c9c58e4337960e0aac076833728b62ca219bc2ab01da2c1c19b8b6f0d7a11d219bcb0714b60aac076843d16c22cbc0d0950302e6020c8e681430a262bcc12490c3066e0c7c16681db2b81144e1558b07165e10f45b08a5b034203b40458d8516821afc2a08b5889431404a3e8b7288e70aac0768555160d0aae155832b96e62c1c58e82bf8a464d8c00a42ab94b60cac2898b07087a2d844738b1d057e14fc2a390db28fa49dc5ac8b4113d6067407888d313c21e54041808b0e8e2054579847302861284aa4929d055615ac16d892d23760a0a250c6bf160e10f45b08b7524de1144aa842bf94b6144c29f8b590d7e10f45b08b2f03422c1c58e832b0d1e239c351854721b61ad45a082bf0e2a018c250854d16ea15642a58813276a15c62db89ca8ab34f5c0ad94be8a9b10f47c18b608657144c195854d16e62ca452d8b1d087a2d845838b4913d6052c3d186d3165e1de45ba454d887a148c5948513160e2d84285806321ba00549da8b128a47151c289c43d0a26437c5b945138a2651f421e8b4f0ab22d82289c43d0a262dd45a78b0716c2148c59745138a9a2d3c2898b2f2aee4aec5b385ff163a2db42c3869d14b62c1c21e8b61034258143c787b906be0c940848b5909b31afc26c45138d3e144c89289ea8ab3140c4f5455591962c722a6cb4f087a2d8429ac4ff00c5148e52d81a101f24fa458e4513969e10f42818b60887b2c1c21e8b73163a13f69b1806c87bb5aec1ee412b8d3604aa268c5e11715133e77e9708886b133c21a44cb8b321e2a23ec0bd08f913260718e7a896f046462644ad8d522812254d39b199d12967099012893700ec479448790f65132242c4d51f910eb62cf83ac88fb02fc8bb443d887a2c1c52d853d16b22c7459785430a8a2d3c5a082bf098611ee1cd855688cf03e4261814b1dee552c866443d960e10f452d847b08ce03e423a439b8736018a23dc5430a8a14f452d8b4f276a58945b7859316b2130c07c93ad168209745948ca1085a04544b58b1d059a0e345ba869b0aae0e6c96b80630c022dca23ad5511639119e35f853d16b109961ac8467023a4c82131c26304ca5422233ca5b16e62c1c078846688e703c4a8244678eee2c7221ec543169d0afe8a38b67057e2dd49558b6d0b0e0d649da86a3160e0b3c92881db124a10f436086bd165202245b7443da28e2d9c9558b6d276a161c5a086b7169e55447838f78857f451c9da8b4116ce1a2c47286bb065e2c1c233866b057e50143cd886901a210f2233c32f0d76451c9da8b4116ce1a2c2398467169d11ce35d86b688cf296ca578b4483db0ca40f6445d8d1214d222cc6971ed510f6167946d214e291c952848302fa223a215cdd7194d02962c580a4884f0d9c4678e97024e39c214bc325046f0a5c59a423582964adc187417b8c925a3c35c824310c502264cf86470591021e212862f02964b6c866937702f61e4c3c6879510664ad49ad8747248a149480881710ce613242658235046e0224043861309064c12205c593003e0f0c94c91a704224db49ca80bf08750ff6b638894841b08343ed43df8a8616342a383df07720f0c30484bf0eb25adc2e082410cf609e483c865705fe48121efc53f0a864e0452885c509a21a0c33d82ff0eba13dcaea938a87bb06942c643c79aa60f1c69a950d18990f1e69a8d530d7e1b0433886bd1b8a34146f98c4d0a820d8c5c387b915fe1e3ca5243ab946e141c6d043a98a7e1334017902d01fe0ea433f91332c510ea601780eb0d0e3a9c0af84f5017a4a321c9c5071b310dfe0f382b70e3a2a1a1bdc39d0c66079c2da933a86eb37e41948d34808b2f9c02280011cbe39944b38e60808b00fc0228e428677157ca5f4339908a45448a0432d92a652fa148d55918a20a44604958517f50c36014801911ba07d2161c0f916ed0aee31d932710da51b215ac20719750a9e56c8ac1084a2ac214cd05514850a4eae785c08523312431d8c50850b0c6c18f82dd2ce509a66778d0284bb052c5c0425b86860dc20f5d66115f22b840f58b1684b342d45b58bcf03c6310a07ec63701f9092e4d38b050342189a11ec58f22c9081613482e6838f314cb0441c193f647d20d9cbe9040e2c1a0d4c6ab208e075a08cc00d17f206cc61a8a7d17d22c1c0a58119064a06a208cc00d17f20b540e381c1023230a40d98c350986148c186854b0f4e08243ce8873188906a60e0874d0351071e624800d17f2046461481b3186a130c34481c714fa052ca9c86ad10921ffc7f0860f0e462fa20e3c1c1023206cc61a86bf0ebe24ac92441c1836630d435f8c4f038e070462486311645)) (q (ReplayFast.packedGroup 6 0x14c94e40a1a5521c5c17c81070e1e00bc93b91470d46175421387232a6608dc0508725081a0f941f485ab0cd624b4398c731063e0c6c0c9962a8e630914005881681431a8c050872589f21a1491d831c814308dc93b91470d46103420783e907c60dc4392868509a613bc050831c8e4b07840ed927b0e6e07ec166804905ce004c3c98e73293e207c74191631af50f8ea99892d18c23e1418f868507c51c8e01792770e1e4aa417c81070baa1c5c351836511ba16ac24483e9120d122627c84f509a638cc95091bb082a12242bd907e8bab4aa438b914703ee17541b285aa8bab451c0fb871724ee1a8ca99872300a60c742ea87250b551ca642a84f48e4b4fcc47140538d0a1a0c16d84f9081a0f942d589790016014a391d2a9228e07dc38b82f9063e0c6c07386832c5621d42d5836b22e204b431580fd147a3fda213d2a905f2041c38b871d255208dc17c89f90366109a11bd533046d1c766248657225e06cc8054717843a438c3c3470fa5520be407687170e1d1c6e3518345156a04244f288928e2f4aa417c820f0d4600bc93b840d1f79101e32390da805f101c017470fa1b6083a386d13921b5101e07686a325520be41f9820e8807134c3b843f3899a436c27c8f7b09ed00be35192a905f200bc10e90e30432233c77e821b1f2a007401887b3063602fc1f984f909ea1304269854b07da133c3f6840324b604b2201c9f91412273c77b89ee87db09ec04a402f8d46101c01784030e1a13e435186b10d0a13341f692a905f21a8c38184f51666219c031470d88061a8c27c86810d62181c89c85c488074aa417c86a30e061c34201836b0e1e1c5c7928df68e2f04b4572470f89f2134c3b8812d1bee2b92201d2a906ca1a541b582f90d461c0c92186b10c0e16f4b1484f91656134c9ea877108051c3695482f90d461c0c2d5843d09ea4aa435186b105f21c0c25385bd09f238cc20144a78d46244221ed2a905f2496c27a4403825a018c38e8ae487db16f4705402f8d464aa417c802f070f084c08395bd0517133427b402f894e436c203805b255200bc096836706d62b8c2d5857f0516088c72682ed030a0e1ca588545087a31dc2818c72870f0f3c7318e5f0002031c021844b070e4b8438b846d1cca100c638438784aa4d1474a846f01d23992017c4a7079e101c95482f913f22b94017836b0b56076c17487950e8e0b943b3871485cb065ca61402fa5520be44fc840715ca129c1e786a30e1a1c6c015802f09aa0fb41c384f7059a0b943ca87470e46020c392870f120e0dc2387c3650e1d1c960a181708e474aa417c8ae500c61c5438e819302ba14f425e471d9dc63d3a38dd2a905f21a8c2538ae50e1a018c38b83f32b7a44cc05e84f71cee1dc4190831d06ca16ac76e8277044638e2386c3cf0e1a020c3c487170e2b3a0c23689fc8e1f0c7418f913304ea48e2386c9f914124ddc3ca87470f1256f473b8171029628ac10389fe894f1a8c35892a905f23e4471380b3017a124c25384f72c5639dc26687711da616ac1b58365063a04b459f8a090e0a44e46fb470593be274a253c7b3009e129a203c6a325520be4203870524b20df438686692cd91c3672a90070e1310240314705a5520be435187031caa400c318c40100c5101e95482f9080e18c403147039f7a041a203c40700c51c064468e54880f348438b82132002101c72a46ff83ce18cc1d188208dfb079c07246f58b32177c27d86228dd34aac28680628a0f141c61446b58d3a209453c85d109821e82213d2a906ce233c21381518262054234ad533026519ae016801b255a25e2334cf172b65191e20684f88c6f413c62e400f8aa2003c9b78373266a0db2318cd29080e10048cd460f97ca03e454445e1943a30746b78c2b19ad0cde18183368b6b14fc560457f928239d2091c5ab15de15fc09189848b572714722822504463f9a2cfcfbb1c9e088c7df458f81ae3a3410f8e888aff2bbc73a42a185422a5a2bcd2c5246905460a890528aeb28d44eb8c951405033e2a38b0921b5030e06180cf019238ea061cea501863d9a223cf611ece111c7b24559859e56341978f5b043e0aca2aac6c7233a1e5cb54454d972603bc5cb45238b262de4007451b8a8e29d2289c2cf279e232a264c587107d12862c3933b03ce236223ac2b703ca1cd2239c0f9072b079c174839515921e5207ac0f512d619a2228cecf23811136319872c887b14341c94337998a0692195c04f0426040ca7985b72b650afe0ed8a848557164c89a41a586560994a3e8b1d02da2bcc52d82ab160e10f45b089eb020e27840458547168105b61328a5b087a2d840b6819d13d651f41954173857e2c1a0b6cb07055603b42aa8265055610f45b0816d169e1284083416d82e6151c3cb879504ca2c1c347801516e605b49da86c70d761b0435e8b75165225ac5b7416d84ca0aac0768a5b087a2d843a3816d028620540a6853f00c62d6459c814b24de15e459494a116e905ce15580ed14b610f45b087950e8e05b40a18173102a1e3495a82650a8e2d0419b81a5089a11442bc853f16b2052c2a7851b165254dc5ba41a583b64abc3cb8b070d1e239c363886f11061af45ac8b29034a2dba19bc2ab009a076c58393b503f6220c9508b2884cb296c21e8b61055603b459781a1066e11d41328b6f21e2589428991cd02e6) (q (ReplayFast.packedGroup 6 0xf42a185068083436c02883c8807b4aa461d82f90dd227e2010c6a10d6217fc0314013800200f435086b10bf617fc03192a905f2095c2ec8041099a13dc0098937146e0194b2a804f008e150c2a3962d097e00846bd40138d421ac426684f90bca17ec2ff92a905f2033c0098a3680831a8435885fb0bfe018c95482f9075500f6000804103ce4aa417c86a104ae1ac42fd85ff00c600f4266804301da151c86d853f0a860f2402584bf00a238f427c8eb709f628c475a80f10a1a1124553404380c6079c2a3854300860e7450d850d1ae9010e021885f06563ac2021c0cf1ca500f695482f9020e083c01e8707078a397a01ed2a905f2018c107803d0a1a15141c940418d421ac42fd85ff25520be40318065140e0dec50d8547041e00f65128f35072900d60f38782805f0c942894013825a0dac0914001805e00042a3803507b64aa401786a30002133401a82f90076004c92d84f6807702e427b4013805e00042a392770d464aa417c80351f7a103429f821307d210ec3d98219081e451c42f854309ba0fd401d8013004200f487e90f7089e111a01ec03d026201044ed4013a5520be401783f5228e00042a185470d4600d47de9277081a103c3d982190a7e084c1f4843b0076217c26e8013007a0104557403d9eda38f47b78f71007a010a020c04102ce3a1c85d80a92172010e0988bd880273d4c87680c321fa426c87b835b21f63d5c238804306ca0de44cb90f5074e023c0a380130f8500ee26e86ab007601bc0508053033a024404a40a19876079c6b840959ea63a7c74b8e851d4a38ec751804300b606fc4cb837902924a9a048c22102a101be4fc81e7142d00ee0108221007601bc0988fad0be501be8818f590896441a029c51b03ce2aa201ac4cd24ee1a8c203401380b6591a005c1b3188900261038cae8003004c954805302660be4083870f005e49dc8a386a307ea1aac1ac812d13f228249bb82d10f261e3440f876d26b641a40048255001600042678035081a103c1f4806f146a280c1038e552002319c803406f8002079c03794610dfe18cc8b18a2280df00047268e511cbe39941168e5502f2113c1588715046e0dc49d096ae806b0004096872909f213d42ba84c109a6152c01a8e551c722b9201ac2d128c2218437f8ef7143d002e95482f9020e04b493b86a30016103c27c84f509a650f40c582c10fae1584234854880174aa417c89f905a21b040839147001607840248035082a11ac1e640358d464aa48a3804903f649ec26981cd04ee0be44fc84f10b061524231862914824afa005c08325520be44fc93770f2a1d1c0c583651f2a002c59f9139082a0fa449696790e0a05c41838ff91cae08847f44009825a0fd40fb80fd1ca63f447d480cb02f202440048ff50aee145c3a98bbe8013103c04a80091fe200d47f9847900dd02467e8817901960fd45f3927f17221b5c7fa840f0e51004e017870f00a64aa48a382f9020e0dac351801303ee16ac910821d21c6086410d92df090a00740e980bb017e31d426980950c4a1fb42218545012a065c08383cd07ee3a0c5328b7b17364b6c5d6401380a64aa401791470e1e0be4083836b01421cac00983f50316076c77e81e10b3e061c00080912db2031c7d58e55025226da063c107040e031c15782e513f22f845f2857f0746088c72f42e585d21e4c40f91631106316a157c633195d031e5ef8c8118aa4eec2d74091800209542228959006a0abc72a8e591c9a081c0638090855f5224a3042379caa0abc72c4187a552451c17c810706d60284395818b1dfa167c03a801306ce0fd40248277296250f423181fb087a11142a2925b039a0fa463a91c11dda18a432f8187046e0b945728a090e0a3ffa172c57f0e02088c157c05b1cd642bc7324187a3821c72009d2a906d60d9c17c8107228e49dc3518187017602f40c78af7035e086c27b84f509aa103420785ab07c6076c0fb8013055e08de0ed91d505c9061e0c3843c831716ac10e827a830f4aa417c86a324ee451c083836b06ce103420783e507d202840c381db1dfa07dc0c581fb05be012400987370d0e09fc310861d08da3a0c7158a191b06334c18e8c8280274aa417c810706d60d9c0cb84d309de470467883e3046e4fac0098e8322b6359482b8c18846f1a0455e8545046e0abe4fc8c270a0630ea11bc2af046e337a1f1c9d915162b5454a831d866a2b8a157c2371412140c6794237a5b61e146de83351931062e35181c9039a49ec27884d32382062c13f862908c62af20c5c1970cae4fac157888700263a0c5558d6519a630644148d6a830f1a8c2d59221043a086410d92df003a074c63a84d307da15143129297099e3a0c3f68bb0814300b47ba82190b55014e95482f9020e1c3c017914724ee1a8c38b80530142109c229840d081e0f941f483e306ce0daca9982370b5619ac0c5818702ba39dc2a0853729620c720c3c187110e004ca4f831d9d0636020c5c18f031658ac18e43e3a5520be4083842708a60fa41f29277081a451c35184892a6608dc1b8866b125a0f8c3984489a5520d941a1834111ba0302229c05325521c5c93b86a308a60d9424485aa88a71a8c3924427a552451c0fb82f9020e014c38b85ab06d604b44fc8a3f146a114c4f940538e2e451c93b86a3068a548438d953302121ccc0fb84a5063e) (ReplayFast.packedGroup 6 0x30da01cc6bf0a8e00441dc8ce5001e0c041dd83af0722030c01c8cbc818703c42da40398d7a1b042c388cb1c0e1e4c3c78039103e1ee42d981db1a6a34146f989030b510266029800f00220ee4a0a83bb075e151c04c8c4119ca34b451c8cb11ba2068c1678e8f19f6026c96792bf064a1afc4bf8db8813703c456840999b9e143c51b4053801e00ee00093208073009c08140118076436c01c853f001e151c109885f0022026486d93210602150c0dd924b211614fc2a381cf082a107402983e90b72485c3e74011801e00e486d885f042600ec99083010a8606ec29f85470aa600440e780528023004486d849d04fe003c01c924b211642542c98243242e171a01dc0010022003c17f8a828023436c01c800f2496076c076908b099a150c29f854707b609cc9aa809b00020bfc01d86050b721a1c90b82130d22148c2ed80c3032e4a4425d8e47002206342f040c387ce073cab68e471435026e86d853f001e00e4139804d0a86151c0dd93210602084c2ed81cf00a60bac0de4053860206ec0b78299018a447201cc00f00724c84007908b0a8e436c1ed8281043a150c01c853f0426014c04cc4fb2b8d014e1ed80fc8073151c00a800f2116436c2a1800107b600e4302803ba4da106201cca5107be294a007c547099a216c02990db0a7e003c10b803911ba00ec5f98a51013252c44ac409987b60a0a01dc3e501860784141849d12bd00e610d83eb07d20f94266885b0a8e025c02990db0a7e003c10b80ff0e7a00ec0008a9d013200e40c58965013624a46e1875e831700540468b2b1b8654ec64d40399bde062c5f9808d14a241e4302803916e5062e47481531269026601d8001045a086c1f583e500a60d9420e86950c0a29445f9403b899a216c2a3809700a61cf4116821b07d60f9486d853f001e085c07f816f046e1a8c8a38361007651dc04c818a846f0bf46f78e471686054c643422d84360fa42a185470975086e2a3821b0a86499c27a421b80a6105210bc4fb2aca13d2007c53f0a8e003c0d3c03101d5003e02990db099a216c10b81491a1e14fc2a1854717e60f9421a821b0cb208440d38523048609cc0078135204e0dc210dc0530a86151c1f290db099a216c10b81491a1e559c20980011615052601496bb0291085ea3b80530a7e151c266821701d6191210bc0530a86151c1f290db1a1e10d425d8414831b1ab4424878f013b0ba425b4053813a150c2758053031a04e4804926311b5063604e947680a71334a60853f00a60ebc2a3927309ea58ac09884fb07d2485c121865f0c4503ae2d080ea813b027402983b9099a216c2a384eb031a07560148148831b04e47bb818d06d22274885824301220d5a04ec3b9000250540298543075e0e44266885b0a8e027429f836f0d2a06f4048801514c6339412888a7042d02760d585471eee014c1d783b9099a216c29f84eb037a4e0404e41bd83f60734075c247026102765758a631c4203040af803307d2578c27c40538772133442d8547013a00540de800127ce5054029853f1392074c01685432d6e08bc0ea94291de61a9c07584a920f20c8a10bcdef037f2a840754053837a00042a3809d002a014c1d783b90722133442d95331266240c1178245114e20c40198def2142379c32b90790c0a16248d782b516e106f602983af099a216c0de933d0a7e151ca6981bd013a014c1dc8391099a216c37b80150d221a8c35386a9037e37ba0dec09d037a074e89c932e837b133442d85472d6e090404b8ade813b014c1d783b9099a216c04e91b5126502761dc84cd10b6383435186910a8e14fc51081db0772505404e93e7037906fe9f3941519960bf414891eb16b635f458a8268837b1aa43518def0d4e0ee41c88543035b2134075ccb11ba236e46f58af519f502765108c9a80a70ee4266885b00a61a9c706854700a6133400a809d07d2103495d89c91eee3d4414f82a504f9027602986a71f79026601989032d09014e1d780532756026427584cd10b6151c9c096b71f6e35041528357048a03ac019409980a60ee427a853f0a864eac266885b0ada2a8c0fd8f7500c9014e1dc84cd10b6151c466840d00a606b40c68195027e04e429f8dc31ce60272029c05307d20ee42a384cd10b60ebca388099005a072c0e4895706424ff47bb8958813b03b409a809d194a554461d4099899a216c2a385430a7e26b4019856d2d8a58ac09c80eb29623d8c04c827e80a710341f58547002a014c0de80290162128c10b835524ee0d94a8f88e8837b151c1f48053037a0ebc266885b120606fc4d6803301d60264b5b41bf8a8e133442d82452d6d06f69fe8f77118a09f2029c547002a0fa41f58661081a13340ca84f70d4641e40298b728367014402690da83171bb400e86f6830f21243c780a882a3059c153414983f64e020a3c081086104c63128f290c51048e489806281fb00540dd8303018a000c88c90f31d3a44747ae822108962d0a067cb2100c5032e4928bca818f2cc452e81a116c503165058a32818716541c740bb9a6a376c9ec8ada81530b8c25b40a180a2105204ac5870379024687786a712e602343288ece811f1aa412b406f80020bfa032c1cb0392526c9504053857a3e540624043ac763e5413d403d91ae52ea010c3870e05004e15186730ccd00060d2800100264aa417c89f90042))))) (q (q (q (ReplayFast.packedGroup 6 0x3c435d81030a820f7429e895b133218cc345807900e61d543ef84550746048e29f8d988207040c29e8cf2820701d403b830f0f521d1c484807500e6230483a853f12f503c607e8541137a03c429e89a281e31aec4b188c10c5e01e403b900f0e8a1d2441980f081fb027c4a140f18c32198c36340e39fc21ff483a409f8002271a04dc53d127d00e603f8081016202cc32e4031956234540d08d768043150c25f40118022008400780250c9214fc0188e7f0a8e13ea018d68f0c921a9c2f7968b0c150086008809b11ba00c41fe86a7099a14fc01080e3007203f44d64021801e008204dc00f01e2026c010c6a700420fca04dc4cd0d4e004404d803101e214fc07e83fd001e00e4334809e81fb49ec2d0923e813f0b7c265948a8073027c008803107fa1a9c00784cd0a8e0f244f696bb007103c604d809f002200c41fe800f0c92261c73f910f0066151c1e584d681870c040dd8f69113628244ea87b713a5026e04f80310022026c1fe80250a861a9c00780c3242e038c324968f130e443c139827500662fcc07395b3060206ec7b48547113600544ee40e3801e004401883fd0186485c04f86a7099a151c86d89ed0cd20b7a061c5991e2d027e2a3800f004a0044018801d00360b7c04d84cd2916164c29981f90a8612fc04f82b10186005402882fd1225030e67283c6813f003c2a180310022026c25f8025099a007400d82df291607e40078011099a00c400e801b05be522c2c98533004a030c04f804b0602244a061c01d00320094007828301e20144180812281370044048808d80320522018c01112d6151c29f801104921a9c8778ab5271a0d348488ef1000a1612012c011000200c42a390ef0a7e00941248ab521224e32012c0110a8e14fc0d3800102f6003ca3b80252642102c01cc3a90071004626680110002151c018856b011a1a9c3018ba9281a2ba2046c0110d4e14fc4f2808d2a661142046c01125760004353809b28ee15c4046409b8136023604690da8137003c2a386a7006215a429f89e5099a3d047a8408d899a004435392bb0a7e151c4f284f90076034c080935d01da0004192808d03b63bfc41b8fa5242e0b3404d91690fe6456c34e8513040e099204dc00f0a8600442a38fa50a7e026c25f80630016348204dc68f05ce4abcac386f2811b4e04b5b8bf31a820e246d140318d4e0a2a008c53f002205bc04d8547002a076c2a180310032009c0578965020606d4452888312760d14a994031899a1a9c008816f0a8e026ca9780150a86003c01881f305fe1d7437293590c060d241a3889d097e0dcc04b892d011a12ac76784950c12481c8fe920324022e9c7c78bab21ad026e07580c2806300442a380150d4e133493d81fb0022151c0d980148023272404d80eb0a86151c00882b12bde0f1a008c011013600c429f80e30d4e133407884f70ad63b3c1a5824100c903c600f922717e503ae3539549068a159ca9989e51d9d038e04d80110062151c04f8096818b0fbc304409f80f6007c0258bf280631a9c00784cd003a00c4a8d82db079214fc9b5409b8022030c03080c50136027a062c6a7099a180a04fc6a7001e1334140927b013e436c2a38051070616ec17e92172d8a0b7a04fc1010d4e133493d854703f6133407f86a724f60b7ca458101007216e404f40c38d4e003c26685470c06026c140827f24f6030c08080ff06c20b7c01c94930a3d030e35384cd24f6436c02883830b76485c16f80271d7a04e204dc54707b61c32029c547175100e601982df12fa55aa008c543001e151c25f84cd0d4e00e42a3800f013614fca978011003a006c16f81630a86030c17f875921aa47fc80d82a700a60a62061d48b003e006400e804f009a011c52985a30dc6023204dce7d0071004617f801080cb24cc210831e802300e42a385430d4e003c266875d0a7e4d64a9780650eb212fc04b90d523fe00440a88f8c80cb30bc0da405381e222245fd4039801e150c18081bb018a151c008c4bf0eb2447a007d08b0072038c029809b01de37bc00883b9282a0eec1d783910a8e150c29f8251001e076c07e803301d601943d681ac801f14fc2a18053013603bc01c80110772003c2a3812d15fe030a096c2511bde50541c88ce5037d03f6016801107720eec0fd403981c600e400883bb075e151c26686a713da00cc048809b01de014c030952b0a8e1eb435380e31bde161c00883af07720e44016866b03a6076c8ce40e380220eec1dc81d4818741e432b82ff1549026e29f80e30072030c2a1801107760ebc2a384cd0136092465089330cf60d0c9c5409b81c6150c00883b9001e026c5178a031476282451486d313ad026e00883b90186150c02983bb075e151c04d81bd0029038e01c80c30a86014c00883b9001e151c030896b19d203f4071809b9ba22b440ce809a81c703f465580e281fb28e48d1877a81c71d7c2879328813731045688db919f6026c96d40c38072133406186a701c60b0424382790a3e3b3a071c01101861a9c00783b90072150c1dd8a3701fa038c0968c7506ce224a071c10301c6428207ec039099a1a9c00885470eba3ddc301827e818700441dc8de500a6151c739877b1bcd02669db82828073150c04c80ef0132014c00883b90722003c6f780c30d7e00e429f8a2c8187151c6728aa11bdd00e635f80390a7e) (ReplayFast.packedGroup 6 0x5419181e1131236c420b4323891612e2055c323091602aa191c01b2c92263c299426d84da03bc0308acf1b6e0464acc8cf90d4e150c2338da084db03bc3558d4d0d4e08ce266826d00ab151c00a401b86460cac9f280610686192402a834525d634242b2801a80ab018407783430c9236d4191922906560d2c11980550ec6316a119c76319710156344875510661b1c3d582330abe01521a5c6ab0ec615321a1d3ef06550c8e19593ef06560c8c19bc6f127ca0d14975953314bd0c8e07780610c9236d419189272d9a1d8a191c64906564f942a2801526120cac37886a506461514824801486470c8c496432bac920cdc1a2814501de018467485330d560cac97a8d4c866f14cc35280ef00c21b6c3248db50bd24f9419596cd1d9d0cae28592fc864715944b940a981520462190c6d52129045e15b8579022d0c3e7ad8be0857b0af457e40c7861e031a18ec139066d0c3e6f7842b040e31b40d08a8e860f2ea4b34801d012e0262181c5932d7a092417589a11185095ea3690a709060cbc16787bf0f2e1bec1ae835f29724a94068817d04ad0c06a87918127450be62af82e593c64fba15ecc0517b50ad60269510854f4e640eb42a597a6085a151c1f3253e075a14fc1f7002909b693d945f257213b210bc45d0cca19c49ab415d8d4e5524a9283450cde27942b5801b82ba535c00d40d3ac7a16442e286a505460a7c0eb80d30db60d9413684eb042d09b6556821681a71a942c885c105460a7c0eb93592c7a19242ef9105054a034c556826d15b5034e352859105461714158963d09d609b406942a58c9216442e285c1010e4cbc2eb84e728c90a8e1b4849f0db64e04867429f8d4a16448698aad0a8a58f49f2829106ca1b7434a8ece8533142c6cc429182822852136c3ff00c5034e5378a7f15322b641368a5c810f000404380d285174a8ca3282de81a71a0c45740878d061714043868527ca034c1458653270219fc9fb428ba7021a0c33f86db0bf21b646a08349092629aa043c7db275243bc22f8976804b0094043427d804a30ca13cc025093509d601291c680d70094035426b804a27a2134c0252609099601293da84af00944474251804a1c82123c02512c108e601286e6846f009438f422d804a4ec210dc0252499085e7b481371489084e32b85c70916238478a41f98746079c31986ff0cea19dc2d994570ccd077e9ad92b50296149c80840439dfa010a0eaca510422570a0e7c573221906fe79f8d36832f2bdc2b28582805f00ec6e381cf1b6e2d6464e802f1a3e0be45d181971b7500be0df8d931b8e30d464e81cf1b6e1a7c7d28dbb16b21a741038b55178207546768abf13ca03e40178b5c83ab580c3cd879d0f1e1e943dd8b4c837f32740e78db71b8e30d434f91251a3e3e945ac8dbb040e2d540df41cf986a073c6d981bb193a2d641bd85451ad9073e0e78d9309fe06ea0e9cb2d1a3d073e61a81bb193a2d641bd85471ad906fe0088bc08377371c0da8dc50376018a0dec6b50f1906ee0dd95771b6d06ee0dd8dbf0c5a561c61a86fd16b106ee0dd81bc81b31b0c06c41bd986a36ec2c3869f16b2079c64e82cf2676081c928878d0d861ad20ddc5ff1fa506e604593e0836b03bc6db81a3834615142a38db30a02364a0d9c50101f208e20d6c0ef1b6d068e0eb81db186a2df464e419981f2144a0cbca5502a5064e1e79094831b0b54818418b87f2018a0b1c657286e0ab42a88aa282a317049a886088293181430485bd082901a603493e28153077c054412d9bde32c458f8beb20c2317a091d2d103ad006e0af815d00360192084c39118f503f61a282491f6a57fc18f819327f103c647b819920ad027e1b381ba813710bc385407987ba10b203aca0d26722842039d319283a0cc2012c02500e651ac497407380e6009407789b280e721243c78741121224bc012807500e652e40ed81d70a8e230483a897a80ef092407a8522804b027c4a18077004a23aa03bc077013e099203bc07703c6242203bc2b7118201d4039807704d61e043a3900f00f241d404d89230a86246203cc8c1056e01cc03b826b0f021d1c807877d256a01d403c8c3b0a7a23fc7f0854311f5038e0f181a481370b3c0398077056e078c0dc4025938e03f401280f10136027c03a807900e6038c47f88f5114630ec47d84c30342246a071c109013625ec03a807320ea038c3a1891d255e5812071c07500f201cc071410981e2026c04f807500f222ac45a88b11fc220143a4933681fb03f44d180f191820424078807500f201cc7f088050e9241d448441098a8625ea07ec8c1013e026c4e3807500f201cc07e8995128a403c0d0873f12364ad426085250a961a8c27b40fd80ea01e407e900f0e7e4ad484380f1931a026e04d80f1121e03c44e3809f0a7a228c47a8c3b201e06843a387bd20b20422078c09f00ea01cc078892f024614fc49e907501f2374a091c0f10246271c096809f00ea01e480781a10e8e1ef41af8325238214b429591232151048e29e892f01e201d403981490f2a1d1c83a8122829314f4b028122825b24bc078809b013e2514096853d135104b68078743255e581429f898081e3026c46389c70d3e159c73b409b813e250c04d80f10d7601d403b88c1201e1cfc3a4935b061e15044b1810312720f744d941038d16316204dc09f0136)) (q (ReplayFast.packedGroup 6 0x360d1800d1b66347c61a8abf19da068409f8dc50a02364c0d981db150a06b20d9c2d11f621e4209fcc3519da0b440d18d1f157e068434790c9005e38d4194813f1f721ee43c880ed01f21e940ed8d931daa436c117825f0a8e2f0410583c32d6d00366d9800d005e32740068abf03461a6c68f8c35034a068419782cf0ee61e4410381e71b763e946db400d993a068c55f8dc500d606cc00641a38002068c0d68dc4834700040d18dc483670b3c07381b31b2505ce0d0950a82270794ae641038d1618cc08192531ef24a0437d8675277d034e2d0802d049a0b6c0698113293501ae0778d2b00d601f42a3806b00fa004414f406b81de37a4035832f02de1a5c356835310ca211c42887990f7e0d741468483065e1834445817d01a21904090c7b5101e08dc123805b05dd01ae22c80ef065e1a5c0b989af159e1ab41a98865040e211c31e90810f3205f40cd806b2b5e0bbc99682d902410756068817d043507463078c8a83130624200847f04c906ee5be8c428357378431d8de8830f090cae8827e827f0ca4a024137906a1b1c4348256823f00e403b40dd8d161b1c3cb883510d21e6c34c858707ae51b4465832f21b2501450980dd0c7e18f408f825082671dac397412dab5230ea073c2bf16f902fe3f092b280fb01bc07380ef1b42039c00d807d01de046435580bf05fa03f45448acb1536295c7a1820716aa054c5498a69119e08640e8902081fb140407c8c9f294e372a074c1a11495039e03e80bf0352036e0ed86ab096e030e5be9278817f01f435380db0b2201bc3248987281e425405f81192d160e14061824d16760a9c0ed80e88187036c03786490d4e503cb4580bf01861644556807d00361aac83d82cb05fa039c12792630521039eb1081c90dc212c418e40c380de192488780db0b220a8c83986a7017e006c08c940f045e1aac03e8aad212a261c1fe82fd1e8a00cc07380e903b600542e2846105060ac49328137018503a63558b7d188d036e03e80db014e14ca06dc87f00dd034e16d921a817f4f7419840a78a0a0a6203ec545023201f400a806f014e00a400c96bb03f9029e037823b014d02ae1a680c0814f01f405390ef0abe005429e86a7000a49cc9ca40a7802a076c152408d83b6020696e8e1d05d101f603e86ab09fa12da03ec5f5010201f408c4081803601bc1a781a903b62df408c407d803601bc1a781a903b601f43cb8851297a32d203ed6bb25ba0ba41718a81059a01d607a807880e34f2410b406f803605ba013c027114101a6013952c80c30c6436184a0804f5664013806100220572030c3451e021522013c02704124f94106402b896e3414b408ada804f01c40008027005601841a288cf003633946f7812d0006019610381a480c3006c1b680610d4e023475e406183ee08f2015c00100e21812013c3671c560d9c03781ab0d2a4fe200dc6ab0036009c2a2854300ea01842be81af005650242c9820906164252030c061004e1bc403a855f01d2160a030c06500ea006c01385430a8a0184355860900d201f477d95fa80fb0e042c991df118642cc145832080d31d34013406580d2006c013806d03e601841a2953301fa0cdc1b886df1d16019203ac0bf005622dc013402b80d2009c2a2959927de1d349b48306804f1a9c075801b00d21694015807d06ca0da404081f1014e009c28f82df027e196403a40a786920d1c4968ecf05ee13d2043c8490f1e02a2040c02b0d4e03ac03e80690692006c9c0892d08fa0bdc030935901021aac20a914a8103006c0eb806900c244e41db828101a6021c06d81a90b2e029a03ec02b01d6006c034807d03ae09ec141846b03a901f6015806911ba0244034801b03e20d241a386a701d6570c13f888705ee15a427a402b8d4e03ac00d80690d561b7436d802b11ba0db41b882ff03560ecc00883071a3619541e0827f07da11aca1d81db191a01f46238b7d181d01f60ed86ab083a10542dc84ef29160b340c386ac805701a416086a70db61b74055801b01d659e47678b831a3601f4015807b010224ec09993810cb208fc25e8e090b7a11b4468403f807e05e43ab40db8d5650040eb406980d215142a38a71003601a40dd854500c202fc51094170a8e4f8c06d8501234906ee0ae80bf803601c6b5d809080d301a4353807105ee495a038c0bf037601c448b41bb8e9a01a60308233017e006c0eb91db25c2469c51081db037601a49f28b0e8467006c0eb86a71efa50c4266927b056a254427641bb97a61aac10b8c0e80d3075c0ed8068817f006c0eb95990d4e0d1436d95210eba54cc03086ab094a4a74950868505ba15244a882ff25c21912054c6ab015102ae36e84970db5006e05580eb003621fc28f809081571a9c13680ef00c202ac364801b07ea06ec35f8233001e1a9c05f88930692018436483f503761afc9f18fc32afa030205fc0bf00c20d1c7158a9d12de03bc65586c907ea06ec35f8323001e4f8c8b78d5f26c609ea191d2290ebd09b6055801b2afa41f2055c01b24c2018405580ef06921a94364801b07ea06ec35f826d046748a41198cf484db1bac07793e500c21b241fa81bb0d7e003c92786970ebe5b3406040abacf21a9436d80ab28ea1952055d22900c21b2400d83f503761afc35587630d65006e00d80ef04da1aac9f780111a99006e00d96490156) (q (ReplayFast.packedGroup 6 0x1bd2022c687226e04541c58115049214e2011c29f0037048c0318019014e048c03781bb0346166403980790036574416285bd0a8a09cc29e960f18ca44140b7401b80de06ec2cc81a3024600640d2807300f216f400d81b106b2047403e80230a8a14f41b88c6500be192c32685dd155a412412a806304ee09241ab84b902ea011202fc25500c64254b079073117a09dc5518357087612e40ba8f1b008b219c74c805f17ba01143ab822317c5008e03781bb0b32068c091801900e601e47be92e10f5e027413b8545037607242de801b0362018c00c811d00fa02a484a856f0a7a0dc4632843b0aa658b4011846f1d32017c5ee83ff080a016c85b828903c902a60d885990bbe177468e825b06e259cc1928e4924822b7204ec06f03764b841758a590a8a14f421d407980de006400d81b100f2477c03e81a500c615144618e9b06e2425417583250c7209dc282835308ca2aea03cc5451186420c6cd4073834a01bc0d185990d560bf40398f9b239501ce091806300de1aac17e81bb0b3216f47cd80732c1e177c8f840738b7a006403181a50a0a082c424878f0d560bf40ed81c904ee01cc41e8aed00f23b72039c06f221602a2037c09d0032003c03780732a76060c04e854703ae076c5e9821680e7060c04e80190a8e01cc0eb409d8d5612dc0c1809d02d606ec0ed80c283773cdc0fe41238b2201cc091416b80de02745ab88490f1e06ec08c850102d5085e3af8217189506ee0378b57109e20ac0d28d27191e36a47968da6813b151429e818303ae076c04e806f0d56370c6c584b7013a01bc0ff845c813b4de4424878f030615140eb81db0a8606ec04e962683773cccb13409d8d5602745a984b68307060c14f854701de08ecb1381ba847748a40c1c183047603bc0dd418380de03bc6f293791092060c11d80ef159a03bc6cf8c490f1e58146af90a48477003c036418381de4de442486ab195e12dc077878f2636060c2a38d7a847303bc6f442339f3609ea10dc24901a63f62106d473282507b691e81ec837701f46f441ad89ea103c2c14197969601f467e86931b3a52f4b3b884f108e2df466e882b0f322c9499392bd052e37320b5d09d158d04c60dd8cb28147028c6c295088147099c9ec87430e8e4abc3de82e904c60d8a028c0f92199001692b80052576056c19d4005a4d6000417d82f9000a014204ccb7f01f22eea002d2bb081e4aac29e869f0abe57ec3a693130a8a41f400288ed261d014617c92ab00a24aec300811d013214f42b7816f096a00340d28a5500020b2c5c480a3000204c40058c45187e11d460341318fba00047ef82cb0d5604c46578c85196a31ac2c394a3056e0cfc928881922b2112c33b92b5129e1482098c7dd00023f7ca8787930eda04c453092351bbd04c6a87878d256a1e4c3bf881f059e0004355899d1f2e49444a78d811a6219cc170837f11521d2c29040a39fbe2dfc5e88b9509422f2a04cc051032e07da028c00124d60144098855f014605ac93580010d3e1b747ce8099035a3bfc00341adaaee0cb2051c58100a305ac0cb947300a2157ca5f84950b061a7c05186dc832f55dc17c405182de05ac02892bb0b7a07842a28543079905be46a841500c505ae0b582a100020b220b5c28324d6000413d8545094604c40cb81410ac652fc52682e4828303044629588826315142c083db000d039e11c87cc818b14f4006407b962255440f54079803616040a0401b976600662a1801900da018c288850b13f2039c50040198a8e07f40368063003201ec2de8543097e031400d80790a1620e4a4f80870262102478584eb027252c41b38e4b1b2e112463f41318b7a3c4491781312359021e9728086826330ec2de83b503b614fc275800d207604c411191e718c2025c1b2836b12663e8489e8cf302d6454c4414131967a10945af4087a37258ec5d481f480f301b40fe807b0b7a150c25f8130803701b40fe801900f6150c062801b00f25aec0ed816f0d22021c356416f876a16ec27484cd0a7e04e42f884f68263018c7748409240501e6b5d85bd076a16ec48180792766366c786853102610316036816f2d76150c25f81fd00f616f41da85bb00321aac031883924e2031426682fd0359031694685eb091a425203dc54300da1aac03184bf00f605bc8ef88d50a7e1bd4304407b80f61aac25f80631bfe031446a407b897e00640fe806d0d56018c26690db01fe37fc03d943103ea18240e5859c80f714fc46a84fb165601ec18689011c8e142c4ae401980da007400c801f07862fca105c07d26f2324c3564209aa1e06920fec06d03ae07f44299373077d07f6031806d03ae151405341f18a8200320f2c17d04e9074e29f800c836b034410d41839b425814567406d830603bc031806d036a00540ed850b16fa327a0dac06d00c6151c053406d80da076c2a1818301de018c2828b7d1915058eb5d8163032a06ce45e80c0835b1a1c93d890320de0b7a0d1c4d127a5037635d868f01b905b6167832f0f2104de67581a4805f01742e8400d836a371464e800d186a04dc167802f0d762afc47b85431b2504de09b81ad0346074c68f802f186a32745e0833d034904de0da8dc5001a1514105800d026e150c7d28c9d1b2600bc61a8abf02da36ec07c8207066506b60da8dc4827f0e7c03141378346347a06ec0dd026d) (ReplayFast.packedGroup 6 0x47c0fe82ff203d029603c8069006a12dc01b8545060602b42c18055014a0bfc14d83e6815b0c342a18107006e06bc92d815f018901e60348035096e00dc2a2830303622cdc2a180c500f20154052c1db059e0b9c052852302c64dbc1b840798a96031401a8545006e0ab4123811f008601ac15581fd02ea200421284c3235601e41038130814b07f403582470f2620cc052817480d301a40d895fa80d31a9c01b830d0a8a04442af8242806f0c342a284b30aba2cdc034803506061574059830d09662cdc2a181070a8a52c40e0803708de09542b781fd0cae40f473580ad205616f411840ad889e02b49cb932a81670c342598545166e02cc034c069048502ce01b830d096600d42a286570166165406282a704c502ce25985c51bfa0ec424c82a7018900de18684b3006a151418185430b2644dc059814904862cdc05e85230b8a08741de8f770b060a0c1b591c9021a000c80e901b202e396c7f69015038208840648037052a06220a4c563091e115a05ec0350b2602cc18684b3029102ce05e80b312d90c3630482308293052420d42f7965605420d9c0350a8a090c1569095121a0eb427a415f806a151412182ad0606057c0d981fd05563f3c820851d206d06ce01c81b2855b195c3e3852284870c0c06285430d4e147c36c86dd055a0d242f3815f166e0bfc0838fc1203a147480c849105bd08c601a8545060608c406286a704860bdc36e95210db20d240af831909220e3448642f78abe08c2121c55f006a150c3538aad0b261b7436c83470cb60bdc8a64231806a34e42a28303061a150c75d8a0f023e148c062936f048608c43e385c70c3e02f424b815f06322cdc0834319a06a40fc28e8fcc846303148ef85430606425411891cf166e041c73481a4861b151418181fd0cae150c062904300d63c6c1539231084a05d201ac545002a085c0d28247060600d425b430b83ae5542183c0c10682551c14243038a86000412742f98d161552172c01503ce12da091c8bb02450b863188a4885bf251c48641a987ea06a2162c3f507b1018e1ea806285830fec03142bf8742018a15ac5190a910abe28c856c8557146421f42a78a3211020afc51902bd058628c8160801b14ec00642a588660032151c4370019055e0ab800c854310e4006429f8a5e003214dc55b00190a66295800c82b30564006429789a6003213ec5bd1611035606a827c82831ae4211407f80fe0502148c68b0e4d01d6b5d8074851f1a7495e41c7910a071a0d1c1a3275d0a2e2cd84ac84fb11dc13e4279819a09e207ad6bb01e90a2608994eb0ed10a064c7806284ff1a7426c42778f1256f213ac13507e509ce93d82de84db159c0064267a9622bfa132d6bb0605060e6cc8d19295e01ca018c031280a060a131c3e90931028e0d080a2802b00546f340c7802a031a015c0150055097e00a8a448177005405d4031802a00c212dc01506e9095e00a83c6838300540e0424f802a2e12123c0151bdd08fe00a928e847b00549a4423b802a1d6211cc01523ed085e00a8ce4842b00547ee420b802a378a0fec01520f1079600a881083b30054aac41d7802a54620e8c015273506ee00a89c8835700544e141a9802a14520d3c0151a69065e00a8d688307005468a4175802a36220b5c0151aed051600a8ada826300546484123802a2f2208cc0151bb5041600a8ca681fb00546fc40ef802a363206dc0151981030e00a8dae8153005468240a7802a338a04ec015172d023600a8a988103005458f407d802a2a3a03cc01516a101ce00a8ab880e300546d5406f8a8a01b600a95ee80d30bfc034406b802a37ca02ac0151979006e00a8bd4803306ac6ef4015802a006403e801500c601bc0358593003601b435586091186425414d85c7131d0056037805500d601c42a1807d00da006c08f8119002a1e5c4288b56802b023400a407180aa003c03680db002901b6037806b00e2076402a96bb0a8e01f407a81db0232006c036407180361aac304806f00d6046402a801b1d760aac0ed807d023e01b65ab88490f1e0202035c05501de01b4007806b0232006c3bb881d1512322c15780fd0a8a3202035c0ef00aa01b400781d1023213f4077805500da003c0e8806b003651d408c819701fa1404561405f883e12ba02ac119034a01c40f1805500be07dc00a801b01de1aac3028acf1b42385c2a28eab20ad01c602f80ef1795015602f81f700a9017e0d2805f03c601cc03e854716fa01c2039c01b034a017c0f18b7d16ae2a3465f884900e61e3c2a38f3905d101ce0d2805f03c62df49e4962680bf017c00a81db0209017e037801b03522f44536854703b652f404c939c80470adc635401b8036017c011401b8a8a006c077807880bf01bc0398599022a44dc00d806d00be59d4453405f8a8a01bc0398541001a006c077806d001e582431c805f19fa4a542a78dce80e7006c07780730a8a01e62a38fc680e701bc039809d051e006c02f80ef00da166435586a909a649ec03c95a50c72029c2a592951bd1029e35484d326f50276037801b00da166435581a700f20facad28639013a4a542a584f4813b006c0778073051e076c02f813080f31664b1d82150c9a1892039c01b00be03bc66380730c720d4c11c40738d5201bc2cc86252c76006c03683eb0bf1017e037807d028a151c9ee922d0a7e)))) (q (q (ReplayFast.packedGroup 6 0x151c11d84bf203604bc773407b807601ec2de90da80f7001c007807f00f6452a03fc0070a8e05d203dc5b700fe01ec003800f03a6151c2a181bb00aa046425b80810036004407e86090da61aa44e580a8810308ec25f808b01c63dc203fc007028901ee003800f1602452a025c4bf047642140948ee6807713ac0078007205a17142df804b0076182426686a9267256cc139404b800e003c81684eb0b7e17142a184cd0022182435487e5011e13dcad9894d07e202bc4ba403b801e40b40e984eb0b8a20f400bc02d05b64a840e48f852c99003e003801701da003c0e984b70d1e00ec17488cb013a078c040403b8d7e001c0078547047249f200bc1d30d7e436c0078547000e0e4486e8239211600545508246800f1334351801724ee436c32392770156181c26687e5002e150c2a384bf0156436c93b827d03a61334000815b06fa0e5c2f183c91cfe012c97a8007164e1afc165803b01ca29848af87091d5900ee3138b0504b207ac1258f82800f005c86d927702b61a8c95480010db6479400340178076150c26680170fca133435184f7000202ac03f8017041a0fbc4d683f1020201ecb29942912ea4f041f68282802f005c05584a680ff06942a186a30d620004055807b019207dc05c80b1002e035c15b80b31d5a1c2403f40d7802e133435180b9000202ac03d80c9255213e40fb81350c0e1794059835b00fe15dc69140c98c4e2c1412c89a72cc221742a781d28173000416540b1815607dc058807f016701ec00b86a3099a13dc27c84930a8e074cab982ae816302ac0fb80b1198a04d41ad8577178d02c626686a32c3e25c496f80b1011e26b203fc4cd002e02ac3518eb722be088c27c917322921794303407b8202133400b80ab0d460004002926b00224aeca8881350596181c27b84f9011e0fc42f285df0ad606941ad824b0a8e13ac25f96832c5e1f6c03f807b016645b41298eb681671c242bb8611178901ee71f870921fd005e05586a30002133426e8547001e00ec08e80ff2d06005c002926b257604d495584f709f25ab452a826d0ad61034207964d00fe07dc16581a506b606a407b87f5124a4c7c06b944b20ce41b482f90630c863c7c7374017801e02ac351803b0a8e13347ef80ed24ee13dc27c96ad081a150c0e986bf072e0abc03d80af002e30fc0d28b7f0fba0392055c03b1f4a053435180ab09d60fca055c14d0d464aa413a81d30d7e151c2a184bf099a047400090db01da13dc27c902d0a9602e413b95bd079e1714343830503b64b84166858500220f6c059812d257e1fcc055958d219502ce35f80b31876312405e842504c20f8488990e4817b29d45ff8c1f10ba2f7a059c2e70f2a205495f91530fe602acac681ff2c0e35e2055cd130c5e34ca053c60b22e5023635f80c4804f05d4347801b004e03ec0d282cb0416078c0a288770116380c1384027834a006c0f1823902ea1a3c04680a900aa0514a8787930f2e1dfc78182b1004e531407e408d8036078c11c888280fb1b643298972801b01c412784b7028a05d401582c307460054006804580d61af4018d55100a900360d384b7008a00c4082807d001a21dc2c980a70d7e074c04640a783420034347802b0d8e1efc105836280630114006868f0056051405381d30d7e439c0ed821116320e4411d8031064a02ac0d08a27102502ae091816a806352bc0918030814f003443b8593011b1a9c55680bc801b00ac00686c105a22c4c039822f2072051447b80710296074a006c0450b265aec00882b5001a5af42c6811505422caa006c04500220ad43538593011a33cc05981a1052e09b4a4586d90dba003416683250c3e41740394045896e02ac2a186a7018a00ac06486bf24d21b1c3cb80dd008a023407c80a6808b164c022955b0b19037693486bf0de61fbc36387970b264afc17482cd03b601141088109014d032625b85930a861a9c5568877017b05d40a2823f2342006a055c4b7018a150c060402b842e08e403684b7005608bc12480a9015602f406280c1828a097403840bd8d4e12dc15a80bd064a09b436e40bd849e043a059cea7053e1b7418a86868157004411c402b80da08e410b8073002200aa039c593046500ae10b806d2c1e194432781bb047200ac05480ab156900ae10b823903b61a9c03682eb083e12dc01582990dba3e4c5d4402ba5ba1e3495a83050d4e01cc2a586dd064a00aa039c3d30a4a052c03940ad847201540d2811b096d029658884e305f101e6030824680df14d4038406981fa069c02a80dd096d00de212868f0d7a21bc42c8857255e200c41786130c2e19cc33a822f248a0b8c0a181db063e4e947404035846200d42bd8581035a0c3201ac035018a00dc186854500f2150c05280b304f608bc03482ad00de084484a83b1121901be01a80c50a8a0c0c037824700d6162c35f82ad03fa02b430a8197106644b2059c0a500f24e042a180c5006e1514181892d01662a7436f80ad02e902ce01a8079014a031401b830d0b2608440d98565239e1f3a056c06b055607f421290370dda0074016810a814b00dc01a8079270202942a28907060e055405696b71f0a00743418150815b00d403c9381006e0294183890702aa0dbc12281510d06575459b82fe814b06bc48380c104820a1203cc037006a15141818069055a01e42a18107014a) (q (ReplayFast.packedGroup 6 0x40018d19059e0d7c3c887bb03b61e74b1e828f1b4d009e0008c8f059e346419780272586544c10f889e804f00046478d19059e0cbc6758bbb0d9218e40138da71a4e081cad7960f023e003c199879b045e33840b28e66804f3e94001401f803e366406286bf185215140d28d670e59007e00f80011a3206840008d191b5a30a464781a506020b3c0f38bbb11e21e446d48325064e2ad4670401f800234640d0868b191e3d24527854f03e2359a00bc13f0729005695480028027409462440018002000a008c68b0d8e215c7bc87ab03d9000e0038002801b1d54379881f0fde004a001c003001a004407580fc801b12dc0548071028a1b040068c3880231aec25b800d003d000e25b8011001a08fca2d95030152005c001854504ae02ec158808322160112008c4b7047e0034a2d8032801b003411c8011018a04640388535001a00ac07e80550d360044062811900da183410b81bb034a00541de802701520cd401a8f37048e12dc103824f0a2500d619a82d50d3609540ed84b705c61e3491e879926b634bc367828f0401005603682170056084404281db048e047c25b80a905a20b8c9e18b46802312dc0068015002202a200ac071098600340ba821700da00ac01c826500ee051402a85fd08f612da008c06d0182085a006c0110a8a0032008c011002a01c402a81a5006a03f425b80710076130c0f8403b834a0154008801526761e543f8878d059e1a6c03886c30d8a19e42d3824f09c900d6316806b03e221fc25b84c300f100960a58050803706541574011896e006c0a28071047e07c426180110152052c77b80510a960c94835825a802301c40f884c3002208fc36180f50a8a01ac08c805511961e3429a941713ea091a008c01103ae02a406081f08037051403884b7049e0094008801b03ae02a416881f10986052c0ef873f0f1a08140b84025896e051403880250d4e07c407584670151009625b814500e200d407a8025015100d62a28035282e003201ac06b01fa151408c824f096e0514038865703ca091c02a81a50086581410381530f1a402c17f923d026a073ca70402584ba07c2006c06f0231000e0d28055004a000c25b800700e206ec353800d0ade051415a95f704da1e3436e807d0f320c941478246804b12dc001802b0d821a3c36387bf10ae4d6c0d380250036000c25b82d100561b0413781db295a0152012c003096e0b4401586c104de232402a400d800e003408c874d064a05d406284b700060c0c012801b028a2204828867c804b05d408c80c5096e06ac0018303006a051401d802500d500fe1cd8c7a80770c0c06283050d4a19243788bbd0b320c94087822f05be18aa001c0030067004405440038006001c035802b096e1af400f400380061afc0548007005612dc4b5868f0d8e1efc0a281a701e201c2001c0c5006602a435c8249008618144b582fd0006031c8909265175100ce05496bb0b2601d408a86b92d7a0b6c15082f6805700ac03681bb0121009e2c9807500960452010c24104f5007e02a824f2aa1005e01082490072005c00a868b0062007c19291d7007600cc3328067048e05042cc81c705ba0b6c1898629205e0a2c1c28093121a085c01380c5030500ce01d8017004200c41248039002a00fc4cf8ba90092034c2d689030066430c0a08159048e161c25b814500aa09fc038403f8076007c8eb8325002e00840188249002a1a2c4c8938f096e1a0c04d8625042e18e40a28fd50186036c42580ee8077007c0108f932215007e010887d2bfe186c01f824906360b6c16e95ff10fa124418f803b02ae007c0498146803f025c00f890c8077092418d82dd2bfe21f4248831f038e593492e82a5175100c6018803b0081012e150890280831a0c01fd10b030e0b2201dc54704cd00c612490211f0a567c0294021802e07440348014802f005c26e8021028a00c4166867f0d062ab425b82fd25dd008607e81bb096e00ec035824900ee5a4c03981a70c72076c010403b89ba12dc306806d028a08fc0d3805529ba151408c403180ea0764013c4b7028a03e40184021a586015200bc00700e1004625b8007047e01c400d814500aa00440d388cb0f2a1d1c00b8119014606e435f81f102e9005e00d808d2aa2151411e40118036004404685450159004602a8007037612dc11f88cb255e008400880910036085425b802700aa001c11f88cb0f1a4ad408c807101fa005c45c805f0a690046347955110de1aec00880fc8043015400384b7047e05740ec830a802f07c411c401184da5522007c2cf0d361dca003c00700220bfc003800f0022097c2a18547009500460078021002e13340f080410042005c00781e128e6001c01d860b002200544d681cd0396072448280cf07224094035862504260a0201dc01703ee00860108007001e150c2a3823a8043151c01d800f004100ee003801700760b940d2403b802e003c00380a6802f003c03d8081011600ec03f90db078601ec003800f0a86151c11d84bf002e095408e813d21320bf404391ad29620d647d0808f007e44f2047c36b06ce3c448f392191dca1c4200bc08b0076436c1e181d300f6001c00785430a8e08ec25f943f1f423df40fa801702c205140b490ea811700ec003807b001e150c2a3823b097e40ea040d02d0b8101fe00382ff000e097c007803b0a86) (ReplayFast.packedGroup 6 0x1ec43ea800709e60a5c148904501aa0034017806304d207a415f85b0805f0b1420883770b620894761821d1da1007634c86bb10861e6cad740198b0e0054197863d0c7e1a6426086770032081cad782b30f3e152c415969d1f4d006633b832f0d320064179879f015620ac02d802e8033130400a8059259a02ba007c63d0c7e1a6435d868f059e003c2c380190086005400e832f0152016c10380ab21b202bc056854b0f72210c26084f6803b003c00e8061034900760498043002a006400785870c761aec31c801d0b961ad43c684df119500762c382cf0d321b2403285d1105a1bec00e82f080470a1ca5c401d864a01c402895ff011d0066983800f803201cc00c800f04aa18ec2e4863900e2583c84a821d083e08243c9878d0eda4ad43cc801d00aa069402f8007079e081c0f18229051e01ec36583d305c20a8c15284b90045007600c863b00e218e4007960f045e08243c6935b2ce2012400e859304aa55e475d4019865e003c1678136801f0b3c31d863d0c7e17243648639034a081c00d811d01620cbc2ac95af001e1e6c3ce817d0f1e1e943dd94b906ba076c0ee82b904f202640448019135e02e467c40198c72022c00c409985720ac42ac832f001e05f4199854b0166001c04c8a6c816702cc182858d0e2e26ec13d822d26164bb476083170b1d02ce05989bb1a0202e63d896708167164c75d821100aa49c427a40b18b921b24039807100a2583c08f822f011e012470a90a3051d022e4cf95ff209e092404586831f0902b61af80ad06b902be7a48f5b015b05e40da40ab8df61e7443887bb258e0d7c0ea835c8153161c167832f0d32003c17882b302fa1e6c3cf879d0f1e20ac3dd933b0ba20d7402e81b480fb311465a8ddf11e237b200ac07d002901066248041187d029e00f8a66813f092418f4005951a019c0d28be903ce001462e83291082052c0f8400597d216946af8a8d00ce1b2435d80050492034c64785451fb20c4465282b102e5027600186bf013a027c09f81a517d2313c197869b0206151460d409f987e027604e809f073615146bd409f8986155c657409d827e11cc0d24025813602745e3832914da026c00380c5004a2eea04ec09b172a29b4a6e80070131026e15b81a48127001c03d40878fba032a01bc087011500b6898872d0b0e3112014c093006d00760168029003a1be41268624812f315c62740938316094c76c40379dae18c48e9402382de16f402140018002008a018c001006d00160008030800700140014091800208ca047c001037d0236001800102f5022e000959e81130004530408780024f02042ca550005020e0008f9a81034aac001407fa576000a03ec6af000501ee0008d1880f3000454f407580020d42039c0011a5501c60008d3280df0004698406d8bf6000a035c5ff000501a60008c6880cf0004635405f80020b2a02ac6010005014e0008ba080a300045d2404f8002348a026c00118dd012e0008d36809300046644047a28e000a01dc01f1565009e00f8ab6801b00ecad580272432000401d8027001a408c02289f90ade30a4271920d081a04e427a818f036d00d642e8be8804f0004006803b0ade0054019803513f2027c0138a7313a2083c7f14035800215bc2588138804f06740798fe28037000401a400d8002006c00680270d92005402289f906a20c1409a803b006614d40258195009215cc26d80472155012e00086c906a20c141aa82a9052e229c53e8001009a011c855804b21890136000905b20ee012e0d082bc808f05fc023401b8002003401386c9002a01144fc8351060a475c09a803b0ade153c00d80498006425c89d90e92226059c7cf86a324e656ccb6b400d8006000401380150d92064407080ed007615bc35d80332da639ecb6b868d0a6a10742e186af080613dc2a589b108da26d405e8813001a29ea023d44b01be262a022c0010089009e0008027008b047401ac2fb0029009e001801513f2009c01a803b0a6a012409a80470bfe0114005871722110116001803b13f2009c01a85350092011c2ff80450e2e002c83b4047883a106c1be804f237e23e2022c003000200ec2b989f9004e00d429a868d009215bc36486bb0bfe180453d8f1b00960074026804f008e08640b78045074602f423683e9083e07c42f683d31006026c3b288588097042c8df81c2808b467c1768be8804f27e40248015026a00ec893804b243256ac00180450c0201340fb81e103f651cc013404b800200ec0748afc809306940008015026a00ec62b91290a963bbc90c804922d601141128535061e3462024c0030d5e20dcad98e7a808b3bbc001916b044a08848e89197243217fc7ca403b807630ea021d277000500ee5f4800300863e9401d80330d1a1aec34d80390a8a26d43688ac52809010e6228001180e0694019868d00762fa42a28c1b0086312436486bb040e011435b8c3e808b00042c981a3232e0d4408f82c71292460a01dc03b17d1010e28480c4808304fc812403b865e00e60008c06806b000468c832f17c100ce00f8a768057001c8e140279206091418d40218006000434f8088803f007c6d08001000606943518d19191e30a40138dad000a36640d08301177600ac19283270dba1b6cac08ce11e9636a401081db29721e4c4158fa51a8e369a010c0032c7a2a74010966a8057))) (q (ReplayFast.packedGroup 6 0x29c00d8047003a14d45e3401d80062e5400585c9001e007200dc007014e004c005808914d2014c5c9934f001e2f0c0018bce8033001c0018013191e32bc65280470a69005e2e4801c802700bc005801701f2004c5464017801606940f380130b0e169434781f90bee1ee400b800305d203640338ca5190a1e543cb87470d8e13246af8b9503e22a348e68c010342050c62e835f064a027a00bc1e70f06079c2fb85870d8602dc00b82e907320e943c68cbf0d32006434782d3098e19e200cc869104e000436685cd0b9e11fc02e820301ce0b12009c00b003604740d2858703ce008c03084c5098e081c0f3869d059e161c1d284e128fe45fc2fb878d00ae1da43cd8827044e0a3cb1982f504d621147d380cd265a06140e284810ddd002e00581a4801f0004103800e8023181c021400f865e0082005c00b0022000c03f800f18750046627801316fe010c008806d00722fa400c8c448027010c0098010804351b444f886b0cea1c4a009cc4f17d201b401c8c450576312408f80368023002c61f400f987e001c02a95aa8017003c024800b0eca017c2d281f7007205dc0438c4f1c1e000c61d802d010214d2007c04900161d942d286bb010e003c040813f2501003e00585a5010e1aec3b2802c8017002c2d2800f0c720004622801100262fe40038c29010204fc01c902518925a4c73f822f083e0a940128a7c8027001c0008c45010230a401080408023001c6148001188a020409f80390d7616944da9025189200840088bf8801f001c614800b0d921aec34585a500262fe404b800f010204fc01589b516d100ae0c08007185200e40f8819f14f9003e00586c90026025c5fc8c45001e2fa2009c007185200e435d8013188a1adc60d854503e229f461d854f0069004e0038c290d76020409f8013008602042d282492c1216642ef80910c52076c015928102de116c5d740218c720004b048c448017001c6278043008a01ac04280330b4a4094624800b17d2311401089b515420ce43608e1b0c722fe42068411115a298c12480a11a2d00865f4869d000630ec2d28039004229f2019cc4f000e010c022806b0b4a00cc1d18c1b00b231248b786bd000630ec345803917d229f46228755295e20ac1928f2d0c7238aa02cc0031876169401c800b17d229f4622869d0043068401082b1043606345fc402197d200e4184836317f21eec09980208093001c6144045800e011409f8032808b16940218607189e02340094037989e025c6228be900162fe400082d5113d00be0038026805302740624025898608d200ec04b1be22d945eb400f8b0e10a2006c00f00190066000812a801f388cad6400d811e019a002c1e725860cbc00082cf2676079c2ac878d02da2484241879902fa0a34068812113361902000c00d001e007402a8caf0c7632e403381a500321b2431c8be903ce001462e8025172a017c0fb8001117e11d2012d10f049200bcaff400583ce41847eb93bb000a009200ec019003a003c006863b0b9218e401b8cb9034a37042c9802901060b8201bd1e1001d006631c85c90c76003400780370d76069400c8cae803b003c006863b0b9218e400e8037034a32bc5f480670d76079c1bf8b95000e323c35b8c85000a1c6201bc055032632e200ec1a5006e076c007800d0c761b2400e8067197237045f481e3172a163403a8c5d0652016200ec037001a18ec00e803703b600342e486c90c72011403481eb221e022c10c80752da20162022c03703b6003436481e703d6172431c910f0116086403a809700b100de006800f008a00dc02a8caf0b0e18ec65c8067034a18e402483910b62208c3b78113172a443c8dd4049801a003c022803700aa32bc2c381a50b923bf405a800700ce1aec64783a3190a0a245ca8005226100de31c85c90c760034007802980ce06943038cb90b7216f4b07822f1d16072401b802903e60adc5ca4045808a003c006863b0c7a18fc3648639009201540d2806717d232e4657837f172a022c03a8c5d1fae4844af2832901a20a7483240498b92181c65c8dc10091016677585cb1d81012675485cb1d6500760f78cac801f00340d28007003a003c6478caf027e2fa405b80f91519003e007800d0c7618e465c960f0b263aec1179435052600de0ed8be903ea56c431b401d808e00740068cae803b069400686bb003302545ca8be9089a1cb40028c84801f019c006c00d001e00e2006c00f0c76172431c832f001a0954624801901360694005805f06ba355408b87bb187e076c3b593af212a08ac1e782e0803300340078047034a355461f400d801e18ec31c800d18920cbc5bf910f003a30fc00c81a4803b0cbc2e486c90b4a002c10c9199006e18d403a400d801e18ec31c800d034a0cbc6248c3f0033583c2c98b7f045e413c5fc8873214659c2006c1a50b0e0cbc34c8207001a016402e96aa801b0064103832f001a0074177402f806e3f6200ec68b0b0e007416a82d905ae081c197863d0c7e1a6401785d1105a1efc1ae835f024e0942017c01507a213d427c854b052e3d247ad90a702f2094415c886910d6066c092822d0ffe1dac114930b03d2053c09d8528801b1a2c2c38019003a0b6416b8207002a0cbc007863b0c7a18fc34c85c90f361e7c37d879d103620ac43887bb1f4e429c1ae835f07a2152c15c817d046e) (q (ReplayFast.packedGroup 4 0x5c35d8043002a081c2e48019023e001c03d807900e258142c581bc8033001c103869d00f601e40478198802f004c000804a8027003400781a5008e0004005801900f1003e009800100e500360338001834a00040078add0006001c000800d008e009c29a8ac6801f003c546400d8002004c56740018016069400485c9002e011c00d801d197e24c4000800d00ee32e400f80211949003665f8001001a02fc62e401f800e14d400f40218a8a0314642932500610076003801b0086005400f80f90b921a7410396050666144c3c689cd001a01dc6fa911b0b161ad200dc0470032011c0038003003e14d46524019800e007c07c869d040e58142898793064a20ac71586390b9e174c339818b0aad005e003801f001603e40d280090026006400b8caf0d3a081cb0285130f260c94193882b1c5618e47968de1156a33e200cc013034a003c6574017802637a2004c1a5001201e400d800b16ca2a34004c0070036002c0f18013003e03e417487930eda005c04480092ae9005e003800b0036078c00f80f905d21e4c3bf876d008e005c15b92351e06006465f86bb014632142a28ca4802f001c005801b003e007400b80030a6a013a00bc017009900760f180f905d21e4c41586990002019c16782072d2245fc2e986730582155a00dc051000e) (ReplayFast.packedGroup 3 0x3404080110002000c00580050011000e00080111bbe37c400880090016000c0d281e7001e37540038cb500fa11340528d811b9207c45698c01269e33fc158821a800b00440d28ddf000a32d2008c047001b002c000800d008601b40088007196a2b4c07c96050f2a1fc42a280c5007e3602008c00d008601b400080070a6a3752007c66d03ce0362003c0071b4d0036003800d0076002456785350052373a006c00b001200440d2802f027e11cc5468005007a562c56e8a6d011a2b5a004c0010012010c035806e8013001c039807b001604fc0d2847300f1000600781a50012003400580010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36782 : (runProg 6 (evenMask 217) (s36782,get4 s36782 0) p36782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h52 h56 h64 h68 h72 h75 h78 h84 h90 h91 h107 h108 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s36782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7099,(R u1 Z4 1)⟩,⟨Z919,(R Z4806 u91 91),(R (R Z7757 u28 28) u52 52),Z919⟩,⟨(R u44 Z1827 44),(R Z5344 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2706,Z6051,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3990 u91 91),(R Z7242 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4952 u78 78) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5458 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R (R Z6759 u68 68) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z481,(R Z4284 u90 90),(R Z7413 u28 28),Z481⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5078 u84 84) u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2254 44),(R (R Z5581 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3352,(R Z6864 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4587,Z7582,(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5206 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2495 110),(R (R Z5744 u56 56) u120 120),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3533,Z6986,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z7139,(R u65 Z25 65)⟩,⟨Z973,Z4861,Z7809,Z973⟩,⟨Z1873,(R Z5374 u90 90),Z1873,Z1873⟩,⟨Z2764,Z6469,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4058 u78 78) u90 90),(R Z7297 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z4989 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5489 u91 91),Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z6786 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4342 u91 91),(R (R Z7451 u28 28) u52 52),Z548⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5101 u84 84) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z5634,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z774,(R (R Z4662 u56 56) u120 120),Z7612,Z774⟩,⟨Z1728,Z5241,Z1728,Z1728⟩,⟨(R u121 Z2551 121),(R (R Z5776 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,(R Z7029 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7171,(R u1 Z41 1)⟩,⟨Z1051,(R (R Z4898 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1922,(R Z5406 u90 90),Z1922,Z1922⟩,⟨(R Z2848 u56 56),(R Z6720 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7324,(R (R u71 Z333 71) u72 72)⟩,⟨Z1210,(R Z5034 u78 78),Z1210,Z1210⟩,⟨Z2083,(R Z5508 u91 91),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6809 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R (R Z4458 u56 56) u120 120),Z7489,(R (R Z598 u68 68) u108 108)⟩,⟨Z1581,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5666,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3452,(R Z6912 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),Z4716,Z7673,(R u1 Z817 1)⟩,⟨Z1757,(R (R Z5289 u56 56) u120 120),Z1757,Z1757⟩,⟨(R (R Z2608 u118 118) u122 122),Z5833,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3620,(R Z7058 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R Z7203 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,(R (R Z4922 u78 78) u91 91),Z1086,Z1086⟩,⟨Z1957,(R Z5431 u91 91),Z1957,Z1957⟩,⟨Z2877,(R Z6741 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),(R Z4176 u84 84),Z7377,(R u65 Z418 65)⟩,⟨Z1296,(R (R Z5058 u84 84) u91 91),Z1296,Z1296⟩,⟨Z2145,(R (R Z5548 u56 56) u120 120),Z2145,Z2145⟩,⟨(R Z3263 u125 125),(R (R Z6840 u28 28) u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z650 u78 78),Z4540,(R Z7522 u28 28),(R Z650 u78 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R (R Z5705 u56 56) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z6938,Z3501,Z3501⟩⟩,⟨⟨Z873,(R Z4751 u84 84),Z7720,Z873⟩,⟨(R Z1791 u43 43),(R (R Z5317 u90 90) u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2646,(R (R Z5857 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3677,Z7076,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R Z7105 u52 52),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4823 u56 56) u120 120),(R (R Z7768 u28 28) u52 52),Z935⟩,⟨(R u44 Z1836 44),(R Z5350 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6245,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z265,Z4010,(R Z7262 u75 75),Z265⟩,⟨(R u7 Z1135 7),(R (R Z4960 u78 78) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5466 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6766 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7418,(R Z490 u90 90)⟩,⟨Z1464,(R (R Z5086 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u44 Z2258 44),Z5586,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3359,(R Z6871 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4636,(R Z7590 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5210 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z5750 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z6993 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7147,(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4877,Z7824,(R (R Z994 u28 28) u52 52)⟩,⟨Z1894,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1894,Z1894⟩,⟨(R (R Z2770 u118 118) u125 125),Z6511,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4068 u78 78),Z7301,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5006 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),(R Z5493 u91 91),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6793 u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4352 u91 91),Z7458,(R u44 Z555 44)⟩,⟨Z1557,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1557,Z1557⟩,⟨Z2321,Z5639,Z2321,Z2321⟩,⟨Z3424,Z6894,Z3424,Z3424⟩⟩,⟨⟨Z783,Z4671,(R Z7621 u52 52),Z783⟩,⟨Z1735,Z5254,Z1735,Z1735⟩,⟨Z2570,(R (R Z5783 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3595,(R Z7039 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7176 u75 75),(R u65 Z67 65)⟩,⟨Z1058,(R (R Z4904 u78 78) u84 84),Z1058,Z1058⟩,⟨Z1928,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1928,Z1928⟩,⟨Z2862,(R Z6726 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4126 u84 84) u90 90),(R Z7333 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5040 u78 78),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5518 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,(R Z6813 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z606,Z4474,Z7496,Z606⟩,⟨Z1589,(R Z5150 u84 84),Z1589,Z1589⟩,⟨(R u110 (R Z2396 u78 78) 110),Z5683,(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4724 u56 56) u120 120),(R Z7691 u28 28),(R u65 Z843 65)⟩,⟨Z1761,Z5296,Z1761,Z1761⟩,⟨Z2613,Z5837,Z2613,Z2613⟩,⟨Z3641,Z7062,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3882,(R Z7208 u75 75),Z163⟩,⟨Z1095,(R Z4931 u78 78),Z1095,Z1095⟩,⟨(R u110 Z1965 110),(R Z5437 u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2940 57),(R (R Z6746 u52 52) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4184 u84 84),Z7389,(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5063 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2171,Z5560,Z2171,Z2171⟩,⟨Z3321,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z657,Z4548,Z7533,Z657⟩,⟨Z1640,(R Z5181 u84 84),Z1640,Z1640⟩,⟨(R u107 Z2444 107),Z5715,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3509,Z6947,Z3509,Z3509⟩⟩,⟨⟨Z880,(R Z4764 u84 84),(R Z7732 u52 52),Z880⟩,⟨(R u107 Z1796 107),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2655,(R (R Z5861 u56 56) u120 120),Z2655,Z2655⟩,⟨Z3692,Z7083,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7122,(R u1 Z16 1)⟩,⟨Z943,Z4843,(R Z7780 u52 52),Z943⟩,⟨Z1856,(R Z5356 u90 90),Z1856,Z1856⟩,⟨Z2735,(R Z6363 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4023,(R Z7273 u75 75),Z270⟩,⟨(R u7 Z1143 7),(R Z4968 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5471 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6772 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z499,(R Z4316 u91 91),Z7428,Z499⟩,⟨(R Z1472 u30 30),(R (R Z5091 u84 84) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2262 44),Z5604,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3378,(R (R Z6876 u52 52) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),Z4642,(R (R Z7595 u28 28) u52 52),(R u71 Z745 71)⟩,⟨Z1712,(R Z5215 u91 91),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z5764,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7003,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7155,(R u65 Z33 65)⟩,⟨Z1028,(R (R Z4886 u56 56) u120 120),(R Z7842 u52 52),Z1028⟩,⟨Z1903,(R Z5391 u90 90),Z1903,Z1903⟩,⟨(R u62 Z2781 62),(R (R Z6563 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4083 u78 78),Z7309,(R u71 Z325 71)⟩,⟨Z1182,(R Z5010 u78 78),Z1182,Z1182⟩,⟨Z2058,(R Z5497 u91 91),Z2058,Z2058⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z6798 u68 68),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u44 Z564 44),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7465,(R u44 Z564 44)⟩,⟨Z1564,(R Z5125 u84 84),Z1564,Z1564⟩,⟨(R u110 Z2330 110),(R (R Z5644 u56 56) u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3430,(R Z6899 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z803,(R (R Z4682 u56 56) u120 120),Z7636,Z803⟩,⟨Z1741,Z5263,Z1741,Z1741⟩,⟨(R Z2584 u52 52),Z5819,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3610,(R (R Z7043 u28 28) u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R Z7185 u75 75),(R u65 Z71 65)⟩,⟨Z1072,(R (R Z4908 u78 78) u84 84),Z1072,Z1072⟩,⟨Z1940,(R Z5417 u90 90),Z1940,Z1940⟩,⟨Z2866,(R Z6733 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),(R Z4144 u84 84),(R Z7353 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5045 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z5534,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),(R Z6821 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z621,(R (R Z4502 u56 56) u120 120),Z7506,Z621⟩,⟨(R Z1601 u91 91),(R Z5155 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2409,(R (R Z5690 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3472,Z6925,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4735 u78 78) u90 90),Z7700,(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5304 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2637 u52 52),Z5841,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,Z7068,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3886,(R (R Z7217 u28 28) u75 75),Z194⟩,⟨(R Z1102 u30 30),(R (R (R Z4937 u78 78) u90 90) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5443 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R (R Z6751 u68 68) u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z452,(R (R Z4256 u90 90) u91 91),Z7400,Z452⟩,⟨(R Z1363 u28 28),(R Z5069 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),Z5565,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,(R (R Z6854 u52 52) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4568,Z7552,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5188 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u44 Z2459 44),Z5732,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3517,Z6954,Z3517,Z3517⟩⟩,⟨⟨Z897,Z4778,(R Z7741 u28 28),Z897⟩,⟨(R u107 Z1808 107),(R Z5329 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2661,(R (R Z5867 u56 56) u120 120),Z2661,Z2661⟩,⟨Z3713,Z7088,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z7131 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4854,(R Z7789 u52 52),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5368 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2744,(R Z6411 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z296 u72 72),Z4046,(R (R Z7285 u52 52) u75 75),(R Z296 u72 72)⟩,⟨(R u7 Z1149 7),(R Z4977 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,(R Z5483 u91 91),Z2024,Z2024⟩,⟨(R u57 Z3029 57),(R Z6781 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4331 u91 91),(R Z7445 u28 28),(R Z518 u43 43)⟩,⟨Z1490,(R (R Z5097 u84 84) u91 91),Z1490,Z1490⟩,⟨Z2295,(R (R Z5614 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3385,Z6886,Z3385,Z3385⟩⟩,⟨⟨Z761,Z4651,(R Z7603 u52 52),Z761⟩,⟨Z1720,(R Z5221 u91 91),Z1720,Z1720⟩,⟨(R u121 Z2544 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7019,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7164,(R u1 Z37 1)⟩,⟨Z1044,Z4892,Z1044,Z1044⟩,⟨Z1914,(R Z5397 u90 90),Z1914,Z1914⟩,⟨Z2825,(R Z6715 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4096 u78 78),Z7314,(R u71 Z329 71)⟩,⟨Z1199,(R Z5019 u78 78),Z1199,Z1199⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R (R Z5503 u56 56) u91 91) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z6805 u68 68),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R (R Z4411 u56 56) u120 120),Z7474,(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1571,(R Z5137 u84 84),Z1571,Z1571⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨Z3445,(R Z6905 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R Z809 u72 72),(R (R Z4700 u56 56) u120 120),Z7654,(R Z809 u72 72)⟩,⟨Z1752,Z5273,Z1752,Z1752⟩,⟨Z2590,Z5826,Z2590,Z2590⟩,⟨Z3615,Z7054,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R Z7196 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z4917 u78 78) u84 84),Z1079,Z1079⟩,⟨Z1951,(R Z5424 u91 91),Z1951,Z1951⟩,⟨(R Z2873 u120 120),(R Z6737 u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),Z7364,(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5052 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),Z5543,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6832 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4524,Z7514,Z644⟩,⟨Z1606,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u107 Z2428 107),Z5696,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3491,Z6933,Z3491,Z3491⟩⟩,⟨⟨Z859,(R Z4746 u78 78),Z7712,Z859⟩,⟨(R Z1787 u43 43),(R (R Z5313 u90 90) u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2642,(R (R Z5847 u56 56) u120 120),Z2642,Z2642⟩,⟨Z3663,(R Z7072 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3976 u78 78),(R Z7227 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z4945 u78 78) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R (R Z6755 u68 68) u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R Z4274 u90 90),Z7404,Z459⟩,⟨Z1439,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1439,Z1439⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z5574 u56 56) u120 120),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3337,(R Z6860 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4578 u56 56) u120 120),(R Z7568 u28 28),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5195 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5737,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,(R Z6969 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4796 u56 56) u90 90) u120 120),(R Z7748 u28 28),(R Z913 u84 84)⟩,⟨(R u44 Z1820 44),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,(R (R Z5872 u56 56) u120 120),Z2665,Z2665⟩,⟨Z3729,Z7095,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7100,(R u1 Z5 1)⟩,⟨Z921,(R Z4807 u91 91),(R (R Z7761 u28 28) u52 52),Z921⟩,⟨(R u44 Z1829 44),(R Z5346 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2713 u120 120),Z6059,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z247,(R Z3992 u91 91),(R (R Z7251 u28 28) u75 75),Z247⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4956 u78 78) u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z5459 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R (R (R Z6762 u52 52) u68 68) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4294 u90 90),Z7415,(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2255 44),Z5582,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3353,(R Z6866 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4588,Z7583,(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5207 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5746,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3534,Z6987,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7140,(R u65 Z26 65)⟩,⟨Z976,Z4863,(R Z7810 u52 52),Z976⟩,⟨Z1876,(R Z5375 u90 90),Z1876,Z1876⟩,⟨(R (R Z2766 u118 118) u125 125),Z6471,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4059 u78 78) u90 90),Z7298,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z4991 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2045,(R Z5490 u91 91),Z2045,Z2045⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6787 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4343 u91 91),Z7454,(R u44 Z550 44)⟩,⟨(R Z1499 u125 125),(R Z5102 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2318 u46 46),(R (R Z5635 u56 56) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z777,(R (R Z4663 u56 56) u120 120),Z7613,Z777⟩,⟨Z1729,Z5243,Z1729,Z1729⟩,⟨Z2556,Z5777,Z2556,Z2556⟩,⟨Z3589,(R Z7036 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7172 u52 52),(R u1 Z42 1)⟩,⟨Z1053,Z4899,Z1053,Z1053⟩,⟨Z1923,(R Z5407 u90 90),Z1923,Z1923⟩,⟨(R Z2849 u56 56),(R Z6723 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4112 u56 56) u78 78) u120 120),Z7326,(R u7 Z335 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5036 u78 78),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),Z5509,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),(R Z6810 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,(R (R Z4459 u56 56) u120 120),(R Z7491 u28 28),Z599⟩,⟨Z1582,(R Z5146 u84 84),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5667,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4721 u56 56) u120 120),Z7675,(R u1 Z823 1)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨(R Z2610 u122 122),Z5834,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,Z7059,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z155,Z3879,(R Z7204 u75 75),Z155⟩,⟨Z1088,(R Z4925 u78 78),Z1088,Z1088⟩,⟨(R u110 Z1959 110),(R Z5432 u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2935 57),(R Z6742 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7378,(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5059 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),Z5549,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3317,(R (R Z6841 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z651,(R (R Z4543 u56 56) u120 120),(R Z7525 u28 28),Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R (R Z5706 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩,⟨⟨Z875,(R (R Z4752 u84 84) u90 90),(R Z7721 u52 52),Z875⟩,⟨Z1792,(R (R Z5320 u90 90) u91 91),Z1792,Z1792⟩,⟨Z2647,Z5858,Z2647,Z2647⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,Z7106,(R u1 Z13 1)⟩,⟨Z938,Z4836,Z7770,Z938⟩,⟨Z1845,(R Z5351 u90 90),Z1845,Z1845⟩,⟨(R (R Z2718 u84 84) u120 120),Z6269,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4012,(R Z7266 u75 75),Z267⟩,⟨(R u7 Z1137 7),(R (R Z4961 u78 78) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5467 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6767 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7421 u52 52),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2259 44),Z5594,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3372,(R (R Z6872 u52 52) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4638 u56 56) u120 120),(R Z7591 u28 28),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5211 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R (R Z5751 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7151,(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4878,(R Z7825 u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1895,(R Z5380 u90 90),Z1895,Z1895⟩,⟨(R Z2771 u125 125),(R Z6545 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4071 u78 78),Z7302,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5007 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),(R Z5494 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z6794 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4356 u91 91),Z7461,Z557⟩,⟨Z1558,(R Z5117 u84 84),Z1558,Z1558⟩,⟨(R u110 Z2323 110),(R (R Z5640 u56 56) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨Z790,Z4672,Z7622,Z790⟩,⟨Z1736,(R (R Z5255 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2579,(R (R Z5786 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3596,(R Z7040 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R Z7178 u28 28) u75 75),(R u65 Z68 65)⟩,⟨Z1064,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1064,Z1064⟩,⟨Z1931,(R Z5414 u90 90),Z1931,Z1931⟩,⟨Z2863,(R (R Z6729 u52 52) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4132 u84 84) u91 91),Z7334,(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5042 u78 78),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z5519,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,(R (R Z6816 u52 52) u68 68),Z3231,Z3231⟩⟩,⟨⟨Z609,Z4486,Z7501,Z609⟩,⟨Z1594,(R Z5151 u84 84),Z1594,Z1594⟩,⟨Z2401,(R (R Z5684 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3469,(R Z6922 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4726 u56 56) u120 120),(R (R Z7695 u28 28) u52 52),(R u65 Z845 65)⟩,⟨Z1762,(R (R Z5300 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2632,Z5838,Z2632,Z2632⟩,⟨Z3642,Z7063,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3883,(R Z7209 u75 75),Z164⟩,⟨(R Z1097 u30 30),(R Z4933 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z1968 110),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2941 57),(R Z6747 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4243 u56 56) u120 120),(R Z7390 u52 52),(R Z436 u75 75)⟩,⟨Z1355,(R Z5065 u84 84),Z1355,Z1355⟩,⟨(R u110 Z2180 110),Z5562,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3322,(R Z6849 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z663,Z4560,Z7534,Z663⟩,⟨Z1649,(R Z5182 u84 84),Z1649,Z1649⟩,⟨(R u107 Z2446 107),Z5727,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3510,Z6950,Z3510,Z3510⟩⟩,⟨⟨Z882,(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z7735 u28 28),Z882⟩,⟨(R u107 Z1799 107),(R (R Z5325 u90 90) u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2656,Z5862,Z2656,Z2656⟩,⟨Z3696,Z7084,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7126 u52 52),(R u1 Z17 1)⟩,⟨Z956,(R (R Z4846 u56 56) u120 120),Z7782,Z956⟩,⟨(R Z1865 u108 108),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2740,Z6377,Z2740,Z2740⟩⟩,⟨⟨Z292,Z4030,(R Z7278 u75 75),Z292⟩,⟨(R u7 Z1145 7),(R Z4973 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5472 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z6773 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,(R Z4322 u91 91),Z7437,Z514⟩,⟨Z1484,(R (R Z5092 u84 84) u91 91),Z1484,Z1484⟩,⟨(R u44 (R Z2264 u43 43) 44),(R (R Z5605 u56 56) u120 120),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3380,(R (R Z6883 u52 52) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R Z7596 u28 28),(R u71 Z746 71)⟩,⟨Z1713,(R Z5216 u91 91),Z1713,Z1713⟩,⟨(R u121 Z2538 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z7010,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7158,(R u65 Z34 65)⟩,⟨Z1032,Z4887,(R Z7846 u52 52),Z1032⟩,⟨Z1905,(R Z5393 u90 90),Z1905,Z1905⟩,⟨(R u62 Z2789 62),Z6577,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4084 u78 78),Z7311,(R u71 Z326 71)⟩,⟨Z1183,(R Z5015 u78 78),Z1183,Z1183⟩,⟨Z2061,(R Z5498 u91 91),Z2061,Z2061⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6799 u68 68),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z567 u28 28),(R Z4362 u91 91),Z7468,(R Z567 u28 28)⟩,⟨Z1565,(R Z5134 u84 84),Z1565,Z1565⟩,⟨Z2332,(R (R Z5647 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3437,Z6900,Z3437,Z3437⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R (R Z4683 u56 56) u120 120),Z7637,(R (R Z805 u72 72) u78 78)⟩,⟨Z1744,(R (R Z5265 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2585,(R (R Z5820 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3611,(R Z7044 u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3866,(R Z7189 u75 75),(R Z87 u68 68)⟩,⟨Z1075,(R (R Z4911 u78 78) u84 84),Z1075,Z1075⟩,⟨(R Z1945 u46 46),(R Z5419 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2868,(R Z6734 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R Z4148 u84 84),(R Z7356 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5537,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3254,(R Z6823 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z625,(R (R Z4503 u56 56) u120 120),Z7507,Z625⟩,⟨(R Z1602 u91 91),(R Z5156 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2417,Z5691,Z2417,Z2417⟩,⟨Z3475,Z6926,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4736 u78 78) u91 91),Z7705,(R u65 Z853 65)⟩,⟨Z1766,(R (R Z5307 u56 56) u120 120),Z1766,Z1766⟩,⟨(R Z2638 u52 52),Z5842,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3649,Z7069,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),(R Z7220 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z4939 u78 78) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5444 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R (R Z6752 u68 68) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4260 u90 90),(R Z7401 u28 28),Z453⟩,⟨(R Z1364 u28 28),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5569 u56 56) u120 120),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3327,(R Z6856 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4570,(R Z7559 u52 52),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u44 Z2461 44),Z5734,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z909,Z4779,(R Z7742 u28 28),Z909⟩,⟨Z1814,(R Z5330 u90 90),Z1814,Z1814⟩,⟨Z2662,(R (R Z5869 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3715,Z7089,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7132 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4856 u56 56) u120 120),Z7798,(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2757,Z6419,Z2757,Z2757⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4048,Z7293,(R (R Z297 u72 72) u78 78)⟩,⟨(R u71 Z1158 71),(R Z4985 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5484 u91 91),Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R Z6782 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4332 u91 91),(R Z7446 u28 28),(R Z519 u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5098 u84 84) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2308,Z5616,Z2308,Z2308⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨Z770,Z4652,Z7605,Z770⟩,⟨Z1723,Z5224,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z5772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7022,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z7165 u52 52),(R u1 Z38 1)⟩,⟨Z1046,Z4893,Z1046,Z1046⟩,⟨Z1919,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1919,Z1919⟩,⟨Z2836,(R Z6716 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4100 u78 78),Z7315,(R u71 Z330 71)⟩,⟨Z1203,(R Z5020 u78 78),Z1203,Z1203⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5504 u91 91),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6806 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4412 u56 56) u120 120),Z7480,(R (R Z595 u75 75) u108 108)⟩,⟨Z1574,(R Z5138 u84 84),Z1574,Z1574⟩,⟨(R Z2347 u125 125),Z5659,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z6906 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z4709 u56 56) u120 120),Z7661,(R (R Z810 u72 72) u78 78)⟩,⟨Z1753,(R (R Z5274 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2596,(R (R Z5829 u56 56) u120 120),Z2596,Z2596⟩,⟨Z3616,Z7055,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R Z7197 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z1080,Z1080⟩,⟨(R u110 Z1952 110),(R Z5425 u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2874 u120 120),(R (R Z6738 u28 28) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u84 84),Z7367,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5544,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6833 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4527,Z7515,(R Z646 u78 78)⟩,⟨Z1614,(R Z5170 u84 84),Z1614,Z1614⟩,⟨Z2431,(R (R Z5699 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩,⟨⟨Z864,(R (R (R Z4748 u56 56) u78 78) u120 120),Z7713,Z864⟩,⟨Z1788,(R (R Z5314 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2643,(R (R Z5850 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3665,Z7073,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3978 u84 84),(R (R Z7228 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4946 u78 78) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5452 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R (R Z6756 u68 68) u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,(R Z4275 u90 90),Z7405,Z461⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5074 u84 84) u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5575,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3339,(R (R Z6861 u52 52) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4579 u56 56) u120 120),Z7572,(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5197 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2482 110),(R (R Z5740 u56 56) u120 120),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3525,(R Z6972 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4797 u90 90),(R Z7749 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,(R Z5338 u90 90),Z1822,Z1822⟩,⟨Z2694,(R (R Z5991 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3732,Z7096,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7101,(R u1 Z6 1)⟩,⟨Z924,(R Z4808 u91 91),(R Z7762 u28 28),Z924⟩,⟨Z1831,(R Z5347 u90 90),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6063 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z261,Z3996,(R (R Z7252 u28 28) u75 75),Z261⟩,⟨Z1129,(R (R Z4958 u78 78) u91 91),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z6764 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4300 u90 90),Z7416,(R Z488 u78 78)⟩,⟨Z1447,(R (R Z5081 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u44 Z2256 44),(R (R Z5584 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3355,(R (R Z6867 u52 52) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4624,(R Z7588 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5208 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R (R Z5747 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3545,(R Z6990 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7145,(R u65 Z27 65)⟩,⟨Z982,(R (R Z4865 u56 56) u120 120),(R Z7817 u52 52),Z982⟩,⟨Z1879,(R Z5376 u90 90),Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6495 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4060 u78 78) u90 90),Z7299,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R Z6788 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,(R Z4346 u91 91),Z7455,Z551⟩,⟨Z1553,(R Z5109 u84 84),Z1553,Z1553⟩,⟨(R Z2319 u46 46),Z5636,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨Z779,(R (R Z4664 u56 56) u120 120),(R Z7616 u52 52),Z779⟩,⟨Z1732,(R (R Z5244 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2560,Z5778,Z2560,Z2560⟩,⟨Z3591,(R Z7037 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7173 u75 75),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z4901 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1924,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6724 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4114 u78 78),Z7327,(R u7 Z336 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5038 u78 78),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z5511,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3188 62),(R Z6811 u68 68),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z602,Z4467,Z7494,Z602⟩,⟨Z1583,(R Z5147 u84 84),Z1583,Z1583⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5669 u56 56) u120 120),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3455,Z6919,Z3455,Z3455⟩⟩,⟨⟨Z833,(R (R Z4722 u56 56) u120 120),(R Z7676 u52 52),Z833⟩,⟨Z1759,Z5294,Z1759,Z1759⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5835 u56 56) u120 120),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3633,Z7060,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,Z3880,(R Z7206 u75 75),Z161⟩,⟨Z1089,(R Z4926 u78 78),Z1089,Z1089⟩,⟨(R u110 Z1961 110),(R Z5433 u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2938 57),(R Z6743 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7383,(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5060 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z5550,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,(R (R Z6842 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R Z4544 u56 56) u120 120),(R (R Z7529 u28 28) u52 52),Z653⟩,⟨Z1637,(R Z5179 u84 84),Z1637,Z1637⟩,⟨Z2437,Z5712,Z2437,Z2437⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨Z877,(R Z4754 u84 84),Z7722,Z877⟩,⟨(R u107 Z1793 107),(R (R Z5321 u90 90) u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2649,Z5859,Z2649,Z2649⟩,⟨Z3690,Z7079,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7107,(R u1 Z14 1)⟩,⟨Z940,Z4839,Z7771,Z940⟩,⟨Z1847,(R Z5352 u90 90),Z1847,Z1847⟩,⟨Z2719,Z6271,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4020,(R Z7267 u75 75),Z268⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5468 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6768 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4306 u90 90),Z7422,(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5088 u84 84) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2260 44),(R (R Z5595 u56 56) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3373,(R Z6873 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4639 u56 56) u120 120),(R Z7592 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z5212 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z5752,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z6996 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,Z7152,(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4881,(R Z7830 u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1897,(R Z5381 u90 90),Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6547 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4080 u78 78),Z7307,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5008 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u56 56),(R Z5495 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6795 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7462,(R u44 Z559 44)⟩,⟨Z1559,(R Z5121 u84 84),Z1559,Z1559⟩,⟨(R u110 Z2325 110),Z5641,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩,⟨⟨Z791,Z4674,(R Z7625 u52 52),Z791⟩,⟨Z1738,Z5260,Z1738,Z1738⟩,⟨(R Z2581 u52 52),(R (R Z5787 u56 56) u120 120),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3608,(R Z7041 u75 75),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7179 u75 75),(R u65 Z69 65)⟩,⟨Z1067,(R (R (R Z4906 u78 78) u84 84) u91 91),Z1067,Z1067⟩,⟨Z1934,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1934,Z1934⟩,⟨Z2864,(R (R Z6731 u68 68) u75 75),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R Z4136 u84 84),Z7337,(R u7 Z340 7)⟩,⟨Z1235,(R Z5043 u78 78),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5529 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3232 u64 64),(R Z6818 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,Z4494,Z7503,Z615⟩,⟨Z1595,(R Z5153 u84 84),Z1595,Z1595⟩,⟨Z2403,Z5687,Z2403,Z2403⟩,⟨Z3470,Z6923,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4728 u56 56) u120 120),Z7698,(R u65 Z847 65)⟩,⟨Z1763,Z5301,Z1763,Z1763⟩,⟨(R Z2634 u52 52),Z5839,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,(R Z7066 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z165,Z3884,(R Z7210 u75 75),Z165⟩,⟨(R Z1098 u30 30),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u118 118),(R Z5441 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2942 57),(R (R Z6749 u68 68) u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R (R Z4244 u56 56) u120 120),Z7398,Z440⟩,⟨Z1358,(R Z5066 u84 84),Z1358,Z1358⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5563 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3323,(R Z6850 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4562,Z7541,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2451,(R (R Z5729 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3512,Z6951,Z3512,Z3512⟩⟩,⟨⟨Z884,(R Z4768 u90 90),(R Z7736 u28 28),Z884⟩,⟨(R u107 Z1802 107),(R (R Z5326 u90 90) u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,(R (R Z5863 u56 56) u120 120),Z2658,Z2658⟩,⟨Z3708,(R Z7085 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7128 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4847,(R Z7785 u52 52),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5361 u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2741,Z6379,Z2741,Z2741⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4038 u56 56) u120 120),(R Z7280 u75 75),(R (R Z294 u72 72) u78 78)⟩,⟨(R u7 Z1146 7),(R Z4974 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5481 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6779 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4328 u91 91),Z7438,(R Z515 u43 43)⟩,⟨Z1485,(R (R Z5095 u84 84) u91 91),Z1485,Z1485⟩,⟨(R u44 (R Z2266 u43 43) 44),Z5606,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3382,(R Z6884 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4647,Z7599,(R u71 Z751 71)⟩,⟨Z1714,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2541 121),Z5768,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7016,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3818,(R Z7161 u52 52),Z35⟩,⟨Z1038,Z4889,Z1038,Z1038⟩,⟨Z1909,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1909,Z1909⟩,⟨(R u62 Z2790 62),Z6579,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4091 u78 78),Z7312,(R u71 Z327 71)⟩,⟨Z1187,(R Z5017 u78 78),Z1187,Z1187⟩,⟨Z2067,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2067,Z2067⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6800 u68 68),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z584,(R Z4364 u91 91),Z7469,Z584⟩,⟨Z1566,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1566,Z1566⟩,⟨Z2334,(R (R Z5650 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3441,(R Z6901 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z4684 u56 56) u120 120),(R Z7646 u28 28),(R (R Z806 u72 72) u78 78)⟩,⟨Z1746,Z5267,Z1746,Z1746⟩,⟨(R Z2586 u52 52),Z5824,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3613,(R Z7046 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7192 u28 28) u75 75),Z88⟩,⟨Z1076,(R (R Z4913 u78 78) u84 84),Z1076,Z1076⟩,⟨(R Z1949 u46 46),(R Z5420 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2869,(R Z6735 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z4150 u84 84),(R Z7357 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5050 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5539 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3255,(R (R Z6829 u28 28) u68 68),Z3255,Z3255⟩⟩,⟨⟨Z637,(R (R Z4504 u56 56) u120 120),(R Z7512 u28 28),Z637⟩,⟨(R Z1604 u91 91),(R Z5165 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2423 u43 43),Z5693,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3477,Z6927,Z3477,Z3477⟩⟩,⟨⟨(R u65 Z854 65),(R Z4738 u78 78),Z7706,(R u65 Z854 65)⟩,⟨Z1768,(R (R Z5310 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2639,(R (R Z5844 u56 56) u120 120),Z2639,Z2639⟩,⟨Z3651,Z7070,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3931,(R Z7221 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z4941 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z5446 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z6753 u68 68) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,(R Z4263 u90 90),Z7402,Z456⟩,⟨(R Z1365 u28 28),(R Z5071 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5571,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3328,(R Z6857 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4574,(R Z7566 u52 52),Z705⟩,⟨Z1659,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1659,Z1659⟩,⟨Z2463,(R (R Z5735 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3521,Z6964,Z3521,Z3521⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4792 u90 90),(R Z7743 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z5332 u90 90),Z1818,Z1818⟩,⟨Z2663,(R (R Z5870 u56 56) u120 120),Z2663,Z2663⟩,⟨Z3725,Z7090,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7134 u28 28),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z4857,Z7800,(R Z969 u91 91)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5371 u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2758,Z6425,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4050 u78 78) u84 84),Z7294,(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z4987 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2031,Z2031⟩,⟨(R u57 Z3033 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4339 u91 91),(R Z7447 u28 28),Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,Z5628,Z2310,Z2310⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨Z771,Z4654,Z7606,Z771⟩,⟨Z1724,Z5225,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z5774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7025 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7166,(R u1 Z39 1)⟩,⟨Z1047,(R (R Z4895 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1920,(R Z5401 u90 90),Z1920,Z1920⟩,⟨Z2842,(R Z6717 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),(R Z4108 u78 78),Z7320,(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R Z5030 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6807 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4431,(R Z7481 u52 52),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1577,(R Z5141 u84 84),Z1577,Z1577⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5660 u56 56) u120 120),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3449,(R Z6909 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4711 u56 56) u120 120),Z7667,Z811⟩,⟨Z1754,Z5285,Z1754,Z1754⟩,⟨Z2602,Z5831,Z2602,Z2602⟩,⟨Z3618,Z7056,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R Z7199 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z4919 u78 78) u84 84),Z1082,Z1082⟩,⟨Z1954,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1954,Z1954⟩,⟨(R Z2875 u120 120),(R Z6739 u68 68),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4164 u84 84),Z7371,(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5545,Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6834 u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z4528,Z7516,(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5172 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R (R Z5702 u56 56) u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,(R Z6936 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z866,(R Z4749 u78 78),(R Z7716 u52 52),Z866⟩,⟨(R Z1789 u43 43),(R (R Z5315 u90 90) u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2644,(R (R Z5851 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3670,Z7074,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3986 u90 90),(R Z7232 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5453 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z6757 u68 68) u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R Z4276 u90 90),Z7406,Z462⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5075 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5576,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3341,(R Z6862 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R Z7578 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5201 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2484 110),Z5741,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3527,Z6976,Z3527,Z3527⟩⟩,⟨⟨(R Z915 u90 90),(R Z4802 u91 91),(R (R Z7752 u28 28) u52 52),(R Z915 u90 90)⟩,⟨(R u44 Z1823 44),(R Z5339 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2695,Z6029,Z2695,Z2695⟩,⟨Z3733,(R Z7097 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7102,(R u1 Z7 1)⟩,⟨Z926,(R (R (R Z4810 u56 56) u91 91) u120 120),(R (R Z7766 u28 28) u52 52),Z926⟩,⟨(R u44 Z1833 44),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6131 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z262,Z4002,(R Z7259 u75 75),Z262⟩,⟨(R u7 Z1132 7),(R (R Z4959 u78 78) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5462 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6765 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7417,(R (R Z489 u78 78) u90 90)⟩,⟨Z1461,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1461,Z1461⟩,⟨(R u44 Z2257 44),(R (R Z5585 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,(R Z6869 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R Z7589 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5209 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5748,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z6992 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7146,(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4866,(R Z7821 u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1893,(R Z5377 u90 90),Z1893,Z1893⟩,⟨(R (R Z2769 u118 118) u125 125),Z6509,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4064 u78 78) u91 91),Z7300,(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R Z5005 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),(R Z5492 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6791 u52 52) u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4348 u91 91),Z7456,(R u44 Z553 44)⟩,⟨Z1554,(R Z5111 u84 84),Z1554,Z1554⟩,⟨(R Z2320 u46 46),Z5637,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨Z780,Z4666,Z7618,Z780⟩,⟨Z1734,Z5247,Z1734,Z1734⟩,⟨Z2566,(R (R Z5780 u56 56) u120 120),Z2566,Z2566⟩,⟨Z3593,(R Z7038 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7174 u75 75),(R u65 Z66 65)⟩,⟨Z1056,(R (R Z4902 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1925,(R Z5411 u90 90),Z1925,Z1925⟩,⟨Z2851,(R Z6725 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),(R Z4119 u78 78),Z7332,(R u7 Z337 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R (R Z5039 u56 56) u78 78) u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u57 Z2093 57),Z5515,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6812 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z603,Z4472,Z7495,Z603⟩,⟨Z1588,(R Z5149 u84 84),Z1588,Z1588⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5670,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4723 u56 56) u120 120),Z7677,(R u65 Z840 65)⟩,⟨Z1760,(R (R Z5295 u56 56) u120 120),Z1760,Z1760⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5836 u56 56) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3635,Z7061,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z162,Z3881,(R Z7207 u75 75),Z162⟩,⟨Z1092,(R Z4927 u78 78),Z1092,Z1092⟩,⟨Z1963,(R Z5436 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z6745 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7386 u52 52),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R Z5061 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u110 Z2167 110),Z5559,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3319,(R (R Z6843 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z654,Z4546,Z7532,Z654⟩,⟨Z1638,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨(R u107 Z2439 107),(R (R Z5714 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3506,Z6941,Z3506,Z3506⟩⟩,⟨⟨Z879,(R Z4762 u84 84),(R Z7725 u52 52),Z879⟩,⟨Z1794,(R (R Z5322 u90 90) u91 91),Z1794,Z1794⟩,⟨Z2651,(R (R Z5860 u56 56) u120 120),Z2651,Z2651⟩,⟨Z3691,Z7082,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7112,(R u1 Z15 1)⟩,⟨Z942,Z4842,Z7777,Z942⟩,⟨Z1850,(R Z5353 u90 90),Z1850,Z1850⟩,⟨Z2725,Z6359,Z2725,Z2725⟩⟩,⟨⟨Z269,Z4022,(R Z7272 u75 75),Z269⟩,⟨(R u7 Z1141 7),(R (R Z4964 u78 78) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6771 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z496,(R Z4311 u90 90),Z7427,Z496⟩,⟨(R Z1471 u30 30),(R (R Z5089 u84 84) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2261 44),Z5597,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3375,(R Z6875 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4640 u56 56) u120 120),(R Z7594 u28 28),(R u71 Z740 71)⟩,⟨Z1706,(R Z5214 u91 91),Z1706,Z1706⟩,⟨(R u57 Z2522 57),Z5762,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R (R Z6999 u28 28) u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7153,(R u65 Z32 65)⟩,⟨Z1023,Z4883,(R Z7835 u52 52),Z1023⟩,⟨Z1900,(R Z5390 u90 90),Z1900,Z1900⟩,⟨(R u62 Z2780 62),(R Z6551 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4082 u78 78),Z7308,(R u71 Z324 71)⟩,⟨Z1177,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1177,Z1177⟩,⟨Z2057,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2057,Z2057⟩,⟨Z3106,(R (R Z6796 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u44 Z561 44),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7463,(R u44 Z561 44)⟩,⟨Z1560,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1560,Z1560⟩,⟨(R u110 Z2328 110),Z5642,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3428,Z6898,Z3428,Z3428⟩⟩,⟨⟨Z794,(R (R Z4681 u56 56) u120 120),(R Z7632 u52 52),Z794⟩,⟨Z1740,Z5261,Z1740,Z1740⟩,⟨(R Z2582 u52 52),Z5788,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3609,(R Z7042 u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7182 u75 75),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z4907 u78 78) u84 84),Z1070,Z1070⟩,⟨Z1937,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨Z2865,(R Z6732 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z341 7),(R Z4142 u84 84),Z7347,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z5531,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z6820 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,(R (R Z4501 u56 56) u120 120),Z7505,Z620⟩,⟨(R Z1600 u91 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2404,Z5689,Z2404,Z2404⟩,⟨Z3471,Z6924,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R Z4734 u78 78),Z7699,(R u65 Z849 65)⟩,⟨Z1764,Z5302,Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R (R Z5840 u56 56) u120 120),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z7067,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z166,Z3885,(R Z7216 u75 75),Z166⟩,⟨(R Z1100 u30 30),(R Z4935 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5442 u91 91),Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R (R Z6750 u68 68) u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z446,(R (R Z4254 u90 90) u91 91),Z7399,Z446⟩,⟨(R Z1362 u28 28),(R Z5067 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2226 107),Z5564,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R Z6851 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4564,Z7547,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2454,Z5730,Z2454,Z2454⟩,⟨Z3515,Z6953,Z3515,Z3515⟩⟩,⟨⟨Z887,Z4776,(R (R Z7739 u28 28) u52 52),Z887⟩,⟨(R u107 Z1805 107),(R Z5327 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2660,(R (R Z5866 u56 56) u120 120),Z2660,Z2660⟩,⟨Z3710,Z7086,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7130 u28 28),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4853,Z7788,(R Z966 u84 84)⟩,⟨(R Z1867 u68 68),(R Z5366 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2743,(R Z6395 u52 52),Z2743,Z2743⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4042,(R Z7284 u75 75),(R (R Z295 u72 72) u78 78)⟩,⟨(R u7 Z1148 7),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5482 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6780 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4330 u91 91),(R Z7442 u52 52),(R Z517 u43 43)⟩,⟨Z1487,(R (R Z5096 u84 84) u91 91),Z1487,Z1487⟩,⟨(R u44 (R Z2267 u43 43) 44),Z5613,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4648,Z7600,Z758⟩,⟨Z1718,(R Z5220 u91 91),Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z5770,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z7017,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7162,(R u1 Z36 1)⟩,⟨Z1041,(R (R Z4891 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1911,(R Z5395 u90 90),Z1911,Z1911⟩,⟨(R u62 Z2792 62),(R Z6713 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4092 u78 78),Z7313,(R u71 Z328 71)⟩,⟨Z1193,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1193,Z1193⟩,⟨(R Z2078 u72 72),(R Z5502 u91 91),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6801 u68 68),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4384,(R Z7472 u52 52),(R (R Z593 u68 68) u75 75)⟩,⟨Z1569,(R Z5136 u84 84),Z1569,Z1569⟩,⟨Z2336,(R (R Z5651 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3443,(R Z6903 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R (R Z4698 u56 56) u120 120),(R (R Z7650 u28 28) u52 52),(R (R Z808 u72 72) u78 78)⟩,⟨Z1750,Z5271,Z1750,Z1750⟩,⟨Z2589,(R (R Z5825 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3614,(R Z7047 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R Z7195 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z4915 u78 78) u84 84),Z1077,Z1077⟩,⟨(R Z1950 u46 46),(R Z5421 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2872 u120 120),(R Z6736 u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z387,(R Z4152 u84 84),(R (R Z7360 u28 28) u52 52),Z387⟩,⟨(R u57 Z1250 57),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5540,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3257,(R Z6831 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z641,Z4516,Z7513,Z641⟩,⟨(R Z1605 u91 91),(R Z5168 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2426 u43 43),(R (R Z5695 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3489,Z6932,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z856 65),(R Z4745 u78 78),Z7707,(R u65 Z856 65)⟩,⟨Z1771,(R (R Z5311 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2640,Z5845,Z2640,Z2640⟩,⟨Z3661,Z7071,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u78 78),(R Z7222 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z4942 u78 78) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5447 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z457,(R Z4272 u90 90),Z7403,Z457⟩,⟨(R Z1366 u28 28),(R Z5072 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5573,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3333,(R Z6858 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4576,Z7567,(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R Z5193 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2472 44),Z5736,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3522,Z6965,Z3522,Z3522⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4793 u90 90),(R (R Z7746 u28 28) u52 52),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,(R Z5336 u90 90),Z1819,Z1819⟩,⟨Z2664,Z5871,Z2664,Z2664⟩,⟨Z3727,Z7094,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7136 u28 28),(R u65 Z23 65)⟩,⟨Z971,Z4860,(R Z7801 u52 52),Z971⟩,⟨Z1871,(R Z5372 u90 90),Z1871,Z1871⟩,⟨Z2761,Z6427,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4052 u78 78) u84 84),Z7295,(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z5488 u91 91),Z2035,Z2035⟩,⟨(R u121 Z3045 121),(R Z6785 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z547,(R Z4340 u91 91),(R Z7448 u28 28),Z547⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5100 u84 84) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,(R (R Z5629 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨Z772,Z4660,Z7607,Z772⟩,⟨Z1726,Z5227,Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z5775,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3577,Z7028,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7170 u52 52),(R u1 Z40 1)⟩,⟨Z1049,Z4897,Z1049,Z1049⟩,⟨Z1921,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1921,Z1921⟩,⟨Z2843,(R Z6719 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7322 u28 28),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6808 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),Z4443,(R Z7486 u52 52),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1578,(R Z5142 u84 84),Z1578,Z1578⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5665,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3451,(R Z6911 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4712 u56 56) u120 120),Z7668,(R u1 Z814 1)⟩,⟨Z1755,Z5288,Z1755,Z1755⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5832 u56 56) u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3619,Z7057,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R Z7202 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,(R (R Z4921 u78 78) u90 90),Z1083,Z1083⟩,⟨(R u110 Z1955 110),(R Z5429 u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2876 u120 120),(R Z6740 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4172 u84 84),(R Z7375 u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5057 u84 84) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2140 44),Z5546,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6839 u28 28) u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4532,Z7517,(R Z649 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5174 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z5704,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,Z6937,Z3500,Z3500⟩⟩,⟨⟨Z869,(R Z4750 u78 78),Z7718,Z869⟩,⟨(R Z1790 u43 43),(R (R Z5316 u90 90) u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2645,(R (R Z5854 u56 56) u120 120),Z2645,Z2645⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3988 u90 90),(R Z7241 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4950 u78 78) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5457 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R (R Z6758 u68 68) u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,(R Z4283 u90 90),Z7412,Z470⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5077 u84 84) u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2253 44),(R (R Z5578 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3351,(R Z6863 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4586,Z7581,(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z5742,Z2489,Z2489⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4805 u91 91),(R Z7754 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,(R Z5341 u90 90),Z1825,Z1825⟩,⟨Z2700,Z6031,Z2700,Z2700⟩,⟨Z3735,Z7098,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36782 ok36782)
