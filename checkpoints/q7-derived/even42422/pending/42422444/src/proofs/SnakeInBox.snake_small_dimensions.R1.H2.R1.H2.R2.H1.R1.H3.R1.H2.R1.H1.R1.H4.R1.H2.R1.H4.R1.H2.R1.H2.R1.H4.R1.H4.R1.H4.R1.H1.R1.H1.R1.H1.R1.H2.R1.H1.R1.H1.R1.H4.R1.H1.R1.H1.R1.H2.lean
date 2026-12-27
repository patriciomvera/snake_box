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
private def s26707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144019866924613643) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 109955995058228) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 5903624713299868942348) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 909834889216999492) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 112160387203096) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 12885426230) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905947) (lf 127553281114132) (lf 52232909905947) (lf 52232909905947)) (lf 3162395)) (node (node (lf 50031738724379) (lf 1117012562409111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 136351925076026) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 936839987327189014) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 15235080355) (lf 1008926169741606952) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139946) (lf 7453376406470775062560) (lf 130857656139946) (lf 130857656139946)) (lf 3539321))) (node (node (node (lf 1335435) (lf 1144030862913814612) (lf 1335435) (lf 1335435)) (node (lf 96768634421388) (lf 1144016568389681204) (lf 96768634421388) (lf 96768634421388)) (node (lf 12396644407632502259728) (lf 909804095509020684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089087) (lf 7674755366246876266558) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 105557411561500) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 1117009263874179126) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 7231844334202947633172) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 1279039888305635340) (lf 864785690750451752) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 6051252716781923729434) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 94569074278532) (lf 17046683688) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 125358956118106) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 1044949473765752868) (lf 140203773485287) (lf 140203773485287)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1008922871206674484) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 7231844329804901122060) (lf 1745107) (lf 1745107)) (lf 3252619)) (node (node (lf 1220629) (lf 116553870114844) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1144040757645852726) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 7453250299084138692628) (lf 15101321423) (lf 15101321423)) (lf 3522861)) (node (node (lf 14966579355) (lf 139646432870440) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 119860189937736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 7453232287984164061210) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)) (node (node (lf 15436406946) (lf 1144008871808253996) (lf 15436406946) (lf 15436406946)) (node (lf 8634058124478159274122) (lf 128657893703776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 1044939578295173158) (lf 974931) (lf 974931)) (lf 1138716))) (node (node (node (lf 221195) (lf 1053925882802274328) (lf 221195) (lf 221195)) (node (lf 11879694508) (lf 1144040757645852724) (lf 11879694508) (lf 11879694508)) (node (lf 16510501062) (lf 1044931879968833548) (lf 16510501062) (lf 16510501062)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 12885426204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 8412670162993851039802) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 1044957169273520148) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803)) (node (node (lf 105563922088088) (lf 954868679756480552) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093924) (lf 828753601639006240) (lf 136355080093924) (lf 136355080093924)) (lf 3539303)) (node (node (lf 90068884532267569981440010) (lf 8265123224305089069100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 9372063010803357253738) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 8191264189316566958122) (lf 991349) (lf 991349)) (lf 116553870131211)))) (node (node (node (node (lf 286727) (lf 1008918473160097803) (lf 286727) (lf 286727)) (node (lf 11068262641749675245580) (lf 125351036895284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (node (lf 16712122600) (lf 909835988728627270) (lf 16712122600) (lf 16712122600))) (node (node (lf 139275) (lf 9150539907251877609496) (lf 139275) (lf 139275)) (node (lf 34638307581975) (lf 981894675969933366) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 828747003763834900) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293467)) (node (node (lf 102815008776339) (lf 1117015860944044060) (lf 102815008776339) (lf 102815008776339)) (node (lf 869299194036617376) (lf 109964048269376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8634112179769926238370) (lf 111063023042582) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591)) (node (node (lf 29139809902627) (lf 1026943867054456872) (lf 29139809902627) (lf 29139809902627)) (node (lf 4899528773) (lf 125358553464916) (lf 4899528773) (lf 4899528773)) (node (lf 7315742821) (lf 1071984265401319456) (lf 7315742821) (lf 7315742821)) (lf 3391869))) (node (node (node (lf 1597603) (lf 14630469643) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 12885426228) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 6272586616372495335436) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902398014) (lf 1044946177378304068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 128649974317084) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 1053962166686400566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794253) (lf 8191075026037589147668) (lf 1794253) (lf 1794253)) (lf 3408169)) (node (node (lf 2214846491) (lf 1008900880973791272) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 136352327729216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 7010483408616565243930) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 9150639022727563657306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485231) (lf 7453277330577507614758) (lf 140203773485231) (lf 140203773485231)) (lf 3489890315))) (node (node (node (lf 13221666949) (lf 15704612970) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1144030862041055284) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 6272631652368769122316) (lf 1728659) (lf 1728659)) (lf 3326211)) (node (node (lf 46732801155093) (lf 102258474139676) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956087) (lf 16643981366) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070927) (lf 936849887495585812) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 35736342732825) (lf 116553870131240) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7453250302382673575962) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 1333091880732508196) (lf 8633941012189639344172) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 128658162139236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 8191264187117543702566) (lf 1007667) (lf 1007667)) (lf 327691))) (node (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 17046683700) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 127555697999884) (lf 8120967253) (lf 8120967253)) (lf 3326223)) (node (node (lf 1253401) (lf 13422362652) (lf 1253401) (lf 1253401)) (node (lf 1144019871287689374) (lf 8412697184591615311930) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101206689) (lf 738675003700232214) (lf 15101206689) (lf 15101206689)) (lf 3211583)) (node (node (lf 123158188531864) (lf 13422362664) (lf 123158188531864) (lf 123158188531864)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7453250305681208459296) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 129204227498147) (lf 8634085127377715462188) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 101165002874900) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 127555698294832) (lf 2023543) (lf 2023543)) (lf 123151745204235)))) (node (node (node (node (lf 286739) (lf 13690830859) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 139646432886836) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7305577262904345001996) (lf 16040845519) (lf 16040845519)) (node (lf 16712007864) (lf 127556906319946) (lf 16712007864) (lf 16712007864))) (node (node (lf 1302667) (lf 9150593950447406153752) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 1008918473160097846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070931) (lf 7453178241490100633620) (lf 14967070931) (lf 14967070931)) (lf 3473693)) (node (node (lf 981871590588432522) (lf 1117018059967332380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 8634031095177303195712) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 909834881834975254) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 55528357437477) (lf 1053967664244621352) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 9371981933915436531796) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 1044928583044513828) (lf 7315693613) (lf 7315693613)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 1026943867054456843) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 954873077803057204) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751240) (lf 7231817308207136849932) (lf 123159329751240) (lf 123159329751240)) (node (lf 140204243271902) (lf 1044946177512521798) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5570207763) (lf 94561624227868) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 1053965465221333046) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159933780172) (lf 7453223277486374420500) (lf 123159933780172) (lf 123159933780172)) (lf 3195179)) (node (node (lf 2080595991) (lf 1144008871808172072) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 8043699260418551283784) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 7674566195271317061658) (lf 65428391780423) (lf 65428391780423)) (lf 3539285)) (node (node (lf 56628540153895) (lf 900814488306368556) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 9372063002007264231514) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144045712696983726) (lf 891813892429758502) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 116553869918219))) (node (node (node (lf 581639) (lf 17046790270) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 14630469684) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 828753600296828940) (lf 5704818709) (lf 5704818709)) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 125351036895260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216672815) (lf 105565599039546) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587343) (lf 7453340371076686266388) (lf 17114587343) (lf 17114587343)) (lf 3506485)) (node (node (lf 53330676293657) (lf 128649974431784) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 128656283091016) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 127555698114586) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 139653278580836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 1071984265803972646) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543863340))) (node (node (node (lf 24740957921293) (lf 1035911484024471576) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 1035930175722176566) (lf 3959873587) (lf 3959873587)) (node (lf 8120868889) (lf 7674755338759085572108) (lf 8120868889) (lf 8120868889)) (lf 3277077)) (node (node (lf 2214797333) (lf 13690830876) (lf 2214797333) (lf 2214797333)) (node (lf 35738356162593) (lf 123157785346106) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 909815090625380374) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 3422855203) (lf 1117004865827602472) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 936849888300892192) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359091)) (node (node (lf 8633859947400709554314) (lf 9150611975841031946284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 792723702625468452) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 7453376415266868084784) (lf 8523800679) (lf 8523800679)) (lf 442379)))) (node (node (node (node (lf 1204357) (lf 1026937272601968724) (lf 1204357) (lf 1204357)) (node (lf 96768634470564) (lf 981886979388424244) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395921) (lf 1044916486805815308) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 130857454469230) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 9150638986443679940632) (lf 1695903) (lf 1695903)) (node (lf 12886417560) (lf 1008922871206674486) (lf 12886417560) (lf 12886417560)) (node (lf 14698569883) (lf 6051252713483388846100) (lf 14698569883) (lf 14698569883)) (lf 3211553)) (node (node (lf 18143888236557) (lf 16643981340) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8634085138372831739968) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 936859778536783894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667)) (node (node (lf 55528894275589) (lf 15435874344) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399365) (lf 9372062998708729348180) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 1044931881579446308) (lf 61030076833839) (lf 61030076833839)) (lf 3408255))) (node (node (node (lf 1155205) (lf 15033524320) (lf 1155205) (lf 1155205)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 6051252709085342334988) (lf 5704933443) (lf 5704933443)) (node (lf 1148553160883421374) (lf 1071984268219891786) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14161191059) (lf 11543085084) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 15301640246) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701903) (lf 7305658332095684329492) (lf 69825498701903) (lf 69825498701903)) (lf 3326251)) (node (node (lf 10805829787) (lf 116553870114856) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 6493992588950267789338) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391835)) (node (node (lf 88859811120685952419553286) (lf 1008900880973873196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 9150612004428334268512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372022478413690945710) (lf 127555698212902) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 123154631229468))) (node (node (node (lf 13423018116) (lf 1116976278524887064) (lf 13423018116) (lf 13423018116)) (node (lf 11215841098488869093392) (lf 15301640244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005383) (lf 7453250294686092181516) (lf 14967005383) (lf 14967005383)) (lf 3260685)) (node (node (lf 83572884127876) (lf 12482723868) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691405471) (lf 112162668904506) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338129) (lf 8191264177221939052564) (lf 6510338129) (lf 6510338129)) (lf 3424567)) (node (node (lf 87046201075363972919787536) (lf 864793387331960872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 7674755346455666966554) (lf 128108608659657) (lf 128108608659657)) (lf 3359079)) (node (node (lf 58827831861283) (lf 8412670155297269645356) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027432139) (lf 136354877866086) (lf 14027432139) (lf 14027432139)) (node (lf 1859795) (lf 7453340383171314171946) (lf 1859795) (lf 1859795)) (lf 425995))) (node (node (node (lf 80999653353768227677749252) (lf 7822320290746845429784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 900825483422728246) (lf 12550824083) (lf 12550824083)) (node (lf 8120770585) (lf 1071984264059142156) (lf 8120770585) (lf 8120770585)) (lf 3227927)) (node (node (lf 12416458905) (lf 14227767324) (lf 12416458905) (lf 12416458905)) (node (lf 175926222913568) (lf 9371972912422530613306) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 855774093314916374) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 12013838499) (lf 1053958868151468072) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 8634058127770183745620) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962059) (lf 7453367399271520305184) (lf 131407411962059) (lf 131407411962059)) (lf 3408249)) (node (node (lf 26941055131661) (lf 136350985551916) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 882796794684669990) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 1071984266475061296) (lf 16712130791) (lf 16712130791)) (lf 12483387450))))) (node (node (node (node (node (lf 155653) (lf 13422911560) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 112155286749236) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929))) (node (node (lf 94567463469188) (lf 9150503878454858579992) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716796102272647188) (lf 1116998268757737526) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 6051225691885624573972) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 139650460008506) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 101166478606358) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 12013887651) (lf 1053962166686400552) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278210) (lf 9150593983432754987092) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 130857655943338) (lf 1044943975939096608) (lf 130857655943338) (lf 130857655943338)) (lf 3187075))) (node (node (node (lf 1597579) (lf 1008926172627337306) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 918839882200645684) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 936825693675896844) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438225983) (lf 8781560010671462629438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 116553870016540) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 1144030862041055286) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 7305631310497920057364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 1279038238836817932) (lf 900814488306286632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 9371972915721065496640) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 6125039693076896153626) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 125355869642914) (lf 94561624293420) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 9150612001129799385178) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411994831) (lf 828755801064947750) (lf 131407411994831) (lf 131407411994831)) (lf 9328361479))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1026937269984591924) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 7305631306099873546252) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 29139004465171) (lf 125351036878876) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956091) (lf 15704342582) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 7453277320681902964756) (lf 17114603743) (lf 17114603743)) (lf 3178801)) (node (node (lf 14966841503) (lf 102258474139688) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 8412724213885960978504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7674593216869081333786) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 15436464295) (lf 7822257251347178405932) (lf 15436464295) (lf 15436464295)) (node (lf 1679437) (lf 136354475212896) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7453367402570055188518) (lf 974899) (lf 974899)) (lf 139646432673803))) (node (node (node (lf 352267) (lf 10200875032) (lf 352267) (lf 352267)) (node (lf 105564995961004) (lf 15704342580) (lf 105564995961004) (lf 105564995961004)) (node (lf 16510599366) (lf 882806691430170636) (lf 16510599366) (lf 16510599366)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 1116998268757737500) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551866527) (lf 116560715481146) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321425) (lf 8781650059574266019860) (lf 15101321425) (lf 15101321425)) (lf 3440955)) (node (node (lf 123156108132504) (lf 12885426216) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 9371954907919625748556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 7453232291282698944544) (lf 128108541542600) (lf 128108541542600)) (lf 3359083)) (node (node (lf 102816082665643) (lf 8634058105779951190060) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432077) (lf 139654620758136) (lf 14027432077) (lf 14027432077)) (node (lf 958565) (lf 1044946175633473578) (lf 958565) (lf 958565)) (lf 116557561364534)))) (node (node (node (node (lf 155659) (lf 1008918476045942860) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 126450682740788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (node (lf 136905708339384) (lf 127556637884486) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 253969) (lf 8412697165899917639704) (lf 253969) (lf 253969)) (node (lf 65424633159703) (lf 1008916274136809526) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844702937114) (lf 7010456383720266088468) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3375389)) (node (node (lf 120409073901723) (lf 1035953265466703900) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115221553312) (lf 8633995066380284166208) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 15570763798) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 29140078338083) (lf 1053965465221333032) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416071) (lf 9150611997831264501844) (lf 5436416071) (lf 5436416071)) (node (lf 7315742797) (lf 828753601907441700) (lf 7315742797) (lf 7315742797)) (lf 3416479))) (node (node (node (lf 873787397950750852) (lf 14630871130) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449485359) (lf 1116998268757737524) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 6493947545257412608012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140204310388927) (lf 8191291225207982391364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 327708) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 14630469686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843413) (lf 1044923084412551188) (lf 1843413) (lf 1843413)) (lf 3424553)) (node (node (lf 2214846487) (lf 1026915279751708712) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 7231844337501482516506) (lf 125909249589412) (lf 125909249589412)) (lf 3391829)) (node (node (lf 125355869642884) (lf 1144008871808237612) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 9371999951612480929882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 7674638259462424887334) (lf 140203773452495) (lf 140203773452495)) (lf 9328558108))) (node (node (node (lf 13221798021) (lf 16643981319) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1008926169741606964) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 29139004465157) (lf 116553870131228) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576148527) (lf 17046683702) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 999900282278887444) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 53328528777241) (lf 123151745204264) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 125357748158536) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7453277323980437848090) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 162730472685604) (lf 105564659515436) (lf 162730472685604) (lf 162730472685604)) (node (lf 59928551710733) (lf 9150639028225121796196) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 1044946175365038118) (lf 811091) (lf 811091)) (lf 1138728))) (node (node (node (lf 1400971) (lf 1026904284635496472) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1144050653250650164) (lf 3691421747) (lf 3691421747)) (node (lf 6510256153) (lf 7453340366678639755276) (lf 6510256153) (lf 6510256153)) (lf 3178773)) (node (node (lf 18143619768341) (lf 1117002666804314140) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019871287591070) (lf 8634058113476532584506) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709957996704) (lf 101165404733462) (lf 123709957996704) (lf 123709957996704)) (lf 3277119)) (node (node (lf 1335331) (lf 1008918473160097832) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 126457528238156) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084363) (lf 7453277327278972731424) (lf 61030211084363) (lf 61030211084363)) (lf 3309935)) (node (node (lf 129205167038635) (lf 123156845821996) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 765696606900404250) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 7453340386469849055280) (lf 8523817079) (lf 8523817079)) (lf 125353654517814)))) (node (node (node (node (lf 548883) (lf 13691347020) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 864793387331960884) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 7453151215494289850380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1040507) (lf 127557308973136) (lf 1040507) (lf 1040507))) (node (node (lf 1433739) (lf 125354526933016) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 1026932871938015286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070923) (lf 7674539170375017906196) (lf 14967070923) (lf 14967070923)) (lf 3490077)) (node (node (lf 981886983952621706) (lf 15435874332) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 116561118134336) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 936856480001851414) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162443)) (node (node (lf 55528894308389) (lf 15301640232) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035271) (lf 128657088397396) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 828759099465662500) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1026943869671735392) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1008916274136809524) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734856) (lf 7305604284502109274124) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204243271870) (lf 8781560015069509140550) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127763) (lf 954857684640038940) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 15033172022) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7674584206371291693076) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 4228112411) (lf 3624304680) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8633995070778330677320) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 8781370839695903424538) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 30239724199971) (lf 918828887084285996) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509461699) (lf 8486529217773582450784) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 909828290939273254) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 116557561364508))) (node (node (node (lf 1245316) (lf 83565568294936) (lf 1245316) (lf 1245316)) (node (lf 35737416605713) (lf 1117012562409111604) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308434414017740820) (lf 7453232280287582666764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178765)) (node (node (lf 83418980840614172431630340) (lf 442396) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 96111964126363120197550110) (lf 9150449853951027707962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587295) (lf 7674701299961603538964) (lf 17114587295) (lf 17114587295)) (lf 3522869)) (node (node (lf 87045020344130017658339344) (lf 442408) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076843046387410583718) (lf 7453340374375221149722) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457381)) (node (node (lf 25841543503907) (lf 8265060173910305767468) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124496039062568972) (lf 9372063007504822370404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 7453277332776530870314) (lf 2023651) (lf 2023651)) (lf 105557411659787))) (node (node (node (lf 42333143965709) (lf 10200989720) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691405347) (lf 1053944574500094006) (lf 3691405347) (lf 3691405347)) (node (lf 8120967241) (lf 8191264172823892541452) (lf 8120967241) (lf 8120967241)) (lf 3326229)) (node (node (lf 10805780629) (lf 1117004865827602460) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 8634103149472806371386) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 936836688792256534) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 2886000675) (lf 981901273039798312) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 139651667968076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609002) (lf 127555698163744) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391859)) (node (node (lf 8633913991695749628042) (lf 9371972904725949218860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 127554355683364) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7674755358550294872112) (lf 8523800631) (lf 8523800631)) (lf 1138742)))) (node (node (node (node (lf 1335429) (lf 1053958870366240852) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 1053944574500094004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 8781316788803793485836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007725) (lf 7453367415764194721854) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 94560953106460) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 1026937269984591926) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 6272613642368306118676) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 15944730714125) (lf 17046683676) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382180388) (lf 127556905418774) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 15704342568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 8634085152666482901082) (lf 15638012101) (lf 15638012101)) (node (lf 69826438291535) (lf 909828290805055524) (lf 69826438291535) (lf 69826438291535)) (lf 3441023))) (node (node (node (lf 1220741) (lf 1144037459110920203) (lf 1220741) (lf 1220741)) (node (lf 11879702695) (lf 13690830900) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 6272613637970259607564) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 1071984268622544976) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 3624304668) (lf 12013756563) (lf 12013756563)) (node (lf 104466155389082) (lf 1117018059967332406) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393756454942) (lf 7453232284685629177876) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375405)) (node (node (lf 12819112095) (lf 119852807651368) (lf 12819112095) (lf 12819112095)) (node (lf 55530236715013) (lf 8486457146985404858440) (lf 55530236715013) (lf 55530236715013)) (node (lf 13208400242012120989734) (lf 7010501423015074758682) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473755)) (node (node (lf 88859811120685952352403462) (lf 1026915279751790636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 9371972933313251541088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958563) (lf 1071957877524906022) (lf 958563) (lf 958563)) (lf 125353654517788))) (node (node (node (lf 1638552) (lf 774702701744554008) (lf 1638552) (lf 1638552)) (node (lf 11215908654132681342992) (lf 1117018059967332404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104774) (lf 1044928581433901068) (lf 135254830104774) (lf 135254830104774)) (lf 3293453)) (node (node (lf 116558434312338) (lf 1116994970222805020) (lf 116558434312338) (lf 116558434312338)) (node (lf 140200686117051) (lf 9150503897146556252218) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338081) (lf 1044946174157078548) (lf 6510338081) (lf 6510338081)) (lf 3473719)) (node (node (lf 106113677910169) (lf 1026922976333217832) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 119860458373196) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 1044946174559731738) (lf 136904835915977) (lf 136904835915977)) (lf 3408231)) (node (node (lf 90067113590792198824411146) (lf 8634031084182186917932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 139653412798566) (lf 13758980293) (lf 13758980293)) (node (lf 1859763) (lf 7453367404769078444074) (lf 1859763) (lf 1859763)) (lf 1138740))) (node (node (node (lf 81000833945388945089052676) (lf 8265042148516679974936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266595197074) (lf 918839882200645686) (lf 102266595197074) (lf 102266595197074)) (node (lf 1549291054011318296) (lf 693635708220522516) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3277079)) (node (node (lf 101165808427156) (lf 1117009263874179100) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115691389105) (lf 126456320278586) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 909817289648668694) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 15235063971) (lf 14227767336) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 119860995244116) (lf 13893181639) (lf 13893181639)) (node (lf 131407411962027) (lf 7674728328156437577760) (lf 131407411962027) (lf 131407411962027)) (lf 3424633)) (node (node (lf 24741897609229) (lf 139649520484396) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 15570763899) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 909831590682116158) (lf 2040055) (lf 2040055)) (lf 954868679756480523))))) (node (node (node (node (node (lf 286725) (lf 954875280517398604) (lf 286725) (lf 286725)) (node (lf 59926672416781) (lf 116553870131252) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 127556503666756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112159649513604) (lf 8265096191712208519192) (lf 112159649513604) (lf 112159649513604)) (node (lf 1387172460461588500) (lf 918844280247222326) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 6125012668180596998164) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 1053965465221333020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272032) (lf 9372062984415078187066) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442819) (lf 909820588183601174) (lf 15772442819) (lf 15772442819)) (lf 3342661)) (node (node (lf 15235113123) (lf 14630469672) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 8486529211176512684116) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 7674755349754201849888) (lf 129207784521898) (lf 129207784521898)) (lf 3219847))) (node (node (node (lf 1335443) (lf 1026940571136852058) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 981890277923356724) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 6051225687487578062860) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544902529118) (lf 1044949475510583358) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288604689) (lf 119852807553052) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 1008926169741606966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843419) (lf 7453205263087864905748) (lf 1843419) (lf 1843419)) (lf 3260711)) (node (node (lf 1279039888305586188) (lf 954857684640038952) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603460) (lf 6272613645666841002010) (lf 127558718603460) (lf 127558718603460)) (lf 3260753)) (node (node (lf 1026915284114751620) (lf 918828887084269612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 126458467762266) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994799) (lf 7453250308979743342630) (lf 131407411994799) (lf 131407411994799)) (lf 83572212285464))) (node (node (node (lf 13221601413) (lf 15704342535) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 14227767348) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 7453205258689818394636) (lf 1794259) (lf 1794259)) (lf 3293443)) (node (node (lf 29139004497941) (lf 126450682724380) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356211759) (lf 1117021358502264886) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862863) (lf 1044931880505704468) (lf 140202833862863) (lf 140202833862863)) (lf 3211569)) (node (node (lf 1318945) (lf 105557411676200) (lf 1318945) (lf 1318945)) (node (lf 97926681115943859833552900) (lf 123158724870216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805324288199) (lf 1044926383350136858) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)) (node (node (lf 126455515504802) (lf 8043618180232095678508) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 139653010145376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 7453376409769309945894) (lf 1007715) (lf 1007715)) (lf 112159514787880))) (node (node (node (lf 614411) (lf 774702702281457688) (lf 614411) (lf 614411)) (node (lf 12886352046) (lf 1144042956669141044) (lf 12886352046) (lf 12886352046)) (node (lf 135254830104774) (lf 909828289194442764) (lf 135254830104774) (lf 135254830104774)) (lf 3260687)) (node (node (lf 10256632915856673923078) (lf 918844280247222300) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 864796144299262110) (lf 9150539925943575281722) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321377) (lf 1071984264596013076) (lf 15101321377) (lf 15101321377)) (lf 3506491)) (node (node (lf 123158188531870) (lf 1116998268757737512) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670172895966150788) (lf 125358016593996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355080093896) (lf 1044926383752790048) (lf 136355080093896) (lf 136355080093896)) (lf 3441003)) (node (node (lf 129204361732267) (lf 119858310889516) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758931085) (lf 792710508485935116) (lf 13758931085) (lf 13758931085)) (node (lf 958549) (lf 8781559999676346351658) (lf 958549) (lf 958549)) (lf 119852807667723)))) (node (node (node (node (lf 286731) (lf 1026932874555457612) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 442420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 7010429357724455305228) (lf 14966972615) (lf 14966972615)) (node (lf 16712122552) (lf 936859785516154954) (lf 16712122552) (lf 16712122552))) (node (node (lf 385041) (lf 9150566928849641881624) (lf 385041) (lf 385041)) (node (lf 11437260579116744491030) (lf 13422362678) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696388194831515674) (lf 7231817312605183361044) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391773)) (node (node (lf 120409073868947) (lf 1053967664244621340) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 112163071557696) (lf 1597507) (lf 1597507)) (node (lf 59930162520133) (lf 130854232637462) (lf 59930162520133) (lf 59930162520133)) (lf 3260743)) (node (node (lf 55528894275619) (lf 15033172008) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416069) (lf 9371972926716181774420) (lf 5436416069) (lf 5436416069)) (node (lf 7315742765) (lf 7453232293481722200100) (lf 7315742765) (lf 7315742765)) (lf 3441021))) (node (node (node (lf 1089541) (lf 1144034160575987723) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 1144019866924613684) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199944) (lf 828747003226963980) (lf 114912791199944) (lf 114912791199944)) (node (lf 140204310257855) (lf 1044949475913236548) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 136347495235612) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1026943867054456886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843405) (lf 7231862348601457147924) (lf 1843405) (lf 1843405)) (lf 3457321)) (node (node (lf 4228128799) (lf 11543085096) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715075) (lf 9372062987713613070400) (lf 55530236715075) (lf 55530236715075)) (node (lf 127558718357668) (lf 7305631313796454940698) (lf 127558718357668) (lf 127558718357668)) (lf 3424597)) (node (node (lf 30239321546787) (lf 837764092583657516) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509478091) (lf 136354072559706) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773452463) (lf 855785095410728998) (lf 140203773452463) (lf 140203773452463)) (lf 105557411463179))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1026940568519524404) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 7453223273088327909388) (lf 5704933397) (lf 5704933397)) (lf 3449251)) (node (node (lf 46732801187861) (lf 119852807667740) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148511) (lf 1144050653250650166) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070879) (lf 127555698065428) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 35736342732817) (lf 125351036895272) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 909828290133966874) (lf 135805189808295) (lf 135805189808295)) (lf 3375461)) (node (node (lf 162730942472230) (lf 7527172396562072010796) (lf 162730942472230) (lf 162730942472230)) (node (lf 44535388872717) (lf 9371999957110039068772) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059)) (lf 136348770959400))) (node (node (node (lf 1663115) (lf 10200973336) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 954865381221548086) (lf 3959857203) (lf 3959857203)) (node (lf 8120868937) (lf 7453367388276404027404) (lf 8120868937) (lf 8120868937)) (lf 3195157)) (node (node (lf 1677910037) (lf 1026932871938015260) (lf 1677910037) (lf 1677910037)) (node (lf 1144019321196232862) (lf 119859250413626) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859683) (lf 909811792090447894) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 2617548835) (lf 1026932871938015272) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 128656551526476) (lf 56630151012419) (lf 56630151012419)) (node (lf 59930565173323) (lf 855785095008075808) (lf 59930565173323) (lf 59930565173323)) (lf 3342703)) (node (node (lf 129205167022243) (lf 9150593961442522431532) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 909811794976522266) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7453367408067613327408) (lf 8121147495) (lf 8121147495)) (lf 126453166161974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901276328181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 918836583665713204) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 7674512144379207122956) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007723) (lf 1071971072872398928) (lf 1007723) (lf 1007723))) (node (node (lf 1695883) (lf 9150611964845915668504) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 13690830902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967070875) (lf 1044919785877618708) (lf 14967070875) (lf 14967070875)) (lf 3522845)) (node (node (lf 8043618172539877081226) (lf 15704342556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97322144410151951708749891) (lf 8634058116775067467840) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604257418382426148) (lf 127556502716438) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 55528088969221) (lf 1117018059967332392) (lf 55528088969221) (lf 55528088969221)) (node (lf 14027399367) (lf 136353669906516) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 7010555471708161441828) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1053965467436007520) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 13422362676) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7453178237092054122508) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 1044949476047454278) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10403094675) (lf 1026915279751708700) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 1117015860944044086) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 828753600833699860) (lf 53332690034767) (lf 53332690034767)) (lf 3260715)) (node (node (lf 4228112407) (lf 102258474123304) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 112163608428616) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 6125057707475405668378) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342681)) (node (node (lf 88858040197222780681601030) (lf 954857684640120876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 8634103170363527299168) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144045712696787118) (lf 936849888703545382) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 119852807454731))) (node (node (node (lf 13423018116) (lf 1026904284635299864) (lf 13423018116) (lf 13423018116)) (node (lf 35737416572945) (lf 15033172020) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295802005) (lf 1044926382410612748) (lf 14295802005) (lf 14295802005)) (lf 3195149)) (node (node (lf 117108257235091) (lf 136347495350300) (lf 117108257235091) (lf 117108257235091)) (node (lf 96114251527134608856825886) (lf 109963645616186) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9371954918371161129118) (lf 7453367392674450538516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031)) (node (node (lf 87046200935750735069642768) (lf 136347495350312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 139651399532616) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 1044942876024799258) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533)) (node (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531337228) (lf 128658296356966) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023635) (lf 1044931881982099498) (lf 2023635) (lf 2023635)) (lf 116553870114827))) (node (node (node (lf 42333143932933) (lf 102264782405656) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691405331) (lf 12482723894) (lf 3691405331) (lf 3691405331)) (node (lf 6510157849) (lf 1044946173620207628) (lf 6510157849) (lf 6510157849)) (lf 3162391)) (node (node (lf 101715631349909) (lf 1026937269984591900) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028256) (lf 125356808634426) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 999887084514967574) (lf 6913024067) (lf 6913024067)) (lf 3440961)) (node (node (lf 11208532131) (lf 1008922871206674472) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 9372062994310682837068) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288176133265261412394) (lf 1071957877122252832) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3252619)) (node (node (lf 1417261) (lf 126455380754476) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 101166210785318) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8191264192615101841456) (lf 7986798647) (lf 7986798647)) (lf 136348770959414)))) (node (node (node (node (lf 1597573) (lf 14227767307) (lf 1597573) (lf 1597573)) (node (lf 96768634470540) (lf 12482723892) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396576851988690042896) (lf 693631310174011404) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958573) (lf 7674728344649111994430) (lf 958573) (lf 958573))) (node (node (lf 113261375897738) (lf 3489988636) (lf 113261375897738) (lf 113261375897738)) (node (lf 16644513944) (lf 1035944469373550646) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066907) (lf 828750302298767380) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 18143888187405) (lf 94561624227880) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8634103152771341254720) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 999913472794427414) (lf 128108474425541) (lf 128108474425541)) (lf 3490125)) (node (node (lf 125905692565667) (lf 1117021358502264872) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 123159932829786) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291503) (lf 127555698196516) (lf 69826438291503) (lf 69826438291503)) (lf 3473791))) (node (node (node (lf 1351813) (lf 15301640199) (lf 1351813) (lf 1351813)) (node (lf 12819243183) (lf 1144026463994478644) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 828750301761896460) (lf 6107586627) (lf 6107586627)) (lf 3195139)) (node (node (lf 14161240211) (lf 105557411659804) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 1144039658134208566) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913288357932668928030) (lf 7674593213570546450452) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457325)) (node (node (lf 14966595743) (lf 426024) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 116561655005256) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 7453223280784909303834) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490139)) (node (node (lf 11678310562) (lf 11543167020) (lf 11678310562) (lf 11678310562)) (node (lf 8634058124478226456714) (lf 126458870415456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1007735) (lf 7453340380972290916390) (lf 1007735) (lf 1007735)) (lf 128652189450268))) (node (node (node (lf 1138699) (lf 83566373699608) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1144039658134208564) (lf 106114751783085) (lf 106114751783085)) (node (lf 14899888326) (lf 7010555458514021908492) (lf 14899888326) (lf 14899888326)) (lf 3326221)) (node (node (lf 116558232961156) (lf 1026926274868150300) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 8043735281518988918842) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 8781559987581718446100) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 123708011454623) (lf 1053944574500093992) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 8634085144969901506636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 6272631663363885400096) (lf 136904835899593) (lf 136904835899593)) (lf 3424615)) (node (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 136355146301546) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7453376411968333201450) (lf 1728691) (lf 1728691)) (lf 139646432870411))) (node (node (node (lf 81000834017446539126980612) (lf 109961363914776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 1008911876090232886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956157976) (lf 738671705165316116) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3293463)) (node (node (lf 1269787) (lf 1026940568519524380) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 128655343566906) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 101166210138134) (lf 15369789603) (lf 15369789603)) (lf 3457347)) (node (node (lf 11476983971) (lf 1117009263874179112) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 8412724220483030745172) (lf 15503794375) (lf 15503794375)) (node (lf 131407411765419) (lf 8191237162221244547104) (lf 131407411765419) (lf 131407411765419)) (lf 3449251)) (node (node (lf 59926403964965) (lf 102258474139700) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 666609712141336588) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 936853188446388286) (lf 17114783975) (lf 17114783975)) (lf 1008911876090232843))))) (node (node (node (node (node (lf 548869) (lf 981896878281670732) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 123151745204276) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456441) (lf 1071964475802632260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 918828891447050372) (lf 116558433779736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 954873077803057206) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002698) (lf 6272586620770541846548) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 15033171996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624206496) (lf 8633977051981774651456) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442787) (lf 909823886718533654) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8634103163766457532500) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 1044946174962384928) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375485))) (node (node (node (lf 1597587) (lf 1053962168901124186) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1035933474257109044) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 6125012663782550487052) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544902529086) (lf 1044943978355015748) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436088337) (lf 125351036780572) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 1026940568519524406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794261) (lf 7674566191972782178324) (lf 1794261) (lf 1794261)) (lf 3309863)) (node (node (lf 1302559) (lf 981879282806915112) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 128655746220096) (lf 15235375299) (lf 15235375299)) (node (lf 127558718603428) (lf 828750302701420570) (lf 127558718603428) (lf 127558718603428)) (lf 3293521)) (node (node (lf 125355399856260) (lf 11543150636) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 128657491050586) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485263) (lf 828759099599880230) (lf 140203773485263) (lf 140203773485263)) (lf 9328459804))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 1117009263874179124) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 7674566187574735667212) (lf 1728707) (lf 1728707)) (lf 3318163)) (node (node (lf 46731190542357) (lf 426012) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 1144042956669141046) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862815) (lf 909828289731313684) (lf 140202833862815) (lf 140202833862815)) (lf 3309873)) (node (node (lf 35736342749213) (lf 112155286749224) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853827) (lf 9150593976835685220424) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 828755800259641370) (lf 128108608413863) (lf 128108608413863)) (lf 3408225)) (node (node (lf 26940786663461) (lf 8412580083304722071596) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 7674755353052736733222) (lf 1007699) (lf 1007699)) (lf 119856096297000))) (node (node (node (lf 1155211) (lf 8412490000317058220056) (lf 1155211) (lf 1155211)) (node (lf 12886352044) (lf 16643981364) (lf 12886352044) (lf 12886352044)) (node (lf 6510256201) (lf 936849886958714892) (lf 6510256201) (lf 6510256201)) (lf 3293455)) (node (node (lf 10256632915856606773254) (lf 954873077803057180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287689390) (lf 8265123232001670463546) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025113761) (lf 720660604922314774) (lf 123710025113761) (lf 123710025113761)) (lf 3522875)) (node (node (lf 1008911880453079192) (lf 1008916274136809512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167501956) (lf 9150611993433217990732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080077512) (lf 8781397864592202580000) (lf 136355080077512) (lf 136355080077512)) (lf 3457387)) (node (node (lf 102815948431523) (lf 8412724198492798189612) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 909804098395127820) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 909828291610361904) (lf 958517) (lf 958517)) (lf 119856096297014)))) (node (node (node (node (lf 548875) (lf 1053954472319729740) (lf 548875) (lf 548875)) (node (lf 11068532859376786243596) (lf 136347495350324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (node (lf 136905708339384) (lf 999910180299456586) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 81605370723245044590002182) (lf 8412724187497681911832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1117002666804314166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825607806998102042) (lf 7305604288900155785236) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440925)) (node (node (lf 837756402512576650) (lf 15301640220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 9150503900445091135552) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 909831583300042774) (lf 55531981545509) (lf 55531981545509)) (lf 3293511)) (node (node (lf 29140078370853) (lf 1117015860944044072) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 126458065109076) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693645) (lf 7453250307880231714852) (lf 7315693645) (lf 7315693645)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 1144034161448697946) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 918844280247222324) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751244) (lf 7010456379322219577356) (lf 123159329751244) (lf 123159329751244)) (node (lf 140203773386943) (lf 1071984267817238596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 94561490010140) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 1035951066443415606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745101) (lf 7305649324896429572116) (lf 1745101) (lf 1745101)) (lf 3162411)) (node (node (lf 6375612447) (lf 1116987273641295912) (lf 6375612447) (lf 6375612447)) (node (lf 46734412128323) (lf 7822338331533634011208) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 7453205266386399789082) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 56627600613411) (lf 864785690750533676) (lf 56627600613411) (lf 56627600613411)) (node (lf 129206375243971) (lf 139652607492186) (lf 129206375243971) (lf 129206375243971)) (node (lf 1144045712696983758) (lf 882806693175001126) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 112159514787868))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 35737416622125) (lf 1053962166686400564) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 1044925282898968588) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 123151745204252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705591) (lf 8412580091001303466042) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 1071957876316946452) (lf 140202699612367) (lf 140202699612367)) (lf 3473717)) (node (node (lf 53330676293661) (lf 126450682740776) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 126457259802696) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 936849887898239002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 162730942472228) (lf 8633977040986658373676) (lf 162730942472228) (lf 162730942472228)) (node (lf 59928820162573) (lf 136354743648356) (lf 59928820162573) (lf 59928820162573)) (node (lf 679987) (lf 1044949473899970598) (lf 679987) (lf 679987)) (lf 11543085067))) (node (node (node (lf 1155085) (lf 1026904284635512856) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 1026922976333217846) (lf 3557187603) (lf 3557187603)) (node (lf 5704851481) (lf 7453376395475658784780) (lf 5704851481) (lf 5704851481)) (lf 3227925)) (node (node (lf 2214797335) (lf 1053954470104891420) (lf 2214797335) (lf 2214797335)) (node (lf 1581121) (lf 9150566947541339553850) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1071941381091704854) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 2885984291) (lf 13690830888) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 9150639015030982262860) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 909828290536620064) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 6862972516324592599178) (lf 125355869110316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 909811795379175450) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 1044942877501194288) (lf 8121147447) (lf 8121147447)) (lf 128652189450294)))) (node (node (node (node (lf 1138821) (lf 1008922874092453972) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 954865381221548084) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 8191020978444014092300) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 127558248497246) (lf 1007707) (lf 1007707))) (node (node (lf 1433759) (lf 9371972893730832941080) (lf 1433759) (lf 1433759)) (node (lf 136902151184537) (lf 1117004865827602486) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569931) (lf 8781343814799604269076) (lf 14698569931) (lf 14698569931)) (lf 3178785)) (node (node (lf 18143888236565) (lf 1117021358502264860) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 127556636950550) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244363)) (node (node (lf 55528894341157) (lf 1144039658134208552) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 139652204838996) (lf 15638012103) (lf 15638012103)) (node (lf 69826438324327) (lf 7453277329477995986980) (lf 69826438324327) (lf 69826438324327)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 1117002666804314164) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 140203706269886) (lf 1071984267951456326) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013707411) (lf 1053936877918584860) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 1035953265466703926) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701915) (lf 7231871355800711905300) (lf 69825498701915) (lf 69825498701915)) (lf 3309867)) (node (node (lf 6375596055) (lf 105557411659816) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 8265096218100487585864) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 6272631660065350516762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 981879282806997036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 125359358771296) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144045712428351662) (lf 999900283486847014) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 119856096296988))) (node (node (node (lf 1638532) (lf 10200776728) (lf 1638532) (lf 1638532)) (node (lf 91880723694654925561987088) (lf 1117015860944044084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112082825364) (lf 828755799320117260) (lf 117112082825364) (lf 117112082825364)) (lf 3244301)) (node (node (lf 117108257235077) (lf 1026922976333217820) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405487) (lf 8043699252721969889338) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 7674755343157132083220) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 87046201075363972919820312) (lf 139646432886824) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 7453376403172240179226) (lf 136904835916005) (lf 136904835916005)) (lf 3539301)) (node (node (lf 58827831894059) (lf 9371864818334892130348) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 9371999958209550696550) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 909828291207708714) (lf 2023603) (lf 2023603)) (lf 119852807651339))) (node (node (node (lf 42334217805837) (lf 9150449835259330035736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 1116994970222805046) (lf 12550824099) (lf 12550824099)) (node (lf 8120967193) (lf 8781559983183671934988) (lf 8120967193) (lf 8120967193)) (lf 3211543)) (node (node (lf 12416393365) (lf 1053958868151468060) (lf 12416393365) (lf 12416393365)) (node (lf 1441187619047604256) (lf 9150611983537613340730) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1071944679626637334) (lf 15504023779) (lf 15504023779)) (lf 3506497)) (node (node (lf 11476967587) (lf 1026937269984591912) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 8412697198885266473044) (lf 13490512067) (lf 13490512067)) (node (lf 109412288167125515646877738) (lf 7453340377673756033056) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375481)) (node (node (lf 26941055131685) (lf 128654404042796) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 101166210834470) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 8781560002974881234992) (lf 17114800375) (lf 17114800375)) (lf 12482723851)))) (node (node (node (node (lf 1204363) (lf 1144030862041055243) (lf 1204363) (lf 1204363)) (node (lf 95119165653132) (lf 1116994970222805044) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396644407632502292496) (lf 882782497342144524) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 208915397509228) (lf 7453376422963449479230) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214731789) (lf 3624206364) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261784) (lf 14227767350) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 7010483405318030360596) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 1279039888305635348) (lf 837764092583575592) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 130857453862934) (lf 128108474425509) (lf 128108474425509)) (lf 3178833)) (node (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 8634103167064992415834) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503516619794991923246) (lf 7453340379872779288612) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559))) (node (node (node (lf 1613957) (lf 15301640203) (lf 1613957) (lf 1613957)) (node (lf 16040468655) (lf 981901273039798324) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 7010483400919983849484) (lf 6107586579) (lf 6107586579)) (lf 3227907)) (node (node (lf 945853788618653843) (lf 112155286732828) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1564735) (lf 15435874358) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 8781397857995132813332) (lf 123710025195679) (lf 123710025195679)) (lf 3506477)) (node (node (lf 12819095707) (lf 136347495333928) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 9150539933640156676168) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 828753601236353050) (lf 128108608643271) (lf 128108608643271)) (lf 3539291)) (node (node (lf 126455515504802) (lf 1116987273641377836) (lf 126455515504802) (lf 126455515504802)) (node (lf 8634058123378647646346) (lf 9150621011627589025888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 7674701309857208188966) (lf 974947) (lf 974947)) (lf 229387))) (node (node (node (lf 106507) (lf 1026904284635398168) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 15435874356) (lf 105564995961004) (lf 105564995961004)) (node (lf 16510599378) (lf 7453277316283856453644) (lf 16510599378) (lf 16510599378)) (lf 3162383)) (node (node (lf 116558434312324) (lf 1053947873035026460) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117023) (lf 8265096210403906191418) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510223393) (lf 8191291198819703324692) (lf 6510223393) (lf 6510223393)) (lf 3359035)) (node (node (lf 123708011454617) (lf 12482723880) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 123158993305676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 7453223284083444187168) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457383)) (node (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980237) (lf 139653681234026) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 7674755355251759988778) (lf 135255098540210) (lf 135255098540210)) (lf 112159514787894))) (node (node (node (lf 81000834017453136398098442) (lf 9150485864056349065240) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387172460461703204) (lf 1026926274868150326) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 909808493555531796) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 32437673631771) (lf 14630469660) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 9150639005135377612858) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 909818389160312854) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 12013854883) (lf 1144030862041055272) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 8634085149367948017748) (lf 15503777987) (lf 15503777987)) (node (lf 130857656139978) (lf 1044942876427452448) (lf 130857656139978) (lf 130857656139978)) (lf 3473785)) (node (node (lf 59926403964941) (lf 105557411676212) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (node (lf 2089207) (lf 127556101013566) (lf 2089207) (lf 2089207)) (lf 12885426187))))))
set_option maxRecDepth 524288 in
private def p26707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c0467f80b3009a04cc6d282a304523bac03181e103be05ac0b781f51e0e36327d7c0af18fd3eb6059864183c219043594f5f83c21a1e7af86868ddb1d0c3764fab9b660a2468447198dde1c627a9c03d00a51a063c186808d4f00547a986a69f5302b407580e09f4f009c1b24fa582ea3e8e12481bc9f430df42304f2f9e5e07827cfc03f1cb93e7601e80569f3712143284f99807239e2332c665011d3e5e01e8e789eeb013c7ba4f95872e015a7c9c40101393e46201809c9f1f08fc13246718ed219c27c6c2f102a53e2e1e1842c9f133d840ac4f87845a3b7a38ac7850e293e16035823901390ef603683bc9f0708f41764f818e3e10827bfc23b01393df6099806101660a2436346698cd2023a32fc65f011d06ae0d581b68ee71e2c3b985d09ef706d435387430cfa039a169c2a305a53de626e84208dd71da43754f77812e09927bac0b30262018c151828902063da47b9cf0d0d093dc618783ed1deb00540478ef50c793dbe3a186b69def01ac77b47038eea1c0a7b6c17704391c463778710842b010c10a817703413dae330808e9cd3023c20d8e690cbd3da605980e083b7018c0ed4f418bc23d027b3c23d04313d9612882f89ec70b0c17946e18f161b827b0cf0d0d353d7e3b486b49ebb1ca4377865c9eb71adc3a1865a9eb3085c12f425b83ea096a790c067042e3c827abc77b0de9192e32587289eab135420684609ea71d0c3224f51847606f27a7c6051e9b187c3bc878b0f113d2e0e48f498d9e1ab63b786ac9e8f03d41834f4586fa11927a1c23b1db13d062f586049e7f0774775ceeb0d653cf63cc87398f161ce2378c4b308bd1b7e37886de8ef71df43bd46678cce023a395c78b0e553a4e2f3826d05011abe3578e9304ad3cee136827e9d9f09c416782a88f2b1e5c3ca8ece9e73178413682a90dbe1e5c3bb86049e6f101404e4f35827e0bb2794c5e71e513cce07c82fd02c13ca61368f289e630774797c08f1dea1ac2796c7830d5d3cae3ba86a281c7013407146c7809a1b1a794c27f1d760aa2793c7970dbd3c9604c82ec9e1f179c13f8ecd0c093b763588f0f04b1001e01d80068cab1e1432a4e539dba0962328c5d10c3e394c3b846298ca218a2791c5e10ca23b3a772c5d11dca1d32790c04301053c7e3c286b09e2b013c78a4f1d82520464047807b0cbe1e0c3294f1b8142080412c4f1980ce00e4041464b811e192c33446638cc6023a385c7750e153c5e35387430e1d3c560b981b69e1302cc7844f1382760bb2788c03d1ced3c3e3c286c49e173c2c0474f099e12023a786c7750cf13c2e33c87750cc53c26332854501c11b1e04786630c83190433c80e68c8f191c3634f0780860682782c7830ce93c0e0c989a69ddf01347774f0181d2014a77fc24703793bf63b486869df704c40704ef98ab2069a341c7850d053bde0bb81f28e0f1e0c3834ef58f0a1982779c69702a93b6e17783e902a6023c76d8696822701a40894ef185da08f41854eef81663bb604786631dd7190433c80e29dd303dc029467b8cf61da43524ee78d3219b63c2866c9dcb1e5c3b84e8380da3a0a771c6470d4d3b8601c805283571a9c04786470ccd068e0d1801b03553b7e0b981b49dbb023c3618edb8f06197a76cc17503793b5e00e80290341398601f8e609c8f189c328c7950ca21e1e3c3861e822b01a408a46dd86d21182174c5eb1c8d0b9e174809705cd193e32786dc9d773aec36f4ed582fe06042ef4ed38ab61822768c101023d3b3e2f58ebe9d9b1de4365c78b0d9519363bd864d0dea0bca765c24d05e51d1e30f84e10e8e1e22764ce8500553b1e2f986289d8b054417a46f18ca21bc417a4ec38de21b563cb86d48e8f1e2c3a34ec1829e0bd275fc6130c511b3636682f50c9a1bd275ec7951d771e5c3644eb985023a1e30f8e870d993ade13581b1051d3ad6347872d8efa1cb239bc7370f2e1a2a759c5f70c653ac602381a49d5f1cf43a586e49d5b1e5c39b4eab8c9a1b641484ea985720aec13b81f09d4f1a3c752c77d0d99142601280270a113a8e0c2824503e13a862f982c9051d3a7e00c802706bd3a760bc817705793a6e15c82bd00d605dc12181f09d330b6c15c4e97816e0362231c31f08c50f060368407063e0f0274ac0d9004a069a749c7830d853a46746846080ab18041c1400781e60152000c007000600041f6838b06de038c747c70d0a8b1da433d453f870614fc2a285de9d1b04f42ff84d49d17178c28d8e898c3e1d44743c77d0f193a160bc817b0bbd3a0e20483c09d0317ec3044e7f8822027273ec5d30bb2117a307c5f90c1d39ee25b84e09cf303e40294e77873a015a73ac5f70c1939ce2738403086139c61328e6f812e0592736c39b00ad39ae18082649cd31e0c38f4e67847e16da231c06d080e0ee222ec4630baa1172732c13d09ca058a72dc06d0632396a731c317070539662008e589cc30e6402b4e5f88020e541c14e5d8732015272dc3d707fe0ee272cc3950861395e30f82f30f121e2c3794e558c2e0e9c2c584870c3e1cdc729c7970f0d15d630b858b074e15d2728c5e10c0a14543bc874f8f161d3a727c20b1c9b187c35e876f0f1d392e30b83a709193926213809c9c8f181431387771c8b1e5c3ca4e43817a0442720c58d133538fe30c827105820a9a0e2c17d0482071271ec1b10391) (q (ReplayFast.packedGroup 6 0x240778cfe80130894052867518a607e408c80311b1a00f47748008896b0bbc1724009844a029462981f9023200c4094806319761af4057802f00f2195c32986590cde1a04796869d01a2033c08281dd02aa10dc76980090d92197c75684b5090d3cfe10e885a806300c40b78f3b80f23d6c0ee467580ce3b8407480a5025208940318cff009a02cc79d8d8d1f3a19d47764f3b844a07dc0b786c39f62077233ac675028637241f786c29e3b08943cb8c5303f2028478e4f39823601e432b8f299e1a038a791c2fd05313c767838cbb023600bc03c86531e5a07740b78d8d1f2e36ca76ecedd03b90c7630f86f905e90c6e18e831b0bbd3bae2ff84c30c613b3e78280e29d8f0a3c74ac6d50d911e5e7cc8db28f2700ec029479182361e42073c6a50a8a039a3c8c0af04511e3e78b83708f1b04dc77546af844a1aba0d5c04f035518a630986288f1717bc79c4785813e3c72114c22f04511e0e1f78f788efb08cc7be47758c263c8a174c61305d11dc60238e948edf04ac7d4476d8c323ca23b5c6191d9d1da602381a08ebb184c76345778c2a15da2b9c6150ae515c630a8570891f185c247448b8c2e122a243c617090d145e2f185168a33178c28c410380c2040a0dac04f036901f602f807c83bb018c0ee410580c20412083c061020d0dc6028837080f3017c03c43ab80ca0eaa1b7c05106dd0dce02883728377013c0dd41b7809e06da0dcc04f0371039e02680e681cb013407240e1809a03821d4c065075101ee02f807a80ff017c03f42838bce0a0a140c5e705010a162f3828488a71794229427f8bce09fa0f0c06303c118162f086048c4b184c31242a78c320a9a246c6170919122630b8488855b186415642ab8c320aaa154c6190551189e309862683bf018c0ef451b8bc6146a289c5e30a2514562f185148ea31df43ae46d98efa1b62355c77d0d551d2e3be87508e271e2c3b8468d8f161a3231fc7750c7d19be3ba866e8cbf1e0c32f463b8f0618ea37dc7830e251be637d86f88dcf1bec37346d38df61b4a360c6fb0d811a5637d86948e931d2c3a4473d8e961cf2397c74b0e5d1c763a5871c8d271d2c34943158ede0c523b3c76f0ecd1d7e3b7875e8e371dbc38d47538ede1d4a2e8c7970ba11d8e3cb87628eb31e5c3ac46ef8dde1db23a2c6ef0e891cd637787348e531bbc39447058dde1c123a1c7430ed51d063b487408e671da4399469d8ed21a7231ec7850c791c063c287008d3f1e1434f461f8f26187a3c4c7910c3d1dc63c4861e8dfb1e3c30f46498f1a187a2e8c7710ba10c5637e8314802b192400a46458c8a0052321c643002918fe31f80148c7b18f400a463b8c760052799c04f1f0d3bee059804d1df51ade09486b69da7179c79d4ea382763cca74bc5f91da539762fd860c9c8701ac7514deb808e3a5a6eec04b1cd90ee603683b8810f019c04343bb80da0eea1dfc06d077d07ce03581f283df01ac0f741f180d607c2042c0670109020e03380828dd301a4721411180d20442087c069021d19d61f4809d049637341f883fb0ce91abe35781dc8d8b07d40d046bd80c6314c65d81f9015e046c0ef868702051ade03080af022e040a358c505005519e636786618ede1af2320c3ef07f2377c1ca8ddc84b7096c08c81171825096e622811b194909660fc81f7189908a6031813305463d7c081408f845236f46f58d531bb2343c027822700c204c40b982591aee029412d8c6b03f204640ee86b10d6e1e143a186610cb6023c03c802d006600bc70d8cd11bf603dc02c8e5d072238841f68e1e84b7354c059813100c23ef401c8f0102e6089c0278f3e84b3096c635825905a7367c01e825684b3089c030817303f2077435887850d8a02840e3825884b700e412bce791bf508a61148d4b1b52374c683806102660a8c059804f046605cc1448640845308a412d8fb504ae35246828c59026602cc14480a105a6363c33c8d6905e2046407786a382663da47b081528cf300f47df42d3809e05b40e38f7a84af08a4031817305a633b46108133054602840fc81e10d621adc3c287430d8a196c3448d0904ae33c408c80790006040a12bc1f901423e5c07c8cfb038e095c177829885a705cc031804f045204d414486a305a630d469781f903ba1acc3ba86791f52324401d8fba85a70a2409a817300c608a415181e10d661ac43ba87850cf21ba47b482d301d20bbc1788edf853235ba351c28902e6018c02782291f5a30d40fc81dd0d661dd43518edf038e3ede7db803d1a793eb6144813502e6018c027822905463eb27dac2291b4a350467f8c5300c604cc15180b303f2077c35b87430d12040c08c811b1ac632ec783c03b01e6014a361c3f90ceb371c1ca8dc484b700e47838fb51a923414780803904523da433a87830d863efc6b480a505e2096c78c4fbf9cf2375a7dacfb51f7e33b27e0c0391e013efe144813502e600e41148fb91a5e3efc3ba8fbb9f7635327dfc0630d6607747dec1f51e313eee02786791f523ba46484fb980723ede73c8d4c9f6b05cc031804f045204cc15181e10d661ac43ba87850cf21a8c34c86e91f6a02947db82891dbe09541694fb78072342473c8cf09f6b00e4780813300723da46848f9919e20bc40a981171dd231fa7b4c133009e0a247b44f079e0e35027d9c0b31f6301347754f078072) (ReplayFast.packedGroup 6 0x3ba2357c0a5023a00bc79d416784da0a9a000c00102ce19c60778d0482cf0004682800118b2059c016802f006633046ed80f700b20e6c6f141678166000462c81190252029402782bf02ce071c6c78de3007a3c446ef805301ee330426f81550d361a643378f0d0d06033c3b7810304d63b4c75d82a6850f0f3403d41678002316408c80a5044e013c42980f719821e9c0b38d8f1f3a0966059812900c233646ef84df1aae3b7a0b3c1870402086c44d4001800203a40b3802d01de308401980591a360e6c688416782e6089c14580ef184100060b9812900c20294113804f02ce071c12c802d000230840fc8119005e00cc0ee86b51e3e3dbc34e8f6b0cb6055403f8415050e03dc6888f9f1a310a1e66b8e7719b50006027822702e6071c12c8003025200040fc86c2800300b40948c75189a3c44638828701ee01641cb800118dd0a1e7888c71005a04a4609803718da0e6c291800118de0c5c7bc84af06c10966052828b18ea31346108f1118e200f40948061028a02cc12c805909be37cc07b825b02a909661cd839718da3dc4637416782e6059c12c828701ee30840fc8f3e850f1abc0178c2084b3059c0b98227051630820b3c0a5050e00b40b38ee902e63e1c60980371cc231b20b3c02d02e60184052867101ee059c10d825910b5059e07b81668ce305cc09480a5028a089c12d86710d5e00bc01b8c71189a31b40008c6f07223e72357c0a51f0e304a338c1f7006200d46094287816605cc03080a5028a089c027828b0d5e096c1438c131dba31347ce8e61072a31b463784510ce11abe0b9803b01ee2f9c62681678532218417781670d5d2f9e0c381f70436216a145c0a502323cea143cefb05160a1c0598173025201840528145044e013c12d86870c323cec5f38c7118263b7426f8d5e9e7707e479d4f7b811e3dec7518d2e9ef7023c0038ea31ad13d867828fba801335040048da49d9f3b3c796c66b0d2e033c0a98f1584fe1b2c37982f29c53137c0aa4df19d0a069a6f6c2a90ceb3c9c3c3416783ea3dea041c0390106059c6d48d4b1ba6013c0b980611f3235ac77080e901ee330c08b80af1cc2015c6f68395006e11443388df082cf020c01c808f0cea35240b38d690252014c07480f71982341408b80af19b2015a6fbc4db02aa37ce7b080e299b30e6466c8dda82cf00e409d82fd01f2059c02c84e7072a117233ac039044a37cc0b986751f3234bc02980e901ee32447de8ced015a07740958fb08ceb37cc0b9804f00c6020c01c80071dc2398402b80e901ee0e741ca8cdb1c5238c408b86749beb114401b86709be700246a0408380ce023c0418da91a96374c6f9804f045a01846fa8ee101d203e407b8d6b198604a40538f149beb0fbc6fb81431be937de1f483f1013a092c6fb408380ce023c0418da51a92377c027822700c202a46ab8ee101d203e407b8d69198204a478ac11709be3b7e32f8ef29aaf0fbc6ab81431bc1355e1f483f1013a092c6f240838072018c11280831a82356402781730152015c73c8d2f19da04ac7de81dd1e3e3dac6ad83ed072e355a041c22500c600e4033808f0012001c0278173014a3b8407480f70106311609486b30d6a3c7c786869d188a3daa6eec24b0b6d361e22880d09b0302947964d7980823ba26afc1550d3619bc795863f1e2a13d476f4cd9806e11440688ecf0cd531160948771022e02bc0aa84df01c634623b8c3e919ae0fbc1f88cd919ba050c3b8486990d20b9233ac03708a202bc338c30f01a219c43214007801205cc112808f000e071c6bc8d81188a357c6b78d8703f2028401e81dd1ede196c7d480f70ce936060b98f07044a3a8c6328cc703f2028408d802f1e7535e60e38173009e08940318fc31abe35bc6c380391dc2015c07b8f111bba0e5c6528cf11b0a35e46c080af02623eb27e1cea3038e05cc027822500c6366c70880391e0e015c7888ddd198e34241cb8e0d1c0202bc0988e091f5b02a401b8f709efb3df43434f8783f23cb27bec2a105c91a1e081868703c13c8e74281a89cc7103c7314edf819e3b7c06840838106077276fced308721af62e886c8800f00240b98063011e001c07486bd1e4631140fc80a10d5e0bbc76f4f2381d23df40508f2318c93df60748f531f5921a612586308d7b3f04003c6bd0142001c62288691f2e3192434c0a10436096463280f910d1001e35e80a9011600240038d851efa357c7888d869efb05cc11281f703ba1acc6b78f0d1dc203dc6528f7d19e1020e0fa8082800f023c09d80a900723e1c00380f3010a3a8c0b184291c193e1e7de8f8700113efe2ff86309f0f05cc11281dd0d663c340458ee101f2331c6848f7d815e038a35ec00902e608940318f7d0d7a31140fc81dd0d5e3dbc177865b1f523e1c76f4fa9988a096c7d48ca49f7704c47dac0b301c51af67838fad1f2e31940fc8173044a1af27d6c17304b23cb235ec1dd0d663c3435e4fa9805e01e27c3c0f71add3df600481731f7a3cb27bdc1a102f6161276ec173044a07dc76e4f79862e0e3c1b14f5f8e3e106a7adc54501c53cce317824b05d53cb61128edc9e3b3a2428c4efb9e6619ec77d47718496027235eccc71a1202bc09880e28013023c78e80091ac50f8e1f180848ceb1dc46f580d90a3e02e42ef8607053900260048db2800b01e400281dc8013))) (q (q (ReplayFast.packedGroup 6 0x33c08185931da619e41054c4d8cee3da46824bef805e19543368079031e033a351c0051bb200040038dd71a921b0c660878d18b2046c3518265047e160c4544bed81f20582351cd490d8633043c68c5902360bbc1808d690d4634123c6c6c3198202bc09980391cf2015c6828d691ed2045c7828cd90d2e38a46ef476f8bfe130c31a407f80fe3192343cc4d0f2232c2152cec305e501fe3c88cc6800b001c000800500fe0a9227ac5a70c610a9611e82a504c910563448d2e86db1b0c6a642a585f6353203fc2a50d1208b40b9804f062a01fc20a836d028634240598d6f1bee383a25acf051de50db6344804f02e608b418a807f082a00c41b68d09002e008411e822d02e602cc34382a11b3635bc0d081f503ba1ad434e84b486db0c5411e822d02e6018c027809d07d23dac78f81e105420db221cc4f90a49105608c8d6e80ff01bc11e806305f61b0c12f825b03ea077435a8f1f1ede1a747b5865b1f5201e403f8155005e00cc20a8cd51cc2335a197c11b02c203cc66342a5854a08b40b9804f062a10e46108c65016608f417d825f03ea0774361825b0d0e0cbc15081df18e50db61168063009e0db46b744398d8a0c5411681731e3207d40ee86b31e1a3ed4684436d813a3b6c172432f81661e3218ac129026233c2169c13b05fe08f41168173026202cc7be42a5827608f47518d09045a05cc027813118ca018c0338f19013a07d41f48f30800b001c1528d5319da33ec61a82d31a5e04b45f78bed045a05cc031804f0512341c648802f023a1dbc05686770cfa151432186550cda3c7c7718665000a01ec06881bb03fe0cbc21c84f506da0c5437e4d07851233ec61a82d31a5e04b46838d3d1ea603dc6a64d07845a05cc0fd81dd0d663c340724cfb85a610a6697822d02e63c640fa81dd0d663c34676804f05121dbc6488d791a990b4e7dc8c3519da0a2409a82d31e0e3242169c22d02e602b407086771e3e07740fd8fb6854b001c000842905a6330c1168031049a33ec6cf8f53045a00c468d81731a1e02cc34382a51a0e343c0598d771a3633440178ece99f708b401881730f223dd463f8cfb1ea603dc6844cc3845a05cc08c8d77054607843598f0d1ed233c2169cc7705a531d611f825e85a708b401882d302e61e447ba8c7498ef046c12bcc7719a200ec12b4c77845a05cc15181e10d663c347b48c759e0e31fa214c42918ea001c63b80071986343c11681731a363ecc7de81dc998705cc1148f75015e31fc6bc8d0898ef31ac7ba8c208dd737ec0b98229015e331a214c001000e10a463a822d02e631dc68d822d02e6018c0278f1903ea077415d8f1f1ed609940b9822d1e3207d40ee86b50dd6346c1778ee1198635dc08b8cd11a0f03dc6fd4cc387d208b415182d50c4216d42c18afc98eb001c116877d82e631dc11681731e3200e40fa81dd0d663c3473c8dfb1ed23422214c00700021df41168173009e31d42148c7798ee31aa214cd1b047e018c78c842903ea39640ee82bb0b063c7c7b58afd0546388c1fd8e1e98eb08fc1168173009e330c63a8c709987346c11f822d02e6018c0278f1903ea077415d85830d663c7c7868f6b1a0e330a68dc133025235da683c3f11c460a8c57e4cc39c423da468c4c778546078461086b314e73c347b4477d800208b40b9804f198629cc000823f012e0594273842918d631dc6398c2107fa1df2214c03900ae10a40424a73812e05840b28001047e29cc63a8039095a0212539ce21054603e47d582bb14e5330e12e83011e32319263ac06318d631dc151813307e23cba637c4e702c9214e6de8689847a0bfc13241df82860b92003cd410002001c3448d631b66314c04f81191b4a077c6de86c585f6085a0efc22f03be00c465d88531b191a266378db283bf046c057822f054604cc3c8810302d605bc3448d8d1ede00f436281de98df3c1c65d8c531b4a0c047cb8d8d02de1e446de8217847a0992003c0011a8236943cb8d631b66001c10b8dbc94e7160c5394c6d85b2027262fc23d02863e42622c143011d16d62db85b517cf13fc2c244b5896a054a430c4df08351abe187836e842f0bec11e825f03ea01840338ee100723d6407b80571b1a32ec67f816f006a02bc0268217011a029c0ee8dc70d660e541cc863f1b8a0c3c6e1421799fe013465d8117015e08f409480611bee37240a18f91011e37341188c4503b9001e151822f02523b8401c80f7197602bc08b868702d605bc6c682170341000600080071bcd1a6629783828517055403d80a18caa1a62003c001000e375a047c24b1cfd020e27c8584801319bc32b40078002353404780e9001205cc113808303f207747b780a100c6013c000800702520a2c333802d006638047cf8e0d07da38241c88058811f00046a6800902e6089c04181f903ba3dbc32d86b50d3a0284031804f0002001c094811905160554333807f0066135c1f483c3082a380470683990855020e0008d4d000231947e080011a1200240038fbd0252089c0b98fb303b9000604780830002374c7518c5f1b5208b46a58d6b0232027c0188d970d5e214e07b8f528d5f317c6d4822d1a9635ac08c809f0062330c01780f11b5208b40948173015e1a1c15282bf1e5a3c140718d06806307ec01840018106023c0048f7b0002089c6a48c3502e61abc64886c38076) (ReplayFast.packedGroup 6 0x19d26ecc2971cb9349637e87530a25321e033806b00d230a4692811d190d374e3b385729b9301b40348d2f09be3562417c82f059e1f9a6e3c21d012609926e2c09300d6019c132821c9b8701ac033821f1b7b005c01081a69b53203c041880c904f04044134d6980da01a422284cb0945356e30c8712993f18646ad4c8b908216244244c3f80ce01a46458d69193e046c61f4da58dc21b5a694ceab0f35322e6458d289ad71b4c6b54d9f8f7211a43d94d9b8c9e1e026cbc01f002e03726c3c5e10c3211a43d981011bd91fbe036806b0b1a16446c387ee9b1f09b475c477589660b3c3ba4d8d896e12226c3c0830fd535f640a8469104535e640d8469106930de08e8117186d35de30b87129adf1d3c38985c50a2935ae3c086049917322c08e8c2e9ad3045c08c8c0c9ac701140434d5f8bce1b2c38982070509356e2c681d50f0e3c9c1534d57830606142ef4d5387ee0c4c29983729a9b136426f8d7c9a9717c43134d49827a02726a0c239042234f60bb81ee8f2b1e543bb4d1b99e2027403482bc9a1f0f1c1e28c0e9a1317ec14c860c852b103c318428d851a170c14a4d078ade0eaa081c1310166040a682c23d05c933fe1f58cc299f700dc6c34cf180d6090c04e4ced815a02cc5ff4cd98176045266ac4e502c9334622889dc9987013477645238096148c0d3468582623ca43428102998308940b781f703b932ee04d81bf1963006c02b4367880e0d9a652c12b1e160392648c13f0566090c1724c7f9d4a1bd23a6c4ef0a29037e3ac874c81b7037c00c80da98ef15747404c7384860baa635c5e50df9316614b860c86cf0c7c1c1435d86ba00741b34c5386320d7a626c26b0da609fa61ac72f0f110aae16182aa97df0d44539c44108ad214e13582c905211e5e1ab852a8f231b8c7528e928f1b07ac15e477d89f215fa3b8c3510a491bae25b848a8d6b13f427d802a8d633d5c17a46a3849616ca34ec0cd02451a262ff86348d0f0afc17a46719e4e1a2a32dc1eb0b0119063c3826d1e4e0ab2214c4cb0c6910560f582b687d309b415643e380c2017c1b6c14f02410cbe21b848c862b090c1598f3485a700640d0425f808a021212dc047034d096632a870880f3047403c425789fe15fa0f0c0390109028624e86e880ff17fc319407d80f202840aa4007807e39b2002c0a300660f3403e4001800200140038da500fe19c46b4407f81d207846ef807f01463b8462c41e181d2078203fc0e91a92377c6eb8061009e3e6473c8c590d12005c016803f0d46016c6ec8ddb046604cc1e6807b0ca6197c1f4864107e237846f28031827a0582003c031000a03a403f80071a5e027c7708c34800f01fc0188007000a000412b82590009095e0b9825701d23b8412d86c50ef908a628386b082c308fc04e403180fe001c0028001006208a41b68160845303a43c9822d02e608a212bccc701e235ba114c0e91ea63b84029805b04b6005c1ca822904ae317c22e403180020014003803104b303a43c94031806205866978c9101d633b2018c0e91ea608b40b9804f02c23f0412d803082c303a47a980631dc2014c12d8017005a08a412b823d05f6097c18a81f503ba3c7c7b78f6b0cb61dc47d4807901d6308203fcf0700fd00c663280311b3501fe000800504b235340008005000e09640748fc100fe0bfc09d816084b303a412c425798d600c46cf422984521a1c05780311825055e19183210bbd022e388836e800f001c3618db2800f001465d80071ac603ac67f4007800200140748f531b1a32ec6a0816f0f2e314c3c88852800b001c002808b02ae35a404f80a718b2377c12b86c31bad095e6b48d49198202bc08b803900ae33646824157800a001c0ab8c590146377c6eb80f903c3016c1ce8de282af001c7cc8dd6811b1d0425e408988020e0a003c005000e0004044808d1aa6055c61a809f0829055e7dc8d2f014e356401c8e771ab502360468c350146027c6ac8d2f1a9a03e402d839d1ab502367dc8428811300140038001011202340ab86c31e0e07820abc08d0d1235e46b780a71c1a01041f1408d811a1b140ab81e198ca027c6b741578d8a04ec17f8c65065e0b4c684408d80ce08f40b9808b011a1a243628d6f03c2317c78c8e0f198e07d4132811703ba0bbc35a869d09b6055a0f0cd6f014e3832044c005000e02240f0825714e61e3436186ea94e7078404480071af237ec375cf751a11095e783808883c3001c00280890d8602340608257198629ca044c00702e6001404681e10dd602243bec77d015e08a43c6cc6b013e35da3becca5013e304a044c1730112013c01c80570efa33446bb80af014e388473083951c3637d470f477d82e63dd47d782288dd7001c002808d03c21df4375407f9bf605cc03f477d800203e412cc3011eee05820f0c1730efa096415181e10d663c347b4878c8efb31dc3be4a7382e6319478c81f503ba1acc6fd8a731a111e36678811718fd096666881171aed082e21b8486800b00146a480070002082c6eb823d05f61b0c12c825f1a0a330462c81f5026202cc0178f388d47046c08c8cc11e0e35a212cc6c319821a246b481171a0a02cc098804f00ce00e402b82591bee08d46f08c451bc9082e0008005000e37643518dd71a9204cc12686c30f1a330462c80af005e046c62686550cda1a0c5f7807900f6)) (q (ReplayFast.packedGroup 6 0x198c00580e298a71b3c35681ca989713dc2934c498bb2174c2304c438ace159427b852a8f0b01843c24c3f89de144a61dc6cb0509002608e8008986730cc696811b188530ce08e8117186530be2f5862498470a241198ca4983f0c4c1d44c1d82623bba5f5c6cb04fd2f9e0c98ed29087065c2c8851a801301ec00480d08c1717dc305425984b201ea41ac26b1e2920ce613827e905f110423040e781ce06ea415c2c90eba209e17988258df21e82411c2db060d208611381aa90370c3c1c4836e903305b440bc235036d205601c8058901f103c1c1480d89fe161a405c3dd100f0c641dc4805815e046c082449d893a04523fcced50379199e02681370ccd1fbe22383270bbd1f9e24f84628fc7077435c86ef0b3d1f7e2f785ed1dd61f8c2528eeb0b2a17bc2f08aab0fbe12b454a47e3957e168456147df8b7a16fc1d3858b0dfa1d9c2b8473b8ece1cea3e8c73702411f062fe86308f7b13c428947bb827633c202ec4f700b91ee629385250096314a3dbc4f903ca16023d9c59300ee0f5637e871b07a91ebe25b84868f4f0d241aa802a8f4b049475a84528eeb00647d346c185920bd233ac06d00d62f9a242c7f9090a00022a9c5e71bc512163f987cb108606c4033806b043a087c3ed824d030e3d2c76943659b4636cc2b78dba859b13dc1be855285971924752827e800300043fc405d8ab21492000c00100ba213a106c20d18460f1460f420d878e0f2468941ff86263bd202ec25b1cb900063f9825b0fa200043e0805d1bc101c60af80fa80bb1784049806700d60084034810104e218646a38c2d19d607fc30f86e705520a240de8d3e8003096c3e8805d00da01ac1b284a5095a00040ea80710f6e0b343d7407184e217840ea858d0c32327c30f8675057e1b040388dde80031f4402e825b06ca12b425282710bde178430c800100da01ac10687b30f6e1ef421b858509da1942000c2710c32019c0348001101e209c16540018bde1784049806d00ce01ac01080690b0a13b427f81bf00021dd42c980770ca230b4242882a8eeb36a44028651086e201a1b2c2710bde178430c806d00d61ee440b83650952208c21b81010eea20d40418585106613b42c886508eeb09c42c68c9a86cb096c3dc880b00ee205c03680670046005c035806918ae30b40ea8c5d010620cc1b2833d18c50b361d38dd680bb01743e0420d80da01ac2c685910f7a020c3dd405d8fa2178430c825b08d201743f787e30c3e129c34a87e7020211dc3d284af0fbe01dc09181210182051407d405d88d2135c3e885e10c32096c138805d0b22187c373820d0f4e1dd46be81011b0e1dac15f82cd10411dd603680691ad21114410877509451e9e12d87d108d2178430c805d0b22187c37382710f4e0aa40808de08f4f129c642825b0fa211a4106805d057e129c26b809501260244036806b08820b3426a845f1cfa18042db8586859b1f4413885910cea142c0498067002e008403485ff0c6616840df81a5183908362f0805d04e2135c10684a70f4e18642c887870ec609c40ea84f1193e19d42b982bf0202165403f882e841b18642c8861f0d82206c0ea8c9f0cea0afc080881509522014038c30300ee0934106405d89ae178430c806d00ce0174035806917d61e243a4847700e21e9c0418819094e20942578101101a0b2e03b8c2c80e309c40ea8c9f1a8e340c62b8dd7059a0b2c03881191dde0fac1fa84e08f4f019c0348d79094e209c25787a718592fae036806b0b2616346d48841010612bc40d48398b2a189a130cc9d19120464605425b84c21fe43e88c2b012600840de830105f601b403587f317d6096c04188490f8202546cb84a71056040425584af085e20e440983a71b91096e17d830117d6019c035802104b6087a5f5c7c1187630fc1518bea9857019c035821c98531454613c7530d9d1f1e13580c505011f16135828084c309843fc47ab8c023e823d3c077101d1b0e64c811918050986033806b00d2098436187a70f5630ec6cb84a7095e1f1c3e2810100ee30a23d5c0171cf11b0e01081f5002e0684361801700d601a46138d368d87063c00b8e790d8630ec3d54c279cf23122130c09303ea09846154c1d983a07ec63d8d3a983b30746138289185d2fae033806917d630fa615c1d51a6a213c049802103ea0244036801700d6312c18382ed1aba30ac6f28d229abb312c18381d503ea01b4035806919d231742c185850c5e17642518ddb1bbe12bc2568d5c8fdb17bc2f687ec9abb35f40808d9e98bb209c25384a51af1312e0fa8067002e008417e8d5d054631740d08c4a9abb07d400b80211ab931760fd81f718b937960d280831091378e7438ed29bc3129c4154c4998921f026efc7af0202201a6cac7790d963b4a6aecc2b0342348a615c06700d207ec0fb8c2a9897312c0fc8d949937075433a4c8789e2145261dc06b190e30ec08c811b193530ee643806700d6301c08b8c3a9893019c0358c49023235726edc82b0f82019c0358069020201dc6918c2b03ee30a2413c8270f7936a6036806b0b1a16446d44d39874e15c269ac297002e014a398c6d30e61348e033806b00d2309469b81f91a7133a600b8ce78042068263dcd35051233a25f5cbeb051231ec673811d18393216080882a97d7019c0348d23190a047461346758c3201ac03482ad17d6) (ReplayFast.packedGroup 6 0x28cc2368a4091132a642368a8a90ff224443f84671111419e82b82b6a0cb17ac831c5ef0bda2b02830c5ef1419417e07e8fcc949f185c30a8a4ea0bb0ae415d806b20ad3f362598fcca0b701a403582baa0b311047db505784ee09e4015504d85760ae403585d720993ae62f38eb8a0ab0f042324fcd9f9a411a829c2db0609414630b86151751413e30b861516292aa630b86151551413616d8ea90576412e12286328af70adc2bd85dea09303447738154a08f0b6c31a50458f0e3ab4725504384ee13f42ef49f793ee162c2c689d49e130134784504197ba16344fc4827904e189a81fc18f04fd40f62c689eaa0773ebc1648826a0733a140d050358bce40d25d5c6130c2e2eaa81bc18f1fc540d638990338de60be2818c14f205f409c0924b6d84020a124fbcb6d0b2627da7fec319077d3dce2208f729beb37d47fe502d979216444fb4beb9ca21de42e68beaa057170c41950298296047a813c5e70d1e1a54752861f0b920a02812cc270e99408e0cb8193125140860cb8c4ca03f065c0c9892ea03b0af415c824303e13cce0a78f32a037176c15b501981821f123b2c7650ea214da626c5e71899405e1648e568c9b19343024835859220d280ac5910e25404e192845a8367013c0d950119d121ef2804c6d32011403e0258362a01b0514275500b8b2e17c431250098b8609fa803c14f1ef5401608d83d2a00701dc0925001804a07c2165c5e705953ffe0c789769ffb0b6c7104ffb832624c27a8c01b1ea13fe63ac87769fef13bc2fa86bc9feb09ac2fa85d09fe717b45054ecb857e3b2a7f8cc2705093dbe0c38f6e894312842ef4fef8c26187a7f6c06f02493fae3008f449fd317dc3184fe78bda18127f2c1971fc709ac13f4ceb99d6187a7f0c6fd0ece3f7a5ddc46917753f7e27985970ae13136626861e9fbb01dc3c4871d07a53f6e02180849faf053c18e475785920c723aac7550eae1b4c3978fd705053f6612682189ef70b247bd42f78d2a1be40a782bd056e03f415f836d05ee01bc126821c9faf173c2294fd58b1616245b34fd38bda32127e8c18704fd3f3e0f082209f9b175c74c45c78da21b4c397861f0b8e114a66fccdf08a5388671086349f970af47e4c2b7027e04427e3c61509e216247e2ce890a293f0e040821c9f8318042ef4fbd8bf215527dcc09905d53ede2ff85de9f6b1d943a587bc9f6717842f18a5a9887310c2964fb1847207ca7d7c5f30592189a7d6c5ef0c093eae30085549f533aec0b34fa78c32363e2f38d8e9f431cbc3aa4f998bfa1552193c327063214927c8c18502ee149a78acf150f353e1e234846d16891af613586bd0f893df61a7805c9ef71b343e24df585b637d2774c6131dd1317638986490ef23a9462e86049ef303347bac14f024930d661a84529ee717ec22d4f71922a03345c94f6f9d4a0a127b4c6c904fd3d662cb8b4e9eaf165c5c74f4b98761de23d7c4370f5d3ce60668f389e7f00ac13c8f3b8892177a79cc14f1e6b1f1463f82f89e670be47ab86049e5f00740d34f2d869e14aa794c3591e33067c2954f158ef63d02785c919019a2e5277dc5e10bca291a779c13901393bbe75287c49ddb012c1104ee98e261de47a04edf85861db276ec46708d22d3276dc23904c93b560a7811e9beb18dc31a85fd1be93b3e2fb86349d9b053c5944e2b82ee069a6bdc589121d35362c48b8899bf173c14046418c321902654ccdf09b2137c6a684511951337e66f8e2b09b635ea75ac5eb0bde284250dc6190c2a286a755c46708d228da532c6130c2a299266fc45119be136c6534ea394b21624531407d813e01f23c5c6190f15192e04f864a811f019c0474d03815e340a143c0a3050d335609e8cd48d0b02cc3424079805e01e23c1c0a70f050ba62f082e89d3705fc0e048c387d6230a44ec141113935e60a08d789a2700bc6894e6b847e39aa73fc2c90eb939b60a18f3298df04f4637449d82821272721c03900ad02860a080a08af715ec7214e238822091404e4e218bae0ada70fc5570c11386e11d81c29c1f009400c81a69c1305d40e04df789f2149a6fac40b048a15f42d94ded8bfe1114265845a9bcf011c06e4de59bca2f242c78b6c9bcb162c2c48b649bc70af41088e9a893b02f424e467b8cf603926f0c0391ced377e0b682330369376e0f4821e9baf05dc0d245038a0600aa461c311078a0ea2457c541101d2276204849f09a9226e44d889d115e064c45a489d831e0644461489b9136229c0cb889c8b6318042a745af8b5e026c2d84dc983d608626d4cf73020d367e1c683cd0066028c1f6830f10361c2438587010e460d04235841a9b2f018405981311de9001618783ed000a195c385836e9b0f00fc1cd80589afb163c289465184d6194240bc533102d192e017864a904305b44104d79893e04426b4c12b014a330a0d9c02f00be02b40958d13013e195c3298f0d0c7e197c0d980e09abb04ac6a3c0ad01c534ee09b80e29a6f0f5c72d8d35894e0d7a696c42b09560d7a691c0ad1e51344e08e809f00f5340e017811b01a1192e08e828a801300bc04f8008883f192c20f4ceb8da60a12652c6051d9a0a020d5c1730355146e613851a8f2b1e547a04821838e208264fc4ab01b932762fb8608993703bc0958158990b35ac3e24c7b8b4218ca62ec5c30501315e386870b0a8a)))) (q (q (ReplayFast.packedGroup 6 0x79c15e454f8b42153a8a5c1010ed91fe612387f8a293064c5f54031882200c28a3c5a11fd145162ff84d30c69450e16785ef21ee366c7a050d1828243422a8c5fd0b4215428a0c445064943de0d890f6985f12dc6175049815a04ac824513f894a044289ec2cf04e20a9a250c4a1057930b60f582bb056e176c05d8d790b0924fe89e893f185944f608e8c2c837308cc0dc513b825a029c33450f38b5e16cc20886349c6309140f94dcb8bea06c48794d2ba1ca18d2412c8250d81328e2f287129883372c71885331c7130c6618811b022e3102618cc31023a34aa647cc8f1821328600e8056991b323408c8ca0991f328c08c8c8e987b0fec0b6830f07121e3a616cc3d022e30b2693c38908a2239a49fc11b1a4d24be4ca893f032e24ba89cc18f0322296a89bd1371412063c4dd5137832606444d1402380460d8289ac409100d05f60be8543037d44ce25d80ab226311fc0884df3825637cc64d512f8c06159a892c28901c93e2604c842c8e0b09c4154404b809600ac1a69124863700a4013831a81c304ac7c480e08cbb1c1432e512d807a14940d34e29814e38a2895c4f70aae149a120c17d048206f2430c38b10c144a618c83ba852701340278292a05709240e14beb97d616fc8154beb97d61812893c3eb0839449602581a8a2470e842ca81d10b05448620483b8a23f17742eb845e8f3b1d7c3ce511d8892118288dc5e11dd1122675784889ba7178c6e951198a66382a88bc58b12dd34a62f98d290eb944565e591138b1e2dba888c1371a8d443e1fc881aa21b0fb440d510b80d6090404e510987e60c4c1b74105815e04a40825107861e0e24882c4510681440e27c8580a0db0afc836510189fe196a87fc14f09c143f61fd816d0f1d43ee06687c4a033406422b50f984da0aa287bc271051d43d625384d49d133a246be50f384e20b0414750f18cb607ac80d4ddf86a20172353c16d0d4e377a6aec0eb1ab91ef62c487bc811f050c0474079813e01e27d9c5e71f6519462f386509847013c6114c57809a315a3c7c5330f1e205a6afc06118392db65b682058c3608146af903296db1c4c32486f31d4a2db417c50158bc640526b7c5e31add43be12e809ca1db130c27550eb8bfa16b431950e9819a3a4a768ced121cf3a9c749504b8c66091482582bb01760442358c6b10c09439616f82dd0139425e84b8a8ea1c72f742c58b70a1c312dc3ae50df84da0b0c36650dd8baa175c05f4a57886e114a444c88914ad2cb627e819d0a4d2c165828b2ca1b70b2432650d984da433a545c18f1515435e0fb82f28b87170c75f50d58b2616345854f3b8c023cea869c06900d60af2868c1430571433e16182a8847308e411f8580a19b012c292428780660a1a865c13f02290b4e01282d2a193038c005865e950f090c0f94325864a0ee2444c88908e62a1a863c2bf0d9b1b3413f4efb8bce3bea861c247037d16e612585b89bfb10341c148538be6214a582cb0505822b32547c2c305e92a2e5198c7f1da52a1e5438a8b08d22a3a43fd0c310fd35b62c9820e970704ac66141c9831e072259bc14308b92b4e201842a90f709240df487990f621e423b8b3690f711c4234887a90ff2b4c1678a8288eb37f426f8d6c88df11bc43f8475170519062f3864094af295c55050c585860a9a18dc27b0635430e16482c314ed430636c879aa17f02dc05c85dea17b111c19450bb9da60b0c7d44d959b2a3d0275ecebd1f5d42e60d88ea0a16f2b2c1608b02977f263c0d88bbe946f18147a08a36a16b29142338a34a16728ec20b8a349e2b3c5461750b18c56177a636c2d718d942be3008550a15b17ac2f78acaa15708f417550a98bd62eba853c2c905e5429616d876ea0970b8482582b6a14711a45c450218c26408282ad08320a9411630a9044a05740ac28a45038c02177c280c5010a0542862e784889e47012c791509f888e14047e04f3d896e2d7479e875c9d573ab475546538df6194a7dac4d10c6113c67da84f08e631cc42295081a1021b227fdc1971ff626aa816d02d0b1a16244f7509d9cfe3af675e8fe289e313c42b9509b8326321a808c615202121760c8885c990f3f8c6138c8693c7185c30a89e2906720cc6434b9f8c2e18545cf4dd38dfa13c46e950998c2e18545d34ec59d8a425e63f8280a12b06c429b50939d661044767509186ea0ca2847c4d106f6117239dc73b0ae13956614827e87a30e9c72a84d907a13f1e2f18fc69eab3d5422f508d8aba327223ac475167d422e122807ea11317f43195087888e3eda842c44706ee0ca2841c409077942067568488a0ff11ac6ec887ca0fb1e9c2924c7384d23f42129c2bd18e60ae2127c253049e199270fc5fb1c3d41ee38987990c49413616d904ca0f3184c30a8be0877710241dd50778c2a1c4a83ac469148941be27b906ea0e73e8c2d8507184d63ae2294c4f70a5141be1be85b0a0db12cc31a506b8bfe411a834c239060d417e243905f09193aae21b84889b1b006c014835e9737185c30a8b9a975718545d54b5d886e36324e9cb5d0b1616344e94b5d96ba164c4f4446f88de21fa5bcc46908da11c443d4b47972616344ee4a618c2e18545bc446f88d611bc5a34a57956a119c5474a4784d617bc1474a378bda2982519c25105e528c65188a3714ae119c5234a3194663aac2398a309467) (q (ReplayFast.packedGroup 6 0x6ec0d58af9180d039e0c08c1507e2039a0dcc2890cf606e20c0c00301cf306c4578c18800700346008bfd0256324400140e181c20e143508c1523120e3460740e1830230143508c1501ce0fbc60b8143181a2ff4144813d1802050467681bb09be03bc19080e081cf1a8460a8127001a30040738c0d027e050c5fe8ced182e03bc071867f0e521e0a073c6a1182a06ec07381bf17f90c8604b82ef05e2099460441bf830230143508c15037608cc00541bb814e0f5a073c52f01ce30440df800d1802039c60886a1182a0604602809907060d9c00e83170642304c1f3805900ca343c0748bfd1846303409f814317fe128c60b84831661039e5fe83d70d42305405380e703751a8640d8c18837703bc0c08c05224e06ec350481b873a02642188819895a3e223c7c0e900b51c3e18f88ae8d8f355c0f946a18512303234fc0a507af003460041bb824e04fc0dd8bfc847703bc60041bb99da038a0c0cbfd012e06f400d8f01012e070c0cd8097038606042a18c188303304404b81bd0036015c1208c0700c606040e1812718360fec11885b1070a0034600839d182a029c8c941b5838a087a0cdc5471831039e8cb87290cfd00461f687230e16206a006cc190022304411d8c1b001a06d45fe4011872e4682006cc0b1cd63022005c135009a0a2400586630d8e3cac00881ba8017002c00680e6800708d43c783d718221004001870f0a5e397c5198c1880071a843528f1f0d3e151407280e30512000c0598ced181a01a47ce813f19e2300c04e8c07047a066c604470f90323e7460143d78f1e08d429983fb0e1e354c0ed83731826303c18683ff07ae00fc696470f8e1a1c3c2a28ee301c600440db478f870a0e541cc8c11181e0c3c1fd81db0f1e1c340088f5a99232ff409586c5073a3062362ce61181e015c7ce8089180630440e381db1816302438686c50a8a44946064089807a300c0e38c0917fa302c02d80f9180204ac0748c1902da013c01f8c0f003a22bc60d8235192230543628089181a14bc144867b037532465fe812b00b603a40538c91071a137c1f88c13080e0d9c3008d5f17fe32ec20d83c30fce450422f4cbb8e461c7c78690c899230fac03280a7072e001c02b8c0f1a1e00744578c1b191e3014027823517fa137c1c6812b1cd1323e1cb854719760e0a61ec01700da304c60c8057073a30541cb822518211076031822f0cc508961c580a7191e1c8c8cb417d84460894113822b180e30140be8c1a8603015c0dfc397183106d60df8c05044e01440038c0f061e302c07c8f971cf2016c601802d073a05b40e38c1507da02a48868d970e121c3c5ff8f1f0d3e3b8c0da8289181a066c17e8c91180d06fe11d8c1b0492150c0df801b233508ee5fe823b1812467c20e423ba33e001c60783fb10361c3c7718f5318060c0411d91a28603301411a853302da06ec60582890602085c606441d80a6361c60783fb003a00f46018c3d180a016c1c2839d10363054384870b01523c7c391841d08420f0c66b84d9182e04f420483bb221615a46608c06987b071c61e51a384ca0c0460551a180b6467e07c8c0aa33b1cd423e519b9cf2302a7fcc0a908413d4629781c099eb3d4402b47e384621f8a5bcc391231106ae03181aa9647127c1e04af9881a2bae0a18cf09467007473b41db8a660c3c1fd8372833705bc0fb819b03b61e463c890f8910b0e3c45743d58b260f5243cca3318fe40fa23cc61515d511be237887916f211e4239888493af16442c789d6927f3f9c7fc919884c324fc1304acf957a2c8c1608af894ff33d453f82cf159d33d616482c314dd2c1667984d919e921fe43f8b04a33313bc29c4aeb8c2e18645754cd7a332335c1e48c14a3330f341e28c12a32f0fb426f838b0841465600e8382a24f04ac0724721878a449c2b787210e2a0eaa024c04901b9449e1e291269ebb3d7420e51939986315c8c8c01306dd463e15e813f056d46360a084950225462e2ef82af0b09043e05d810ea31300fc02b43db87b6124c89a50458b1641127e0c4411f81461e0668eb8904b19d4645473b904a39fa243c3a70b161cec243509780da01ac03484a30bb21612757ceaf091934861618e46901b01b4035880c8b6b16d42c14c9984da425a361c6c3190530e661c8d21023632620ffc3f303fd323e3859108986730cc64751858126024400082e4a30704640aa43718e160dc22a7c5fd09fe153a8c0cc53050545fe014802704f5454e27b9152a2fb18542c58712a137162484d4213842608f415e813f013945ee8bd81e720cd45ee015810d20b945e627c802703d609e432d8083057a102c08683b8a2ef01ac03680829e330d6c78c517583d645ce042821ea2e3132c7df516f84de030c140516d867a1ef28b5c40b1bb945a61bd8460a2cf17bc6b58fe2a2cb14e48b0828ca2c7173413f51618c9e1d827a6cf4d1fcd45462c89150a2bf0da422d515d8caa344a12cc0a322120f1c12c515b826a351a883c4ef1a4940462c490109dbb17bc3584b8b97163b745dc4b7d88da2df25a1cb431dba2ce25bec47316f942be01b91069f5742bc7d5837d0acd456627f8580a12b064c6ca4f498bea42526ffcdb91a160a246ff41c99e9207228abc4ff0b4216028aac0b51af13f661608e3f05e607447ec5153848215528a8c19717d5453e3fc8554a29b) (ReplayFast.packedGroup 6 0x20ca6c7c0cd1b1d30668738c189cd30b2453a4e5f95c6394646c80cd14393936295838f0a4d3756777868e9ba72ae42c48ac2846708cc1178da29b332f0c76689189b2f045c5474bbb8ed62832567cbbb171929fe53f8ace9b23175c2ee86c6852b134414a4d85859e1d726bec0d501ae00aa6a9d05b1d51323e0948c8e801f029c0074d2d814e465a60fc3f3183d154627f85509a2303b48884105822e04123abc6130ead343e3098c4c9a0f0b848254005870e0012419c589106533b618f90128b8f17942e341b381d606ca643c589190d335e16e908a89e316242784ca183463db40d34c91808e3b22647c09f230531c60a080b50111091e24f8e828387091c0e14c618db20a3a62dc5f521ed0ad615a8fc320ad315e0a7873a989f035c1a98456987b02842304c2389ee1e5a60ec4ef1e91306e86181c5056d3066066811e982f2ebc080891a982b2f642cb8bdc982718042304371813a133c2d38370841f01dc726820e9823063c0c88a58981f168412b4b398bc6179459c4c0d8b261c4a605c5850afe091612285b69813018c7984c0785a6379a0abd17f02ad30160e18247056d1d367f8874c980717dc62c486990d218d2600cec3051d2ffe2f78bfd8bc23d3a598c2db10d2411a57cc1871c7928ce0c98514851301fc2c082bf0511259e30c82710ee51d463a88f488cbb00cc1a0865d00f514562f386fd0c3e1d4c3698514907316440cb874f0d9614568b1851489db13b42df88390b01248e740829a915f04ac0aa45438a8640aa442c5fd098a21ee2d5863090d30c1418180310c650fde3cc86e10e724284154416187ee058240bc20d1a21202e2fe86348f1f21a431a40f181e238a47738cfa83ff01940ff4783827605923b8c6490b8a144a3b2c1eb22f23f2a3a2d0f722c23d22362cd851ab2046463846a580820212350c585043e102c405469f832609241424679856612720d2c025003206922a3c1eb043d12f62c48dd28863179c72b43d785b6424a190c33d1af90c062e28e50851307441534249984e145a11dc44706fe1182112d0a90fbe2e72064c027003a0362063c225018e0324463422591f2031452241f780da10246a4417d82fa318462781f718b507ee5ad858f174107e643d858083b73f7c2798764837f164c7ee41bb841219e413f41b98ba61dc20dbce87206d06ae0f5858483370ec42c24181816a0442005c0a5001505f60be8dd503f636620bec20103f236420b0c3111a0d039e2d785b708161612070c4dd0979022624a811080a709047a1821e801b00fc029400380063062005c22b0cc5000e0058c1b000630441cb819b115d000e0448c0902fa000c60a81bb001a30045fe800f87da04ac077838b01c2003c8c9400b811230240be8003182a06ec0068c0117fa04ac02683f1001630440778cbb232d0386077838b0d41002e0018c1507e216540448c0902fa06ec5fe8397011a3014070806300ca01846038c1317fe0d9c297800b181a2be41eb40e1872e2ff4070823b182d03860018c1503760fc45fe804d011230240be800d180204ac3348745011a301426e841f078603840db8c1281c302246048003182a2ff400681b9180102362a38321038102260068c01187a02340448c1a811b000c60a800d180203841248161182208946094089800e303c0068c01187a000c60a818100ae1e3c00e84df071a023460880e7191e13ac044408d800630541c683f1037600346008bfd02560da4112830f037e023422e4181800e303c0018c15001a30041cb8c110602089460b82891825023660984090301000e1ce878f0356000c604808d08b9000e0ed843118360e743c78057003a323c00141db82fa1a7c2188c1b073a2ff40068c010f1e06ac60b83fd0256304473b801b007e315c60781db061e30147a88372811b10041ce808d232a3e52044c967011230120b0c40b02c11a8609581be8007000c602467b89f214aa311c317110910c660c8405073a107621684ad08610f5e3e083148477003411d80e6870715242a685de86e318c42e9857e864300a400d8321072e0e0a190c37b00ad0c06608838500221e0a144cc0f18220c3c1f6805100da0e140dd80e108120a2460d800d180202747bf8f85047a30146038c0d0a6604b41b8841c851310240708160836f06dc2314249881e038411f809d002e0c020dcc0ef009e019409783ef09be06ec07082270cd23074661874522662ffa0dbc47f097502360068c01073a016c07481ab182e04bc0708c3d0512306c1fe8057000e303c7888c030a5e0c84602816d046a06e46088f931cb2022411e84d7036e30343528623011906e60068c0101d206ac60b812f0372092440b4321873a33d2144c23f1e6d092678b81da8357306420180e71822003460080e11e22300c0d58c09000e30f4607809d1efe317c1878389047e30146068c1b025a43f40dcc6c517f906ae7308f110806039c60880e1181e0c3c1c481b9182601b404e817d001a3004052824d18062ff409581bf07f6306c1248245180a301c10d81c7035506fe62b836e8373039c6088c0f071205f40068c01014a01941f98bfd0256464a0d5c1f71245066e00e8f9481cf32846fe80e7033630120c0c0e10371039e6fe800d1802060460a80e71832150460d82350356022402b41b9844602720d5cdfd0a5e2ff409581b9181a))) (q (q (ReplayFast.packedGroup 6 0x168e2d185a5013932062f18d2498cb0cac0608a728fa31f4424644298bfe10a23c7d0f30c650d761ae8323169628d44b4878f1465318e1958a72969b1104281478f895e1e3a17fc4d1013900c617f803096932d245a683c7078a318a5a6ce01079a31925a4cc671c1a0f247014637898e16cc31b487b8bfe134443d4115a196451408a4b3f84ca086259cc5ff053a2cc22bdc0a1022209e42bd470f984e320224ec5951e910d7659e835d16720c8c5a588e9146a033459f849d0e1e1e3c254910b16822d3c21b8ff715192cfe06683230c923a943e28a8c96771414843478f8b1e2cd2387c58916a112762c889d086bb12742548b3d093a132c59f8e75167e1c3c6ec8ecf167610cc1ae82fd01b632a45a2470f967e12742658ecf22e211142fb878f027e128c232870f19392cfe59e8b3b1f0e2d4a59dc4a50939157e0c984ef04d63fd47b441f383e638c41218632893b2cf459d855f093a12b483f8b4496772cf456a8b41161228d447480cd02023aec546455f967a2d4c24e84ad1f0d127659a8b3d093a2ce45a58b51067a404224ec55f1676430c2fb914709fe12740a08cd90bbd157e2af849b181e430c59dcb3b0ace153c2318c0e96772cd48678b3f167513d608080770245126e2ea8325093613d259fd0cf16722d2c19e8323220e2d3a2afc55f167e13fc60784631dc92cfe59a8b4d1679157e2af85fd09fe1684607863308c6453a2afcb35219e157c59dcb3b167e17b4873455f8abe0d745a4833d1aaa2d0456a810111d12d268678b489dcb17dc2d08fbd0ff23aca5a6cb41167210dc56a8b4b169e13bc1918a8d064209c42fa8ee496930c8c5a68b49222317b45fe50e786462ff2867c58f1695406e2ed8e6d0b01203e0f5901b0355021e0438d63008619ea191c61316aa0c8c30a8b508647439c26590e7219e1f0422285ff1bda45c431a8367101e0c8c8c541b3878e06ca885c5a1220143f617085a90c6543de26187c0a1cf185c5a047c18b421f0286bc4cb1d9d433e30c8ad4a193132c22f42a78bfa202c31882bf0b2a0a9c2e68572a187158c64e50a98566044a850c58f1b2134e62c58d389de70fb41b74e8988fe0ee26cdc2c121ae38fa6c8c6170c911e7e135879e9a2b13bc34f4cf58b1e13bc7444cd185820bd2653c4ff0b423e62623c1ed05792cc616d905b166121a68728868987317b42f7894e986b090c6c845c78b8e0a042e485cf186930962ae86088d87410c79f463989fa05d4293454d858243dc6cd8fe68a9700ec02b438387061b0a2a4c5490236046465345498006045c623445980d23bca1c1cc39023a045c612417d98d204746b9408d99ea390c04685b104822de41c1817d0436015c01d8ccd1c0a29cc66843838a9215342a585b116f202342948e4300ae006c77f838319ea090422c85810c72182414d46398c72316468a509797863e1c5c043838482015c00d8eff003215341c1845f037a025c13d80890575422e03b80029a2b086c816817d1a2916c601e85b100ad3c260308f08a103177c24dc49b08120c9277cc25113f1205e1678ad08b63382440b85b09a3331248964817902e3822610cd7d08ad205e01e8816960b12cc26d8b048b6316c40ba803d034e13dc896481782ea3be2106c20d102e30841e68d189dcf00bc08e82589c6724542c588f09b070fb41f883eb1c6516c61cd8fa502ea38241c8803d034e14842d8442187e210826b2cd891b0614cc6b24d3389f23b9c60540499bce012429543e587ca097a67bc1ab0816196a116c043034d07768748b8882e705cc11681dc99df141c0f48580825334cc67b812919dd34ce098812b1a653bbe0f5821c9c47179c0668cea9a2b27ec88d89f8856301ac711410f827e0ac40874c8189de064c28b49ab899211042c28d57210a35f2264c5050a0e35f224bceef1cf9124664084511a290ed60c8819313550dc607e83710486092c2c085830926125c2e9845e86e304ec252816505fe12441b8809d185646121b8c095076a0dc41764491892211141da84c90945124604e8d1b00da425c24885d70bb6462a42bc0c710ae033443640318c6600c431a507d9d1e3eea825c5c7050140964a5895508d22522809cc1517c53fc60f5910293ab16442c789d49fbf064c8128be69fbb061c3664eab9bee0d3c2b24c198be212dc75f4c018582289660082f49433040460c90e909b63aac3644a138c2e186450c42a585820a946e548bd944a22f40808a129f97178c8084fc38282044a75dc7c51d7639aa36fc2c10dbe39aa7cac2c115553e4e11c826498bb178462e4f89862e37f2525c13b228928fe5258469147d008e00b80229f0b033454f4f7f8ab2312a7b6cb930b162d5a7adc5651bed3d46195867a9e9f13cc7a44f43869e19ea79bc40b07713cc6138879f85021b4c3c08fac8b871cfc39e86e70f3e170a795c2c11db93c7e2c58a3a9e2f009c00e80dc9e032b642c78af4844b08946524eef9bfa312260cc101019a3062773c5a504ad3b8e596907c9d9304048408e928e0b3b2434d448989121c12766d19d0cfd29b6231832508c123264fe88c9019a29b2764cf0d1f753b0e25986889d53284c3b589fe829b0ff4115812f029a394a741c61905820c72734c2c31cd1170e2e190ce9cf3111422f493f8bda24fa73bc6e1055939ae1608704951f053c54748338326) (ReplayFast.packedGroup 6 0x1b2c5ff89e3206e22a258ad0fb12f12c462f781210c0a1de43658a6311be2ffc4f190370c2e260e253898293c727a44f18469094e276a4e4c5e113922c642348b11095e43546c884a7162935360a78f2a948317bc30287790d96237c0908a631482353448690fb09562e1a6a6c5ef0c0a1de43659151116e43ec668c4ab13b5290609088df14c617bc30287790d962904668890d21f612bc5c34cd1a2a227a423484af13b52e6e30287718ef21dec3a78770963b019c6e348df91be04842f78a6304d612bc7b88ca494c312cc8064905888a17fc86448f78c322ffa46fc5ef0c0a1de4365812114c6237c47b890521f63db42f786050ef21b2c53190fb17fe129453048f78956237e0908a630bde18143bc86cb11ee237c48290fb1ed9237e0908a630bde18143bc86cb0f8a03045398905178217bc46f812114c6459c0c38f33049a477a482c121122923de0908a630bde18143bc86cb163a241409088f6963b29042f786050ef21b2c0908a630f8a03048b38187160e129c5ff832308e62e6a583c3510a56176422b4a41824237942f786050ef21b2c53187c50182290447b8905a1f62e4a47bc90508d223da520c5ef0c0a1de43a7877b094e29cc1958bff0ee22e7a46fca410242237c2f78a6304d6329406684ab162129060908b19148217bc531826b08d2329458880c117de11cc5834b0b8b96114a520c12116162c74090858f11be17bc531826b194a2ff4066904f094e2c42472c61917f9048647284ad11ca048452081210bde18548d08bfc948312bc2f78615168e2ff2090cf491a9a239425684af0242290483985ef0c0a1e0437c87790dc21b2c8b387c5030e3f647284a418bde18143c086f9148223e46688ae282430484257834ba0e617bc30287790d9643ec8d14121895e17bc30287810df21de43468b8111f229140a791671d823ccc0c382bf049a08840378081024203f415c905d0bb60d2c2954d4d9a9a17bc30287790d9647246bd90fb1d45353647284af0c2a35345ff4cd1829e3342520c5ef0c0a1e0437c87790dc2290456f91d922cd46fe0358067043d46a60c391669e93239425785ef0c0a1de436591d091e313cc2cb8f4891cb17bc30287790d96239430a84ab17fe162c4788f1ea2db11b451a4d5584d63552517c74b22d9239630a88e513ee2ffa472c61511ca46a45ff48e58c2a2ffc2c58b5f0c2a47042f786050ef21b2c5ff858b08e646fc8ee8a2f11ca459c3e28f33030e03041268a7323bf097c11051dd97de03043e28f1ea38317bc8e0449d89e612728dfc615237d476e30a8f6d17fd47660c38fd891e33db487d88f0a3af180c2b2458d8b1a269a8eacf1f17f9473e86991cf1af9474e1608e6b022e3b728e8c8e1145243ec58951c18c2a47045fe51cf84ee079c8e6c2bd231e06028e5c7a70a5547262f7861517f9471e30a858917fd47160f39066a387064c7f14fc189ee3f027d8c83707c61efa596c5591659289e10f8fb10441221e0d88a268f7b1ef455c48578a123eda063c857018e221a8e0c58b161946fe6f28bfe85ff134c17f51bd8b162a524d9c58d0b1626ca8ddc4f31fe9042600f8108a09313dc82451b98bce45f2210c0a9084115362f6854c860316f418040e187de0382430c0a710c141be2ac906e859b156416650a9827e42a20dcc55d037130d61578c349e9b179c7a64b6d8bce2db2350c6a10b011dc62f187708e8b17d43a2472187d61c82353c04f0d4d07fe02881fe83b7165c0ed4cbb809a32ea109c0670425341e04b8d06a043164481044bd8c2a12f2180c61b0601038609780e09feb179c7fa486187da21822a9c6190aa533b62fd8ceca2f7416c8bd5067a0b6419a84bc603212d46de5ff8aac9a370b8c1708d1aa36b01fc26890e4a3670b6c3c74f8382863e0a8d8c4af1bc946be54f847110e546b60668be9230d46ae16d880aa3533db42348bc10b162d7a8d3ca0708d228128d2c427232e1a8a8d1c469120d4686234903ca33f2acc8cec469153d466e201842e8d471dbc3518eeaa32f0df48cac4c308b941d65568469153541ce83a8a54976b2e1c2348bb4965b0df459684f720e60b328c9c26b14e9462e87d8ab2956f17bc2f68ab68213009c00c906720ba078c084809c9fe717fc04e84d308bd257630c861512b93aa62f78ff2917b22f47544a9d955e11a454e4ac78c26185456342cd8c020b32825c4410f552cce13580cd067a412a4e7d07f0431273659989cd0b16273a599c58d0b262cca8c2c7871c8a39fc16484db063942b63ef90ac982f305c581457b828215ea8c1c4ad166945c636486d51d41458688180830b4e0ee28a7cf1f14c5451e5ea858b16d544ce1ab852497af184c30a8bd6a24f184c30a8bdea24b28ec53183a714a1439e873897a9c83390449650e788d22632870cbdf0b162dca84bc473212d433e0a184d483f307140fc50cb8d6a149283fcfdb0439412627d8496a02302640b24fe18b160e9c7f04ff78b1e1c4a579c61915e53ef61268f69843208b410e420f8b26083a7b1ced318fe3d8a2d6c5ad0b560272772c6131c8d2f36309861517992bce30a8af28a9f0df42a74503971211a45db4447888e140a75dcc6d20cd38c6075904887ef0b3c87084b702020fda701c4b70c51380625b873a99b3040466c4d55819a329266cc7871e4e1daa654cd5b0ef1)) (q (ReplayFast.packedGroup 6 0x4752548c52b0bb240624f0cc4f219230824d8c5590a51260e30b86151305268e2f08a9113c22ac460b860492db12ac8d184ab16be26c43018c4306b645cc8e684ab12da268c239832317fd268e2f786050ef2180c5e2496d8bde18143bc89b10c06310c1ad9173239a12ac2c58bc508e6129c5a88df703d611042b289a312da43525e2c6e1237207445e08df703d61594578913d02ce2f1415f91d18b4201fa8e6c4ab2341305e2c58c16a07f12ac4c649b1895626c42398a8d08e60c8c2f085ef0c0a1de44e88c0d16bd26c625591cd23422acc2f786050ef21b2c81b91d113612abe30287790d9640fc2e48bfc93c317b42f78aae93632784239832317fe26c24f0c9b917fe185c25389e0a3a33f1481b89eaa39b12ac4c6847312d147066528c8504da29d28b6d16d1489468e55984731519468652a84731469305e83b8778855b44f460b82aca33b0404528511584ca0882889c1eb0d41441e263809ca1d7112486a50d9a2ea01142a350d58bfe1182867c6011e7d27564ea81211bee1564851d1890cf53d6e0c7916693ab3d6c4ea4b5f966a11cc5af4f5b824219ec1cd8df693ab180c7ad8120855b0fa41568271141925b62a084630ef924ae4ea892b0b2625b26e3c1e90d412f2e5e5899e912322446e38b1b21452bbe27f85a11f552b6e56d83a715dd43260359172a1034204293449b8936020a84bc5a1220542268bb907a910722341d388829df31ba422f4bcb9df22ca25b3cb6717460e9c5e550819e5a159283dc5a90b4e027282ec4ff0bfa168480e8c0f08c615527eacfd522292b5e56b899283e7355c0f9504f85ba43aa54eca9d17f9411627f85a11f5640762d0900d84824562802c1d120070e840414fc5937a164c54a4fb9838e0a3a7dac19117512d5e2c78b569d573aac33d4cf5867a33d27c3c58f15291b7e0a786de95bb053c5124ad78b1e25ba4edc1c113b618e24e6c92d0b2625ba4e2c6170c322712190c60517fa1de430b85c50c322ba43a78add06422b5a0d2c1a513990e7e1cf83ff085d18de8728306812f025c04c82df0c6d3dc672889f89eb3335c69e42e58b4245643e0908903ca0b927abc5fd09fe1f048408c0e9b8f371c5db4f4983d6473279dcbdd0b122f3a1acc3590a553c762f18f1c991b16142bf85a91a79215e224885693bf277c5ac807711f530c66188c8d00050b9626382e49e570cf47e54f258b02160c28283b89cc7044c09f81410c6939462c98b70808345d4020854693af2edc2c78b5e91c7275c4714e478b7e2ea2716c4111815365e2c889f49763365c2c8810113c92c6e6e3859108d2277254ec5ed0bde2a72484c58f0c3d21de58d887702a224225b4cfd52225238e5b4859313e506163098617176106068e68185030107c62f19106830340740f8818090ef21dc58d88e283e3025c0f8918e9a971e846a54e278e26187c37986e71fb10bae15b918f05d5375e1b38e630afd224653e89f890b3224442c48ed8b2623b26e3c59113d5098e11c82629b2f164445c4d7b81363ee22eacb971eae2e4a194c5d50ba60ca2668cbff20e931866688bce971716fc7234b7d8be6189c630879a96872d0c5be8b8a9adb184c83d4cd999b238b41c58e2699b30e341c48e3486eb0c7c1ba8c0a99a3163c5b84b1b8296052458d48919122053c43b48819102163c4494be19bfa447a5d4c5e31f892dfe2ff85a71f692ba630b861915d12c6630b861915d92c565cb846917892c462eb85dd02861192552c3af0b092a26867845c950b27544f7859316c929f62c88bce94f30ebc04149d393a62b12520c0771ad9261e4c3899c940f13fc223cf3b088e00aa500c807181527a64c6841712dd278e07d881493b709042a1910293a711e45f08bcb122e2bfc5d485e319b127264e48b50939b375c11440e781ce1602114c5810b0601b411449a3968a268c474498792e20e9c4c3460f8aae183a4e4cf5916a926ce20b8b7093472b545aa8a8d07ee2d02477c09b1e49237e11f85b2919f1aa40e748b79f0e425c59e47bd921e04045d0471da1b2365c74943d18b1e446a090c121158604841e884ad0c2a46f48568bfc8b83452481243d182422acc090919d095e0f44090919e87a304843de86150e3a26cc5fe85c111be22dc06084a717de29cc19583d1150a11cc54843d18c2a17841e888cf13722a941d381be916f17843c4869318ba281c50188bb116e268a38ec1210f7a272438e8a9108e62fbc542471d894e18542f0858b0f122ff4477871d0b822fbc539832b07a2233c55283a7200a41121e8c6150bc2162c3c4871d08e60f4454449c98c2a03048de88ef97fa31742f68a07141611cc5968a0091bf185453e8a7b13fe11cc2c58c5d14f203045f748b7829e400a3dec121116e18543de9075234e3f2c5198c5d08a225223dec1210c2a22dc2f086fd0ea61ef41958a730182317450648b78b12162c54941218242298c8b388b7031e17bc1358ca511be22a645480cd12f1237e25588ee916f0484531826b0bde237c65288ef116e033466848ef8242237c5208a630bde18143bd826b194a03043bc86cb1fc6061c4e489e3139a40dc2c9820311de12bc45490fb1e662dfa477c9d31e6623ba4e6c9e908d2276c2578b0708e627324f1c12111be298c2f786050ef21b2c5ff89e3206e2c4458a812111be298c2f786050ef2) (ReplayFast.packedGroup 6 0x255c4a484a70956417400a894e8d4f228c44f84a717fe185c452464783ba1914090894503ba22842c7915117fe23dc490861912c22d7c4ac46458b1e16fc19e893312722ffc30b84a712750db615f90f0820f17bc30287810df21de4365868d22de3ccc1f18ec10c8a190c16382c50c8e3bf40838f1b06d90fee30b90730117129c5284015831a45440ee81210bda3f9c7a687790efe1e0430b868d0ebe1be447288cb01860f8c76086a7127e14dc02883fb01160052465c8cb094e2332472c6190c2e26e454c8b5f11c916fe2f08b9b0b7e16f469248f78b1e2cca3bdc77b0bc224ac52248ed8bc2288475a8ca90c09239657384a715bd21065578a588fc723b445a47bd8b22163c4d2478b819a1dc662e85bd0b9232923a5c50b16d11c862828aa4837306e461246c78c26461235ec6151fc11a862f386bc8abf26ac539451386221c82157c2af20350c862f3855e860304c478442b5813634ca144c0690569077647b81dd0c0606042f0832105122b5c180893d0d42250c363864917fe2ff475c874b0b7e40940608c630a251b1e30c895e8d43180c16d89270d42252c4a884691f96252419586c68d432b5c2f786050ef21a844c18bfe8d43178483b8978860306044c4894d08d22ffc4bb86190c2a256c5af89908513077447b832105121a840c983010ee23e1c28a477183ba23dc19082890d42064c8b346a1941a077447b832105121a843c58a1b155e2ffa350c78b03ba23dc19082890c0606043b8893519de3bfc3508aef1d511dc635085e918f63aa2350caaf0bc218143bc87710d42129c5098bfc8ee311a451c833d0ee11e2e0c081dd11ee0b6c4938de506420a248a4818103ba23dc16d892714c618546f28bff14191b1e16d905b0bfe41ac220914500fe2cc4208845721de3d1c14e428983021f8c28182891bca2bcc5fe8bff0bd22adc556847308ee413c220835d10de1b1c62791728513060452c87e30a0617842538ae90f162bd45fe861f04da2adc37385a109fe0a223c5c18114b21f8c28184a710822ae478087bd0f160afc8a2907b00fd1f8e16d89271bca2ae48e48bc8864307740c087e315ae2394852832112ba12ac2f08bff0c922b0c4a38a2f12910c8656b90a509560c8487b8c3891cb2b5c4a690a50bde23944ad47e383ba06044a087e312521f7c302877903261b2c7698f01229124a64a087e31252286c53184ab178928566ad8a14978b2f142f78a031e5628125e2caaf17f924a60ee89290fc624d43b74aaf8b1e28ea190c4a506412506494818103ba296485284ab0ede24d46f28af315ea2ffc13688d1230e2a6a49ac5a10b4e121487249299dd60772493c1eb185a388248fd151125923de4a0818111ee2a1448f914922a224a448e85ef08d2249c2538924923f2f1449e48f7928206043f18a85126a2abc8a8891f11ee247249ac181150a1f8c60b893511ee24ca60bc181150a25045e2c9a715b306444984aaf83022a148a48940928709ac1368942924f45445fe8617124d25060c089410bde2ae24a0c99314b22a1455789ee91c72adc5fe47e3a14a07720d6c1ad0fc5077647181dd12822b648a489a095b3163c5b948e383ba06045e843d18302140a0eec94103022b6447181dd07a23d043bb8e450ef21ce4370911b1bca275c78084a703f61ef461783e922461baa5c8c1ab19ee0ee25afd0d9008229ca56cc9410302238c25581dd83ba0f461e88b91212a2b620eecf410ef21b2c88d8f0103ba243a471c8e303022d7c8ba80390a8d2e4656b911a96bf17ac309898b9bca2ff24a0c94114d11196259846492f3262c2348978932f1eac2b04941932e2502583ca0d059e28724d8ca3b14c617848be499787a228ea4a0c18114b124c61808e4717f924ae25389b091c706042f088e312563ba44984843984e210a471cb07132e0ed40c088e3060240543bc894091c70ed418088e317fe27024cbcb070302297455e8f5b13e5250630291511d6924c6498899722a2250220fc22b083d2c1e88d818115092ac612583068fdf45fc3f74aa988823082548c6051e82418a50bc52b0736149a223c0cd1c65012685f804886ff111c01585dd06fe11924f0c59313f527568de8ac293630ab46c88a5088e317fc3c7434b8b162f7a156c9a70b2628ea0edc1b1172106060c089d5055a076c54f8ac3237a11a488d8ab315962a7c23691af13c22a320edc181055a076c8ed8b9283b717bc15681db0c0a1de43658e3321f6453a0edc181136245b44d8893d055a298c1a585ef13aa12947bf912514be06c40ed8a6908e2278443649b1855a26c450b4a4f82be13aa50bd1c9122927860af91a521d90d2e0c0834a936317bc6aa49a3899641aa438c0cd18b91cc6066873121f50ab66fb867b07360ab2350cd5b142d0ab61568181151a11b454f42ad830222dc2f786050ef21b843018df70aca19ec0c08e9f1b1a13e443889a321b2129413d86a11eae07448e082ad1cbd268e43885ef0c0a1de4365818110e640dc4b6c9dd21f622e2439c97b21f622aa438d16d030325b41a889b10cf612ac52789a308ee060429585d909f613f44f08872830312ac4b683510cf6293c4d884a7134611dc55489d513ee21c41a8867b0a562c1c2ed84fb09fa06040008d7c90e344444384a4f8bde25b41a886050ef21b2c54885ef06a2129c33d8a63149e))))) (q (q (q (ReplayFast.packedGroup 6 0x492326c1eb1ed1191612889a683230644781892c832306440cb893c8b23164449643ad875a216c0c988648b83040452945bf820243e21d9c3b3068e42422c1c5e319e90d86257836108ad15462778f1c883316440cb8ba887ab141424b43d1978626cc5a943af9aae45ca1d6c19710b90de67e38a6286eb38b42bf42f7875e00aa162cef106090a4e1bc8374845b32440dfc0291e5d05ce2c88fb4829b04045ae4147a2ae09042a840cb837e0f4409080cb02e605340a39167030e089c2f786050ef21b2c8a884af12d905ce0a385ef0c0a1de43708173029a1e7c06683d1037e08b48e984af1cbd08b62578b1282e705341e89151024215a40a39167032606342f786050ef21b842f788e111b238fc1608edd1b0219320a6c1470bde0f4430287810ef206fc09085e3029a231c25481731aee29420b9c6f90a16164451489a703d612b417b8a54829b0f440a381bf118e17bc30287790dc228a450e84a9233a39aa0a3c3d1141a45440658121037e051c469814d17d6061c1ea8227136e185c4388172844f07ac2a380810e42019c82b9067231e346c83d83ad0b0505ce8a884af136905361e8915111a606fc09089bd22162afc7f387790d961cac0cc8172828f28340df8147215a2acc2348172828f234c16281bf044e3292065c3d1024206fc0658147045a05348b381870a1e1bea0a6c3d10242032c0a3822d0bde0f4430287770daa09ac14991510f021be472287790d9604840df91672386061c287841913961f3c73f90a71f5e0534360450f83d637242a3872100ce020482b90671af6084a20cd151117108b653485ef0c0a1e0437c87771c8a142c20c8a29214e3ebc12685951b923bbc677822c883317bc30287790c2640544d34147959606fc1e880cb141a45444698a8102423d043bc87810d961be44de8147044f03340b9c4af153d051e140828501ff09a40c3827c81970f44090841903ea143c06585ef04d6459c3cf860503261de43bb87810dc2391436a86f90b7e03fc8e98b030bde0a4c8538faf0d8239fc75080a5044e0ff40a387f71ca503fe2f786050ef21ddc36a879f15a22cac37086cb0f8e09ac2f78569059e44f43b58a47052205cc07f8d230d6516fe1e885ef0c0a1e0437c87790dc2459c0c388e11fb22362065c50f01963d0456540cb8b7e234c53a80cb159516fe1e88a808a1f0f440df8eb50c0a1de43708a0d0a1e12a450e8e6b233a231a287c4a90b8110661e884190c0a1de43c086cb0dc21be42df91510c8a1e7c4e588b921f6474c28789c28c8b270445889af0e3a26b22dfc3d1083218143bc86e1037e283425485c1143a39ac5d885be85ef053c17b82f904ee3ef22e0c8bd14590bae0f582ea883317ac2f786451d690f460df84af0832471c3c583d10832162430185c08833143c353878b08322b0c2f79167190a064c454441988321ef41e887e30bde467a3f1c3d10c0a47043bc8e5f0d963b4c0c98873233d106620c81bf095a2c523dec2db124d1e2e1e890728ef713fc2d0915706fa09047cc46a78a1e1a9a37dc6451ff6459a353c3d10d4e454458d914917d6408c23489248d4f269c1e881bf0b22469c2f78bfd0c2e12a451f46478b22269a322d151138116fe2f187131ade284c0cb89c48b271bec7af4511882a33dc63644198832143e25781be88330f447a087790d96467c83991c310e50f5625481be87a312b40df43a583d644042d282ea8747009c08841bf837e00540c39167002a061c7c38bea86db210449841bf837e28ea163c4a713090b161369192837f163c00a81871261005600a80c303022d92065c7790f021b2c37086f90e39030e1e8836d0b2616fc322850f002a06042f080c316be2ae457a86191c4d030e28780150302144406580c313dd032e28880150302053c5db40c380ee178481780c10196030c55c8077176e20f441f84a714e62e8419586171b2206fc1ea8fd71d4a0e941d18419058e0b147f1818b1de91916287859306da00540c08645150a2d7c4eb8ab91a9a2bd2322c015030223447d687810df21de437088d10fc62d7c7ec88d68b7f060400a8a588b2712ac1b6c36d07a30774090436d87a20db40c080150b2616fc87b84a5156e18145fe87790c2e1b2c5268aa721f62dda2dfd11b171a1e2c52e459391a22ffc30b84a511f90db62c9836d07a300541e8436d802a060428885bf10822e2455c80cd1e622bd4252836c8b7f00540c089ee8a2300540c0890e86db0db48ba85db003a2e42287c1dd0302005458f43fb8d4a289a1dac33d08a50db68ba878d082a006409f913e84fb10547658dc883330334142851119bd005613e8199002a077409083b50bde18143bc87810d961be48e183fb0a1e37241268f8f06da0bca287c9a50f7a2b621fdc1810bc2210450a43b594063e1c8a4433188fe118a13ec199002a077453d85ef144635ac8e141998b1e00542df833d1262446c8a481dd02420604301829b033217bc5ff860517f609f42b083fb0ef60b9688582e484fb163c0ee812111da0ed45af8a488333446c0ee81210302180c5089137140a2d7c4fe861917fa4114754410783a2431200ac96f0c8a163c3238beb031a066488d85bf0ee20cf419b83310a1e09f435380150bde2ffc30286170c321ddc36a8293020e227c25384ab1301227e4ba84a512e500560cc81dd0242) (q (ReplayFast.packedGroup 6 0xe2400784d701da1abc38685450e663eec23e8d3f002a02d46f3401181c236bc1c4800f09ae0fb44a280a30022106a070c0e11cc236d2070c0e11b6203b41f6838b0a7e1c7c3c980f319fa358409580e48a7f03846d8879301e634b46b040e181c24622200cdb51b72100429f43dd87860f74461841a8e4b04ac45780e50d2d1c1e231845a801f003c2a5c54b0b270e746dc44bb87860b461e481e118a1003e6da800f09be254209fc3911b6103861c78db8801f3c1c0708daf1b6a152c1c280ed1ac2029c1c88db119fa0fb4007812b0446039434b871f19363fe417782651b4d03963838f0506de004c07140e19b6a152c1c285931b6e253c6b08cfd025e029c1f784d901da1c9407084bb08fe039469f8fbb0cfe1ca44ab40e581da02d44a28111083604fc3918cbb1b5a3c3416880e48e4b029c3a0872512af251420d494f929e34fc09c80f302c5253e6da894f19f9164e2c989519e0e35822c9ccfd1b6a137c053854b070a25144a88d3f016a05046bc8593022125466da894f8a9603b44a48db112970e5c6dc4949a0fa44324a2c3c3079a25124a3c26b22e21f124a2c6a518a103b64a28d6101da3c1c65a40ed81da33f2116cdbd045901ee0518f5d00f525160748cfd01d61e4c65a465d879a1972461c3eb1b65164e6d9847f07d6164c46144b5823a12d46ae46398c723e8a0efc5f71fd2077c319494385be45124a0cb951652299c56489191e722f0a49fcf0b14cd24ee87486c91d5a3c9c197900507d11a8621b80cd0d4124e611c89ce8b8f17942e3493597163202144c41503d643c44078c2d0e42175c15d840b1a56399c144493183d643c44078c2d1bea102c73389ce897307ac07341ad851e44f425c81ac925f17cc1678e028d4f03143e3814b0d4d1d5614187550da21464495c72f161512360e89003091919962b08e188cb3184c80b424f8bea17c456641d3893e44820c5c65907960fd4032809f00f219940a9818b03a6093c72746538ca601ea492c5d90bb602fa474cac910fb032c55c480397fa27845b946c7925e1b1c89c901f13511b1e4ca913913e10c8e1918a348c17187c8048bfc86470c8c5a9860b002a061c8b38a8c8c170c8c5a984af167a11a42568b448a7b3ea4749451189f23ca40f5865b035629e4833905722d614441d24323900612bc29e887d06462d142358b3c8a7b23a45468dd916120c8c5a2860b16aa14f45a585e3166a163c36348e9951a37645848969146a0c8c5a2853d1696182c5aa8193213a12dc2548b40864714f45a5832312d228d4519858f2305200e59a853d1696163c5468969146a470c36985e30646187a3aec4f903d619ec889819b21b11bee2f9828f21821d7229ece5d1c3e2d3c5468969036224944e8860b16aa1bec0cf819d11d21b2436a88d915aa14f42ca8ff1139114f6546860b16aa17cc51a826b0d921b5414782bf1c8a24944e885fb1c3e2d3c40183230a7a18945a884b309f2203c6768f3e91d324ac43e8a8d11d228d237dc92b1c3e2d3c5468969036221f449289d10bf628d43058b5506461bec5a889c911d214f627985f30d9e1b243af8e451fea14f4805843506d2119237dc4f90cf623a436486d511b22b5437d90d8925724944e88e1f169e28d4546826b0c162d5414b8969161242e436b864f0db21b2c37087a10dea09fc7d781870b2a27247ec8ff115a924965468a350c162d54492887d052e25a458482511253063c41a4925946a2a3447486cf0d5a387c4b4818f169e2a344b481b10395182e51a860b1d011cae16d89270c66411c46f8e65060d182e2fb872b15aa182c5848b31052e21f44b48a8d04d60d742ab8b4f1252274449288e98f8e23a2494c1b1206e063c629460b951a0d7430589d1193a155c5a78969124306c40e4460b85de2484491860a92431cac56a835d12422cf4546826b0bee155c5a78969124a43ec47449258bea06c436786c90ebe1b5414782bf0c66249c2ca8f4f16a12486546826b0e562b542fb835d193a25a42ab8b4f036217d40e489d111d2129c68388fd09560afc56e8b4491fb249c3c741c9a06e09440e4472b951a0d7464e8557169e25a451a85f70e5621f46ec8b091b960b0436b86d915161b2c37086f513a223b68ec8ed28e570d7439586cf0d921d7c36a8c5b057e18cc31a859509a63d3c8448b508e573a4c06288e883331cac365819919452396062814b1da123661678c5a90b7216c58f48cd93ca09444c2471d8df21b4c373871c9197067c0ce802a917b087c76d82208d8727647ff8a4289db17ac5fe44258f1a176c0d541078b9a041c27642b581060ad469e43e786a219ea10ac34f0cf613e47be8c0b0106109410a83e6869b11041a6835b0d851c3e3878be685d712a427c8ff103d63ca4390906720ae092c3c6918f05d61ba485848b1830e154a454c5e719d5229676c82cc91473c1438383f9232234ea09dc13b027a3b3a450c1e5043d227e6828eb290e7070c8158eb290e310147f44865880a16da1abc3570a5921762578180909336c41fc8db69027204c2c5884890b7264c12889ee8fc713f43f145498a9234c42a48c3719251f8e33d8a2689fb13f40ce852a8f17390c1f3476b9d0a0eba37dc4a92225121e279848681cf13e4073417582ea07e2359c5af202637e22e1c5e31fed053616184b7029a04042e146a79d4e) (ReplayFast.packedGroup 6 0x34fc6d68f9d1b1600d403483ab0e2e18fc0b78da30f760c5415984cf022501a60348c45014215a403d408f801e32d405680a11b660c4c1f980ed0e121c3438a8545075634ec7dd915b0ad236dc69f8dad00d2311403dc3650cf20c54159862d03e500ce0508db3078600cc1688dae806700cc6da83c3002635841cc845d0073139c5694033878602846d983c7078a314412f8dae8027004c01c8104802700cc01c8db509ba029c0508db307ea003c65a8385002636bc01b8311078a106c39187032209004e09f83850072004c62880331b6a137405380a11b660c4c03d8daf1de61c2c391828680f702846d98313006600e46da84dd014e0fd41e2841b0e461c2c77940798792192a01cccfd014236cc7308daf0066033c6288e43001e32d405680a11b660fd40768385072a028c6d84033828a02846d9803307e636c41f58db5001e0e5401c8daf001e32d42288145014236cc0768cfd01f602b440a816118a100e607d8f9e806705140198039002603946284039806602846d9815503163142019c08f1b7601ec6d68db7026e08c40198233056200e440d8db88073003c65a8db7011e36ec03d8dad026e08c401982330562050469f8117015e33f4096814501da36d400984df01e231443928daf04c236c2019cdb7011e36ec208807b1b5a04b40508db300ca003c65a80ed0cc63dac32f87030caa1a5c0198c5100ce00e403c8117010a34fc1e18141013a08fc6d382f102b2135c26f80571b6a39641cc8db1215e36ba03cc12d014236cc0328f6b0caa197c34b803318a203b471480bd1b6900ce096800f196a03b408e80790066054c0fa8da705de31d2047c08f1b5e08dc6288e61002508de0a280e5011e36bc03d8dad046e36dc0a2800f04c236c4028828b1b6a100c1f0839909c610aa145c0a11b66019405384df22761ca4143c3dd04bd09861c889e2811f023c118c04d19f905861e48008811f02846d9806500f636b40968237001e32d4047815518a2027c1e4915d1ed505561c28e42811f01ec6d6808f026f029c04f8db518a202f66f08db8811f02846d98065025a08dc188800f196a114401b86630e0612ec1a0407b801e32d405e8daf08a236dc0508db301da01ec6dd808f188a314403483c9001202bc69f407b801e32d405e8daf006e36dc0a1807b080633c46d18145014236cc118813718be01a40338d3f04c231443d183c90f0904de0508db31b4615bc6d78da71b720e747888d8b19821ae438c8f8b02c102f6730807b802631446da84df014e36dc0a280a11b66003c65a80e5017a36c40aa8daf078a01ec09b41559b720e6c0824137878a42ba082c013017102f60338c451b76050c0508db3081a02f404e8cf1044608f46d18da708421c9c28987431b5e167c18b83910d310396007838513c502f6050808f028633c41b240b99c863142009c00f196a047400940a39a7619fc38886ae814300bc62883df005e314401c802f010a314203dc7030e462182017c00f196a03b401780a11ac2027c08e807b002636dc1ff80a31a7e127c72d8daf08a233f40568e310012135c1e1889d0bfe29b2051c0a11ac2003c65a811d0172004a050c0a101460e5408240a381422de46d78407001e32d46da8013079a046c69f813908b233f40518db70fce2c8c24f84ad1d1a135487e8fc28147028c1f7813681770c7c2038055017635e473c811081770c7c203805506ce01b40128019017a02ec22f8a07164502866d881551b5e03946da838b014105566d8815519fa003c65a83890266028412cce731b6d05561c28593014104ce6888e8f221d02866d8800f196a03b46da80130146046c69f8cfd02aa02846db84d90265028624f840901423a420aac0ed09ae04cc2728db682670fb44518f8080f7003c65a802f01da027c097811d09b60a2c00981550786039434d8daf0e16443c6d8839500f504161ec807b880e10b2009c00f196a004c0568cfc8027004c5bc807a81a30c6469a846280f736d40098259061a003c65a802f01da01ec1e1828701a219ac33986810e6a04146db84d908f5041618c800f196a074c89a83bb1a7e11fc08288051ac204cc1b88dac850f0964009831900f60f0c01f844b06be0e6c6dc407b9b6a36c41f68013061a003c65a802f00f50966009830d0026003c65a802f1b6a36cc12c8b791b61004e6da8daf071a36d46d780ed001e32d414386570cde028c2288cfb00261972186c385231104de02f800f196a03b405681371986351c111867708b219546898d60831733f4067c12b001e32d4056804d023a027c017806501da2fd45fb8d5d096a19dc786854509ae1954336869b1a26034406783c30792112c6d7803f07320d7c569830d1b6e062c32140e5863200fc1cc8d3681c311fc72d40b9828a003c07d8cfd196a02bc0768f9f1b5e33ec7b0866a806702947c6400f801e33f2008c4ad0029003e019854b001e03843c980f31ac236d40538daf128a004405a8d3f09ae03b47dd867f0e52108a008c0b9016e009c0088db101c236bc1c2838d080100ce007803b193d004600784ab002212b40074011802236cc1f986a518a203846d783c900660c3c1c4800f09ae03b435787090e1a1c043998343019611f2008c6a518a200446da8369001e135c0768cfd01ca21242738d610a7e455469f453f8e0a323a072c0e11b5e))) (q (q (ReplayFast.packedGroup 6 0x41ca076c4f9035606740cf9179076e00aa045c0cb14b100be2578015030e00bc1b68a58805f022c08284f9095e005407680f10646377c0ba893d0956297c7f387790d1a0d440ce88c714aa180c3ed8bef0182049c53485ff20b204746f58a290abe3dd4506829b036200ba093c0f106460414076893d0956377c52f8fe70eee1b547228a55185e16547f88a1d11b2283208ec5ff20b242fc13d82db1261041625780f10646377c52f8fe713621de2078c4ab08e62952076c4ab234203b430b808a81db12bc00a8ed705a6269c51d85e10fb630343bc844117de32446ef85ff146d03962568a5481c7191449e40d38362003a067d1410e0d02f62f381b68173094416488268157219c435818f10bd028e05580a3132629644f7818f22ce2ae2051c0ab0322028c4d380b5a2ce26f2051c0ab016a06440d18267017228a432280a28173454405540b5923e24f2055c2671796068c36380a38536364a047c51506f101ee81e8bc080e3172472a4013802614b429383911891004e2d882cd007a01c41c8801300d6339c58e848521a617742eb8460806b024c2ff91b30909004e038852106920d3c1c88f53002616c41668e810f4e232c0bb808f0b0201ec01a4069a36a3efa01ac1770b020e141cc839100d2028c0c3803514ca459c56340a393ee2f5c88d9065100501a62c08d6300f6404c03480f91c3101a680985b100d203dc70c4069a0262f640348c412252117203dc45d236a01ea047c0710722023c622845c811f01c41a783490026232c3d3817702f214841a883910b620b340c38e81056e1174051808f082212cc2ca8efb0b5e419450084a5014e35b458a40a79f8a459c15640a388ba12cc2ca8efb17b23dc4053824f0145029e5ec8ded1f6e126c21a8bdd16e2121c5d640a39ada2f8a047cded1f6e1dbc24d847913ee2a7203dc26702420a6c5e58de880e316c41668071007a00840358ce7163a44b42ed90d3090901c6009803d219500de2f6824e806b27dc88840139d0216c416680130a4200dc038839121d611741ed83750b5e0a6c01a4071872243ac5ec812108ba0f6c1ba4037802614841a8834f0b620b3474080371ea501a66b2808f1c6e33947738c78806f0e44875801f0b62117488e85d7006e03dc07980b5180e01c42d78069006b00d4007406980d22f62038c3750812201c26690ef013a07944e74069896601a40c38de31f0637fc5058a711b2a2b02034c309057e1e545ed4037872244742eb845d089203a48758399004e007c01e85b1017e074c1ba80691f2e0b4c03d8071006d01ee0a084c1231a02740f18eba80e3009c224911d0bae02fc0e985e90156061c0f085af188201ec3028d650efe1ab4038808f9b9e38ec2998e3480e331040328d83014e01c40478c5503960f1c26f896a811f08d42998b831a2d01c671b8dd119ca347c0388c7880f716bc8098d891c6e37446728d1f1c7631e41f98071862606ca034c39100e216bc0078035006f2f645eb9147153900d688c8e18802716c40098439006e3d4c00f8449059a01a484785ff120a1a8c22f911d0782134c17f83950446384c70883eb02ca342c074803501f501a674085b1059a004c21c803702423d4c0138025003e2aa407480ab070a16bc809912d1892381c6868395172a38542288ccf01e602d46ba812909be3b3407140379ea6009c012801f155216c4009843908920b3489685d3189245a41ca88690b5e03a40078e191c26342c70282350baa0fc42288ccd01e600d605a8d731aa2029c6af40339ba238bc63c8e3903620f2454b401380660dec7cb8449003e3a0401a845f0026134c14d82d321de18da009c449006a117c2598033072a0dec7cb84390156009c00f80250b620b3401e8e810b5e0b4c14d829d225a0bbc0748aa901ee2494009809d048e43bc111803700d2175478a8dd112fe076c551406988d201ec24880691bde1144662407b9afe11446554069814a37ca01bd0130b5e1acc71c8d1f1b1238ec0528065025633fa01ac0250ba644b2019c0251a31004e0488141124a00aa007c03316f200cc4a5800f196a36bc0508db3002636d41e28451071a00d43c58b2e806b003c53940139cc233f46d78033072a3e746c580b9001e32d4056804d014236cc18880370026358403280690c7a19dc01a4069814236cc18883c9001e32d4228803700f60d1405680131ac203b40c680d300d219aa03dc00f196a004c6b086ff00d33c1401acd1104b100ce67e8db1006636dc0078cb5026636bc0038db8806736c40508db306260fcc67e8033011e0dcc03486770e2a0eac2b48c1f08fe19f4376852f2212004c6b0813d006a0ac46d180a300f636b405e8d3f02223f0c00c802720cd02f611782ef0a5e04c415182d50c4216ba03dc4110c5e16e201acdb1014236cc18983f319fa00cc047837300d219dc38a83ab09e6307c33e86ed22120e140078cb5015a01440328bf517ee36ec1b285990a6215ac2cb8f9d1b1600d431e817100f63e6c69f40a3802602f46b0407b80a202846d98065001e32d40568313006a18f40b580131ac204f41f98715075615a460f847f00f636b409a80a3017b31bc1c58db481470bbc16a82a1022501ee1598a8680d302846d98db119fa00cc0479109070a0c4c1f9800f196a02b402880131ac201940768d471a763eec8ad81271b6e) (ReplayFast.packedGroup 6 0x27342c88b6d132604943cb8f6f0d1d0a061778247046626344558963029e24f411180c106123d24134895305023cd4368824d0d263fb4777431985de088c1198319066a268419b8f49096202dc113433792f60c644c28437048e186c119898d1156258c0a7893d044603044968c070b222db44c98f510f490cd6119898d127a088c06088ab12c6401c4a9431985de091c18484a913990c2625481d315ad0bbe49e896304662634455814f044603044af8e930d961bcc17a82c112a5091e49e82230182091c7d3895e848f088c060893d05de266c30a824685df24f44558223018208cc4c68963029e409c092806f1daa03f4177892d03d61e342a382bb04d2061c86342ef844624f44b18233131a22ac0a780c100ee2db44b7861709522612168c4691bb2267a163c22301820bc449e422384460ad64cf893d12a608de16891a90029088e45582c7056a24f4119898d0f96254c11184a7095e29cc6ec8e81130a25bc431814b018a1f1c35386d100de01dc3498749125a08dc07e82ef20d63a641eb84d304ee43bc291822085df185c49e8233131a268473d83cf20e1088e45582b5094e261430b8233131a258c0a7893d12a60b1c2f387cb0bf612bc539860d12de088c4918323082e0bbc4d0830909661d1c56b83138a3a0d32184cf730c463fa2177c2331c022632163c2b5058e0bbc4cf895f1156254c119898d127a239443181010dbe0fdc4b18c0313410bbe11982d112be0ad449e898d08e60c8c5f7801515ae22c2168c4af056b08cc15a90e7133d0ad615a8dd9046625ec184898c856b08cc15a89a112f624f44c682d112c50ad6177897b056a258c8468c9d1326156c4a9899909de17d4455893d046626340a790fb0d961bcc17a82bf21ae2614186c6170d410ad62fb82b518b2218a184c46b10c50bc63e2895285df25ec119898d05ab119c19142d19156053c0668f7b12a50ad64bd823308d62632119c93d0466267c4a982b1a35200420e9d17703a502e62f980b8855b150c31c41b59c1206d2154c44307650a8e27f83d4816f02dc6f34293805e299a145c60106fd0a2679d89d2850f15ec7e142618a0a0a4a119c233127a22ac252898512a6258c25584ad12f625bc1118437049f09643984235819a10dc0808ec920da1e42119c93d046622ac1278235019a091a12cc3350645093e25584ad094a22ac4bd8ad7222e266c27c8985086e03344e6896f02a6257c5c8876503561ef44a98269064e26842f98731066a3294191855d133d091e8388952846b185c252898484070bbc11a80e91a1108061008203206108d6455899f127a031411a4237818a40a211ac79f12a508ce255897a844731dc4c9822313423a5c4cc84ef05de2b5c2fd893d04d639540c381910466186430a895f00ea266a119cc7713263a5c4cc8ad709de25bc2c1897b20e23194640422398ee2b5c4b789930bc61f2430982c9127a08cc2e18431063a1b5c3cc80a5044508ce164861318ee2b5c4b789930bc608d4119897a846b184c2c1423391563f5c81f41078586041a118c5e10c1508be2f790da844709ac7d78e7f1a1e3a841fe812f1041081e5df8ab483bf13cc69c41d9857e0a2449841d782023abc155412d8b42455c88581e503bd01d66e490fd04c901ce1d3858b02023b443c88e93025a1b3c36486d10ece3ab479386931c96122c1f481230b9610f421f81d703b201d4039857107fa3bd20fcc4f9003a0d6c78c91610cf634f4646809b077107de8bf8b3a83b707dc60741d381da1d7202acd9900aa2ca481a8a6680ab2ca46cc86170c32172430a8bad16022f7453384a905f225043798b5f0d963f42013c4a70882009c82480d500aa175c5f0911c80ab009c05f85df231a044c22e809900a906de0c982511072233a0d9c3370b1e064c28d91c2832f2f8c1618b2881870f0c06140df983a037c61f4165a0f229ac0b28a2b1a42287a0c6c0cd0b8d062e2cb88f10f3a3eba0bac1b1158905c648b8901074e23ca0b7c883113105ae866852682cb298c2cb8a6a82c30adc15d8279227d056656d8afe82ab2dbc5ba8b0f0b2e17c44134153820224ea0a2d137126624740cb894c81570eb4055413f8d8e3672094c2070505049e2d19100820b28340d8893c81e3180c7558180805f028450e810514a2231c506893d020200bc15f80f0805f028450e82710252049c0178a45020a294421b8489055212cc37187c10db2316c52f40f1824e1dbc078412994c6028450e802f148a041452884370bc204a4463810120c218143bc8739065e15b44b38a0c8253049c017810514a2185c5fe87df20e5049e0828a510c2e29a4094812714c61634276412781160284094802f148a11b41918135056a0e84093412994d224f404580a1143a00bc522846d06462834596914314bd049e53480a1143a0414528802f148a231c080832f0e7e1b9c5dd40a1820a022c3ed812714c613e409481ab19ee196c2ca80a114d214443b2832508c6175c2328f14814304a4045812714c61d7449e819d09f206ac301910b14be07e450681b101421ef414d412981e2049c53187db025204de3b78b7f05c60b8404e41359e860602094ca690bd603c40828a510c2e2ff425682ac824f00bc8398569024215a408284ad224a3c7c0178a4514a210dc30b85e10f0e3ab482f84ed14d1041625280f1805e)) (q (ReplayFast.packedGroup 6 0x12bc21740f3895e03cc255919b08b903ce2208c4f095e021412680bf14e6129c020811d01e603dc72e87ab08ba11842eb85ff0652473c7c1830502422f6443f8b4902a90476231908308b9010625384af0082039e0148164808302fc5398441189e01040f484c9094e12ac2578aa906ee0aa411e8b2d0cf6047416881e50422039c07a8a89060d08f605f84ab095e0ddc5398441189e01040f484c9210a0e7c001899683d300848bb83ac8083371405f84a7095e110402081651841010605f8a730992056402081871cba030422084ab094e12bc1bb9085073e03cc1ce85b10f56118400785d70bd217fc7a482e703d221fc23a820683d318143bc86cb03070a141494041817e397453980d5088212ac62784af0cf601048df9173099207a4554827b213e0ddc8428561073d056605f80f714e502fe0ac84ab08aa02fc0c1823d202239bc6a4423d81f60e6c491418382b2371205fc4411fd6129c05f8347095e39f422e911f0756118c1bd905903ca16dc2bf41658a0e05920acc159017e0d1c1a88441189e12bc25384550306086e01083ac830705ec8b981e9215200ac86e839482b30d440018fb3017e12ac1a3832b0882313c2578159094e0c1412d817b06da005486c8c61030a1eac10d415982b612bc12f80bf068e0d442208c4f094e11540bd91bf02b105ee0d3817b02cb07a41d54159914243646ed809d022600ac1bd90dd08c102fe1a88441189e12bc0b2801502b2000c7ea8fb3017e129c4278315004a12ac8b981d10306355c5a685ff047a0a2480984bc84372f640bac1f1047902fe0ac8003095e059400a80bf068e0d441958441189e416c833905703a2079c3d58c1b00562f6442b8bcf0b5e404c2b084f11ba205d44ce4159817e0d1c2208c4f0436471425384af1ffa086c0b280bf06a20cac2208c4f075e00542f485fb0bfe18040ac8bd88437059410d831587ca289a10dc441189e12bc8b981e3010a44520b2c0bf068e0d442208c4f02ca38ac833416586a211046278df10bf617a425784a708f2061c1a88fb304363f5418a41599faa3ecc43f829b02ca37ec4c38b670e1e056218ac6010bf62f642ff8351065612ac121c551047b2aec5dc8ba317a624bc57b421b88f2262a05fc3510882313c05f85ff1be212bc05f8441002a0c541bd838f193a213c12f8ff3047a090c10d4315817e17fc41742ed8056415c8a640bf868e0e4459b83b908aa110462784af237e45cc18a8c3504860bb40f380bf00550ee61c8835108ba129c2558b370882313c26a88ef034e383c0bc43b387f6006c1d74119823205c21d6c1a7237d0bde03682f68757160479b8584832306444f7439992ca22b40a7898e872b0e4488e438390ee21621bcc4fb21790dc65948bc31eea24620b9c4ef02e50db65bf85ff1a5601a42d482fe8477180411d436380060a720bcc17902ee3f2474e43458482386c10c41cf90863f92064c0c906d9000e09280030bf218242ad8370836b0d8c0228220820b064c3a640c7857e0b1a055cc7108bd000e1b880031d0217ec1cb882e800b041452f400386f2397414b80db018e0dc47408c770bf63b846c3839d072e000c1ca8005034602ac44d8cad195e32cc6418c7d1b3e2522002c00303ea06d41a28005039e06c4469437986e23a041cb8378866f163c55c41cf921623140c98c3b0d52073c1268336800b30cc61880050a9102ae0d18c33070630c42a48d9f01550e5661e845c838b071474d8c04818f397414b80c1072a397414b80c70bf60dc4740838f105d0e5653980c6871b0f94539438b888a1ba21bfc44114e611847c4845e86f3397414b8e6508b9032606480db1bfa0dce220845e86e3397414b805a86db20bc06d43658326163c19e875486bf064c047434f89fe1504231857e869b17d43ac8ff50a7210d436e4345997a000c65c8005196d096e82d825a8687009400c85091e7d0d0624b90be866f088401e8ca0866b0e3c230430b8cb629d2073c4b901ce35041858f1306050c6650480cd11a10c26253890085e309ac84e82c91056071c37d42ef8c3e3c74369916285d726ec06589be85a313e449c80e6858f09ac76387c4857313bc20c42b589de470c0c98c2885030334123c193050a1a7c49586d0846f14443de82ea8467163c5194223830e2172101c4f92265049615a80b71bb2254c076892d1156088c49e8233131a218c06d86a700ee12bc4b740ed816e22ac119898d01da052c4318dd90569047e11b893c81db24f411180c105e202dc1118233131a03b44bd82d101b503b607684af0da61b4405b893d0bce00544cf811f15ae187c30986190c2a26844af87bd1335047e05b8223018222ac119898d0d26047c07e87490372129c191898513d2040473d84e112be3f344d040ed844603044558233131a1b44349811f01fa04943a486c91d5a02dc257896f040603b41e583cf09c2129c4c28101096e12044af905f134103b60c38ea50da624f42f387cb0c3e36442a98615130a257c076899a8407088c0238187127a2b5c0d385531d3a257a05bc8ab0466263411180c112c6053c12382ef0406266c720911705023b5409280fd00de0b1c36586f305f20bd412682bf04420ae425780b6850324f411180c10d1e3a941784203848e186c49e89630406218c119898d1156053c11180c10f960c642648281125a) (ReplayFast.packedGroup 6 0x1a74036868f0fca3a9487d406d80c2019402f806c817f024c02c806b00c201943d687b50f620cbc39f86951f61025604a883701271efc05f809300c2019402f832f0e7e1a5434e87d8817f12ac40e40958f7e01ac02c884d00c2019402f8095105a20041f1814f0d161f447568435091612cc2fd845e812b0184032809507c61a2c75686eb012720a402cc05901261f74049884d00d612943d487d314aa0f8c0a786930dee1a1c86b409380d6018402f80930fe202fc25387fb0d3a03346ea40bf812602fc42680c500d6018403283e3029e1a4c37b82f5057e3b3c24a849319aa34ba05fc4a50fe2024c030805f01921b44349869d017d032625290fb017d03163f8809300b201ac40080c5094a20ea062c3e30d1e3a9487d84a7103d024e02c87c3109a17dc2658e7880b301ac3ff80590126184c03080630f7e0f8c34586951e4e0aac254881101561fdc0e9883e8157178c484405980d601640498613015612a40e984a5101220c42c785e300ca017c37e871b07a60cf405fc4a7170102ae05584a515e102ae030806305561b9434987d900c2017c3df869d094e2072049c0950952211c04984a5106d024e30988110f7e162c032806307c61a4434a87670125025603587fe812715dc2dd861e80db0cbc39b869c80d7000c4264059894a1ff2022c06b00da024c04a85b4806723cc587814f16c1009e25584328047007c05580230bfe03241bf4023888217fc0118059006602ac25380bf03ee007c0138341008902fe74285071b8d011613d82a31f6d009e0228023006607dc2ff801f088212bc1b0876b22ee009a055c059008a008c01981f7003e1684406825719de00ac25780d121d501660228033004607dc00f80ab0b4220346778aa900b102ae00f8023006607dc0559059008a17fc22084af14e61dac1a0827a815713fc24b4045895e011401e81e111790116011836d006b005c0f4403380461ef425784a7004607ac2ff8b7f124e3c941718e6d1df2033c21240298046000c01984af16fe129c01481eb124e39b47924029804612bc25380e7000604b400f8dc5218634240fc8027804e00d2011c4410052000c257803309a6008c2ff81f3139e3e3c44f40238052327400185ff0046371418980448047008c022c04514e5008e00f84af0bfe00cc26884a71a0e11040118ff2808b00a473a80f7008100ce2ff8372805300a40908067015500a642780ab00ce12ac2578029049a438c02a4029806602ac01484a7008a17fc22080bf08be134c17f82e103c601a205fc01d1dda2aa2033c5ff20d60b6c265905b1a0e0bfa022c0ab006600a4257808500ce00740228aa8805317fc00f8441003600a4821827706c2129c8e740ab8bfe007c22081f301563e7410f40ab895e1a941c64053895e273a01ac02b04f61ad484340338956007c2578433088217fc257801f006a129c82a803300320454255803b053a0f446a78e0d199205c4029816e806b2ce401a4033853a00ca034d06707460aea019c035095e12ac2ff801f08822cc42538e6320aa01a41e88433010a353c70680330232319a034ca4b02c5014e06285c1143d00d600f84ab053e05a41c184af006710cc1e88d70803f412c00f80bf00a601a40658bd9006a0d447d98353068e0cac25784ab094e0614019818701aa00ac0b281790e96090a019c4a70956014c03480cb003e00d41a88033095e03645af80aa81b306145ec8fb3065631840ba40d5804a00d41a88353034d007e05f801f006a0d4c1a384af088217fc3b5802b06da01a40658053120a4144257874b0bfe02fc5ec84ef006a0d1c1a8832b004a0d0c18a81871e3902fe01a835306a2086a055d0130b5e0a743324069894e02fc00f8069095600d41a98347095e110405581eb1722419c2e982d91ea902ae05f84ab006a0d4401980ab111e21bc44b887511160fdc42a40ab806a0d4403484ab00a60d4c1a384af015605ec00a40bf803e01a42558053006a0d4401984af120a1ef457480d5017e02ae5dc8911029602aa05fc0d5156e02fa06ac8951102238a05fcbfd08ee275a055ca5b12222e8c57b80ab1da101a601a80690bfe11041c8846080d300d41a88bcd00a612bc6f288e3179d007e2558069019601a4029803506a20cac0198bd9017e185c00f84a7111902fe2578c6103e22f6200fc617003e129c529401f8c2e12bc01a835118c200cc14f8353068e0cac05f801f159102fe0628308803f185430c84ef0f8a2fa436786cb003e1d4c3798519030e2ca45808bdd20ae09f2034c053006600d41a88fb306a60d1c257806914b63184590889515762ee40a8826b1d062bdc0558ec51d720afc30b917b174502ae062891080d32edc23b889280a700cc020c0031a11007e00f80d8806b00cc3c98a72806712bc2208c4f017e29cc2538041023a00cc6158035155213f40298fdb1941014e3528220806b0ddc1bc81bf1f9d00ce079837d06f60ddc2208c4f095e021405f8a73094e010408e80d500a602ac00188df02b200cc0348813006a1fb45d58bfc80d3005403488cb175641944c5403397b20554554806909fa404c2b08033133d05563e680d30fe902ae2208c4f095e021405f805302aa03cc1be837714e6129c020811d01aa048410885fb18ee08b40558dc505da0eca108c29b17b22d244b880d3152d0556079837b0956)))) (q (q (q (ReplayFast.packedGroup 6 0x24140238069001206047ac8ed722c211e40c3809b012a413c4524047801206042ff82d319d2110474280470096115a04dc9f70c06047451840958302061c04a40698012060485285ff05b618cc8238b3120b6241430182871d323a742ee82790962012c14e8ed718410026034806700121dec242836c80d317fc07c80cb120a01a43108009070a027c30b8133003e17fc04d878f05be24143108385013e185c54e8c8b211e027204dc09b120a0b7403f88df19ae032c55b8621070a027c30b8169003e2a747518dd3235208620b4d02d17f903e60348009211e1a8a034c009232e241403480cb05be17f43108009070a027c30b80f9026740b40998cd081f321ec065904f120a18841c2809f0c2e007c83a85ef17fa209404e4069a28a17f431980691b8616b2034d02d120a18840048385013e185c3018bff11d10026482806902d2002416d89270bfe341c8d940098012032c0b486031dd6008c5a1400982da44bc301800901f20a720b6c06902d244bc0b8816d02de16cc2078175095e05e4183862b06ba336418d900f036905e600482fb08e105d67ce801482df169c0b4894302e2370c04e416d82e205bc40c816c82e308fc558416f880a01a4242809c82db180c21984af01962d0a0b4c169019624144878ba1005e429457a85ff095608d45c441698196180c5a185ff026711040998165895e0052034c16502d2413c482816d0b4205bc16d91ab1aa6131c034416f920a032c0b685a1173e0594816816902de05d40b88bff14dd05d65ff8ac282e3178437e87670c3e1b9c0ea84c3054d05be3018bff05d505b6775816882cb05a4775816902ca221482782db2356416c8834165819624142d08b9f02ca1fac4128bfe82cb16840b4904f095a005477b8169110a17f40b284ad20fe00520b2c16521dd05a6897816d05b6051c065890515d20d74301816923622d0a0b6c35d0bfa032c48286330b422e7c405904f02d2209417f416988e646da0b2c4c71a55052e0a5893682b305641cc4163800e390c3f1415997b2081c0d88a83029e23520aac4f922f207ac0418ee30f7104567d78e7f07fa0b2413586f90da6193c17982f51fc63a84052812f0229054681b8c7f1ec9052e44389fe808f011c81c414186b2060209ec9f7023904e60d1801482673a147918eb108ad047611885bd0b923c3a088c5ff20d6413416d89a31a0e134c034c111200201a2039c473170100a60148072823700a420f400b8052002a08cc0291de90456014882081ff00a46b440f38052199a06cc0290c790356014866881a300a47b540c98052394a063c33d0326163c1b285cd0b9e14647d083b4818b3c9c7568101091a0fa2061ce09068902ee26d8d66815f205c595402d80822ebc05d8ba1130a2aac0578b17052e183c0168ba4815f02bc5bd8baf14a22aac05d8ba10bee387c5d289850bea06c40e489e501862bb447f8d07019a031c47e40c39b961b5c36c86cb0dc21bd447640af955602ec5d08baf14a217dc62c8b171c3e26145d281b1039202ba05dca5101762e7404f8aab130a06cc2568b5a817702ec5bd8467013d02fe4668b168177294404f8aab130a06cc2578b5a815f008c4f2409f975e01f45d6809f064502b61a686c8813f027c8468ba0813f027c5d38589213229441af8984813f027c05640718c3601c2056ca51174a13bc2fb898503262aac13591c303623954364861b0699027e2ad854e811b01dc7bc407d81962e8401dc03b095a12bc5ce846916f501e623480cd0449016e0658ba0807706040c38a5122ce2aaa01cc0cd058d00b643980d2803309c4600400980ae462401d8e05199a002470b80191c1604cc68540198012385c02b803b005a00648c48f9d00b6390c7028ccd08a203a463480391a16344433b87150cda340c6a88139022202ec23f8e1107920c441fa83a880733814666845118d235cc0be812f09b6192c03e80790786030c0fa8e1108c6184425389de8013015c01d80191c8600e4004408987120c8a01ccccd18d205f408d813d01123542004c02900ae00ec66691891c0a3e746ce802d003a005c00d805b01d200247058dfd1552342c294808d009a02b42288cfb11ea003c473866b02da0cb431d400980ae00ec66691891c0a00b400c8e4318d20c3c05f8e13007235cc04f80091aa205040888d7908fe38441f983c90ca60ea2004ce4318d2016c02b91891c0a00ec66680bf1c2600e46b98f9d01d202bc22883890c22002406188ea807300e42578d26817f46247028387064502de2d78ddd049612e447740a78a4e472c2b24095814e2a72049cbd9157625545078fdf14ed01b6796818080d3044c088801900d101ae1958a5680cb461c07f8e2280c7089c287406183a61d9202fd06f1f4a0b32014c02900be3eb43f8405f80be00a4065883e80bf1de4365868d0fb21fc4014806100be3f8c0c38181095e1efc34e881c80b307ac11b82d0805301ac3ff805900521f3a02cc05900d602da02cc059031e1f6202cc2510f7e018402f806304121afc34983e300ca1a7402c87e909561f82032c7bf04a2017c03182090d7e1a4c1f186bb1d5a01840328a55094a1f5c19784ab0fa90166135805f00c609440c781ba8053213404a802901260164035806100ca017c03687d70fa61ea452a87d5086e053c3e8406d817e016440e806100be) (ReplayFast.packedGroup 6 0x61c0458140823b13fc12081bd0b4a160204dc04b0116032c53f809b0b2a0ba40bd409b8c02008427f85810482012c008837d0aa9022e0108001028e12bc80e8ca7094e0d3a036c5df19ee06ac19281ab03d6128202fc139009701b408a40218042045400f804b00be41940458021095e06040c389f70239017e0458021022a12bc02f81808043180c149808b02e205a40108187013500867bf802080db13dc02f806c82d3012c0b88a910ef21b2c0be802f08d205a208ecbfd023a29920bec04b15221dfc3af81250baa2a7c5c98f4f171d05c625684a5011606040c381710096180c5d58b73052605c4025834b046105c67a087790d96022c2568181030e12ac0be8171223505f67b6911a82e3180c0c184470525022e0458139095e032c0be911b02e105f6816808b811605f406581708117012c0658bcd1e821de4045817d019624340658b8714c61b2c87d8dd3194505f600f80108117032c7a087790c062ae414980cb0d9646e404584af16c905ee0658bd082f33e4c10c417583d601ec7b441079c8a041a0b8c00117a105be22e839309d505b64bb8001159e17ac5c28fe722861dfc3bb916715c21d7c36a86c311e23adc0ec8bb482d3462c483414182822af20a2c14516da40c20a2c2051eea1a3c3498ea50dee0a1410082f8828703343c8413b934e03344ee41379cea000c09b813b17d904de64e90ed073a138c438841c81b303643844121894a00b208fc8a920e2051208acf9d004103b681b8124804300440c080211846475c1ab4021864600440c084ad00410326254802c817f129c01640b7814a0322045cb8921f6243a008c08b01960c8c00880b7002a061c2399167155902de0088323095e0082008c011030e12ac04580cb064611b48b38a9a816345dc05b814300fb1edc04e4079855a4032039c6130bce01ca02dc26b05921b3201dc0510a7100b603e8bad1556016c528803b04d600b430988ff230e12ac5bd403b80f202c401d80bf162e00b45288aab13ca24a4092407980fa2eb402d84ad03f6016c03c84ab1c3e2aac5bd802d14a223fc0768ba5019a06c44a340b180fa2eb2050c339064501e601d8b1680e702c408a405b807601cc5ce8b1714a223fc576814f00f22eb42348b7b0142061c42e805a814309b47ca86cc80f32944576826d00762c5c47f814f0bce2c640168a8f058604dc64c86f30d9a030406686e1030e2dec8628a7303a207f425789e503f60d6c8b94073973a01cc0168aab00e623fc01d85f3162e2944092814f059209ac51286cd0362064c5d28e1f174101ce555803b11fe2eb40058073014100ee001803b00b62eb201dc00300762eb2039c26b00e601e45bd40f3829e40ca055c5e30b1e02ac72b8c811d16193c2e68fb880f7141c01281ed04ee01ec0cd8fc88017032c58f800b000212bc0058001004604e2005c0cb17a2002c16481210bde181417487950eee1e0436a86f905e608ac1fe82c90ad21b0409780a50b3e0356377874301aa03cc027828c801708bc06582c90bde047c41e890f0c0a0ba43ca81b10eee166c35886d5025e052400590b9051a3c3413a8d3a82c7029409780c882b70c6454d4141a2ce297209fcbc90b2e2f4209ec1e50472087209bc2c306390456389861f0f320452075c04500b102c62f1861f0da61c4c3cc86d70be213bc3288faf0f8a0b24429831d0cb202c42ce859b01d603fa099c6ab15f103e68598a5480e7088c8b340178e3a352a000c04b01f2032c5c480f90002005c065802f0c0601cc14d80fb11a2242c46e88a70a9a06c40e480d311ae22d40e181c102fe105207dc469019a2ab47e98bb281f3005c03980f1019f061c30182930137459c8cf4073802e17fc04d84f70096168440690970efa01cc0179153063e03e40f690cf0282061c06740f98136012c2ff909700e603e427b8049002e0004301829b196207bc73780fb08dd03e602585a101363fc4039802f002e051c067818702c5033e30191671111026e00b809b00420d7204dc77b009501ee13b8c4680e74074166402188da01ca00bc4ad005e01ec00a804b0136008400b91770351026e02581370135027e171809c813701ec04d8b7f0986005425285ff019e39f4646409b802a061c09e4095830e024e7698e5f050901ee03d860305620a4a03dc87d012601ec01740938002012c17280f1030e459c017407b8002012c17280f1030e01ec36987811fce2afa03dd1771da60a1413f88c904d2018611b806080d33f1408e404b80020482004c0091045011e004905280630c8430d82b480134294004803100460442018c2db085212c2004c0090f82413c0ed401385262c048a589188013011c0018009002600c416d81c3000231845ec8093001e00d60d8812480630004181804b0bfe00d4018404b834604fa009c003008e1582004c2fd00fe0bf41b1815b04b641ea000c04b00ce0024000801300d22cb40b18c4a80d3019c0048001002646fc2ff80690bb207cc10c825d00f61e3a009c067001200040ce819f0b623e741668013072e121428f90eb04f6421c015407b85be0b7487782ff052a1172034c60321020602000c001095a12bc45b8009000201a42568905009611e47be84af153a01ec2348b4680d30444025c009008f45dc1b64001808e17fc000829523290006034804b00024392025c76f008f)) (q (ReplayFast.packedGroup 6 0x40404540938366005409280bd052501f64548451044901ce01881be80970b5402f402f823a05c400a80730525006e1d385e70c2a36443c487871d4a1cf43b185710aea172c2e681d11c9609fc07e818705763d9c59f400d801a006c27184e902de08da00dc105024200bc11b84ad00fa12ac04980970432074404c80e1003619ec3be83491d11006e0828121095a089c02581bf004213cc30b80e10336006c2b9816d0ece31aa04bc09300fa46fc2558121005e12b411390ef013a237c04b801b02c90276082807d01260484017823709f219ec08984c707b6302a00dc021040e066c1d38cdd07f6006c01280dc812700bc082807d237e024c2568c6d045a042404e9173231e006c2ed80a6813b041403e91bf005e024c1168c6d02120c140f380a70bb64344527829c81270574636809d03c6058203ec02f020a12b4113809901c2024c25580db00fa03ac0cd829d199d01f60498099020a0a4c01784ad044e01f4275801501620a740fd82c480fb08dc25580db005e0574732807d0241024e04c8105052600bc256822702be293c255812101260054058c18704d60a0c0e982d10162350418340938966048408284ad005e03840df80eb01860084103819b02ca121c1d384371b9a024c0d8814083a7066c01081bf0d9e1d9c0ef8164813302640af90ec813317fc0178237095a1cac2618098805f13041188237084e12b452781d3005e02620e9c239046e109c08284ad0b5e08f427d8121040a074a11ec4270a5639341a48413040a048211cc237020a13e411c8231142d08e6262840906e908c611b8427046108de2b2800c8463293c7a941e59196029a089c105095a0264070877d1d12098422e407d820a12b404c80e1044e044c03e819b040e325c671848319b901f6022807c81c316bc12282d08133089c09084ab0bfe1214318863504960b7c7248113149e0a7406d8c891996120c663840b043d003608284ad044e003409085ff0132079431a90470c620b7c08980e108160c9c74441e58986003204cc4c3020a12ac2ff804909f218d431882dd0b660a54624400d820a12b41138231095603ac168812103ca003412288650afa0264208811301c2293c06d40e199b633842418c94801b048421c877d01c20f6c527800c846312b4113819b0b5e12ac0908ce500423c5c1028e39074e0592082c4ad000206a409281bf044e0414149422f830241c2116c09d05ae41a40b042278956000c0e142258bc60bba111c00103260a4a09fc7b3027d087e3f78e88843b0e141b7421b86d60c8a10ac33b0645084623f84b0841311fc26a420788fe0ef2102c47f077d044e23f8112805b128c0164203876200b2085c10b005908061db802c83fb126401641fb897e00b20fcc49300590436086802c8237111401640a98152046a0fbd10b074907ce2f190a080c345dc03041ef8bea3ada093c675024d01e603c89da83db1404145411b87e2046a0f4d177046d07862fa830c82af055c6fe41dd81ea0dfa0edce8504f50766265802c83ab3f6c5af4155a2ee05520b4cb8116263f5c045403380660c740b441d386f6104a0a2c14f028900060008bce82b300040ac40138002004a0e4c00106e100ce0008032832f00040cb4055800201520e1c001127d06fe0008bd8837b000478541bb800239420dac00107a106ce0008f7083530004630419f800229f20cec0011795066e0009012830b000460a4183800241e20c0c001208105fe0008f3a82fb0004427417b8002212a0b8c001165105b60008b5882d30004587416580022dc20adc00116c1051e000891882830004550413f800227b209cc001178504d60008ab4823b00045f1411580022dd207dc001159903c60008b9881cf000458040cf80022b92065c001137d02d600088da813700044aa409580022352049c00112f9022e00088fa80bf00045ca404b895a011e00090e2805f0a74023402180022f7200ac0011591004600089f8801704fc5e34001822a008402f800b011612ac0008011009603ac01780150da61e045484015812a0052045c05f003e0044067801480230084005808b026a017c8bb84af000208dc0c3802f00960042045c04b0c061594010800b005e017c0258df70406061c00080eb00232a443bc86cb0125002e02f80cb0022007c005802f00961e7c3b888d115360cdc07d84ad1525002e065805f0022007c0ad802f0562032c02f8011003e056c005804b1b8600bc0b680fb08d2240a034c3a10429017e01781250116063c034805f0346005402580cb0c0615844878b8917e612b44488e228117017c06589ee80d3017c0d1816480bf049402f818f01160004257916700d1022e025812500be063c8b38a9111a62b2c3bc808b0d9612bc7c282848117049402f818f22ce3f1488d405f80be00540c380b480bf008402580f113ea22e425781871fce04ec7a5404b8096022c02f404b895a012c06580e68117008404d84ff035633dc0258011011645043d5408b895a008404d84a9005a012c0658011003e44042ca808b159e3c5425b8bb68137012c065809b095a039e25785028137008404d80e703ba012c04580cb002213fc3018601088a3a1408e8fab0b2a04e42598f1517a104e630084451e89039e010804b002213fc30180e7023a0df47d5859502723c54259845c8273012c065809b03ba) (ReplayFast.packedGroup 6 0x49400a8029001e0a4c00f805f02fa17fc00684d7028e084487481d90d9218d403686d5057e07bc0df40298526003c00986190bce187c37c87871e4e05c40148011001e0a4c13680130c320b2c0c38fd9002900a6007829304da004c30c82cb1b360052006c01f005a04e43b782bf02ca0484149800f044e003400881470b7e19c427a400d82ca04e4090829302f6003c113800d028e00dc0148020807f096452b4037844e048415085fd0b4222148e884ff057e14f40e8821f0b0d003e00780338012039a007c00f003e008400982930c2a0092007c00f0c2e039c00f801305261ef42f3861f0df2051c0b8806500bd003e090803301ce442c0f580c30ac21ef414d800f02b235cc73889ce8067039c8bb84f900c206ac885917904ee08040f240138026011c0be836c805713e403080530355009e0f18218804b00540e19070803b009c0f58045004a00042f1802f003a0afc6bd803f005616f401b81bf03ee13fc093827904ee0abc2c28b1103da0c7c0408e89035200cc0908168805700fc0128027005e07ac0228001008237244e7804300f61c8482b802b0f1a07dc08681bf09de0a4c0a3801503c2017a020c03f003a35ec15f8025004e00bc0f580010bc6084c79082930bb6018c2c081a90b2a051c77280f101f623dc08a403f803a009c10b8eee803b009c40790f10af201040f582b704ee09e4878880f08160aec01f810b003a020417b401d810a0074744403f83d60adc13c90f1101e102c15d81272262399c10189ce805f00bc01f804880a7080482b40498bb60106777813d04c900fe25781d4805f07ac20a918f2156014a013c02502fe00bc0004025804a112c0138147007e09a42eb85db00920a4c14d91ac804f04740be8293008200840f5805922b2020c0b88595030e009a020c44b052615a40238147037a05c400a9007095a04e201fc061030600ce1498147019a00ca013cebd0029009600f805e80130a4c00f81bd00be00440a38015001205c43e286d10d26009409c8145011a185c0648164804b004403b9071095a06ea004c011001201dc25680928013005400f817d052606f43e28ea5007e00941b68011033e0a4c0048015003e06f43e286c91d5a04e402f811d004e1ebc03482d4804b179c8388d910c26009408e403f802a007c14981bd0222060c1174027819206ca012c1d920d5008e13585f31449007e011801f1f39008e011803f003e12ac25781b4804712bc011801f004d008e01f8023004a088c09240258046007c01f80868047008c539801f2311008e22a801f007e41242958525004600942b284410c023f0485f81da804700fc00f904908aa149429584ab0882008c2b28601182608ec22f90bf19220e0404890f4804b007c82480bf08aa14ac3b4802504ee3a740bb918f2261007e01f80410182007c05f82930bce015c14287c50196063c04d40578c2e00fc00f84af03663a1a020c0bf0c2e29cc00f84af007e0cac5f781b3209600040f881be807f11042fd80411d0229cc19a8e810116158c2208c130082022c5398441062e00fc1b040418082035c02b8041011e03dc73a408f803e022c2fd8041095e110454280c11d02117c2309169071e12ac05f86170662082408f80910abe296409289a71822023a045c0411c3e06e42fd808b08aa0dfa045c1b90bf639740ee80bf0c2e12bc2558433088203a40018a730182117c2309049096631c40ab8dfd06ce14ac2ef82a1030e3b5c134842500461a9404a80f91d722754045909d21c1025630b809514aa298c04b83a7041a1b143428d58812f22fc5118a3d18ae280a04ac2830da21d2475c8e3313aa022c84e834b21fe2d8a045cb0d0b162c9a043c5671b4101de30b8120801305942f380110012028c0928267033a063c0a3808700ee2f941074009824a00440c781b302ca179c04580e7002a051c81b86cf0da61984520824d00123fbc08e408b8022063c0d9855280db18c42d58d2a805b017c0e18293028e0594009818d067a0004016806b80421854019d071002900b60b8829300d600cc09a8095005a021c27c808b0c2e02fc036408b829e00b42f380130c3e1be40ce82f8806701ac01685e70026051c04580bf0c2e31340c3867b07ce0cac0da8033057e025c0a78ec30e8d025e09f815a80673f5c09f8032811700b404384f900db17fc0248098805b004c016861904da22c404181d10c82051c8c3805f020202fa016c06b09f245dc0118211005a45e43ae81ab0402232a016c06b004608442ff84f9016a2bc404b814f023607647db86310c6a00b413482bf0afa3f74041406b8526022c25585ff0242004c04f86171df6187c369806b00da02d406680ce80db13e40368c730eb901ae77d86170c921cb430f86d309f23ae41428269030e01b433d806b019d027e14984f9095617fc0248087013305940a381bd21160042045c293024212ac04e4013835206cc0238293002607440f580e701160264090809d828e054c02f40998bfe0a4c1088099057e076431a4099838614f204bd18d03fa18d408785de8117008c0d94013808e06cc0d480830046004a041c4f902f1004e0d48047220616a42d3817d0366004c073809f124d004e0d481b3030e17fc023808307420a4c00981f90c6a085c4e740139da61b2475682a10bfe022c2598635057e004a045c20b0916))) (q (q (ReplayFast.packedGroup 6 0x2c01a8031024900d6047802b0022008c00584ef0b2e184c2ca80350a660d34364844d0f8900d6277826b0be2188401a85390ec2193c021828e811709247f14043857e018402390f10105008e810800b801603b436786ad024a06c40c781ca801709ac2cb859b0b3a14bc3108595024a06c402182c905e242e401186d70db204bc36586e10dea3f8c1798187031209540458077001620f40518af48017165403c800a8117095412682f10592008c09789470966022c00f813b1171022e04f82a10eba071442282190442034434186b7014e0acc0458d44814f022c6e0409f813e211457e80a3981244f204fc4f91bee19ec0258dd708b9010e297862100c60184023910301d60744041804302ce36940f740799b9243c432d81eb00f2176c8c7409b85ea026c179409d8e7620ac04dc12b016d026632786d90f421bd475f82f502c60bca04bc4ef04d60b242f88023051e1bec09786d70db61b64365875f0dea470c29c82f300a202da035ca5f157e2f1c6438bd4802301ac008402994c600a452c4095802a22ca03dc1eb057500be4698055024a28340c9802f14ea0b0c3b68101019100be506850b1ba6234c02a86210c2600bc0f5807b153e12b47b481991566093407940938002185c0498095014204945068a69059217cc05584ad1475025652c80938126025412c84ad16c9025621b87311571024e0508281024902461288124811f007c034408d9822064203ac07500f1022e0258e42810f2ea451984ef14bd006e5838a688007000c00d402f800600ba000c1370001021600181788107000c05740818002000c0964079800642aa03bc00310b501d60018f7680e721cc000406f9d2e0002036cc9d000101ae303800080d3000c589406780062382032c00305cd018e0018b1e80c3000c593405f80062c9202ec5570001015e2ad800080ab000c54040538006099a025c55d0001012600189c6808f000c4e5404580062caa021c00315a1010663b8000805b005447a4027802a23e2006c027216a0034712800d005a334c52284510736387201bcc571419003601b802700420b5400080030c420b9c08785fb001a0e5c3044037804e0084021800309ae18843c182e7054235ec07482bf004a00dc45d80410d0a2c146948d1d04d22bac15e4041800217ec15f8f3d05aa046c3fc8040806f053c17a8d3119e61bdc01b87491cf5010e013886d08d60082020c11b0f56231c0018043006e34c40208d428087000c6798d010083053c0a5403782623eec0598da88067000c019402d800600b4019c0e905320042016c86d01ee0042013c02714a900ae7408000804f2834000802b1c3e009c01085e50c2617cc01284ad108218a4530831c8057297c0018a29024a00842f28027141a12b451d802b14c6188430981b1005a160c52c402d800613e403c8dbf05ce03ac13186451b55009e0138a0c80571af4090402981423f2a013c2c9004b000c5144021802a230200ec001000617dc03a4015802a2e240018001024a17ec5898a9f148a00745cb81371702053c0a889dd00420afc16086350c66424c5718c2d172600940c38fe30d9e1d7c70f849d171d0096000912b11be009c879402180060004589826b05ea1b3437a81870db244ac0f78b8e803b000c54f826b16260b2400e8ebd2076071c5be401d80062a7c589826b059221e44ee86210b2a00745c785d5036242e488180eb0046251c36b81d115c6045c73b401d9c3e000200ac0151702048430b8a45095a04945ab8a32802b00540018b13029e000c5898b97148a2a7c092815104d6064c4ee8c870d9a2e4c15f82c1124e2b8a00ac0031626053c2f18a9f0e761d5c25b80c916ad004e050824680233974000400f9f96298a001c0030001003622e846121a20e2c12940098bc6187c3c38c810dce041a000c01f0012000400680670239000614980e700be051c30c80011b1d0036309829300020092004c293001200040de8fa7204e039c00e800d095a01540e4824d00de3bbc0354009852606f40008fa70065000600081b30012048409c805f05aa0004009811d002a17cc00481210272011c2b481a902fa049400783550056039c16780111efe06fc14981b103860b1a008c2cf04e217cc0fa8187052609fc3648e450daa3c9c6c2862703de06b2007c0470352004c33d805d030e06fc075829301ce09b413f8e9511b100261498001001e0024073400f80be10dc00081650352011c009804502aa01640a380150ab2093c1494009808e02740d44001800212b400740018012000402f8015024a004408e829300be008421b80c88043049400a80090002470c368872f0d9209ac2f9805f0c3618742e8850d0386114a008c589004203243bd8293086e01ca004c2930022051c02f81bd019210dc00480e702023b240a184b3057e1a240cb400980be032421b8009037a186c0f484ad004204e400a87c50d920b547be91bb037d0026004818101ce02740644011828e017c14981c300520024008818101ce09b406484370202031434586c90252048a014c293028e017c01485ff0192019c11a80e680530a4c0a3805f005a07a401480e6805b12b40168f7d001d00b6010811d095a04e40e18293028e017c2d78185037e005409280c321f606c406986c9197e0a7472280f50176402a014c1530191003e0258138801b) (ReplayFast.packedGroup 6 0x360038009024a01040018005003a019a004c0130006018a003c0550007049400180091236000400f8003000e010401382d5120d002600488d2800f000c009890e8007001409280190a5e006c020802100462b2c3f98007001a0164561801500062aca006cacb000e003400b8a74802b007c16a8014800712b40908a95237a000a011c01f004200ac0088015019a14bc2fa81b121f6251c16386c910a2003402c8bdf224e13cc1a6402180820074020801f0002005416a8ab2803b007c00a80cd0bea06c487d82c70d9e0afc3af807f0b2a14dc29d85cb01121cc200dc01f002a001406681250032004c00e801b157217d40d890fb058e1b3c15f82c10ebe01fc2ca8f4f1792249c57a401d802604940048ab88037004c5e84019824a0064033801b000a24844698019803e001400d818f002a033414286cf0cc21ab400e82511c7a290400c8acb0c26051454a84ad1565007600f8005003600540c780cd00aa09ac0d891808037011c00f80950036010400e82d513d5007600089bd000a14bc00480328037007c04a8013000a01dc45a804913763ce400489e7000227ca00cc01f0002004c54f8ab91566010416a40138086001400980cd0032234a009c005024a064c00c84ef0a16179c0638c3b0de6004c000828500e201545598a950da21b4c349861f0572374c4de80c911a63b5450c814f01fa29d417a82bf00f5004e0c9874d032630ec277861b1a2a004c1428333067e1b2456585f10036179c137843b0ba1006e3cc875b000e189429a853707f201440d780d904390066002812509de064c04580310362064c135844f2301001600281248013001c0d88008801f158c01540098592006a002c005001e0004036800914a9003e5348019134e00ac007805d004a28340178a5e803300ac00c800e80373ebc5be879b0b9a1d4200cca69141a01740128a5f0316298c075804c801f001452c400994b2007c02590b4800b002402d80050c8e014c28581a3004a038c0468a6917e2000452a808700de0b52004c05b000a191c2858613011a002403780a11d150026002850b011a184c3238086800b0014285800f0b2a001c52f80090032287400f8a4500de02840128fcb14c6456412b81d10742080c01a88c68033007c0038a5f00de291400c80288013007c522800714be01bc05080250c26142c4208fcb14c600640048a1c801f007c52280050c42184c2f1850b001e287400d801d00de0284010884112690086072801f148a0094064814d118d00760028621001e006c50e8a5f00462832007c01f148a0094309800f14be160c51d84ad0192231c52a84b7006d003e00f8a4500de0284007806f03d613fc7ce808480331654003910114bd001600f8a690056013c02b8073003a142c7e58a63000a283452f8019108207c406f861917f2165450e877521b207ac01e8228803328342fa800114aa142c0128019118d0076534801f0056013c02b850b00420cf451d801d14c63a8c30a800114aa178c0128a0d118e297c37e8fd70ebe0afc7a7859500fd00760008a550a1600940028a0d118e297c2fa8019829e007412681750032287200eca0d004a0a9417c8a1d0dea04cc00e405b803e2912027c01f009e0284010404f8a1600ac2b18a690102003a026ca690036297c5068005143a001c1388b7c8087007c013403b8126048201ac43703ad00ce0228bdb124227ea011c4ef0e890036011800c805f001c05c40239cd242da006c08300a9002e0c98ebd0592001c13591c303260bc4364805b106a0ff436a812f0456029406a88330b3d001e0118007001a002c2cb852f0ac6061c8518ac2800f003400585970b2a001c7ce804b158600f40d28cef034d001e019800d0016165c2cd859d0c421654003804b024a01545068ac3157206dc4de807900ca29d47b18edf21be0b0c052830119f1001e29785631586001c33d400d8016049400f8023001a2a7c55c80a1141a345406688d2801b003400585970b2a2b0c88184f91bee07447c8816b030e28340d090bb0615008e020802300162ae2011c1250016184c0b989bd141a08cc519802f1529003602a800b801a002c012400d801614bc164800d0122049400282f30dea1aac0e6400d8016165c2ca800d14c60b244d38cef006a29640118124806b0b2429786210a1600140e08dc100ea1934032400d8016165c2ca800d024a0b245318a590047440c27c89a703a2196c50e8c5b1b4a44f2006c12509de0b242f881b1001a01340289164801b008c0d882c9001a0a342f184ef006a09c413a827303620b242cd859d0be200ec29c87610df20bcc17a80ef01fd00ee008836908ba1184259811b0e7620ac73f812b01fe09543cc879b0292034439c86ab03961a0c0ca810303fe123a006c5e309de008c01a827504e606c400882c90016166c2ce85f10dae1b6c32786d90e9e1d7c3d086f5233239fc17982f506d212cc12a812f003e116c08d81f3183202a4006839d043604640ca82150a2d00d62f886130ee61b5c85c402389de0044164859b0b3a17c421a85cf004606c485c86fb0db612cc3af915f2331008e2e782c90be2008c14886db01321d7c027803a804710d4008804d0de20272005c59b0b3a17c430985e704d6002c27780230056004401a82c9012e013c0d8809910a6027404d84b30de61dcc21a845e806b)) (q (ReplayFast.packedGroup 3 0x1ac119807d16d6365c064891314323ce457d824d02e9002e0088125178e002c55f4011808200260028003001200ac02e8011001a2afc48980cd21f61b4439784ad024200fc5b54011801200ac02e8003001a0b545de400f8b8a064c038400d803e2e3a004c01f001200b4003890f05aa00ec5db4009800a001c00781250086028414088d30016073c84d891b1172020448a40078006001c015805700bd001e00f806300d2001405081250502019a001c009024a00640038005000600340098613005600440d8852f002a03ac00f806900ce018487d84f30159005600f81b10bea01a403380830071004e00680030089) (ReplayFast.packedGroup 1 0x4806f0022000c00080050016001a000c00300222f1c5ed8011000e001400081250326003c5de800d157e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26707 : (runProg 6 (evenMask 217) (s26707,get4 s26707 0) p26707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h52 h56 h64 h68 h72 h75 h78 h84 h90 h91 h107 h108 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s26707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1088,(R (R Z5315 u90 90) u91 91),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,(R (R Z4856 u56 56) u120 120),Z292,Z292⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2308,(R (R Z7051 u52 52) u75 75),Z2308,Z2308⟩,Z3441⟩,⟨⟨Z609,(R Z5034 u78 78),Z609,Z609⟩,⟨Z1649,(R (R Z5584 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z7222 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u65 Z853 65),(R Z5165 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R (R Z5771 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7468,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4588,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5339 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2055 u56 56),(R Z6911 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3211,Z7782,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4908 u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R Z5471 u91 91),Z1447,Z1447⟩,⟨Z2339,Z7074,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5060 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7293,Z2596,Z2596⟩,Z3690⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5825 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2862,(R Z7559 u52 52),Z2862,Z2862⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4684 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z5375 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6938,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3322⟩,⟨⟨Z440,(R (R Z4942 u78 78) u90 90),Z440,Z440⟩,⟨Z1554,(R Z5502 u91 91),Z1554,Z1554⟩,⟨(R u107 Z2432 107),Z7112,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3534⟩,⟨⟨(R u71 Z746 71),(R (R Z5087 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R (R Z5684 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2645,Z7326,Z2645,Z2645⟩,Z3754⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5221 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1923,(R (R Z5847 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z7603 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4764 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5411 u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6990 u52 52),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3384⟩,⟨⟨Z514,(R (R (R Z4988 u56 56) u78 78) u120 120),Z514,Z514⟩,⟨Z1594,Z5545,Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7170 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z5117 u84 84),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7413 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3792⟩,⟨⟨Z1049,Z5285,Z1049,Z1049⟩,⟨Z1963,Z5871,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7675,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4527,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1097 u30 30),(R (R Z5321 u90 90) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7748 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1358,(R Z5446 u91 91),Z1358,Z1358⟩,⟨(R Z2318 u46 46),(R Z7058 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3447⟩,⟨⟨Z637,(R Z5040 u78 78),Z637,Z637⟩,⟨(R Z1657 u128 128),(R (R Z5595 u56 56) u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2556,(R (R Z7251 u28 28) u75 75),Z2556,Z2556⟩,Z3644⟩,⟨⟨Z866,(R Z5172 u84 84),Z866,Z866⟩,⟨(R u44 Z1820 44),(R (R Z5776 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2777 62),(R Z7488 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4639 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,Z6920,Z2067,Z2067⟩,⟨(R Z3234 u64 64),(R Z7806 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4917 u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R Z5484 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7079,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3509⟩,⟨⟨(R u7 Z707 7),(R Z5066 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R Z5650 u56 56) u120 120),Z1706,Z1706⟩,⟨(R Z2610 u122 122),Z7298,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨(R Z915 u90 90),(R Z5206 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,⟨Z2866,Z7582,Z2866,Z2866⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4712 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z5381 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6947,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3327⟩,⟨⟨Z456,(R (R Z4952 u78 78) u91 91),Z456,Z456⟩,⟨Z1560,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1560,Z1560⟩,⟨(R u107 Z2438 107),(R Z7132 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3563⟩,⟨⟨Z770,(R (R Z5092 u84 84) u91 91),Z770,Z770⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨Z2655,Z7337,Z2655,Z2655⟩,Z3762⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5243,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,(R (R Z5857 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z7620,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4781 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨(R u44 Z2254 44),(R (R Z6999 u28 28) u52 52),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3390⟩,⟨⟨Z546,(R (R (R Z4999 u56 56) u78 78) u120 120),Z546,Z546⟩,⟨(R Z1602 u91 91),Z5560,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u110 Z2495 110),(R Z7174 u75 75),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3608⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2719,Z7428,Z2719,Z2719⟩,Z3823⟩,⟨⟨Z1056,Z5294,Z1056,Z1056⟩,⟨Z1977,(R Z6131 u28 28),Z1977,Z1977⟩,⟨Z3018,(R (R Z7695 u28 28) u52 52),Z3018,Z3018⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4543 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5326 u90 90) u91 91),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6894,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z7757 u28 28) u52 52),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4887,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5457 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2322 110),Z7062,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3455⟩,⟨⟨(R Z647 u78 78),(R Z5045 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z5613,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R Z7266 u75 75),Z2579,Z2579⟩,Z3651⟩,⟨⟨Z877,(R Z5179 u84 84),Z877,Z877⟩,⟨(R u68 Z1848 68),Z5782,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 Z2790 62),(R Z7510 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z5353 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6924,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7821 u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4922 u78 78) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,(R Z5490 u91 91),Z1485,Z1485⟩,⟨(R u110 (R Z2396 u78 78) 110),Z7089,(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5072 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,Z5655,Z1718,Z1718⟩,⟨Z2630,Z7302,Z2630,Z2630⟩,Z3715⟩,⟨⟨Z926,(R Z5210 u91 91),Z926,Z926⟩,⟨Z1905,Z5837,Z1905,Z1905⟩,⟨(R Z2873 u120 120),(R Z7590 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4728 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R u44 Z2151 44),(R Z6961 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3341⟩,⟨⟨Z462,(R (R Z4960 u78 78) u91 91),Z462,Z462⟩,⟨Z1571,(R (R Z5518 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u107 Z2444 107),Z7139,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3569⟩,⟨⟨Z777,(R (R Z5098 u84 84) u91 91),Z777,Z777⟩,⟨Z1752,(R (R Z5702 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2661,(R (R Z7360 u28 28) u52 52),Z2661,Z2661⟩,Z3778⟩,⟨⟨Z1023,(R (R Z5255 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R (R Z5861 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7632 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z261,(R Z4808 u91 91),Z261,Z261⟩,⟨(R u57 Z1248 57),(R Z5426 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2258 44),Z7022,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3417⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1614,(R (R Z5569 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R Z7196 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨(R u1 Z819 1),(R Z5146 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,(R (R Z5750 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2740,(R Z7448 u28 28),Z2740,Z2740⟩,Z3833⟩,⟨⟨Z1072,Z5301,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z6359,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z7712,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5332 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2045,(R Z6899 u52 52),Z2045,Z2045⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7768 u28 28) u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4899,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5466 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u110 Z2328 110),Z7068,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3470⟩,⟨⟨Z654,(R (R (R Z5054 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z7278 u75 75),Z2585,Z2585⟩,Z3670⟩,⟨⟨Z884,(R (R (R Z5184 u56 56) u84 84) u120 120),Z884,Z884⟩,⟨(R u68 Z1857 68),Z5788,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2838,(R Z7520 u52 52),Z2838,Z2838⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4664 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6932,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3263 u125 125),(R Z7842 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2409,Z7100,Z2409,Z2409⟩,Z3525⟩,⟨⟨(R u71 Z733 71),(R (R Z5078 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z7309,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3735⟩,⟨⟨Z942,(R Z5215 u91 91),Z942,Z942⟩,⟨Z1919,Z5841,Z1919,Z1919⟩,⟨Z2877,(R (R Z7595 u28 28) u52 52),Z2877,Z2877⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R Z4749 u78 78),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z1205 u56 56),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2226 107),Z6976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3376⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4976 u56 56) u78 78) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1582,(R (R Z5539 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u44 Z2459 44),Z7160,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3575⟩,⟨⟨Z783,(R Z5102 u84 84),Z783,Z783⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨Z2695,Z7383,Z2695,Z2695⟩,Z3784⟩,⟨⟨Z1041,Z5271,Z1041,Z1041⟩,⟨(R u110 Z1952 110),(R (R Z5866 u56 56) u120 120),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2961 121),Z7654,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z268,Z4839,Z268,Z268⟩,⟨(R u121 Z1280 121),(R Z5431 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2262 44),(R Z7036 u52 52),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3425⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5576,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z7206 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨(R u65 Z845 65),(R Z5153 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z5764,Z1794,Z1794⟩,⟨Z2757,Z7462,Z2757,Z2757⟩,Z3859⟩,⟨⟨Z1079,(R (R Z5310 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6419,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z7732 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4504 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1089,(R (R Z5316 u90 90) u91 91),Z1089,Z1089⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4857,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1312 u28 28),(R Z5441 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,Z7054,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z620,(R Z5036 u78 78),Z620,Z620⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5585 u56 56) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z7228 u28 28) u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R u65 Z854 65),(R Z5168 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u67 67),Z5772,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7472 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5341 u90 90),Z1129,Z1129⟩,⟨(R Z2056 u56 56),(R Z6912 u75 75),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3231,Z7786,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4911 u78 78) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R Z5472 u91 91),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z7075,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5061 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,Z7294,Z2602,Z2602⟩,Z3691⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5193 u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,Z5826,Z1873,Z1873⟩,⟨Z2863,(R Z7568 u28 28),Z2863,Z2863⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4700 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5376 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6939,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨Z446,(R (R Z4946 u78 78) u90 90),Z446,Z446⟩,⟨Z1557,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1557,Z1557⟩,⟨(R u107 Z2433 107),Z7122,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3545⟩,⟨⟨(R u71 Z751 71),(R (R Z5088 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨Z2646,Z7327,Z2646,Z2646⟩,Z3756⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5225,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1924,(R (R Z5850 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7606,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6993 u28 28),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3385⟩,⟨⟨(R Z515 u43 43),(R Z4989 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1595,(R (R Z5548 u56 56) u120 120),Z1595,Z1595⟩,⟨(R u110 Z2482 110),Z7171,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3593⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1762,Z5737,Z1762,Z1762⟩,⟨(R (R Z2715 u84 84) u120 120),Z7417,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3801⟩,⟨⟨Z1051,Z5288,Z1051,Z1051⟩,⟨(R u110 Z1965 110),(R (R Z5872 u56 56) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7676 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4528,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R (R Z5322 u90 90) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7752 u28 28) u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1361,(R Z5447 u91 91),Z1361,Z1361⟩,⟨(R Z2319 u46 46),Z7059,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3451⟩,⟨⟨Z641,(R Z5042 u78 78),Z641,Z641⟩,⟨(R (R Z1658 u94 94) u128 128),Z5604,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,(R (R (R Z7255 u28 28) u52 52) u75 75),Z2560,Z2560⟩,Z3645⟩,⟨⟨Z869,(R Z5174 u84 84),Z869,Z869⟩,⟨(R u44 Z1823 44),Z5777,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2780 62),(R Z7491 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4640 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1139 7),(R Z5350 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u72 72),Z6921,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3255,Z7809,Z3255,Z3255⟩⟩,⟨⟨Z387,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z387,Z387⟩,⟨(R Z1471 u30 30),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7080 u52 52),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3510⟩,⟨⟨(R u7 Z710 7),(R Z5067 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5651 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R Z2611 u118 118) u122 122),Z7299,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3708⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5207 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5834,Z1894,Z1894⟩,⟨Z2868,Z7583,Z2868,Z2868⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4721 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5390 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,Z3328⟩,⟨⟨Z457,(R (R Z4956 u78 78) u91 91),Z457,Z457⟩,⟨Z1564,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1564,Z1564⟩,⟨(R u107 Z2439 107),(R Z7134 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3564⟩,⟨⟨Z771,(R (R Z5095 u84 84) u91 91),Z771,Z771⟩,⟨Z1744,(R (R Z5695 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2658,Z7347,Z2658,Z2658⟩,Z3763⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5244 u56 56) u120 120),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z7621 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4793 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5417 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2255 44),Z7003,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3412⟩,⟨⟨Z547,(R Z5000 u78 78),Z547,Z547⟩,⟨(R Z1604 u91 91),Z5562,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7178 u28 28) u75 75),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3610⟩,⟨⟨Z811,(R Z5141 u84 84),Z811,Z811⟩,⟨Z1768,(R (R Z5744 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2722,Z7438,Z2722,Z2722⟩,Z3824⟩,⟨⟨Z1058,(R (R Z5295 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6245,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7699,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4544 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z5327 u90 90),Z1105,Z1105⟩,⟨Z2024,Z6895,Z2024,Z2024⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7761 u28 28) u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4891 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R Z5458 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u110 Z2323 110),Z7063,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3456⟩,⟨⟨(R Z649 u78 78),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),(R (R Z5614 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),(R Z7267 u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3661⟩,⟨⟨Z879,(R (R (R Z5180 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1850,(R (R Z5783 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u62 Z2792 62),(R Z7512 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z5356 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6925,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7822,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4927 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1487,Z1487⟩,⟨Z2401,Z7090,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5659,Z1720,Z1720⟩,⟨Z2632,Z7306,Z2632,Z2632⟩,Z3729⟩,⟨⟨Z928,(R Z5211 u91 91),Z928,Z928⟩,⟨Z1909,Z5838,Z1909,Z1909⟩,⟨(R Z2874 u120 120),(R Z7591 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R (R Z4733 u78 78) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84)⟩,⟨Z1196,(R Z5395 u90 90),Z1196,Z1196⟩,⟨(R Z2161 u46 46),Z6965,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3372⟩,⟨⟨Z464,(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),Z464,Z464⟩,⟨Z1574,Z5519,Z1574,Z1574⟩,⟨(R u107 Z2446 107),Z7140,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3570⟩,⟨⟨Z779,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z779,Z779⟩,⟨Z1753,(R (R Z5705 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2663,Z7364,Z2663,Z2663⟩,Z3780⟩,⟨⟨Z1024,Z5261,Z1024,Z1024⟩,⟨(R Z1949 u46 46),Z5862,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2955 121),Z7637,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z262,(R (R (R Z4810 u56 56) u91 91) u120 120),Z262,Z262⟩,⟨(R u57 Z1250 57),(R Z5427 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 Z2259 44),Z7024,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3420⟩,⟨⟨(R u68 Z583 68),(R Z5010 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5573,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7197 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R Z5149 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R (R Z5751 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2741,(R (R Z7451 u28 28) u52 52),Z2741,Z2741⟩,Z3835⟩,⟨⟨Z1075,Z5302,Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z6395 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z7718,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),(R Z5336 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,Z6900,Z2052,Z2052⟩,⟨(R u62 Z3181 62),Z7770,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4904 u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5467 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2332,Z7070,Z2332,Z2332⟩,Z3471⟩,⟨⟨Z657,(R (R (R Z5055 u56 56) u78 78) u120 120),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u52 52),(R (R Z7281 u52 52) u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3675⟩,⟨⟨Z885,(R (R (R Z5187 u56 56) u84 84) u120 120),Z885,Z885⟩,⟨(R u68 Z1860 68),Z5819,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2842,(R Z7525 u28 28),Z2842,Z2842⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4671,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1161 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z6934,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7848 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4937 u78 78) u90 90) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5497 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z7101,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3527⟩,⟨⟨(R u71 Z739 71),(R (R Z5080 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1728,Z5667,Z1728,Z1728⟩,⟨(R Z2638 u52 52),Z7311,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3738⟩,⟨⟨Z943,(R Z5216 u91 91),Z943,Z943⟩,⟨Z1920,Z5842,Z1920,Z1920⟩,⟨(R u57 Z2935 57),(R Z7596 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R Z4751 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5406 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6980 u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3378⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4977 u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1583,Z5540,Z1583,Z1583⟩,⟨(R u44 Z2461 44),(R Z7161 u52 52),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3577⟩,⟨⟨Z790,(R Z5109 u84 84),Z790,Z790⟩,⟨Z1758,(R (R Z5729 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2700,(R Z7386 u52 52),Z2700,Z2700⟩,Z3786⟩,⟨⟨Z1044,Z5273,Z1044,Z1044⟩,⟨(R u110 Z1955 110),(R (R Z5867 u56 56) u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2962 121),Z7661,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z269,Z4842,Z269,Z269⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5432 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 (R Z2264 u43 43) 44),(R Z7037 u75 75),(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,Z3427⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z5019 u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1637,(R (R Z5578 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z7209 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),(R (R Z5765 u56 56) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2758,Z7463,Z2758,Z2758⟩,Z3860⟩,⟨⟨Z1082,(R (R Z5311 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z6563 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7735 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4516,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1092,(R (R Z5317 u90 90) u91 91),Z1092,Z1092⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7746 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4861,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5443 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,Z7055,Z2313,Z2313⟩,Z3445⟩,⟨⟨Z621,(R Z5038 u78 78),Z621,Z621⟩,⟨(R (R Z1655 u94 94) u128 128),Z5586,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z7232 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),Z7474,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z5344 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z6918,Z2057,Z2057⟩,⟨(R Z3232 u64 64),(R Z7789 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4913 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R Z5481 u91 91),Z1464,Z1464⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7076,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3503⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5063 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5644 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7295,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3692⟩,⟨⟨(R Z913 u84 84),(R Z5197 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,(R (R Z5829 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2864,Z7572,Z2864,Z2864⟩,(R Z3992 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4709 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6940,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3325⟩,⟨⟨Z452,(R (R Z4947 u78 78) u90 90),Z452,Z452⟩,⟨Z1558,(R Z5504 u91 91),Z1558,Z1558⟩,⟨Z2435,(R Z7126 u52 52),Z2435,Z2435⟩,Z3546⟩,⟨⟨Z758,(R (R Z5089 u84 84) u91 91),Z758,Z758⟩,⟨Z1737,(R (R Z5690 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2647,(R Z7330 u52 52),Z2647,Z2647⟩,Z3757⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5227,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1925,(R (R Z5851 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z7612,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4768 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5414 u90 90),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6995 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3386⟩,⟨⟨(R Z518 u43 43),(R Z4991 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1600 u91 91),Z5549,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u110 Z2484 110),(R Z7172 u52 52),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3595⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R Z5125 u84 84),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1763,(R (R Z5740 u56 56) u120 120),Z1763,Z1763⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7421 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3805⟩,⟨⟨Z1053,(R (R Z5289 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u110 Z1968 110),Z6059,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7677,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4532,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z6892,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7754 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2320 u46 46),Z7060,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3452⟩,⟨⟨Z644,(R Z5043 u78 78),Z644,Z644⟩,⟨Z1659,(R (R Z5605 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2566,(R (R Z7256 u28 28) u75 75),Z2566,Z2566⟩,Z3647⟩,⟨⟨Z873,(R (R (R Z5175 u56 56) u84 84) u120 120),Z873,Z873⟩,⟨(R u44 Z1829 44),Z5778,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2781 62),Z7495,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩,⟨⟨⟨Z35,Z4647,Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z5351 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6922 u28 28),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3256,(R Z7810 u52 52),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4919 u78 78) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5488 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7087,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3512⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1715,Z5652,Z1715,Z1715⟩,⟨(R (R Z2612 u118 118) u122 122),Z7300,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3710⟩,⟨⟨Z919,(R Z5208 u91 91),Z919,Z919⟩,⟨Z1900,(R (R Z5835 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2869,(R Z7588 u28 28),Z2869,Z2869⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R Z5391 u90 90),Z1182,Z1182⟩,⟨(R u44 Z2140 44),Z6953,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3333⟩,⟨⟨Z459,(R (R Z4958 u78 78) u91 91),Z459,Z459⟩,⟨Z1565,(R Z5508 u91 91),Z1565,Z1565⟩,⟨(R u107 Z2440 107),(R (R Z7135 u28 28) u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3566⟩,⟨⟨Z772,(R (R Z5096 u84 84) u91 91),Z772,Z772⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨Z2659,(R Z7356 u28 28),Z2659,Z2659⟩,Z3775⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z5247,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1937,Z5859,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5421 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2256 44),Z7010,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3413⟩,⟨⟨(R u44 Z550 44),(R Z5006 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1605 u91 91),(R (R Z5563 u56 56) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2507,(R Z7182 u75 75),Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R Z5142 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R (R Z5747 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2725,(R Z7444 u28 28),Z2725,Z2725⟩,Z3825⟩,⟨⟨Z1067,Z5296,Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z6269,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7706,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z5329 u90 90),Z1108,Z1108⟩,⟨Z2032,Z6896,Z2032,Z2032⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7762 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4892,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 Z2325 110),(R Z7066 u52 52),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3458⟩,⟨⟨Z651,(R (R (R Z5051 u56 56) u78 78) u120 120),Z651,Z651⟩,⟨Z1680,Z5628,Z1680,Z1680⟩,⟨(R Z2582 u52 52),(R (R Z7270 u52 52) u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3663⟩,⟨⟨Z880,(R Z5181 u84 84),Z880,Z880⟩,⟨(R u68 Z1851 68),(R (R Z5786 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2825,Z7513,Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4660,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6926,Z2083,Z2083⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7825 u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4931 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z5492 u91 91),Z1490,Z1490⟩,⟨Z2403,(R Z7097 u28 28),Z2403,Z2403⟩,Z3522⟩,⟨⟨(R u7 Z722 7),(R (R Z5074 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5660 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2634 u52 52),Z7307,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3732⟩,⟨⟨Z938,(R Z5212 u91 91),Z938,Z938⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨(R Z2875 u120 120),(R Z7592 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u72 72),(R Z4745 u78 78),(R (R u68 (R Z189 u67 67) 68) u72 72),(R (R u68 (R Z189 u67 67) 68) u72 72)⟩,⟨Z1199,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1199,Z1199⟩,⟨(R u110 Z2180 110),(R Z6969 u52 52),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3373⟩,⟨⟨Z470,(R (R Z4964 u78 78) u91 91),Z470,Z470⟩,⟨Z1577,(R (R Z5529 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2451,Z7146,Z2451,Z2451⟩,Z3572⟩,⟨⟨Z780,(R (R Z5100 u84 84) u91 91),Z780,Z780⟩,⟨Z1754,(R (R Z5706 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2665,(R Z7375 u52 52),Z2665,Z2665⟩,Z3782⟩,⟨⟨Z1032,(R (R Z5265 u56 56) u120 120),Z1032,Z1032⟩,⟨(R Z1950 u46 46),(R (R Z5863 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2956 121),(R Z7641 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z265,(R (R Z4823 u56 56) u120 120),Z265,Z265⟩,⟨(R u57 Z1251 57),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u44 Z2260 44),(R Z7025 u52 52),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3422⟩,⟨⟨Z584,(R Z5015 u78 78),Z584,Z584⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5574 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z7199 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R Z5150 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,Z5752,Z1792,Z1792⟩,⟨Z2743,(R Z7452 u28 28),Z2743,Z2743⟩,Z3854⟩,⟨⟨Z1076,(R (R Z5304 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6409 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7720,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4579 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u56 56),(R Z6901 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3188 62),Z7771,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R (R Z4905 u78 78) u84 84) u90 90),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5468 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2334,(R Z7072 u28 28),Z2334,Z2334⟩,Z3472⟩,⟨⟨Z663,(R (R Z5058 u84 84) u91 91),Z663,Z663⟩,⟨(R u65 Z1695 65),Z5639,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z7284 u75 75),Z2589,Z2589⟩,Z3677⟩,⟨⟨Z897,(R Z5188 u84 84),Z897,Z897⟩,⟨(R u68 Z1863 68),(R (R Z5820 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2843,(R (R Z7529 u28 28) u52 52),Z2843,Z2843⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4681 u56 56) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1163 71),(R Z5372 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z6936 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R (R Z4939 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5498 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2426 u43 43),Z7102,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R Z5669 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2639,Z7314,Z2639,Z2639⟩,Z3739⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1921,(R (R Z5844 u56 56) u120 120),Z1921,Z1921⟩,⟨(R u57 Z2938 57),Z7599,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z4752 u84 84) u90 90),Z194,Z194⟩,⟨Z1210,(R Z5407 u90 90),Z1210,Z1210⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6983,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3380⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4985 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1588,Z5543,Z1588,Z1588⟩,⟨Z2463,Z7162,Z2463,Z2463⟩,Z3579⟩,⟨⟨Z794,(R Z5111 u84 84),Z794,Z794⟩,⟨Z1759,Z5734,Z1759,Z1759⟩,⟨Z2706,Z7399,Z2706,Z2706⟩,Z3787⟩,⟨⟨Z1046,(R (R Z5274 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1957,(R (R Z5869 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z7667,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z4846 u56 56) u120 120),Z270,Z270⟩,⟨Z1296,(R Z5436 u91 91),Z1296,Z1296⟩,⟨(R u44 (R Z2267 u43 43) 44),(R Z7039 u75 75),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3428⟩,⟨⟨Z599,(R Z5030 u78 78),Z599,Z599⟩,⟨Z1638,(R (R Z5581 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3627⟩,⟨⟨(R u65 Z849 65),(R Z5155 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1799 107),Z5768,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2761,Z7465,Z2761,Z2761⟩,Z3861⟩,⟨⟨Z1083,(R (R Z5313 u90 90) u91 91),Z1083,Z1083⟩,⟨(R u7 Z1997 7),(R Z6884 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R Z7736 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R (R Z5320 u90 90) u91 91),Z1095,Z1095⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3106,(R Z7747 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4865 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,(R Z5444 u91 91),Z1355,Z1355⟩,⟨(R Z2316 u46 46),Z7056,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3446⟩,⟨⟨Z625,(R (R (R Z5039 u56 56) u78 78) u120 120),Z625,Z625⟩,⟨(R (R Z1656 u94 94) u128 128),Z5594,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z7242 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨Z1819,Z5775,Z1819,Z1819⟩,⟨(R Z2771 u125 125),(R Z7477 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4636,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z5347 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z6919,Z2061,Z2061⟩,⟨(R Z3233 u64 64),(R Z7801 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4915 u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R Z5482 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7077,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3505⟩,⟨⟨Z705,(R Z5065 u84 84),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5647 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7297 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3694⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5832 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2865,(R Z7578 u28 28),Z2865,Z2865⟩,(R (R Z4052 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4711 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R Z5380 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6941,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3326⟩,⟨⟨Z453,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z453,Z453⟩,⟨Z1559,(R Z5505 u91 91),Z1559,Z1559⟩,⟨Z2437,(R Z7131 u28 28),Z2437,Z2437⟩,Z3550⟩,⟨⟨Z761,(R (R Z5091 u84 84) u91 91),Z761,Z761⟩,⟨Z1740,Z5691,Z1740,Z1740⟩,⟨Z2649,(R Z7333 u28 28),Z2649,Z2649⟩,Z3759⟩,⟨⟨Z971,Z5241,Z971,Z971⟩,⟨Z1928,(R (R Z5854 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z7618,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4778,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2253 44),(R Z6996 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3388⟩,⟨⟨(R Z519 u43 43),(R Z4992 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1601 u91 91),Z5559,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2489,(R Z7173 u75 75),Z2489,Z2489⟩,Z3596⟩,⟨⟨(R Z809 u72 72),(R Z5131 u84 84),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1764,Z5741,Z1764,Z1764⟩,⟨(R (R Z2718 u84 84) u120 120),Z7422,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3806⟩,⟨⟨Z1054,Z5292,Z1054,Z1054⟩,⟨(R Z1973 u118 118),Z6077,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4540,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),(R (R Z5325 u90 90) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z6893,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7756 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5452 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2321,Z7061,Z2321,Z2321⟩,Z3454⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R Z7259 u75 75),Z2570,Z2570⟩,Z3649⟩,⟨⟨Z875,(R Z5176 u84 84),Z875,Z875⟩,⟨Z1847,(R (R Z5780 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u62 Z2789 62),Z7506,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z5352 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6923,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3257,(R Z7817 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4921 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z5489 u91 91),Z1484,Z1484⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7088,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R Z5071 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1717,Z5653,Z1717,Z1717⟩,⟨Z2613,Z7301,Z2613,Z2613⟩,Z3713⟩,⟨⟨Z921,(R Z5209 u91 91),Z921,Z921⟩,⟨Z1903,(R (R Z5836 u56 56) u120 120),Z1903,Z1903⟩,⟨(R Z2872 u120 120),(R Z7589 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1184,(R Z5393 u90 90),Z1184,Z1184⟩,⟨Z2145,(R Z6957 u52 52),Z2145,Z2145⟩,Z3339⟩,⟨⟨Z461,(R (R Z4959 u78 78) u91 91),Z461,Z461⟩,⟨Z1566,Z5515,Z1566,Z1566⟩,⟨Z2441,(R Z7136 u28 28),Z2441,Z2441⟩,Z3568⟩,⟨⟨Z774,(R (R Z5097 u84 84) u91 91),Z774,Z774⟩,⟨Z1750,(R (R Z5699 u56 56) u120 120),Z1750,Z1750⟩,⟨Z2660,(R Z7357 u28 28),Z2660,Z2660⟩,Z3776⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5254,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1940,(R (R Z5860 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u57 Z2947 57),(R Z7625 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z4807 u91 91),Z247,Z247⟩,⟨(R u57 Z1245 57),(R Z5425 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2257 44),Z7016,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3415⟩,⟨⟨(R u44 Z553 44),(R Z5008 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1606,Z5564,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z7187 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),Z5748,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,(R Z7447 u28 28),Z2735,Z2735⟩,Z3830⟩,⟨⟨Z1070,(R (R Z5300 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6271,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z7710 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5330 u90 90),Z1114,Z1114⟩,⟨Z2041,Z6898,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7766 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4893,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1439,(R Z5462 u91 91),Z1439,Z1439⟩,⟨(R u110 Z2326 110),Z7067,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3469⟩,⟨⟨Z653,(R Z5052 u78 78),Z653,Z653⟩,⟨(R u65 Z1689 65),(R (R Z5629 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),(R (R Z7276 u52 52) u75 75),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3665⟩,⟨⟨Z882,(R Z5182 u84 84),Z882,Z882⟩,⟨(R u68 Z1854 68),(R (R Z5787 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2836,Z7516,Z2836,Z2836⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4663 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z5361 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7832 u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4933 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5494 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2404,Z7099,Z2404,Z2404⟩,Z3524⟩,⟨⟨(R u7 Z723 7),(R (R Z5075 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5665,Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z7308,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3733⟩,⟨⟨Z940,(R Z5214 u91 91),Z940,Z940⟩,⟨Z1914,(R (R Z5840 u56 56) u120 120),Z1914,Z1914⟩,⟨(R Z2876 u120 120),(R Z7594 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),(R (R (R Z4748 u56 56) u78 78) u120 120),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84)⟩,⟨Z1203,(R Z5401 u90 90),Z1203,Z1203⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6972 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3375⟩,⟨⟨Z481,(R Z4973 u78 78),Z481,Z481⟩,⟨Z1581,Z5534,Z1581,Z1581⟩,⟨Z2454,Z7158,Z2454,Z2454⟩,Z3574⟩,⟨⟨Z781,(R (R Z5101 u84 84) u91 91),Z781,Z781⟩,⟨Z1755,(R (R Z5714 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2694,Z7377,Z2694,Z2694⟩,Z3783⟩,⟨⟨Z1038,Z5267,Z1038,Z1038⟩,⟨Z1951,Z5865,Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z7646 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z267,Z4836,Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z5429 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2261 44),Z7026,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3424⟩,⟨⟨(R u68 Z586 68),(R Z5017 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5575,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7201 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3618⟩,⟨⟨(R u65 Z843 65),(R Z5151 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),Z5762,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2744,Z7455,Z2744,Z2744⟩,Z3858⟩,⟨⟨Z1077,(R (R Z5307 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6411 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z7722,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4587,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5338 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2054 u56 56),(R Z6909 u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7776,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4906 u78 78) u84 84) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2336,Z7073,Z2336,Z2336⟩,Z3489⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5059 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5640 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,(R (R Z7292 u52 52) u75 75),Z2590,Z2590⟩,Z3689⟩,⟨⟨Z909,(R (R (R Z5190 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨(R Z1865 u108 108),Z5824,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2848 u56 56),Z7533,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4683 u56 56) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1165 71),(R Z5374 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6937,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3321⟩,⟨⟨(R Z436 u75 75),(R (R Z4941 u78 78) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1553,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1553,Z1553⟩,⟨Z2431,Z7106,Z2431,Z2431⟩,Z3533⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5670,Z1732,Z1732⟩,⟨Z2642,(R Z7322 u28 28),Z2642,Z2642⟩,Z3741⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5220 u91 91),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1922,Z5845,Z1922,Z1922⟩,⟨(R u57 Z2939 57),Z7600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6986,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3382⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4987 u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1589,Z5544,Z1589,Z1589⟩,⟨(R u44 Z2472 44),Z7164,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3589⟩,⟨⟨Z803,(R (R (R Z5112 u56 56) u84 84) u120 120),Z803,Z803⟩,⟨Z1760,(R (R Z5735 u56 56) u120 120),Z1760,Z1760⟩,⟨(R Z2713 u120 120),Z7405,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3789⟩,⟨⟨Z1047,Z5275,Z1047,Z1047⟩,⟨(R u110 Z1959 110),(R (R Z5870 u56 56) u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7673,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨Z271,Z4847,Z271,Z271⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5437 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R Z7047 u75 75),Z2295,Z2295⟩,Z3430⟩,⟨⟨Z602,(R (R (R Z5033 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨Z1640,Z5582,Z1640,Z1640⟩,⟨(R u121 Z2544 121),(R Z7221 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u65 Z851 65),(R Z5156 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z5770,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7466 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3862⟩,⟨⟨Z1086,(R (R Z5314 u90 90) u91 91),Z1086,Z1086⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7739 u28 28) u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26707 ok26707)
