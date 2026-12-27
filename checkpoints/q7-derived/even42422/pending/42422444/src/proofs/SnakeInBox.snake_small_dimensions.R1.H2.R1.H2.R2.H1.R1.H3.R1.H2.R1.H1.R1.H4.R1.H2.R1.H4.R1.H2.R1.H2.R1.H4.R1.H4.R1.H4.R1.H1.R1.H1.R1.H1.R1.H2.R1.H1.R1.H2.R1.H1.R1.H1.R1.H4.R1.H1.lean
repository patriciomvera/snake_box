import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008889888475185176) (lf 6494019610548032061466) (lf 90117)) (node (lf 26940786663461) (lf 9150449846254446313516) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 9371981933915436531796) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 1116998270033264704) (lf 127555698245674) (lf 106507)) (node (lf 11215841098488869093392) (lf 13422362676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332377) (lf 137997836271624) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067233) (lf 101164196741128) (lf 17249067233) (lf 17249067233))) (node (node (lf 14161191059) (lf 83569997578264) (lf 14161191059) (lf 14161191059)) (node (lf 12953575583) (lf 8486484160886587736122) (lf 12953575583) (lf 12953575583)) (node (lf 17114587355) (lf 1130525562193559572) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715))) (node (node (lf 253979) (lf 954857684640038952) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 137999849914406) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162463) (lf 7674539170375017906196) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204359) (lf 837764097751072812) (lf 7674737332057157451802) (lf 1204359)) (node (lf 94569476931722) (lf 8265096202707324796972) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502259728) (lf 126458467762266) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307144792) (lf 1130517869235929162) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 918828891648401546) (lf 116555346771979) (lf 891809489148756016) (lf 918828891648401546)) (node (lf 12550824083) (lf 116555346772020) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1130514566271811592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1044925282630533128) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 1026904284635496472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197695665) (lf 1144016568390074426) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 16442392598) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 6051225687487578062860) (lf 3522869) (lf 3522869))) (node (node (lf 532505) (lf 12482723880) (lf 532505) (lf 532505)) (node (lf 58829174317131) (lf 8265096220299510841420) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176132714901618730) (lf 1130512369530224682) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359083) (lf 792714904183635988) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 123151745187847) (lf 891813892295540772) (lf 4630618117)) (node (lf 130304007577771) (lf 125355869110316) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 1711434936395595868) (lf 15570264152) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302667) (lf 14630871130) (lf 114361558040656) (lf 1302667)) (node (lf 16711622809) (lf 1117018059967332404) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 1103473177566429196) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 101164197281800) (lf 3293455) (lf 3293455))) (node (node (lf 5972893717) (lf 7822320290746845429784) (lf 5972893717) (lf 5972893717)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426148) (lf 1130517866014703642) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195205) (lf 6494019602851450667020) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 14227767336) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 123158993305676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291535) (lf 1130512369932877872) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 127553281654804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 1026922976333217803) (lf 891813892429758502) (lf 1630343)) (node (lf 8707709974640019669132) (lf 102261695397940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 1144050653250650218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 7674476113383164837896) (lf 2089087) (lf 2089087))) (node (node (lf 5436219409) (lf 15435874315) (lf 127556637098054) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 8265042167208377647162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1130488178797658132) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 936823495189987336) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 981868288764755992) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736542807803314182) (lf 139650862661696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777123) (lf 1130512369127571492) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 7674737324360576057356) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769868) (lf 981901274113589332) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007715) (lf 138002669437008) (lf 1007715) (lf 1007715)) (node (lf 3441023) (lf 111055641018390) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 94560953106439) (lf 7453250302382673575962) (lf 155659)) (node (lf 1333091880732508196) (lf 900814490588217388) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 136353669906516) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 16845045828) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 1008916276754251848) (lf 127554758049834) (lf 1155211)) (node (lf 105564995944592) (lf 981896874993221684) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 1071931485487022088) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 6862963498122637312024) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1008908578226700346) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 137999044263958) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 1044916486805815308) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 11543085096) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 9150593976835685220424) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 1103496269055787046) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408225) (lf 6272631656766815633428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1071941381092212762) (lf 1335435)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 136354072559706) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905574121656) (lf 138004280197194) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 647185) (lf 1117009264881107028) (lf 108863999754308) (lf 647185)) (node (lf 1387172460461588500) (lf 1008926169741606964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 137997836812296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 1044926382142177288) (lf 3227913) (lf 3227913))) (node (node (lf 10256524826167014998022) (lf 1143997876691959832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620231151792) (lf 7822320312737077985344) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 16846225430) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 693631312992616460) (lf 3473723) (lf 3473723))) (node (node (lf 794689) (lf 12885426216) (lf 794689) (lf 794689)) (node (lf 58829979639883) (lf 116561923440716) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 1130525563669954602) (lf 7315742765) (lf 7315742765)) (node (lf 3506539) (lf 936849887495585812) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000343173) (lf 126453166161972) (lf 127555698196516) (lf 10000343173)) (node (lf 103915460059277) (lf 9371981911925203976236) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 9371981942711529554020) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 134706148212846) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 1144034161448697946) (lf 130854232637528) (lf 1695903)) (node (lf 34638576050203) (lf 868404) (lf 34638576050203) (lf 34638576050203)) (node (lf 794717) (lf 1130500272888872972) (lf 794717) (lf 794717)) (node (lf 3227927) (lf 891787497708224520) (lf 3227927) (lf 3227927))) (node (node (lf 101165338624136) (lf 9371846792941266337816) (lf 101165338624136) (lf 101165338624136)) (node (lf 55531042021443) (lf 9150566950839874437184) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 138004279803930) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211591) (lf 792710506137124876) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 14630469672) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162635) (lf 9150611993433217990732) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017630414) (lf 134701986283568) (lf 139654017630414) (lf 139654017630414)) (node (lf 3187075) (lf 84668301131798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 12483354682) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 954868679756480564) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364884) (lf 138000521404464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 5682263782215928414216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 868363) (lf 127558247759960) (lf 11879456905)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 1130494775867523092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 1071931485487562760) (lf 3309861) (lf 3309861))) (node (node (lf 981871590588432522) (lf 1008889886529028120) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893181639) (lf 8412634141893413404744) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777063) (lf 134701180977188) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 693635708220522516) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472298815628) (lf 8412724220483030745172) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 811059) (lf 16846225592) (lf 811059) (lf 811059)) (node (lf 9060024331) (lf 108857557303318) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548883) (lf 116557292929064) (lf 792718202718519322) (lf 548883)) (node (lf 58827831877675) (lf 7822338316140471222316) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 8486511200076538052698) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 138004682096708) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 1008918476045942860) (lf 101166881636400) (lf 1155085)) (node (lf 1466419) (lf 112157300195380) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 1130500272620437512) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3219847) (lf 693629113969360904) (lf 3219847) (lf 3219847))) (node (node (lf 46732801155093) (lf 8043555118842196099096) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 1026922976736215098) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 138000118136854) (lf 6510338129) (lf 6510338129)) (node (lf 3211569) (lf 765688905285681164) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 123151745187880) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035209) (lf 9371972920119112007752) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084331) (lf 1130525563401519142) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 6494001592850987663380) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 828755800930730020) (lf 1597603)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 125359358771296) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007707) (lf 138002668650576) (lf 1007707) (lf 1007707))) (node (node (lf 385055) (lf 1008926172627337306) (lf 15570763844) (lf 385055)) (node (lf 12819259559) (lf 1144034160575987764) (lf 12819259559) (lf 12819259559)) (node (lf 9224371956933029675210) (lf 1103512759717183496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 837753100688637976) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 7822338327135587500096) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103475377529241626) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 693631314334793740) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 1008918473160097832) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 8412697194487219961932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 101166881873968) (lf 15906676941) (lf 15906676941)) (node (lf 3309935) (lf 891794094777991188) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 1138740) (lf 1071984265669754916) (lf 11074183301)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 139653278580836) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 5682227753418909384712) (lf 2105533) (lf 2105533))) (node (node (lf 139277) (lf 15033171979) (lf 936857579513495620) (lf 139277)) (node (lf 11585104751532957843482) (lf 1144050653250650164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 936825696159399948) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 127552476184584) (lf 3162395) (lf 3162395))) (node (node (lf 12349284488) (lf 8265096191712208519192) (lf 12349284488) (lf 12349284488)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 936849886958714892) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 1117015860944044072) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710733) (lf 13691076684) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630414) (lf 138004279984176) (lf 139654017630414) (lf 139654017630414)) (node (lf 3416479) (lf 90165859352598) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370117) (lf 1116994971498381370) (lf 891803991590617126) (lf 110511187370117)) (node (lf 7449468971) (lf 105560230330420) (lf 7449468971) (lf 7449468971)) (node (lf 14967005383) (lf 138003608412254) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544365527102) (lf 828743704423596040) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 105565801365676) (lf 9150503897146556252218) (lf 105565801365676) (lf 105565801365676)) (node (lf 123710025195727) (lf 138001058529300) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 221205) (lf 126454038577176) (lf 221205) (lf 221205)) (node (lf 15503843527) (lf 8265096218100487585864) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1130534359360454692) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 81369766215700) (lf 3277145) (lf 3277145))) (node (node (lf 56627600613411) (lf 1144008871808237612) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267)) (node (lf 83571943833624) (lf 130849266401302) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1138821) (lf 9329000488) (lf 127555698114586) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 112161729380396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 9371954915616207143002) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 134703462678598) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 13691347020) (lf 7305766433879904206896) (lf 112711552835717)) (node (lf 1532083) (lf 981901273039798324) (lf 1532083) (lf 1532083)) (node (lf 51133398212635) (lf 134699301765128) (lf 51133398212635) (lf 51133398212635)) (node (lf 3285391) (lf 6272631650169745866760) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235077) (lf 9371720692151699734552) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691421873) (lf 126456320278586) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 138001460477974) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 909804095509020684) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 864793387331960872) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747592) (lf 136352864600136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 58830516477995) (lf 1130500274902138922) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539301) (lf 6494019607249497178132) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 112159514787892) (lf 792723698934480932) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 1008900881645305900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322158224) (lf 9371981940512506298464) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 138004280246352) (lf 2056379) (lf 2056379))) (node (node (lf 1187979) (lf 119856096428122) (lf 127556637884486) (lf 1187979)) (node (lf 12752191654) (lf 1117015860944044084) (lf 12752191654) (lf 12752191654)) (node (lf 9224371956382669815962) (lf 137998104707084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 1044931879700398088) (lf 3162383) (lf 3162383))) (node (node (lf 1677910025) (lf 8412580072309605793816) (lf 1677910025) (lf 1677910025)) (node (lf 5570650179) (lf 8265096213702441074752) (lf 5570650179) (lf 5570650179)) (node (lf 1035953273856082082) (lf 1130507970409906202) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 6272640659568023879692) (lf 3440961) (lf 3440961))) (node (node (lf 6644129827) (lf 981901273039798312) (lf 6644129827) (lf 6644129827)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1130507971886301232) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 891794095985967124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 954865381221548043) (lf 792724799788285990) (lf 319495)) (node (lf 6936768500368374268044) (lf 918836583665713204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 139653412798566) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941725) (lf 6493884492663606050824) (lf 1941725) (lf 1941725))) (node (node (lf 3288473609) (lf 15301959780) (lf 127557308121156) (lf 3288473609)) (node (lf 103916399583387) (lf 864793390150582330) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 134705744805900) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8191246156226359771144) (lf 3375389) (lf 3375389))) (node (node (lf 6107127827) (lf 116558433779736) (lf 6107127827) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 126456722931776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 1044939576550342668) (lf 3342667) (lf 3342667))) (node (node (lf 55528894275589) (lf 126450951569448) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 139651667968076) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 134703463465030) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 792726996127137814) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900799099506311300) (lf 1008911876090232843) (lf 792726998811541546) (lf 900799099506311300)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 1818822) (lf 1130480481410842632) (lf 1818822) (lf 1818822)) (node (lf 1153061709118554302) (lf 1044916486537379848) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3422773267) (lf 774702701744554008) (lf 3422773267) (lf 3422773267)) (node (lf 11732417495893935505438) (lf 954865382698156090) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 1130512368053829652) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 828743704692031500) (lf 3457321) (lf 3457321))) (node (node (lf 761877) (lf 136349643374616) (lf 761877) (lf 761877)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1044962122311188646) (lf 134702523793446) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3440987) (lf 828747003763834900) (lf 3440987) (lf 3440987))) (node (node (lf 10847144907794660253702) (lf 9150422824656682041388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731147) (lf 125358553464916) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 138001460691006) (lf 2056403) (lf 2056403)) (node (lf 918817895927611416) (lf 828753601236353050) (lf 918817895927611416) (lf 918817895927611416)))))) (node (node (node (node (node (lf 155653) (lf 10201653272) (lf 828755800259641370) (lf 155653)) (node (lf 22542605918217) (lf 7527172396562072010796) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 14227947604) (lf 14027448519) (lf 14027448519)) (node (lf 1126034062429536434) (lf 134703462531140) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 221195) (lf 1144019866924613643) (lf 7674737340853250474026) (lf 221195)) (node (lf 11215908654132681342992) (lf 1117002666804314164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 1130488177992351752) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067201) (lf 74771354271752) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 981886980462428218) (lf 17114341567) (lf 17114341567)) (node (lf 14967070879) (lf 134705744871444) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867))) (node (node (lf 253975) (lf 981879282806915112) (lf 253975) (lf 253975)) (node (lf 48933703852101) (lf 8412724213885960978504) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 1103490771497566246) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277151) (lf 693635712381304852) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 918828891312324652) (lf 891797394520850458) (lf 1335431)) (node (lf 102266125508746) (lf 954857686116761644) (lf 102266125508746) (lf 102266125508746)) (node (lf 12396644407632368042000) (lf 14630600794) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303956185273) (lf 138002265997386) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 918828891447050372) (lf 116557561544788) (lf 1071953475720118320) (lf 918828891447050372)) (node (lf 1387172460461703204) (lf 14227767348) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357895706) (lf 1103496267042521096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 83569997676568) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 136351925076026) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 16845045782) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 794649) (lf 1116994970222805032) (lf 794649) (lf 794649)) (node (lf 50032947060803) (lf 8412670172889455689804) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1103492970789290026) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 1044931880505704468) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 123154362794036) (lf 936849888569327652) (lf 4630683653)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 1745107) (lf 139653010145376) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 134706147213400) (lf 2105595) (lf 2105595))) (node (node (lf 1695883) (lf 1117012563415990362) (lf 127557308973136) (lf 1695883)) (node (lf 136902151184537) (lf 1144039658134208564) (lf 136902151184537) (lf 136902151184537)) (node (lf 761947) (lf 1130494775330652172) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 127555697967112) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 8265042148516679974936) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 137999044771866) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 1144030862041055272) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 1130514568956166192) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473785) (lf 1071938082557329428) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 909828290939273254) (lf 1122313)) (node (lf 8707709976289488437388) (lf 12482723892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726246480931749908) (lf 139654620758136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975227999) (lf 630578720528236552) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 9731940489) (lf 1144040757645852683) (lf 1044949476315889738) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 109963645616186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 1103472078591655956) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 1044949471886704648) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 119856968712216) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736546106405347334) (lf 9372062987713613070400) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643271) (lf 1130514568150859812) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 891789697939456012) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 17046683688) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027697804) (lf 119860995244116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007699) (lf 16443179096) (lf 1007699) (lf 1007699)) (node (lf 3506559) (lf 114354578554902) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 7674611231267590848538) (lf 286731)) (node (lf 1333091880732508168) (lf 109962706092076) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972619) (lf 139652204838996) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 138003608223812) (lf 958517) (lf 958517))) (node (node (lf 1269899) (lf 13422878792) (lf 101166881472560) (lf 1269899)) (node (lf 12886352044) (lf 1008918473160097844) (lf 12886352044) (lf 12886352044)) (node (lf 53332287234073) (lf 1130494775062216712) (lf 53332287234073) (lf 53332287234073)) (node (lf 1157564758855778496) (lf 6272586614173472079880) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 3556941843) (lf 7084324427007554584600) (lf 3556941843) (lf 3556941843)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 134701180551190) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8781316788803793485836) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035271) (lf 9371954905720602493000) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 1130517866820010022) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490145) (lf 6493992585651732906004) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 11543085067) (lf 828753601907441700) (lf 1597579)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 139652607492186) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056315) (lf 1071967769841221706) (lf 2056315) (lf 2056315))) (node (node (lf 253963) (lf 1117009265149542484) (lf 111063023042628) (lf 253963)) (node (lf 12819308723) (lf 119853881704500) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 1130525561388253192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 6494019600652427411464) (lf 3260681) (lf 3260681))) (node (node (lf 1252013892092182534) (lf 7084387477402337886232) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 138004682096662) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 7305604284502109274124) (lf 3506491) (lf 3506491))) (node (node (lf 6510092313) (lf 1116998268757737512) (lf 6510092313) (lf 6510092313)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 134705745051690) (lf 7315693645) (lf 7315693645)) (node (lf 3539307) (lf 101165002588180) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 425991) (lf 1071957877390688292) (lf 11074084997)) (node (lf 103915728511141) (lf 11543593004) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 15301689444) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 138004683096174) (lf 2105589) (lf 2105589))) (node (node (lf 927828394321723526) (lf 1026943867054456843) (lf 1071978769453793374) (lf 927828394321723526)) (node (lf 32439015923739) (lf 139646433312820) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1130507969470382092) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 909801896486141960) (lf 3277079) (lf 3277079))) (node (node (lf 10268868744) (lf 7822338305145354944536) (lf 10268868744) (lf 10268868744)) (node (lf 46734412161093) (lf 8412724209487914467392) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611234) (lf 1130534358689366042) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227975) (lf 1044931879968833548) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 1144034160575987752) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 9371972922318135263308) (lf 44535388921869) (lf 44535388921869)) (node (lf 17047609574) (lf 138000521166896) (lf 17047609574) (lf 17047609574)) (node (lf 3219847) (lf 1071941381091704854) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 12482723851) (lf 127555698212902) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 981890277923356724) (lf 7449485359) (lf 7449485359)) (node (lf 134154714497172) (lf 138001460928574) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544902529118) (lf 6051198663690790535176) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14026940553) (lf 1138794) (lf 130857453863000) (lf 14026940553)) (node (lf 12953559227) (lf 8486421110491804434490) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357932668928030) (lf 1130496974890811412) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162407) (lf 1071984263790706696) (lf 3162407) (lf 3162407))) (node (node (lf 981886983952621706) (lf 123155503644696) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 127007486189767) (lf 918844282260521032) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 137999715860516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 738671705165316116) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 94565113954348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987)) (node (lf 83571943735320) (lf 936859778536783894) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 8781442897289941483546) (lf 548899)) (node (lf 58827831894059) (lf 8043699245025388494892) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 1008926170412744794) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 1130514570432561222) (lf 8523817079) (lf 8523817079))) (node (node (lf 5167751181) (lf 1035940073810214988) (lf 999900284157935664) (lf 5167751181)) (node (lf 3959857203) (lf 13690830900) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601361141784) (lf 138001058430984) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227907) (lf 7305604282303086018568) (lf 3227907) (lf 3227907))) (node (node (lf 5704425477) (lf 8412490000317058220056) (lf 5704425477) (lf 5704425477)) (node (lf 4362592305) (lf 125356808634426) (lf 4362592305) (lf 4362592305)) (node (lf 6510288977) (lf 134701985955862) (lf 6510288977) (lf 6510288977)) (node (lf 3244337) (lf 792710503452557324) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 426024) (lf 6375858207) (lf 6375858207)) (node (lf 127557309112518) (lf 9371981927318366765128) (lf 127557309112518) (lf 127557309112518)) (node (lf 59930565173291) (lf 134705745018918) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424613) (lf 828753600833699860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 1144008872681259052) (lf 765702102512386084) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 9150566939844758159404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322191048) (lf 9150612004428334268512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 1103503968455868496) (lf 1007675) (lf 1007675))) (node (node (lf 647199) (lf 1026940568519524363) (lf 130854232637508) (lf 647199)) (node (lf 104465954128038) (lf 1026943867054456884) (lf 104465954128038) (lf 104465954128038)) (node (lf 9224371956933029675162) (lf 1130534357481406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 792708305771692040) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 102264782405656) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 828752500785184780) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 112157300195368) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8486484170782192386124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 134702523875376) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 909808493555908628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 136348770959412) (lf 828755801064947750) (lf 1105927)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 15435907174) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 6051162634893771505672) (lf 2007277) (lf 2007277))) (node (node (lf 3288473613) (lf 125353654567012) (lf 108857557303364) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853205) (lf 1130517865075179532) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 7453376393276635529224) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 8412670144302153367576) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 9150593972437638709312) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008067021611172) (lf 1103478676735262756) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162443) (lf 101164465717260) (lf 3162443) (lf 3162443))) (node (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 1117004865827848268) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630414) (lf 1103512762401538096) (lf 139654017630414) (lf 139654017630414)) (node (lf 3441021) (lf 792724797103849494) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187435657) (lf 900825487650652224) (lf 1071984265803972646) (lf 110511187435657)) (node (lf 4228243495) (lf 12885426228) (lf 4228243495) (lf 4228243495)) (node (lf 14899888326) (lf 16443572347) (lf 14899888326) (lf 14899888326)) (node (lf 141304358756543) (lf 666607516205088776) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1130507970007253012) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863))) (node (node (lf 221197) (lf 9371981900930087698456) (lf 221197) (lf 221197)) (node (lf 8486430125394151096454) (lf 8412670170690432434248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1130496976098770982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 127553281114132) (lf 3342681) (lf 3342681))) (node (node (lf 56628003282983) (lf 7084387488397454164012) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 9371954912317672259668) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251)) (node (lf 837753097467133963) (lf 7453223280784909303834) (lf 837753097467133963) (lf 837753097467133963))))) (node (node (node (node (lf 1204357) (lf 1105960) (lf 855768597501820954) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553310987325458780586000) (lf 1026940568922259546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583256) (lf 1130525565549002822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774698310208405636) (lf 1117004867103031372) (lf 891809487940780080) (lf 774698310208405636)) (node (lf 1466531) (lf 1008922871206674484) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 137997836648456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 837753097467363352) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691389105) (lf 9371981919621785370682) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 138001997414422) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 936825693675896844) (lf 3424565) (lf 3424565))) (node (node (lf 122058542669978) (lf 954865381221548072) (lf 122058542669978) (lf 122058542669978)) (node (lf 127557309112456) (lf 139651399532616) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288176133265261609034) (lf 138001058709546) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359079) (lf 828755799856988180) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 116557292929076) (lf 792723700276658212) (lf 2483101701)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 15033253984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 1130534362313244752) (lf 1007725) (lf 1007725))) (node (node (lf 1187975) (lf 14630469639) (lf 936859785516154954) (lf 1187975)) (node (lf 12752142502) (lf 1144037459110920244) (lf 12752142502) (lf 12752142502)) (node (lf 1810525) (lf 1130488178260787212) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 101164197117960) (lf 3211535) (lf 3211535))) (node (node (lf 5972893719) (lf 864774698452910104) (lf 5972893719) (lf 5972893719)) (node (lf 6644392003) (lf 8486457142587358347328) (lf 6644392003) (lf 6644392003)) (node (lf 1876069) (lf 137999044608026) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 828753600296828940) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 1008922871206674472) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 9371927886321861476428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 134701986119728) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375481) (lf 7674755343157132083220) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 981886979388424203) (lf 1044931881713664038) (lf 581639)) (node (lf 8707709976289488486564) (lf 954865381221548084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076869) (lf 9372063008604333998182) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941693) (lf 7010393326728413020168) (lf 1941693) (lf 1941693))) (node (node (lf 5435957257) (lf 1117018061242564708) (lf 122052099637316) (lf 5435957257)) (node (lf 105015911276715) (lf 105565599039546) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 127552745070604) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1044943974328483848) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 9150539907251877609496) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 12885770304) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1130507971080994852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 891789696731480076) (lf 3178833) (lf 3178833))) (node (node (lf 88253503491431971867082756) (lf 15435874344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849485) (lf 8265123246295321624660) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 138001998348358) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 909820588183601174) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900803497552822404) (lf 1035933476740448320) (lf 1044931881982099498) (lf 900803497552822404)) (node (lf 35737416622121) (lf 954873077803057204) (lf 35737416622121) (lf 35737416622121)) (node (lf 14899888326) (lf 1103463281693196296) (lf 14899888326) (lf 14899888326)) (node (lf 1153061709118423230) (lf 738665108095549448) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 5570256915) (lf 83566373699608) (lf 5570256915) (lf 5570256915)) (node (lf 11732696719620923834398) (lf 116560715481146) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862863) (lf 1130514567077117972) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 7010429357724455305228) (lf 3162411) (lf 3162411))) (node (node (lf 761869) (lf 139648178307096) (lf 761869) (lf 761869)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 138001058676774) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 7010456383720266088468) (lf 3473755) (lf 3473755))) (node (node (lf 10847144907794593103878) (lf 9371783753541599313964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1130525565012131902) (lf 2056371) (lf 2056371)) (node (lf 954846692946640920) (lf 7453232287984164061210) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 286725) (lf 10200743947) (lf 765696603612069914) (lf 286725)) (node (lf 26940786663433) (lf 7822320301741961707564) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1117009263874359380) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 138001997414468) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 918844280247222279) (lf 1044946175633473578) (lf 352267)) (node (lf 11215908654132681310224) (lf 1144024264971190324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972287513) (lf 1103472077786349576) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018081) (lf 74772696449032) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 1143997876691861528) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 119859250413626) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 138004279754772) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 666609716570521612) (lf 3326251) (lf 3326251))) (node (node (lf 516127) (lf 1008900880973791272) (lf 516127) (lf 516127)) (node (lf 44535120437257) (lf 1008916274808094792) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 1130512369261789222) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 8781343814799604269076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 981879286095626284) (lf 909811793030365210) (lf 1597575)) (node (lf 837764100167843978) (lf 116559775957036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858317001) (lf 1117012562409242714) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200461544) (lf 1130525565817438282) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 139275) (lf 14228185172) (lf 1071984266475061296) (lf 139275)) (node (lf 1387172460461703188) (lf 1117009263874179124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 1130517864806744072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7305658325498614562824) (lf 3178761) (lf 3178761))) (node (node (lf 116558434312324) (lf 10200973336) (lf 116558434312324) (lf 116558434312324)) (node (lf 9445602264933595545776) (lf 139650460008506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 138003608223766) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 828747003226963980) (lf 3391803) (lf 3391803))) (node (node (lf 532497) (lf 1144016568389681192) (lf 532497) (lf 532497)) (node (lf 58829040083011) (lf 8486457149184428113996) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742821) (lf 1130514568553513002) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 101165002424340) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 123151745187851) (lf 101166076330020) (lf 4630814725)) (node (lf 95119232770189) (lf 9371972904725949218860) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 9372063005305799114848) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 138004682096728) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 1071971072872398928) (lf 1302663)) (node (lf 136352328261784) (lf 15435874356) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321749) (lf 1130496974353940492) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 1071957875511640072) (lf 3162391) (lf 3162391))) (node (node (lf 5972893705) (lf 109961363914776) (lf 5972893705) (lf 5972893705)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 1130525562596212762) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342661) (lf 765688908372852748) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 1035947767908483112) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 9371954907919625748556) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 1103496269726875696) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506553) (lf 765696601867108374) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926082057) (lf 102261695397899) (lf 936849888703545382) (lf 40134926082057)) (node (lf 3288719403) (lf 1144016568389681204) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 137998105485324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975227967) (lf 1044912088490803208) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456909) (lf 1144040758518464614) (lf 127556905533514) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 7822338323837052616762) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451359) (lf 1130493676355878932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 999873890375893000) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 8412724187497681911832) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106338197510) (lf 7822338331533634011208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643239) (lf 1103496268921569316) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 127552744783884) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 918828887084269612) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 9150566961834990714964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007667) (lf 138003608961118) (lf 1007667) (lf 1007667)) (node (lf 3539327) (lf 5906137110) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548875) (lf 94567328481320) (lf 765696604954247194) (lf 548875)) (node (lf 1333091880732491784) (lf 9150485875051465343020) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 9372062998708729348180) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 16443572292) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 981896874993221643) (lf 891813893100847152) (lf 1400971)) (node (lf 11879678096) (lf 1026932871938015284) (lf 11879678096) (lf 11879678096)) (node (lf 66526963769369) (lf 1130496974085505032) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 6493947543058389352456) (lf 3187075) (lf 3187075))) (node (node (lf 3556974613) (lf 7527046284777389129752) (lf 3556974613) (lf 3556974613)) (node (lf 17114325151) (lf 9150593969139103825978) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 137999715434518) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 693631310174011404) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 1144008871808172072) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614601) (lf 125357748158536) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080077512) (lf 134701315194918) (lf 136355080077512) (lf 136355080077512)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 11543863340) (lf 747687704002871332) (lf 1335443)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724066449) (lf 9372063002007264231514) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 1130534361910591562) (lf 1040507) (lf 1040507))) (node (node (lf 385035) (lf 1144030862041055243) (lf 114361557975108) (lf 385035)) (node (lf 12416606375) (lf 14630469684) (lf 12416606375) (lf 12416606375)) (node (lf 122610245001371) (lf 134705744773128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 828755799051681800) (lf 3293449) (lf 3293449))) (node (node (lf 1252017190694215686) (lf 7822257240352062128152) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1153027620096901296) (lf 109964048269376) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7453178237092054122508) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207314849808) (lf 1008916274136809512) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 99739700883462732043010058) (lf 9371900864724097204300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 138004279935018) (lf 7315693613) (lf 7315693613)) (node (lf 3244399) (lf 127555698065428) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 1105972) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 97318390243469) (lf 1116987273641803820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1144039658134257764) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 5460866824533992112136) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 1035951068926492768) (lf 130857454469230) (lf 1187857)) (node (lf 11585104751532957909034) (lf 16643981364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761941) (lf 1130512367516958732) (lf 761941) (lf 761941)) (node (lf 3293463) (lf 936823494653018120) (lf 3293463) (lf 3293463))) (node (node (lf 12349284500) (lf 112160387203096) (lf 12349284500) (lf 12349284500)) (node (lf 55530505183301) (lf 8486511185782886891584) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1103473179177041956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 101164465553420) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 1026943867054456872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710789) (lf 126457528238156) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040902862) (lf 1130525564072607792) (lf 16040902862) (lf 16040902862)) (node (lf 3375485) (lf 765702099425329174) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869320014209030) (lf 12483387450) (lf 1071957877524906022) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 1008911876090232884) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 138001997799494) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902529086) (lf 6124985639985762959368) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 136348770959466) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 918836585679126586) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382577569822) (lf 1103478675661520916) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 666609712141336588) (lf 3211559) (lf 3211559))) (node (node (lf 981886983751221386) (lf 9150593950447406153752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15503794375) (lf 112163608428616) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 1130525563267301412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178841) (lf 747678904554274836) (lf 3178841) (lf 3178841))) (node (node (lf 125355869642884) (lf 11543150636) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1008922871877861460) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 138001460527166) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 83565568262155) (lf 114355115524118) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682626059) (lf 936849887898239002) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 8265060173910305767468) (lf 58827831861283) (lf 58827831861283)) (node (lf 8781650092566125297862) (lf 123159932829786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1103496271203270726) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 127555698294832) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 1117004865827602484) (lf 3557187603) (lf 3557187603)) (node (lf 12691900407449987383320) (lf 1103486371437723656) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3252619) (lf 693629115311538184) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 774702705905336344) (lf 5704687637) (lf 5704687637)) (node (lf 175926223028272) (lf 9371972912422530613306) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 138000520839190) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 855760899175268364) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 136347495333928) (lf 12819095707) (lf 12819095707)) (node (lf 114362699792520) (lf 13422641224) (lf 114362699792520) (lf 114362699792520)) (node (lf 59930564976683) (lf 1130534359494672422) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 747678907909849108) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 102258474123275) (lf 1044928583044513828) (lf 1089541)) (node (lf 11068532859376786292772) (lf 9371927868729675431980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 941365585509941392) (lf 9371972933313251541088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089211) (lf 1130525566220091472) (lf 2089211) (lf 2089211))) (node (node (lf 647215) (lf 1035947770391609434) (lf 936857586492899398) (lf 647215)) (node (lf 12752191666) (lf 1035951066443415604) (lf 12752191666) (lf 12752191666)) (node (lf 9224371956933029609626) (lf 1103463281961631756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 7305703361494888349704) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 9150422813661565763608) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 738667310608580620) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 13690830888) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 981896876067078220) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 138001058758704) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 936830091722784788) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 139646432870411) (lf 7453250308979743342630) (lf 73735)) (node (lf 103915460010125) (lf 9372062976718496792620) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1144040757645885542) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 6124949611188743929864) (lf 2007261) (lf 2007261))) (node (node (lf 5435957261) (lf 15301927012) (lf 127556636950596) (lf 5435957261)) (node (lf 105016045559979) (lf 8043645209526441345082) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853197) (lf 134699570364428) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 7674737322161552801800) (lf 3244315) (lf 3244315))) (node (node (lf 3959676955) (lf 8486457120597125791768) (lf 3959676955) (lf 3959676955)) (node (lf 55531042021381) (lf 9371954901322555981888) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 792723702625468452) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 127555697999884) (lf 3195211) (lf 3195211))) (node (node (lf 55528894308389) (lf 1117018059967332392) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 1144026463994724428) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 1130534360165761072) (lf 958563) (lf 958563)) (node (lf 3473789) (lf 101166210138134) (lf 3473789) (lf 3473789)))) (node (node (node (lf 684626317392527492) (lf 954868679756480523) (lf 828759099868315690) (lf 684626317392527492)) (node (lf 7449468967) (lf 1116998268757737524) (lf 7449468967) (lf 7449468967)) (node (lf 1818834) (lf 138004682154094) (lf 1818834) (lf 1818834)) (node (lf 140203773386943) (lf 7305577260705321746440) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 8043735281518988918842) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 134700107071508) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 6272559594774731063308) (lf 3326247) (lf 3326247))) (node (node (lf 1812111373) (lf 10201415704) (lf 1812111373) (lf 1812111373)) (node (lf 1646665) (lf 954873079279550536) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 1103478676869480486) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3359067) (lf 6051225691885624573972) (lf 3359067) (lf 3359067))) (node (node (lf 10846892702916925472774) (lf 837764095804915756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130517868430622782) (lf 2007219) (lf 2007219)) (node (lf 837753102903230488) (lf 738675007189975066) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1335429) (lf 327691) (lf 1044939577489866778) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 9371864818334892130348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 125358956118106) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161204) (lf 138004280164422) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 918813498284261508) (lf 1008922873824018516) (lf 96762929381424) (lf 918813498284261508)) (node (lf 1466515) (lf 1026937269984591924) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1103490769484300296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 864774695634239512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744817) (lf 12483117114) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095056) (lf 138002265882646) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 76971719704588) (lf 3473717) (lf 3473717))) (node (node (lf 253977) (lf 981886979388424232) (lf 253977) (lf 253977)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1130507971483648042) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408231) (lf 765693306419363860) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 116553870114827) (lf 1044931881579446308) (lf 4630585349)) (node (lf 103915728511147) (lf 9150593961442522431532) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1117015860944126048) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 134705073340504) (lf 1007709) (lf 1007709))) (node (node (lf 1302673) (lf 14630838362) (lf 999910180299456586) (lf 1302673)) (node (lf 12953526425) (lf 1035953265466703924) (lf 12953526425) (lf 12953526425)) (node (lf 6510321755) (lf 1103472078054785036) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 891813890416492552) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 1130512368456482842) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 747674509863337996) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1035944469373550632) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 8412724216084984234060) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 138000521003056) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408249) (lf 909808494495481876) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 981886982677020730) (lf 855785095410728998) (lf 1122439)) (node (lf 8707655931444491223180) (lf 981886979388424244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 16643981418) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 630578719186059272) (lf 1810621) (lf 1810621))) (node (node (lf 401425) (lf 126453166194790) (lf 15569977412) (lf 401425)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008927827197329612) (lf 1130534357749841932) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3490077) (lf 7674755336560062316552) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 9371900836136794882072) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 1116998268758081600) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400242012121219110) (lf 134701180813348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 76971720081420) (lf 3211601) (lf 3211601))) (node (node (lf 88255274378863047984037892) (lf 868392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510062301325) (lf 8412697198885266473044) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 138002266783818) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 96762929217558) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803498022609030) (lf 12886007872) (lf 936849888971980842) (lf 900803498022609030)) (node (lf 35737416605737) (lf 1008916274136809524) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 1130484879457419272) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555359906676926) (lf 747672307484508168) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403094675) (lf 900803493189976088) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 9371900854828492554298) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862815) (lf 1130517865612050452) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 666609715228344332) (lf 3195179) (lf 3195179))) (node (node (lf 1279072873453092876) (lf 94561490010152) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 48933703852103) (lf 8265123239698251857992) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835916005) (lf 1130507971215212582) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 693635711039127572) (lf 3490139) (lf 3490139))) (node (node (lf 15503515811) (lf 8412580083304722071596) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 9371972926716181774420) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 134705745215550) (lf 1859795) (lf 1859795)) (node (lf 981868290710913048) (lf 747682206444732442) (lf 981868290710913048) (lf 981868290710913048)))))) (node (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 7305676349792728727578) (lf 548869)) (node (lf 26940786647049) (lf 8265042159511796252716) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 1144030862041235540) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 16442392644) (lf 958565) (lf 958565))) (node (node (lf 614411) (lf 954873081225707592) (lf 1044949474168406058) (lf 614411)) (node (lf 106114751766673) (lf 954875276826345524) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 1130493675550572552) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 127552475807752) (lf 17249018049) (lf 17249018049))) (node (node (lf 945853788618653843) (lf 774702702281457688) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819325087) (lf 9371927876426256826426) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 1130534358286712852) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 8191020978444014092300) (lf 3391789) (lf 3391789))) (node (node (lf 778271) (lf 94565113888808) (lf 778271) (lf 778271)) (node (lf 48933166948361) (lf 123158724870216) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 1130514568285077542) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342687) (lf 6125057704176870785044) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204363) (lf 1035922481355735084) (lf 127553684307994) (lf 1204363)) (node (lf 102266058326154) (lf 9150539918246993887276) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085573325) (lf 1144034160576118874) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461496) (lf 134705745313866) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 385041) (lf 14227767307) (lf 127556101013566) (lf 385041)) (node (lf 11363716796102272647188) (lf 1144030862041055284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 134699301928968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 747672310840082440) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 1116976278525083672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620231151800) (lf 9372062984415078187066) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859683) (lf 16443572246) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 7010456379322219577356) (lf 3440955) (lf 3440955))) (node (node (lf 794641) (lf 981890277923356712) (lf 794641) (lf 794641)) (node (lf 58829979623499) (lf 954875278302806092) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 1130517867088445482) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 909828289731313684) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 125351036878859) (lf 999900283352629284) (lf 9463472261)) (node (lf 130303739125925) (lf 126455380754476) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 126459138850916) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1130534363252768862) (lf 2056413) (lf 2056413))) (node (node (lf 1695879) (lf 1144034160575987723) (lf 15570763864) (lf 1695879)) (node (lf 1531963) (lf 1144040757645852724) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1103478675124649996) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 855758701897170952) (lf 3211543) (lf 3211543))) (node (node (lf 101715094446217) (lf 9150485864056349065240) (lf 101715094446217) (lf 101715094446217)) (node (lf 1017928978064261315) (lf 119859653066816) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 130307497681061) (lf 134705744920602) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162439) (lf 1044928581433901068) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 119853881704488) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 125358016593996) (lf 51132727140427) (lf 51132727140427)) (node (lf 140203773452495) (lf 1130517867491098672) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539321) (lf 855768595756695574) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79790579942186610048679940) (lf 102263910383674) (lf 101166210547750) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 918839882200645684) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283858) (lf 137999716098084) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826975096895) (lf 666607513118081032) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940557) (lf 1106026) (lf 127557308186704) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 8043699252721969889338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756454942) (lf 1103473178103300116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 127552476348424) (lf 3195173) (lf 3195173))) (node (node (lf 837756402512576650) (lf 8486511163792654336024) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13490512067) (lf 8043699260418551283784) (lf 13490512067) (lf 13490512067)) (node (lf 131407277777095) (lf 1130517866685792292) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 1071984264059142156) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 9371927890719907987540) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811091) (lf 16443572408) (lf 811091) (lf 811091)) (node (lf 83571943604235) (lf 936857579513495574) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 286739) (lf 105562176487464) (lf 7453277323980437848090) (lf 286739)) (node (lf 1400875) (lf 9371846803936382615596) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8412724223781565628506) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 134706147213380) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 981896878281670732) (lf 936849889374634032) (lf 1663115)) (node (lf 12886352016) (lf 1035940071326974004) (lf 12886352016) (lf 12886352016)) (node (lf 66526426767385) (lf 1103478674856214536) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 7010456377123196321800) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 7822194189957278826520) (lf 5704458261) (lf 5704458261)) (node (lf 1144019871287689374) (lf 9371954898024021098554) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510338137) (lf 137999849668630) (lf 6510338137) (lf 6510338137)) (node (lf 3178801) (lf 738667307118805004) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 105557411659816) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147913) (lf 9150611991234194735176) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030211084363) (lf 137999850078246) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 738671708655091732) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1116987274648551468) (lf 1044926384021225508) (lf 1597587)) (node (lf 24741897609229) (lf 981879283881033772) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 1026943867457142880) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007723) (lf 134704133767248) (lf 1007723) (lf 1007723))) (node (node (lf 647179) (lf 1008926169741606923) (lf 12348751940) (lf 647179)) (node (lf 12819308711) (lf 1117012562409111604) (lf 12819308711) (lf 12819308711)) (node (lf 120410684874907) (lf 138004279656456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 765686709349597192) (lf 3326217) (lf 3326217))) (node (node (lf 1252017190627065862) (lf 8043618169236979400728) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7674539165976971395084) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 954875276826345512) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1130534359763107882) (lf 7315497005) (lf 7315497005)) (node (lf 3285391) (lf 1044939577087213588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 425995) (lf 127554355396644) (lf 11074117765)) (node (lf 130304007577765) (lf 1144008871808679980) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 136354743648356) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 630578716099051528) (lf 2105565) (lf 2105565))) (node (node (lf 1140957193) (lf 15033491552) (lf 127556100227134) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 17046683700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761933) (lf 1130514566540247052) (lf 761933) (lf 761933)) (node (lf 3326231) (lf 74772696825864) (lf 3326231) (lf 3326231))) (node (node (lf 101165338624136) (lf 8043735262827291246616) (lf 101165338624136) (lf 101165338624136)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 1130494776941264932) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293511) (lf 909828289194442764) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 15033172008) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 9371981929517390020684) (lf 42336231399437) (lf 42336231399437)) (node (lf 17047609550) (lf 134705745100848) (lf 17047609550) (lf 17047609550)) (node (lf 3391869) (lf 792723697592205334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 84122371432581) (lf 1116994971229945914) (lf 7674737338654227218470) (lf 84122371432581)) (node (lf 4228243499) (lf 1035933474257109044) (lf 4228243499) (lf 4228243499)) (node (lf 134155184283796) (lf 138002266234954) (lf 134155184283796) (lf 134155184283796)) (node (lf 14093884496544902398014) (lf 6493920521460625080328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 936845489248239752) (lf 16643981319) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953559213) (lf 112162668904506) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 792714906532446228) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 125354526933016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503777987) (lf 8043735289215570313288) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 134705745002532) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227993) (lf 101165002047508) (lf 3227993) (lf 3227993))) (node (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 123159530176596) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1103490773108179006) (lf 2056437) (lf 2056437)) (node (lf 774702707851493400) (lf 15569977366) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1106053) (lf 126453166161960) (lf 101165405241370) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1130517868967493702) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 13690830859) (lf 1071957878195994672) (lf 112711552868493)) (node (lf 3959840803) (lf 1144026463994478644) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8781343808202534502408) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691421881) (lf 1035930175990972474) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 16845832214) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 76970377527308) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 139646432870440) (lf 14966579355) (lf 14966579355)) (node (lf 127556839325832) (lf 1144024264971468872) (lf 127556839325832) (lf 127556839325832)) (node (lf 61030076604459) (lf 1103478677137915946) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 1044926382947483668) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 105557411659787) (lf 828759099465662500) (lf 872488965)) (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322190992) (lf 126458870415456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 134705745363024) (lf 2056411) (lf 2056411))) (node (node (lf 81605370723245044590002182) (lf 119853881704459) (lf 108863999901766) (lf 81605370723245044590002182)) (node (lf 12349489318) (lf 15033172020) (lf 12349489318) (lf 12349489318)) (node (lf 9224362949183415074970) (lf 1130484879725854732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 792708307113869320) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 7822284261949826400280) (lf 48929945346069) (lf 48929945346069)) (node (lf 5570617411) (lf 8043735284817523802176) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1044925282898968588) (lf 3408193) (lf 3408193))) (node (node (lf 3422904355) (lf 1117004865827602472) (lf 3422904355) (lf 3422904355)) (node (lf 120410282221763) (lf 119860458373196) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1103486374122078256) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 81369766592532) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 864793387331960843) (lf 828759099599880230) (lf 188423)) (node (lf 130303739076749) (lf 864793387331960884) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 136354877866086) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007229) (lf 6272523563778688778248) (lf 2007229) (lf 2007229))) (node (node (lf 139273) (lf 15301640203) (lf 114355115524164) (lf 139273)) (node (lf 105016045559963) (lf 8265006138411358617658) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 891787498916200456) (lf 3326235) (lf 3326235))) (node (node (lf 3959644179) (lf 954846691000483864) (lf 3959644179) (lf 3959644179)) (node (lf 97926090784102505085681668) (lf 125357211287616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 1130500274499485732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244363) (lf 855760900920426508) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 1144039658134208552) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323595) (lf 136353133035596) (lf 130306155323595) (lf 130306155323595)) (node (lf 958547) (lf 16443179076) (lf 958547) (lf 958547)) (node (lf 3506557) (lf 91265370996758) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7379382255801213173892) (lf 981890277923356683) (lf 7305703380186586021930) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 1144019866924613684) (lf 7449600047) (lf 7449600047)) (node (lf 1720518) (lf 1103458883646619656) (lf 1720518) (lf 1720518)) (node (lf 1153061709118554334) (lf 666607517547266056) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1812127763) (lf 17046683659) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705583) (lf 8265096210403906191418) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603743) (lf 137998641954836) (lf 17114603743) (lf 17114603743)) (node (lf 3408169) (lf 6493920523659648335884) (lf 3408169) (lf 3408169))) (node (node (lf 172045) (lf 1143997876692402200) (lf 172045) (lf 172045)) (node (lf 44535120453701) (lf 116561655005256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999206) (lf 1130500274633703462) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 6125012668180596998164) (lf 3391835) (lf 3391835))) (node (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1026937270387376212) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 134702925807678) (lf 2056419) (lf 2056419)) (node (lf 900803497418096664) (lf 6272640667264605274138) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1597573) (lf 94567060111404) (lf 891797393312874522) (lf 1597573)) (node (lf 102815948431523) (lf 8043735273822407524396) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 1035947768177016922) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583256) (lf 1130534361642156102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 1026937269984591883) (lf 7674737344151785357360) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1035944469373550644) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 1130512367248523272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 738665111585325064) (lf 3449251) (lf 3449251))) (node (node (lf 116558434312338) (lf 1008889885857579032) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557171377) (lf 1116994970223198266) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668572) (lf 138002668584982) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506485) (lf 127552744243212) (lf 3506485) (lf 3506485))) (node (node (lf 532511) (lf 102261695397928) (lf 532511) (lf 532511)) (node (lf 50033081294923) (lf 8043735291414593568844) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288167125515646877738) (lf 138000118349866) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 828759098391920660) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 119852807651339) (lf 101166076166180) (lf 2483134469)) (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1144037459111002208) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 16443572312) (lf 893021) (lf 893021))) (node (node (lf 1695889) (lf 14630469643) (lf 127556906319946) (lf 1695889)) (node (lf 16711688377) (lf 15301640244) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1130493675819008012) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 936849886690279432) (lf 3260687) (lf 3260687))) (node (node (lf 1677893641) (lf 9150449835259330035736) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 116561118134336) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 1130514567479771162) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178821) (lf 1044926382410612748) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 116555346772008) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1008918473831350348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324271) (lf 1103490772168654896) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424633) (lf 936830092259754004) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 1008908577555300359) (lf 101166210383910) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1008908577555300404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 17046683754) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445858999802391134396) (lf 7453115184498247565320) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 663569) (lf 15436144742) (lf 936857580050448454) (lf 663569)) (node (lf 102816351084699) (lf 7822320309438543102010) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 137998641578004) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 909801897425715208) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8412697165899917639704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 136352327729216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 1103490771363348516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 127552744620044) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 139646433312808) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472298815690) (lf 8486484175180238897236) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 974899) (lf 134704134553680) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 114361557975062) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1138699) (lf 12885426187) (lf 999900283755282474) (lf 1138699)) (node (lf 91880723694654925561987088) (lf 1026930672914726964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 134699301388296) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067257) (lf 792708304429301768) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013707411) (lf 1026904284635398168) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 8265123232001670463546) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070927) (lf 134700107235348) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 7305577262904345001996) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 837764092583575592) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 981894677043822664) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 134701315031078) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539291) (lf 7305604288900155785236) (lf 3539291) (lf 3539291))) (node (node (lf 126455045701766) (lf 105564659515436) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 126458065109076) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 138004280098878) (lf 1859763) (lf 1859763)) (node (lf 981868287690473483) (lf 8781397861293667696666) (lf 981868287690473483) (lf 981868287690473483)))))))
set_option maxRecDepth 524288 in
private def p36590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463c8f6c0b723d71af48f4c6950dde468234ccd9502d646d48e58dd5047e36bc1368deb1ae206c48cc80d71966011c8f481951a56352c07b805d00b207d437880750d3204c43658126a3d318e431a85fb23cf0c3c8f2c31b056d472e6f58d711b2a06c48da808902d61924322863904f2096c113802d237e352c04191cb01ba46ea8e5c639236a0224113802323320fac8c780cb0332391a8ddc26700b246b405b4deba36a46640b58245049a013c6d78dd5010a09946f580c502fe06640ca8e471a56352c8c7805701ba02dc35e86950dde45ec6ca91a1040a32cc03a8131239537ae8da816b049a192432186390c6a37ac18782af065937ae6f591bb1965202640486ea9bd746d48d38d4b009e46646f5805d00ea051c0b88d06a3c7062409351e18afe07a28efc68d0d8a04a28ddcd95236a05ac1268dd5040a09146d781b504ca46ec695514984fe45240fa51dd8f921baa8ecc05d00e946d666e91b5032a47628dac16b23ae18e431a91b5061d476e3e586d2a3b305cc6a551d78c92191431c825f04c6475604691d4a33305ac32486450c7218d405c80bd061e0a1c8cc825f04c647560de8226a33305ac31c80bd0c6a0c3c1438dd5062202fc05c82290c92190c31b809701ce038c1de8e3b065a32cc71691a3055e01540438d9504ce08148cc51d38f921d1a8e8c0b70d7a473e34a874b06b947363e586ba82d705ac6f551cb81ee015c8e251ada35a1b028c1c6490c8618e431a9182a373466c3705193a32605cc0448cdc8f3717ec02f82b682d718e431a816b1baa0c6c18780bd051105ae8d98daf0f3608ac6b8822d19ba013c04482650c7218dc8d191c11966026c05e816b055e352c6958d9501ee06d48dc51c981ee471e05b91c58d7a470e34a86c902514706027808901c6026a8dfc195123146f6027809aa37701640fa86eb0d1a1a9406c91a3237204e40018066a373016409c8205024e07d48cbc6cb0f5e1bc28cac12700ce209636288098f921a923cdc8251bd60c6c6ea88090f3607946b88201055e3652412c8250c7218d41874825a32e18dc41280bd032a46528dbc38d08e546d618d8deaa36718e48d8c08d044546be1ec83bca263023c89851ad83ea46ae34d86f2a32f18dc2fc9196901318dc2fc89831012465e0cc81951c8e352c24d8e2d12ff453423d48098c7218d4404830e901b011c03a47a38fa21e8a404cdeb0622261c31c897f101a07b46d782131012202c31b8983234618d418d8dd52332037471d919f07d6463c1d491971c8e38b4284842f077946a637980b70d361b020f6c639044507960f2801d03d9469e31c8637234b022c0b551a3830634aa8d0c1b503e9467e13f919d816e1c3c8cdc7c90d71466631b80e104fe1c3c34686b9016e0fb41f7918ca32f18e431b919302d6352a8cacd4b232705c40b98d0719ba4646026809aa31f18dc1fd83f7231b387c8a68e2ca31706648c4c5f908e9461e02e807aa30703a48c0c32d061d45f632285f70bde012c2a850f58c6a294a63ac6130cda43d430d479b8c8a17dc2f7854b23021e6c63a857d1416391432285f70bde460c70f806122fa15448c2c01f0062078a8c1c3791c2146063cd8a5098eb31d42c18a50a2ff19b4351c7db0d461f363e6864098eb19142fb85ef0a95283e32385f90bde119a48cc6390c6e20ce045816e8f3719142fb85ef05e6152c63a86350c5617e487b8a4f1066283c2bf8a490a5a185430e87bb0d461e6c2ad835b08ed20ce31a8637146a18e44fd88331c8a191c2fc85ef091e120c48c8a2908d2045c0b6815b1a9543de30990f6a2fb17e41b9840f08e945ee1578deaa2f317e423b517781920c3a8bac2bd05360ad28b3c61109b6119a0e3d1670e4507160e281c70c0545ce30685810c49187e23087690c3e1a8635087c4a2e3184c8b5516f8f7a1c663e887188d3f1efc34f87390629189e3068687057e189a8b6d133006545ae316866ea2d31f6c8b3c7dd0e2d44d6152871b8c8244d438d47b78f6e17b23b3c7c10ecd1dd63ba87dd0db119e631a8678a2cb01440f351638ec645863ee8774a2bf1f0438d515d805a00bc29c515b839608828acc4db087716c41ef4433886602fc21d4f5d9eba08c484e5157837e06f48a35155a28e454e04681bd0441454602e80e900e9453e07f811aa2330cf488c514d811e102419e83c0a2970a048a4c6eb0f921c3a173c63905da0b9a8a3c63905cd451631a868322870bbc32f51418e9a44fe3d786caa27b0dcc89dc5630c0544e606180c7006544de3208793226b1f043e95133837e0704301513188160f02897ca5105da2c8a896c413019544ae2fe8474a2530fb420f47818f921e02893c4d907d1449650082ed15b9448e02e839100f144863068626a23f101421c511d80ba03a403c511b8f921d6a88cc08f08120ee288bc6430c8e149228cc5190a2e197a88acca1093632aa888c4032221444e02e8403071a0dca888c38d0871443e32083150f9e1f4439b510d898218c41d385a72217127c320877522131f743e651078c0a18742a087bd0f231f443c851058c821c2c3d987d4a20717e42f991018b6a43fe26c865ea1fb18c426083a7094943ee25e84a0a1f310a421880caa1ef187433690f58f7643ce3ee87daa1e304140b450ef8c0a12243104449888e112401950ed8b52277230dc6050c35) (ReplayFast.packedGroup 6 0xfe41fe92588d2345ec91285bb1902037402c826b19e21fb46468085016e1aec35e86910d2a1bf437789052451240602c917b04d6021405b86bd0d2a1bbc35d86910dfa06d4480522984d649dc9148ca10b2e25d493cc13b195148a631b85f7073a453492c857b0ab248a293bc1b5010a18dc2fb82190b2e32848a692718af64712482c1b5010a01641358229120308642cb927124b11fb631c808d0446089c8eb8245005a06bc64391bf2376020c64145bb81ba18e410285bb011a088c11391d7004600b401891bf120249d404187ed02723422480c63707d60fcc1fc83ff0782388471280e70332032a2ddc20501ba016431a927924ee0fac1f983f907fa49ec2dd868d0d4a49f468e8139120a16f4480527d8c6e453492b8d1b006e04e4033527b8c6e36948a68da0a4f302143f681391a2149de10280dd00b209ac31a80b70d721af434686950d4a1bbc8f68d110272019c4828901000a16e40fb51ed80b209ac8f65275811a18e411381af237549ce0da92718ab207ea937c7b90ddd49b607b9212a4d734446758c8d24d304d4093525ba4b6358a643c201040a321a933c231045a3542932c6e30d531ee435445bb80b209ac31a86b90dd602dc1fc83fd24b2081491685bb0b82277a92cc6371942453464f522599e2489406e8d0f24b205fc0c491a71a5d489631c807f010602146978d73032a489292cccf11a1e49648bd926104d6484a931c0570251498631b83f907fa497e6c3914d1b09484e02b9212a4b303c407b9258a4bb0a8c0e382ce8e471f74391525b845208ac8d98da4a4b346fc69752578c6e023c8a683bd199a0f6470b52558c160a8c929d16f0c3949461158cbea49f361c2ac8e128d671f2c359519da33a0a02884c5ed0c8244243da46a38d4619ba926c6050d4645c2925c0e72379492605b86bd0d2a1bbc0fc52478f961bf2922c059245948a631c922918a5490e6c38ca1245a03648a552418d721f2435851ff811247fa91fc0370d3601ac0fb86a500261a343a3835ea35f10048d7523d87f20ff470952058ea21a7605b869d0d851a6e37586f30d1a1a6c352874f240948ee35e80b6a3df47bc13586390c6e47cc6998da1191a0ff46108b1902ba48e605b86b90d7a1a3434a86a50e964816902806aa46f02dc1af86bd246b1ee43a552338de61e143a7523180b2016c6c2522f810a09ac31c8637245e0fcc6298c2116320844140870f0d1a1ae437580b7245a0574697522f9b16385c91683fd0de61a6c3a78362a45b06d40fb522b8ab2489a8d7c0890c6e46ba914c2111631489e19a8364a44b2464911c02d044d488602c863903ea46840d782271b31487e31b83f907fa47d66e1914d1b81471631a8a47149616e45295181a29a386a678d18123ae46cc1578cf11b3546d607880f7237e34ca678d17b055e017c32486430c7218d404291b5065a0c3c05e817f0332065468b91f5238a04c40998075009233c290ec9dd0422268290dc0670006049a90cc04b2245485e07083f3241548263e58710a36b0abc6da51a3811e10040655181855e468c8bd9181236a05fc0cc81952411485690680b6a4231ee43645209811246648f98db52412013c02f8075026247d61358d171a6e015c07b80dd024e47d4906c6c90f721af2904d1f31a2e4716649805704d6036469b91f5027203dc8e251e1a27e049a8dad181234606ec02780892332017c8bd86390c6a0c3c0658311234e46d411491f303fe48246da83eb00be17dc8f0857508060dac03c8d1700ae48328f0c1bb00be15ac8f092111a2d484e05b86bd0d2a1b24097521180ae0fac2fc920d241f101423d520d84d647bc905c0b70d820a0e14187158d361c52904cd17031234da903c189031a3492902c00706bd47868f08078a3e7020c0428d32a3df038406c8ca4a36b06ec02781e2a34702248cc805f22f6192432286390c6a17ec2fc825b23de468c1878311055e460406591a7236a47ec08391f31b36345c6da8d3704e2062404183eb0bf217dc02b919f01c203646f08c93008e100420183472271480e69a81891a29480669981891a2147ce6da91f31ab147ee0449190a3e708ac6cd51cb8f921b128dac2af2396011c8da51a38c921914044919904b645ec05e817f033206548f8808504e247ec8f982af234647fe023809aa3fb07544f651fb80be355c6868d2d1ada03741ff91c9026204cc09c8ce5190e013403a51f3a2f602248cc91f104e202140ca819902fe02f4324864504b618dc8f98d351a2a37341ff91fb1922011c04f91fd2392037c6e383d91b86165c24d89c6a393015c8e451fd80be04c403a51fb80ae00ec06b813923f3019c8fbc0b72337466c35251f3a2f602248cc91f1033205fc11582af01ba09c404291f30e1e1a3435c91f59a2e379402b83ff016d47ce1388280a3e30abc6cd51ef803a472e32486450112466412d82af2302026a8dacd59234736d41038c92a303192432186390c6a02f48c051998c72070c113517ba2f605aa6f5c1b3010a0f647088e2d008a0ccc00a416b9bd635c48da91990bf236540b582031966392c02e804700f21a661c7847682d7468c6f58d711b2a06c402c91b5011246640b586390c6a472c6ea823f1b5e0214136869923de0c3c18d81f50dde1ee43cd86bd01960fac05b51ef82d646d411f8daf04da021402c81991c8e)) (q (ReplayFast.packedGroup 6 0x18d431c85f924b60c3a482cd39051e350c32386350c8618e40768d410a4a144c5848c3f05ea2d3a380c0d900d20e1c69d44699ad611a469a81091a6e49fc15e880b237a34b40728089026229c469c91bf1a1246641448057120a34cc8f982290d9609bc0d987af0e0129c62348d35021234dc93f82bd101646f469680e502620abc6978d09051201640d88905045208fc3658d3323e61ebc13687018e020862234c0dd0c8e042493f8d37057a04c44ee85ef0bf2202c044846914e20c4c0d4819f1a720abc6978d0902960164100890500ba011c0718d2d1a921b1403c809d24321f241ba83c31a821d6c2114a7194e2045459e51bd8112039412691bc8d3b1a743b052818c5618d431c8977126224ec17a897ca4ff4a0493f528392ee24c417a893aa503042432385ef0bf2255e2348956a4ff248c68481371a852a864ab8923021e2a824abc10d022a255a93ec509081e11da93cc61d24ef19043de87d10f9d49c638e86f98f661be2933c5f908e5466e05b919b00d1348e691813b028a3202691cd23027232a292fc6470c6a190c6498520a4bb173c695461f8c0a10fc24384bf0c3d1a863508768a4b7066423a52518c261872921c5250a1148969128d768eef1f443bb52298bf2137c23a47bf8f821efa90bc6c1016d1d963e88764a3c3182c14982a4a38b0f046f951c18c722c728dfc5fb057546d618d8d368b9348b42aa85c8a3230a4c151518ba4ae37ca8c1cdf307f238020f6c08b03d945f60d78224a22b022c31b86391bd138e604586370c7200e46798de981fa05b26acc6351927101c2e747db8fba1f6c8b846958d2a26223cdcd330b2e34fa34ac2791c7233c48bd86950f3635ec10082051ab2324c6f49115017a460a88ac04b0bee01e41c792709c731a542fd8e39056d43d688a8c829ebb05742728d449c7318d42e585f90ae611ec714c63519d3104c2e74a35880e032a519c26504ce35ca4c1c0571b5246d40c8812e8d2b09e434a92252316260c5198a35055e343c6978911191604e48be491180922442672c3fb07ee497a51ac2af1469321e2b9847a946b34bc0b88ce8946709e491291bf005a006c15789111916078c1038d4e93f7038c8ff49838d2a09e491289fb0c6e260c31a898d0c8e190c20384130a420abc4c284e11b2127ee34a8279244a261e31a85ce921302f406091909017202c65b81711975202e0bb817319c11a5632385ef0bf21a544c38c871212051c23482c101ba16dc17986370c5618e4405820113f628cc4fc89ef02b625f63058e28901746cc40589811c7225f408a8cea93f7181431b862b0c6a18e410090f713f628d44f8815b1c51242664389870d2a46cc32385ef0bf2244400d8049009646fc23680dd121233948f982011eb9339667281331a193d768d98e391302043c675490991f20804484491180ba18d403a80bf0b9d242631c89090c6e2444025815b1a59321e4c38695236603747ae801b237e47cc8c590f51c720814643804f00a231e40bb8c7ca31718d431c918a9ebb18d431c8f5d2317462c15e830e9ebb46cc7ae91bf23e61a5406e898721ea38e41028c81190649e48be51bb8c6a172a8bec6370c7224440ad8908a1eb32346888205027223e271cc635036a38e48dd4f5d8d2a18d47ae80c90b9d3d76016869501ba261c13380590c6a18e4187831103c6321c405919f1c730fac2e749878c6e18e40bf91a51ad51a5634a8637130e45ec0f791b30bee24042cb90f50b7238e48a6857b148d38e60c18d1c930f1a540bf86370c7228bc4c389f5040205746b5863913ea0bcc3158919005a006c0f18c6713d638a6149925c9ad7060c0c08d089203060c68847ed8af6453492146958fda08148bd91b301ba35ac6468695120135ae3f6820101ba09e403d90f5026245ec13380592366051c6b58d511a1a339404281b501e647842e04d6ba36635ac0428081238233126b5c0dd04f201ec098917b04ce01648d98d6b1a2246d409386cb0f5e1afc05b83f907fa49ea6b5c04b04f201ec0a380dd21ea04c48bd826700b218dc31c81b52382078c014802d02da17043d786cb120a337c0bb8cb8920b049c07b80f319c1170602c86bf0de202dc2e081fa8fdb43d48bd826700b2261c40585bd01ba467237dc2190d2302dc8e686fc8d1b1f2437d45bba4ce4944662407b8b7645ec91287ed0d22016406e826b010e02dc35c868d0e1e1d6c8bc805d01ba48948bd826b19e2191431c86350bee17bc482807500f602f4071838f061e475c2bb854b062246cc8e2828503ca499c1008cbe920b35ac482838f071a38e26b5c04723ae012c06e8cf122f617dc4828375071e108420e85770a260f148e28f5d1ad524168be801f00ba33c431c86350bee01f405e80bf061e0dcc15f858d0aed1a462dd805d22f6489402c826b0c7218dc31a8905229a1a44714807d00f602f4071804b061e333c92d83110102485a714c637229a0e3c714490580ba33c48bd86470c8a18dc2fb857b120a48a493b808f07820ef400f83e901c601d293bcd1d249e25c409d8e22a453017432386450c6e02fc0618075003e011c02591d707d20efc92d91c4920b33c42fb857b00ba45ec31b80eb00ea006400f80470096475c8e2925b08020f023f6c5f907e60fe423b869180ba18dc8a68e2101d60e3403e45bba2f648942dd86910d2b) (q (ReplayFast.packedGroup 6 0x1ebc39886bd0f721d2c35d87cb0dfa0dec198835f0aaa07fc0d79287842e4a1c17c52d3a54e350c39292d1833a4b3e3cd8d4a8767165c1d952cd8e4a4a9c6a18d3302fe4b2e02a92c9a56e344294ac26f25294b0e96091df0e4a4a9c6a191f302fe032406280c100aa18dc1e091af258636bc6cf827724ba02da963c4df258b0d6c933525d8d7a1ee43a5832f006201541bd925d06bd4b0e39292c3197205cc68452c38e4a4a9c6a191f3258205fc02a826f016e1af43dc86c90d721f243528139161234ec01e837b00d14b068ef835b0e4a0ff41f7923d1a964afe71d91af02e6337288dc51122354aee1578de4a5231aa43af518ba54e462c95d8db919e24a446e852bba316032431a92bb243e173c6ea52bd837206dc2d79108a53718d494d43ab84de0b24008801302be0eac10e52bb8e4a4a9c6a191f323163664137817f00aa02dc35e87b90d921c948c58d3502fe015495b8d14a473015491c52b9816e1afc3d7873105f149b61bd8e10a43b49b4688520ba29a38928e2d2a71a86367439291f30192030402a8637007606cc00a8219065e165c8e2518b8c86192495380c90c6a173c67883291a861c9431b86392316482c5a38adb16b608440ad8d32a417350c31c831304fa48746ce518ba54e350c06486350b9e33c495986430c920ca4392817f00aa482c189918b02e634e2905d1f30c6a18e49058b6115b62d6c2de92811c01462e06483131c024ae41f983f907fa462a95cc3130e4a34e49538d4323e605fc02a80b70d7a1ee468c86c9256f04e4584523da47a387c1fa8e2ca56b1ae405b49f386260b244f952b3a54209a46ce52b1a3e634cc0da91a8a55f0b2457f52ada55a09d413b8d7ca55b36541398e00a303460471252ab84520a02951c6a525454aa62cb8b02a54f4a9c8c451a9a35207da953c5fb03320aea952c5971b394a8e1b9837500d54a7e17982baa44f08a410b521b80aa080c01d8066a3bf03244c347138d521c4a8e1c05500d2477c352518f9bda34a61c38df88dab470c36a4ce58272035c1028267232924466d78d011ae11c9606086370c72065c90d87251b2233946b98227005a05b2392c197019218d46a1929f1222463c39249118c6e17e4042808712fe3692392cd43032e06540bf8055244e367406b8725122202da392cd43019218d42fc82770e4a36ba488c9111a51489e694813901ae34a40ca817f0192031406080550c6e18e40b6802d005e03c41e081270d961ebc35f874d016e09bc13881ff1be638042aa8573244e37c2950c26f04ca36e294fcd431a52065c0ca817f00aa37ec6d480d7010a09bc94f80b712231af43dc86c912214a7e0cb80c90c6e18d494e8e25229a386c1fe85cf1c8d4a76064863507ea0fe470d8e47253715cc2e94ce5a43633940ca8d7d01ae054c0ce817f0192015431a808504de02dc35e87b90e964a6c6c385970b9e365294dd21b19ca032406080550c6e45341e08d85065e4a661ae8d8186f63602672c63719c9463e1ff85cf231d4a5613b8daea50b0c4c1424e1d8ae64a4470e525d8aaa07fa694c1971a4a4a140ca8d192436343c6a18d1104de035c0bf8055010a02dc35f87af0e62497468a831305f634a433492911a5549760cb8d25250a065468c921b1a1e350c688826f01ae05fc02a8085016e1afc3d78731019218d494a925ca52f1444210529582fe02f433482fb25270c441475291819218d42b485d2a43706542fd81ef0575465602a921b0f0a1bcc0fa800f000a465290dc0550d5a1b3490d528f87fe463a946c055027204b2945c7af0e6124460bf80c100aa18dc31c81391222049a8dcc0b7237206b2944c0bd051d4a1e188822905114a1631b83f707f634748a68d1aa5070fdc05b51cd802a02dc8e6868e8e071e143814d578c72355c8ea8d98a5034a046a54d01837a3402940c2c91b5d1d0e3dc8742a4ff06f412f47518e6a1d4292fc31b051d496e0448639047e088a928c04f048a48a60de81e2a22b02dc88a841aa23702dc2109115a2361ae26f4cd99059236e26a1c08d2331340631c808d04760892670c31b0575321e35486b4961303dc0934a718592085a4abc085042d248e3029250920b0bd418a419d80f6018c0ce91150295067603d808b0c6e18e40ce813f027237a466f4725990e174a0cec07b0e4a065c0ca817f033a0c4431b863512ee258449189051a323494270866912d2497c69549058c7201ec0458637120a2446078816c920b035c31b89610c7218d44bb805500f6022c32385ef0bf2049c36287c90dc206b4270816d01fa255c6804725a34e01ea380c7df0cdf1f443924469a4221b8a0cec9dd033a2c2449d8469062a081c940892288d318dc4b08639126218d44bb86470c56190c39b873b0fa21cf439287e5059e177c33784df09c2147c4b4419d80c6348a03dc9dd0c92190c4828d350e0201ec64182051a6e34bc1578d390652342409c8b0880f71c044828d3508d233843248643122225d40d0819d16b60cb403d83288e0311a46708905026234d46848d6b00ae04b436287c90d4a29c46418d430e0200f469d4a71828e34da482c46919c2191c31b85fb0c6a190c2fc890500ba0124074807900ea051c15a8a71060248a46a2847706d20e349214905990624148da89050bf6342415a82bd027225d2584c6350c724a0a482c90514e3) (ReplayFast.packedGroup 6 0xfa296dc40101da464e8c983c0a5b30c6c6bd4e01a2f638024c1c6c91306344266ec63719ba45349334289811e093431c80cd01b2033c06d8289044e008c06584011b8e496c66951ad806e025266ed227093638b4947818d010601548d68da504e2035c66e52a3817e0a3a8d6d227093638b4947818d01064b648d692a2a5b303640678dc324b6333a66ec0b70d7a1ee43648cdca547015431c808d2332089c6c38023006206bc0de82751ac602dc101803b0d7246a43e485552546493a96ac2af1bb94b4e02a91a1040a377418d8dc2a35b030c913849b1c5a4a3c0c6808300aa18e48cc82271b0e06bc0de82751ac602dc10191aca5871aa437f52bd87da015419a92bca583015495ec37f06bd4a9e8d0929d0d35379618d8de499bb4adc66e529d8aaa172a686cd0d016d4a4e3ad841ca44f18d42e7920b8bf2104423d518d8c72023411380232319477e11689f2a31b19243228639011a088c11380cb037a46328e2c05506fe0d8a8c9c0250195463e2068986a31b039c1314e1d8c72023411380310c6e10341e04deb80aa18e46d28e2101ae02348cc822706fe361c0de82731ac602dc101803b1a1b1af4354806a8e4b335c8d78e34851336a46628da7093646bc6d2424d81ae4a9c39280c90c6e0a241268d3d229a4a6c96946d58592057a126d1df1bd6066412682890e4a4a9c6a191f302fe032402a86371c3a34348c5914d1212460c07b82c90daa057a8c5ce1f247a0fcc0b992569a1b38748ef80c9254e0a246f58199073e09348c587251a8647cc0bf80bd00aa18dc05b86b90d761f243e586a50da61bf43aa8d0d231a45348c980f702be0b246f9918f02720ecc0038068a327346468e83ab076546366f882c9244d38768ef80c9254e0a246f58199073e350c65c920a9bd74a9c6a18deb23be0324144839f22f609c48f84deba3be4a9c144918d0e4a066c157917b0e4a4a9c6a191f302fe015405b86bb0f961d5412686371bd638748a69193002203dc1d98d1ca3271c948e292a69c3b0a246ed4deba54e35c66a18d9a9a1b38048c982c90452057c00782168d871b0c05b4c7189860b2431586350c72165c24d849d07562c8410d821d075e31c433292bc99bb349424d8d1c921334ac1fc8d1c8dab03dc09c86d48d97350c6d0929b19710e7e1cf826f04e237c494d8e00873f350c6ce8da125364a52126c6cb23be4a9c6a18289197202d40ac815b23161c948f9817f019202f402a817102e609341f983f924ae347467d8ccf237a24246b182290366085c37f87b90d924b32126c173016a05640ad86391aa2464c66e83ed07520e7c114824d1c762bb410d8d711bd61bfc3dc8692997349ec1fc8dae8d971b2c0cc92a71a86387465c8cdfa52a4b6265cc725254e350c8f9817f00aa02dc35d86bd0f961ee437e86c902b2056c8c58725254e350c8f9817f02e205cc9668cdf197246f4686522782e205cc67c8ccd237a24249138d60a4171c949538d4323e605fc02a80b70d7a1ee436492c89c3b0a2495380c90c6a38742e946cb85121c949538d4323e605fc02a86cb231a066c905917b04e202dc35e87b90d924a4c95b8d24a5274a9c6a182890d961c940cd920b22f609c48c691f302fe18dc24d929d229a4a4c68e529d85121c949538d4323e605fc68d929382724722905d2a70e4a066c157828901924a6c6ed518d819218dc4c3928f1c364a749054d518c6e463267bc6371be237ec8a6849b1be51b2e93d849b1b510a2639292a71a8647cc0bf805523be4b041448d4b1a6633dc13880b685130a248ef92a71a8618dc31c92c30d962c0c96281991b3a380496a85971be51b2e96091df02b235440cc86cb25254b666ce82711c011b2e9538d430e4a05fc06480c100aa18dc0cd917b04e234446d4849b259a369436583c10f5e0cbc3a68d9f86ba0dec6cf52d58e4a4a9c6a191f3258205fc02a828923be38046ce8271016e032406280c10c6e49761e0925d1bd94b0e0ab8d5103324b12949cd51254e0abc9608725238b350c8f9817f00aa02dc35e87b90d924b3468b4d5185124b048ef918b0e4a4a9c6a191f302fe01546ce8e0104e205c40b980b719e6332c35d91bd12121f2c6ad82290d1e1bf48e244ed8cd213b2144d2a723be1c946a191f3258205fc02a9295016e0a2467bd2c123be4a9c39280c9018a030431b92d30782497469d4ceb87860ef2144c725254e350c8f992c102fe01548ef9295016e1aec3e586d3231602f40629293051233ac16492d502be03d467b4ceb82e233aa144d2930e4a4a9c6a191f3258205fc02a91df252a02dc35d87cb0dfa1b4c6a882c902be003c10b8229051135469618725254e350c8f992c102fe01548ef9295016e1ae43e4875b0d4a462c05e80c11b4e0dfc0b98cc5237a013404e8d51078600ec20d81a300d14a4e9538d430e4a47cc8ef9295258205fc02a80b702b6462c35f87af0e624a4a686cd111972343448492278366489a966c055027204a2949d2a71a864a540bf80bd25254b0e39292a71a8647cc960817f00aa477c94a80b70d7a1ee436492cd23be4b0c96982c90e4a4a9c6a191f3258205fc02a9295016e1afc3d78731231602f46a1929525274a4c17c52d7817a0a32144c725254e350c8f992c102fe01548ef9295016e1afc3d78731231602f4144831105f14b5602a80b70d7e)))) (q (q (ReplayFast.packedGroup 6 0x377258bc2890826103c2fb857b0252380412686350c72165c58b855925b135b60948289082638041d1827107d6020c02a815d016e1af43dc86ef24e64b7a1d1c289082604a41d18d6d1a8633c46ce4d6d8512104c20283a306fe04a4700840b081e0fac06181530bee18e42bd8aeb044608a465f815d164a18e458c4cbf998a020c02a8cbf1b86361c102919c998b09ac13a8d7695d701540318d991ae608142ac91ee874704a41d18d4323e236721d1c1290512104c700840b081e10141f5808300aa17dc2bd815b18de2bac1d1925b1ae609d4903890124090e8e0c083a295d7191c322809107960f945754c6f8c72372a575c6350c722bb457985b915d50e8e09482890826380420583eb198a330c13a83a28253035c0944c65880a103c70b41b780be032a094c129036e3194144840b130e18dc205914d231531960db828902520ff41f792bf0816261a0dbc637051218d4126812908161424285808f07820cbc1de83c3229a3604137818b0106015405b86b90d7a1f243dc86b10eb61d2c0db8e05007a0ea46e086c524ae08b404a46c5870a106a1d4c08f0c6e0f0401283bd0c8a4b6c06580e5224d06de02a835d07020dec704412983160a2412680550c6e18d40db83eb0a12142c63283a91c26018468e8e2301ee04f409486c50f921b840d681730626333c6e1808919990ea66c081b7059218e41d48b1c98cf0c4c56c4c6586b60fd41f78d6d24790cde0369265035906de6c0826f0316020c02a80b70d761af43e587b90da61bf43aa86c9066e06dc68e80f7025204f47114337866e360413780830316015405b86bd0f721b24144849d130e199602a8d2b01ee04a409e8e44893b103c2098e1e866f360413780830316015405b86bd0f721d2c35d87cb0eaa1bf436982c90512137c3158d9f036e31bc24e833706b912761c08e22866f1bf40418013066e08742618591221506e605f828c836f0b24137818b010618ac31a8639093a12641d58597075e0874433821b16420f0c2d781b3037206dc1148665012644246328c67009e028a6e5d24f1631367e14486351b3e33a47164d9f9b0209bc041818b00aa02dc35e87b90e961aec3e586fd0da60a241d58d9f00aa18d46e5835d06ca0e042aa85d31c89372e20284131c75367e02a8dca9b03062c14480830c6e18e46c0808f08160f040188d9f044e0e7493d83ef1b4e46bc8f6c1731989367e31b840b011e0f040188639044e18dc205808f07820cbc1ce805524f6367c3a587b90d7a02dc8c792949b03062c144824d1c5247b46c083fd247a0fe465c8061011a4664484926119ca33346e14d81a3da09dc0c5808300aa02dc35e87b90d9236046a192c8a44f350c19a8d9f80aa367a6e5c37f06b936068f682770316489c1d1818b04ee020c02a80b70d7a1ee43648d811b1f015468780f7025204f46c74d81811a09dc02a80b70d7a1ee436486b90f921c3c31c8d63040a360495582249b031af43dc86ef00aa4baa6b1c0551b96345409e812c997f020c02a80b70d7a1ee43a58335197e4a626b0c08d0d721f2435280550c72089c0de8d4f0076081c6c0806a997f0cd402a80b70d7a1ee43a592f0874702340418055016e0a2412686391a02496c11182270452008c0d78cbf199a0e8c7094ccd8c8e18dc31a8643081e142406580ed0a490e8e35d87cb0d1e1ae43e486b1010601546b08ccd00760e8a65fc08300aa02dc35d87cb0d1e32fc01d8d631b0e0cd49734d6380aa156410191a8997f1aec3e5868f010601546b18cbf066a00dc973522784ee020c0c5921ca40f015491551ed851238a417985fb1b5e382e0469199057537ae19a926d00aa0d72488c6bd0f721bbc6d7808d2332365417992ad00aa244410181b103e9379610291949adb35647104cdd84d209cc6bb499f80aa18e46c28da11b8202341138205035e07da392cd591bd50a2631b922719ba267c8a68e1b05121c946388dfb240e277e72389df04e20ff40418055036a35b42ac8de5235131c6392808303160b246384725819e036c3924c719c8e09c46388637229a386c1fe8e0b164b18d431c8b250b722c72705c055016e1af43dc874b06be0cc47054f5d877e0f0c20e4289a44e33747238637133e453470d83fd1b521bcc144899e9bcb08146e64c718c6e453470d837b1c15267e06b922719ba391c71283f918e237ec3798da90b2e267c4efd2bb1b21267e9138cdd1c8e1bcc6d4808302a618d431c8d6d1b9a08144ef91ed1eba267a6b6c24d0c6a18e46f2830e8de7020c02a8639011a46646c8822704ea06bc0de8d6d040607d437987850d82060405b4c71a44e337472383f9010601540c58277016e1aec3e586d30dfa1d549748d4318e236a2974d22719ba391c1fc80830316015413b80b70d761f2c37e8d9125d236a42cb82c9036a0872974ccdd1b22489c72383f90106062c02a8277016e4ba46e6820525dd4bc62ac8364a5df023413b92ed816e1af43dc86ef0c724674114822525d706bc0fa52e9811a1aec3e5868f0d721f243588cdd0106015431c925b0446089c66b8229035e00dc1d1d1ad07464b9e0ac8014a5c708b497152e5816e1ae43e4875b0d7a1ee43a5808f0c6e0dfc20e83c306ba0cbc1df52e399d646b2970cdf1061e0c6c6ed52df849a18d431c92d99afa4b6418752db811e18dc96d52dd81ca) (ReplayFast.packedGroup 6 0x18d46d78d9d1b4e19a407688c901951b5663286d518d631c46918d171211348e6fa84031be1345e31b86350c720b243348b0698e31b5471d84031c3d31ae6d384031b411b5620384111c2d198e05b91cf0d750cee06580ed1c750ce66e5833923ce18d415782f30676350c331922e86730cec8f3805f0252020c12680550c6e1b541cf80b70d7a1ee43648339130e19947008dfb1be2453466689dfa45637ca332cd4300be04a412686370c6a18e448485090cca0ea496582c9160621742cb8ccd1c25242631b86391c3636a4723914d05924aa471243398106015419d91e70daa0e7c05b86bb0f961d546a181290c6e18ac31a863913be24246358d9d1c0237c48a683391be51b5619d91e71a8604a4041824d00aa18dc31a837f1a2e261c66f80b70d761f2c3aa86d51b3a38046fd87310a120ea46f946d58d7a1ee43a586bb0f961d5436991e71a8604a4041824d00aa18dc31a8c710a120ea41ae922700221b52638c1290106391c6d48c710e62389268bc33b23ce350c02f81290106015431b89df19be02dc35d87cb0eaa24246ce8e010e6237cc047925c92131afc3d7878309be04a4484866909d3144427449df8676261a1e4c4df05ee446a19dd1e71a860cec1578dcb079213b4331917a92234adc68d4663810601546cd8271016e1af43dc86c9256e345a276c4111bb50f2619d91e71b96350c041805506fe0f1c8bd92c70792102c2768271016e1af43dc874b0d92198a398c3350765198e1ae8011066a04bc68e44eda3ce0abc6b843c993be36a21e3c5f906b6104c23d433b8e620cec0c59257081e37c219dc73123ce350c8f88cdf0252020c02a86370c5618d431c80b70d761f2c3aa84ed18d636746f88e01229a103c6f98dfb0673165c6918b03184e0ec419c833b0596198c1e383c9221113b68f38d4323e2337c0418055016e1afc3d787830e6204a431b8639122213b493682c9160949b66d4840f1b411cc6398924f8316062468c4731a3ce350c8f88cdf0252020c02a80b7258e1aec3e587550e6237ec700840b1be60cd46914731a3ce350c8f88cdf0106015405b86bf0f5e1cc435d87cb0dfa1b4c96380bf0252493c164815f001e4a1a927cd431b52102c913c6bd0f721d2c6a192271b4947c68f38d430252020c02a86370c5618d431c8413081a104492b924f1be231b46d08e1b1c260b241378b03160e02dc2ca85990cce1aec3e586d30dfa1d540af83ab23e20eb292bc18b031a37ea17bc4170c8e190c288852105ed493e2068413082e479c6a181290106015432386430a42493c05b82f70a2237ec1378da885ef18dc31a863915fe3064609821305ee3672927c63504374a7435e87b90e961aec3e586d3257a4b0410d8df2a3cf09342fd86350c72479c8df522f8b9e3802379c6f31b51468613691a0a45718dc04692a51171462e1f5918aa40f03b488b51f1899e03ec07c9108a3df1d248e7c7cb0ea9445e04680ca9c47023c1de472580aa0dfc3924e098c6e0fc41f691809c0b015405b86b90f921a940358005235137e61e391089a470ecc1d68d9d0796496c66549118d761f2c37e86d30316020c6a8891107561aec3e5875507d604a40418d51075a0f147084909882e190c3238521025218dc31c8e4712221fd628892ae8e4b0d6c1ae8363065e0cd46b6924f1c591b8694e92bc8513015435d86bd0f961ee4369874b06ba086e0c581290106004419a815f05921c92094c0d705121b843fa81291c5233c2094c7f50dc2350c6ee821b025218dc6f88db9229a4a6c95991831bf11fd63708637051218d4126821b0a12018c31c8909055e445c0768d2302a206dc0ad87f49213086c6ee86e1130e093431b82890c6a14241d4812923063822370c637051218d4126821b0a12142c0a980631c4616dc70291cf198a45e48a68d6b1a464894370921f19ca2422370c08300aa02dc35c87c90dc2093431a8639061e0c440d651cf9c0a18d412685fb0c72479a702ce230b6e377409486371be238148a691829c4704a47118e00a217261c7004e238436261a704c39f1bf1155e2fb86351b0a155c6e04e05a55a37e6094808300aa34646fc80f7031204f48e34ddd86b645e26e5c1531ad5367e07281b6874715541d14d6d8c6e276e04783c087470d8c3a387c90eb6108210dc129051217dc31a840f0826380410d8df1074637046788d850aaf15ec102849993b627742dc89e28747093431a863902520a2420792e1043704a414484131c02103c20285f7043637d41d18dc719e2362c2bd8559040a276a1d1c24d0c6a18e40948289080a086c6fa830f0636378210dc1290512104c700840b07d6137c04180550c5618d431c837f074609c410d8d6d19e237cc63584990b2e2c7462f815d016e1ae435e87c90f721d6c3a5841d257a0f242ab86a29adb0a242098405043604a470083a304e20dfc205840f07d6020c0a980550bee18e42bd8d6d0b2e2c5c05b815d163935b602a8dc31b0e493c102922e962f1af43dc874b06fe01546b6421b82520a242058b1704364b546f9421b82b62c5c0948289082638041d1827106fe0fac05f80c70106015419a8597043607fc0d7821d239e1bfa10dc555257a1d2414687cb04521bf410d4d81816e1af43dc874b06fe35b619a835c962f04a414483a30816093431a86391ada2c5c6f9830f0636)) (q (ReplayFast.packedGroup 6 0x4a431b86391b1605ac6fa42899ab20a22165c3c308690a2607d80f90c72362c6d38df504e60234113818b035e0e7a07dc0f9067204a412686370c6a18e46e38c6905120e8c6ea8cf11aee13b46e080fb080646346cc85971606309c4e382cb040637446da838b16fe01944b082c115563094151861324a513b66788d771baa192431b85f70c8a18e41ad85590af6307c58089c50406355c10785970422370c51691af04bd0e8e14482f301f20ce46e385b7080e442a144c339010601546dc818b0512375413b80b70d7a1ee43648db90316358a144c33901f235646e340f981f20fac1f783f307da261c6a8416b840a0a2207dc63723e903e619c81290c6e03e407d8cf102d6272410dc205244905ae10d833901f203ec678816b0aae0ea4041815300aa35dc1d19203016d0e8e02a86390d7a1ee437783a31b3202341138d57035e080c0fa43a38c6e45346e181290e8d03ee07c821b0252020c02a86370c7203ec6a18cdf0746062c05b86bd0f721b2458282c9259503ee92780f9255a03ec10d81290106015431c84ed1c0235f41d18665040a02342aa919d235208a48be44ed81f24ab40418055016e1af43dc86c90d721f2438780fb025218dc31a863918562c1417a8285040a363a1e3c005073d0e8e31b8e011be236748a688c8873f020c02a80b70d7a1ee4377820503e903ee19c80f9010601546dc8dd5031609dc05b86bd0f721b246b140f9843603e407d8987055e13b207dc339073e261c0418055082610446c28e1b040a099c0c69275016e47ac6d040f984360ce4094808300aa18dc31586350c720e8c1e38d43130e4acc209840d0822495c6368e131c3637c46d080b705921aec5818b070f9616542cc86670da61bf43aa83ab02be0eb407d80f91bf10f1e31a821b0746173c19c808300aa18d4209841124ae36146f88273040a02dc35e87b90dde4a746c28055245a267a1d1c339073f3704208898684370ce409485f706b60e7c10d8cf102d615ec332421b873e086c1bf8129049a015431b8635078e062c92b8e010a12199428583a2878f0e7c1e38d4319be04a410d837f0106015431b80b70d721aec3e487cb0eb61d543658e011b3a1cc4460841d19d637ca365c39f078e350c66f808300aa02dc35c87c90eb604a410d837f049a1b2c370c2c90dc11b2e31b86351b5e30ac21086690a1614246d443c7873e086c1ad8129010601542fb92ad0af60f1c36580b6878f1af43dc874b0e490e7e4c3821b867204a431b821b1a860f1c678839f0316495c7008d9d081623266f987478b2e308a1cfc1290672086c6a183c719e2337c1bf808300aa18dc31a80b70d7a1ee43a5839f0dc20b247008c2b184616e41b146e182521b5631b863916090e7e31b86351b3a36bc6158c230cd216e46d492bd0816369210dc35b025217dc10d857b073e1b2e0c58e010ccb18dc31a8c2b184616e4610439f8672086c1d4808300aa02dc1cf86bd0f721bbc332816b24e64892332c33904360ea41cf820f0106015405b835b0bee15ec1bf81290cca1b543658d911afa365420582c9162e31ba36ac35b0bee15ec31b86391aee37a46ea8559160119961078339075204a433286cb1afa345c6ca46cb8106015405b86bb0f961b4c35c87c90d4a04a40a982051c0a01ac2ac80031c024a040af46659b72345c6ea43a9a55a33140b5439f8672030c31c8153082e0dfc10d839f0446089c11480310106015405b86b90d7a1f243dc875b0e960ea465f8deb1c590ea61bf86371eb90e7e1ad85f70af62bac6d7421b86fe0ce412680550c6a18e4209821b0162063492b8d911b9a0c3c102831106764a9c6d4433b818618e41138223035e08a48a4421b86720cec107821b146609b46bb421b8676093431a863904360c3c206808300aa02dc35e87b90dde0e7c9698d86873f020c02a8d80867718e431a821b081a030c1bf83390106015419d8227037a0e7c1d482671b0e353c01d820700d61a943e487470dc10ea619c80551aee370c6ab83350076080c03586a50f921d1c1ae439f818618e41bf824d0c6a0c3c188833b044608a42068055016e1af43dc874b0dde0e7c8dd919f0aaa081495e8d86873f030c6bb8d570406488219dc6351b3235cc1338205253a3812144c2c91339086e20680c306fe0ce404180550c72086c19d8227037a0a246be8db91ab6099c102803b1a190a261bf83390106015466e82888437103419c808300aa18d4950821b016d0cee2068339010601546cc8d9d04d20a2614480b6867304a412686370c6a479c02f8d4306720fac19d83a90d96261c94786651c020fe41cf80ed019623242de88b88ccb4a3c094824d0c6e18e448482c92316217466643a986760fac1ad83f507f60e7c96d898724790e7e31b86351c6a38841d4850886770fac31b863507de0fcc1f68e091aa2142494d83a91c250ce66e5833923ce350c02f81290106093402a86371bba0cec332898722f61b5413880b70d7a1ee4364839f01da4b6c06580891172165c0b98cce8dab09346d380ed019602248f64665810601546358c7104e202dc35e87b90d920e7c2018910873f015495b8d1e8677377419c91e71a86017c0948083049a015436a8987073e02dc35e87b90d92277c332833b18c9277e6fa8e0101da4b6c4ef80ca867718dc31c82c91a2e217419d4c658c6e) (q (ReplayFast.packedGroup 6 0x3e406b821b0446085c8f38637229a03e407a80550bee34bc69e8d35040a099c094917b0af60ff42ac92b1102a49d210bc24d234e03e410b821b855e03d469b421781ae093410b91a70c7203e41268635061e03d46978267236a34d210bc22323ce03e417980f51a6a34fc697821707d60fe48854217840a03d469f808700aa02dc93a86bd23d234ca0cec3eb07ea4a6c6f840f981ea03e41118d3881f318dc07c914d22f104a631b914d01ea093402a8635081a38746b6802f123234ec69a8d3d1a5e34cc01e837b01b2081403586a50f921bac2e440f981f2067407c8129049a4ab48d380f51a960a1469a8d3f1a5e021c1fc8217031e342210bc20501b2023402a92ec833b350c111828482df4a849598d98825303d40ce824d00aa18dc31c80f9025234e468c8e01011605bc71c802f01fa33cc09a8217010a09c42cb8df3229a0f046f883eb0802102c1cf8df51bf60dfc0c8919a842f085c094c0f9049a191c31b864502520a246a191a704360a1420b808f077a4b740db4289825203d412686370c723774144808f229a0f0469e802f02dd0a266ee80f9049a469c07a824d0c6a34f46a58d2f050a01840468d01199a34b46a282030cd2278a142c0f525a104a609491bf01f2350c10d8223849a469a10dc0f5033a09346a08d4b25b61e6a094c3eb018e030c07c824d00aa18dc31c80db07460a2409482851a864a54111816f005a03c407e81ff076615546a1929501ea04a406d841707d6067402a84150ad636b404280b70d821e143d88e4b0b2e086c33485c4850b0e8c144812901f24ab41424289818e030c07a819d049a1274666840b0512165c709428581b60fac061824d00aa18dc31c822302de00b407880fd044e0a141d9c39d229a49ec68d8cf9010a04d48e3428587d603d40ce8055050a021405b86bd0f721b241d985971a3a49a467d43b380aa34ac9348d06850b0fac061805500c60a1404380b7241a49aa111c0db07d6030c07a819d00aa18dc31c8d3d1a9645343cd8d3f1a02496c11180871a5a32ec11480b700760f2c92080948747031c06180f901ea067412686370c720e8c0b7802d01fa089c94a91bf03fe1554962840b07660dfc06d83eb0186015407d82851a3a33ec0428039026a466a1d9c18f1a5634742cb8d108747036c1f580f5033a01546a582770746350c8f9879b081604a497243a381ea352c13b837f01b60fac0ce8d2f0ab20ecc3cd840b07450ece07a80551a02496c6968cbb040648fa1d1c0f51a9634bc2ac835b0bee15ec13b80db07d6015431a81291a8a19a447180b70d7a1ee43a591c481f318d407c85ce873f03d412680db234e350219cd1d30d49085e07a824d0c6e18e469c8d9d0116085a144c0f5049a18dc31c8d3d042e3682142c0f5049a18dc31c8d3f1b4a085e911816e8253063c0c98d2481f701540439205257903d606b80f481f3104c90540f58252093419c80f507d602d410b80fb22f633c40b580f907fa49848c68cb9040a0a1210bc0f5067204a432486370c8618e410b80fb02d60a24164832906770c4c56a428981ea03ec31b91831c0245341fe918a842f03d419c81290bf603ec0b5821707fa382c65c421b8c6e460210bc6490c6e190c7008daf011a46646ca8329040a0c4c4d340f981ea03e431b8e3b07fa0fe48c5914d1c4105ae90f8dd481f703d41f5898681eb0ce409480fb01ea085c8bd8cf1075205ac10d828580aa018c31b85f70c6a18e44ce89cb138e16e410885970fda27120b5c33901ea085c67883a922f603ec07c81290106054c12680550c6e18d40b58285231a35cc10289cb138e16e49009248850b03e407d80f502d60ce410b8cf1075245ec0418055080a0a1405b818d0de50a16126863501ea18e4187831101f203ec0b58403080a0ce410b8cf107521af43dc8983050a35846c2428580aa081419d42178c6a03e407d821704ca324c0418d1f01ee0624909421781f603e407a8d5902d7093431a8639061e0c4402a8da7011a46648d982271b1608a40d7820504ce452207ac0fb01f20ce4094808300aa18dc0c0816b1a864acc05b86bb0f961bf43aa80f5042e0a241428df51c0237c48a68df32456165c1d983b100260f0c10c8229045a332c07380a08513085c07a80f90302020c02a80fb067205ac6a192b3016e1aec3e587550d721f2435881290c6e0a246fa8e010e6237cc04791af08024b8c66542898dc2085a142c2c90da9085e0b58d43030203ec19c92b31a86020c90e40f581f20604041805501f60ce40b58d43256602dc35d87cb0dfa1b4c31a828501ea37d420385d30ad237fa07ac0f90252020c31b8639059221740af800f01ea085c114822d0456356467e8cd31ace261c02880bf01350a166a186351b4e101c2e985691b5905ae0c0808300aa05ac95680b70d721f2435280fb050a35f41028ded007a34a403542858302020c02a816b255a02dc35e87b90d92363c0c0808300aa05ac95680b70d721f2438780fb025218dc31a820524920a244e586370c7216e458182f505090a2607d82050106015405b86b90f921a941e3806b1c220e1c722416b83020a240b58339254203ec094808300aa18dc31c80b70d761f2c36986fd073e35f4164885d02be003c10b8229045a08ac661924b1a9d0e7e35e87b90dde101c02a8635040a17220b5c0fb01f2) (ReplayFast.packedGroup 6 0x129631884a4894318c425047a78c6243ea169c63305a50b4631982d0859f18cc16746218c0a188222fc60908bd19b6316866c8ce318b4338453f8c0e14fa2a0c6070a811e863e087b68f271f043c9478d8fa21f3a383c7d10e0d1b6e3e886da8d271ee4349476f8f721dba3a9c7c925691cf63e487528e771cf439d472d8e7a1cb2390c73d0e411c3639e870c8dbf1cf436f478b8f1a1e2a3bec78d0ef91da63c687688dbb1e3436e479f8f661e9a3cac7b30f3d1e1e3d987948bdb1f742f647858fba1e8239ac7350f0d1dce39a87728ec31cd43b047458e6a1d12374c7850dd11e0e3d787828ee31ebc3b846e58f5e1b92347c7cb0d1d1d063e587408dcf1f2c37346418fb219023e9c7d70c811f3e3e786408f6b1f5432046978fa619022f6c7b50bd9005634b80148d271a4c00a468f8d1e00520c5c2c9031609bc17c480b80b246823fac0f700ae478a3f6c0e3008e47623d8c60b23211e6e046915a8eb301448a7475581d644421dcc08f0771028e04480a2813f022404f454d8c1e15321ddc08f07750efe04783be83ff017c0ff4227811a089a110c08d0441089604682248cfb18d433e42e38c720b8a33bc6350ced19ee31a867a8c4b183431244b38c6e12ca25ac637096912de31b84b6896318dc258437380c20dca03bc05d00ed01f602e807c813b022404e409b8112026a050c0890141152e307854a8aa7183c2a9454f8c1e153a2a8c60f0aa111be308846e88d7184423544678c22119a236c61108d901e602e80788c53183431442e98c720ba2172c63905c90b8631c82e08e97022c8784169811605a20b3c08b02cd05b6045816c897318dc25c4217811a085a07ac0f524b11d1e025911c8e6703ac90c472581ea32ca387c0f519551c2e07a8ca88dfb03d465246f381ea3282377c0f5193d1bae07a8c9a8da703d464846d181ea3232365c0f519151b2607a8c808d8303d463e46bf81ea31e235ec0f519051aee07a8c968ccf03d465746658d02197a2e9c5b10cbd0cde2898389066d172638e85bb8f661c2a2ccc5b504b5155e13480dd062609fa24ed2090df9105634482ef22010f262da83de878f062c02c8b088757013408d439f8a12112c25b433b8f0a1cca195c64f0cba0c92191c32b0ca20c8a03dc07b0cca056c8e042f78e6a1d62142c04b22a109363e486d081f317e407c91a680eb01d41268197231109368d38074824f03cc09981268447098410dc0e5051d085e31c8226833b0e3423b40f9832e11d205bc05700b2343a03ac075237e350c1268d490c6a15a42e5407580ea37cc8df8d431b3a47cc10b80b71c02165c31b8639163a056c61140b78c6a324c0ce81811b7203746a1816f0d9237c402d80b70d7e1ebc3c18df5130e104c07c8dfa80eb190c3248217065246fc6a1863900ea370c6d283130b9101d68df82170c86192419482f7050a01d410d839f04460bdc1cf80eb1a86017c32485ef0bee191403c83910a960a2412d91fe851306ec0f442238c92350c322825f059203ac02f85ef0bee18e403c83910a960a2411186490c8a097c31c8dd50b7627ca144c1bb03cd086e0758d4300be45e41c6828923d901d68df82170c86192419482f71a860a141cf821b00be191c31b85fb0c6a191419d807900ea45e4207852507be14241b680c103fe06ec15a825b028e027c405433b8c8e18dc31a8643017a02fc921421b878e086c1648dcd0626174a142c635192646fc36482170c86192419482f70316350c0b791f300be18d44c380c3017e0324209833b078e1b2c2ab8047082a1aec35e87cb0f721b4c37e874b0756172c6a186c90d96062c02f8555050a0dd403c4285850a0d7c70d8e17093603841e442f79a8603d4648849d1c52166210bc217237e03d43608c96842f085c07a8ca10d8246fa10bd1bf042e1b0417b43c186da11da17bc0f5196603d46a18666842f38a410b428587ea0fb470b4217a37e350c8f980f50bf2495c1e08c971be636746fd80e90936085c7008597050a11ca10bcdfb07ee350c6ac86c91bea085c6f882f70a22016c36ac0b70d7e1ebc3c184e6878346fc36a83c10d8303a4360828e8dc30fdc1fc8e468d8303a46a186490c86191419386c10dc2098414646e181d2017c15e880c8dab46fc36492668d97190c32385210c72016c6d08e1b1c2e0b24288885e8d93104494d46c180960af48a846b980ba012c03c46678c72323416482228ba718dc31c8ad515b2126c2cb8e468b930b2456d459981ea18e46598c8d0b2e0b24633455781ea191c31b86350c8618e46488dcd01c6126c06584070a42371c2888b4515fe0bd460c44ed8d7e02da19dc6490c8a18e412f91ed059213b419d849b23be335a19dc6370c720cea276c1731991127607a86370c72323464890f505920cea20ac4151b8e38d406e9282882b0fb406f80b6878f190c32385210c6e36646d48da70626126c2888b44878303d465990f51956345c646925b02e631e210dc49b1a2e086a1dec38f00f10ece076840301950e8e076840501950a1607a8c9706b6018467b8285071a01e41cfc049008e202a144c04700f10a166fd86470c6e190c2908df50a22304a10dce470c8e190c290821b1c750936967807a8447165c58e421b8c6e18e43fa421781be37d2094c0f501be329207cc49b0a22139a07ac0f5044635aa07ac24d234e))))) (q (q (q (ReplayFast.packedGroup 6 0x166a3bdc79f0ef5358e1758d62a337466c086811512a5466e490810f1539466602e814aa3231fec08a87f0a31b043c086883aa317017c0ff80290195462631c82eb0cbd460e2218602a2871a248a151818092461a8bec34f22b714ac29f4e398bba177c71c51518606386a884c52f22111c6e305871aa29f3a8c82f837b20c14526297836d0af144f634b915f0545448e8408f55045a4252884c57f0a953f8e08a88529e3714a430391089e2f3f8c78d83c51e2d3f8e1e583cf1fc544461a58deca217110c880c4f708e943ee2158524a1ef1da422f50f59ef205cc77c50f18f7a1c648f0446988d206b27bdc2a51ebb1c843e3861a9e5f0224046825f04b216cc7044f278f0e1c72725c1731de11c6e38d87b09c8f1ef438c87b09a131314302847f0fa61a5c3b48d089c8b0e9c2cd449f874e127a71dc43f08c138a6047808b09a638a271cc4611c6b0a94716c7210ed538a622284b69c4b00a40f14e21806e019a70dc6830cf5385e14782588ac315843014e138f6a1e1c29f4e1184be02e41474e0b8a5e180a704c019005207a2702ccf90b393806047808b0896140425c482d91d616a44164de98c66375246cc8d90b4a23aa6eec089011637746f44deb8e4237aa1f2c43907c937fe14991349bf713842504df9811e022c6fac44b096d321e01b8069190e1eda350c6a108c137ce0bb81711e5d37c605c828c9a23344434b4ded9a72117a6f5c7c70c3937a67bd81771e4d37760b881731df5376e0e181fe9bab16a410887cd0e460b320e5c1c90396180a6e8c1bb03fd373613981932475372e09e812c9b87065416e81668cdb185c3364db5880610d26d7c1bd04491f6e3ed87ba9b5b0f2c1e28efc9b533c1409e8eec9b4f1dcc3574da580c211e26d0c4110ced367602881209b37165c1d74d99887e44326cac0f301ee3bba6c8c68f0d4d363e02b91c69b174b0c4ab4d878d0219da6c2c0bf0cea173a24ec26504fe12744ab4d818aa216c42d980a29afb09940d9822b043135ce05f81ff003a01e26a0c4091a8135c60c19215025935ae16e82249acf1674179820f05c11ce68af87389ac70bf414c82e09ac314a42a04d5b89ae119a092c0fd02cd047e092801b023d355e2c186249a47348c2334d51888a459a6a7c44508cd352607384369a8b1a1c16191209a830cf41b947938f261e9269dc60b0f6934e63b487d29a5b134c6964d378b4a337a69ac7650f2214fc2f3845e9a5b11142364d2b85ea0b42694c44308d534963da879f0b3d348e2fe854a9a3f135c2374d1d8e4e346e8af91e09a330bcc1714d1789c2128a688c76708c1343e309861a8ba7135430785d29a131efc23085dd0c35341e29985310065340622584b299fb0bb432f4ccf897e333a67dc11502f933e63cf87b499ef1c8c36c4cf38c82176430d4ceb8f9a0a4c39182d299cb0a4c1694cdf810e02146694cdda4ee186a66bc7790f7e186a669c52b0b3d333e21f84a4999b01643a79235235648ec00581f69997006c0f14cc98cb619741ef4cc589aa12da661c05103d132fe1af833900d50be6134831305f132ee30781e8997309a418992b89967034c1e78041012932be01e837b06be0ce40344cab808e0272654c4070b9932962da83e68a4712ac3a5451d8a46193c28e4ca18896134427784b081ab035402083d30129327e0b391a5020a12c264dc0ed0519325e29c860286830d0419f860299271d441ae4c918636320a646c40306e5322e2218466938f06c44e3921a929711744a54c8381da0a3a640c31f0cbd31f634084f70cf531e60748a2d809228b263ad211025931c625e869698df09c491d4c6d8d0619e2635c4db0cbd31a60cc83a298cf06648964c658886459a612c5130835307e198835c962f104c33a85d096130a4c1664b0181d6448a575c4db08d92b6689981e884af095c12a865e87bb039c1ee809c94e31d4c36186a50ea229c256ac38900d929c6035800706b911a6234926294671d4c9494a2d828e47624f9c02303c5277e2a481ea93971aa403549c78d4a27168ee81f484bb0cc41af425984ba196c12c49a78eb6106a4cfd13f24c5267640591970fe9261e080860293074b0c035497d80ce20943fa49618cfe448248cc68109ee19da488d1cb24c524261c786b891c71bc489f812e919349bc405485f82721fd240ad23306bd0cde02a8336901b01648d446a38c5a1a8a2e0c2750b811f76030913c81f70fd407d469b80b61a6a3ecc08514e11b1606d86c48faf0fc494b47d584d24a12398c0870e611f4602d92728f9f18b492647cb8c5a43da093c183024d0ef603083bc876701841d947c983064b323e0c18319c91ee61f792c08f6f02048d647b38c6625f23d7c62d18e901ae02a806a80cf0154033406980aa01a2036c05500d9168631785a08b3f18bc2cf459d8c5e16722cdc62f0b35128e31884a2893f18c424f45438c0e150a0fac05903e9025604080948433021410c415f8106057a1b0c05b06c10d7e02d835e875f021c1d7435d80b60d721b2c05b06c90d8e02d836283f701640fd41f780b207da0fcc05903f104be02b812e8257015c095412d80ae04b21d6c08707590ec604383b0854f182c15342a58c160a92154c60b05511196304846488c7182423144618c121182151c60b05450876042821c8c3b181430e466b8c5a19aa166c6330599) (ReplayFast.packedGroup 6 0x5a47ad889d0176005c04e809b0b6a41dc87084d500c201743778e1524c141de1c280610f82426a811c0610042099c139826d2132370c83b501f82e2018480f4f5b86ea031c05d8f5b087127ce00b89f29eb70184739889d204605dc7ad83871ec5408e0b880c50176008400b809d07b2408c6508168a047018480f838720452276030805d1ce6227476b48a9810a06d4347489d80ba018444e845d1d91227602e806102120314010889d02e205a4749489d80c234b423c84df09de0e6444e8489115149a62fe846ca4cf08c404a5261a40632061908c80883f1a7420f525d836207d292dc31b2405496639082a8a4af180423d525387020de475d524f89be3692926c61d22de0a9291fc0d9040a099c3a98d8f0d4a000c03350e180c248fc870838106fe4302870d0b7071242d286ad0d5070e4382925c37b0702437270ace15070a380a924c151023549160da880ca48709b492249c78406271a920c7db124548fe030805d1d7a3b041be8ebe8e231b9c3884edb9db60de4768523d863e320a838c1231f63110c6ad4edd80c245e2739ce731112008400b81229cc33b741e78e609c7712fc71d4ea58bbe0a9273ac06100be41c4752906e9ce701740308e731cea3ee41c38fb09ce739cc1bd83811f6d39ce02e923d06f239ca91ec05d1ced48ce3a69235227e48ec917c00924c548b629585a50a8148ae297854c9d7317f423b4ea99d723aa2913c58d0b1648962978550a44709cc8ca52218e320aa2795c17702e23caa90fc1391ee148762218aeaa42b184c335520d84e635c2902d20506c9472617a9170a1e30cd41d64f6d83124722772c719054539a60ea87b0997f43c4310484390863934439c1731cd1210e0bb81711ca120ee0098005197d20461ac87410d4d203e2d99144900307a43fbc5b30cbd0e663138801108620ec3fb8811082e018402e880f1dca0e644394ee59006005c0118fd7040648840f4858310e5210e41d88010fee02ec02f805d002e008c7728ea71fda19fc312862710e6160c1478eb703d23a7c100880f901e1faa41dc8010fee204441d880300ba3a1401080170266487c73b483b900601841bf81391fd120066d282c124191fde40d86271022105c030805d002e008c42187f710760e6490e858303d248547b685131001210e02e82c102a120ee3f888430902222441d521d882e018402e83990b06235290ac1d501760a3c02e92151d363f3c81b813d0582200a90ac05d040a3a7473d82c10276200a657c331195d3a96030805f00ba0df41c48ea4902348541608810a433018423b520b8402080c75b48139e4e0a8a3fbc7f71112204a408c81110051fde40087f7111211f43fd4fed818e0314030920a90230174010801710223fb40a2813b0282487c7334feda43a04e47f692191fdd487602e8ee124323b9a408d21d00ba005c01181e91eda204491092231dc2203c1008c831d6d488e101880ea44301747e881391d3d204605d8f6d002e008c0f4805d00422044910888902420a3c9118e6b026e39ea911c20502863e2a408c8891021488605d805d0042005c1018201111204841478e7f026e39ba7b6c01700423f5c90f8f6c9faf017c02e8ea702723f5a90fc8890241486606380bb24313db602f805d243e39f40a18f6ca43f017c02e813d026e39b290ec2bf242922260308887888611da409c813090a12044444813913a122c44348119026120440852198b0610e290acda5241b031c0628061224219fc905c509089611da740c1331d013dbe09c813f1edd238e47181fa901f204c0d5880e9d73080475c487391121fdc0d58872a41303cc6c7520381760a3a8c8d18d2321480671691e0a3ff017c8fac30923e70a6415d51f1840a080c81b51ed8b66154a8f5c06100be47a62978578a3cf081484651e380be0c0c15c42f9830a0be28efc34122254716412812c8d371a6c0fb51c18bfa18040e651b5853246b617682e2a3530cc41bc835ca33b06c4888c27503ed37561af80b503ed272e4e5875e9633011c0718076804b007c012802b0062112423548bba2720dca44ac41106e521b62b58dd0895712ac41948698936057a393c0570322485a1e6c44d068a180a1d2c01d02350d4e2569118859b09b40fd421381c601e20abc0510aa1044e30a86050d0231f448c84f70226084c8858215163221b44348afb0b8e0c340658b1d02ae2b8c24182cd02aa2bba166c5dd0bb2132c2d39110842b0c2463e42138976136426883090b6e2bbc582919d1639055e28d8da521f1044e63e8113061a44048d382f309ee177c2ee85d90c0a308c47388eb02b60b3c393872b0e5a1d9c3be8641094a22f426b84d918062f441e6845f0906147487c8b9482ab10bc2904113a202469c63e89190b6e0bcc27b86150bbe17742ec85db0c0a0c3445e84d709b246a444a91b50b8e375445d88c1117e2edc06585a7019a19043e687d30e5a1e143b482cd059e166c10a821302aa055c1d283a124761a4c1a9811308c5375626c88950bbe17646ea91ad0cba1964163919d02b6226416780cb0e5a19042d28bc70a3a039c076825f04c646ee0ef8226a36b30848ce8bcc917b13dc340851e912b22548ce88bca35b28c48ce8a18a3532f8c8ce8ba8a34f442c8cf9101889644028d0c40d068a0eea8cfc4c3099a2f8a8cec5d90bb60e9c2d387b50f3e)) (q (ReplayFast.packedGroup 6 0x4d1689b915a9a13045468453438222118299ec72126792eee25f84cb17754d062dc86170cd54cfe21f8deca67b177c151533b82224a92494c10f125144f6305913c9c6b38d4232533983aa263299bc47f15694cd679382a8a66718b4309930aa6630a6415b4ded8c1237b23b1c0f30ec54a1680f9284a65f4b8c153532d8cee16dc2cd532b8c2a1872994c47f2615496692c8640a64f1ed43cf852d0b72166a4f2c5a90b4e2792992c2eb05320bf41715323a20a08da990c47f263f0454952531d899a13242678ba0a63711fc952ce3925494c66225847aa62f169c2d28bbc9f0b3e140b98f0aa62b114c0b284b2a62707546b0531188020eea987c71f0e421da432085e308c54c36184867aa4cf499c231530b8c163372984c33d08120eea983c5a50f194c1614c9303860e0b82980c62f0a56169497fd1370a814ace42792b311ad33f631c8cfca5fb18d430152fb835206844b252f9a5b61eba8b7d16f0c414bde4ed840107d14bd6302860715814bce33f867aa5e3489c2a952ef81d601e2976c42d01954bae30686850cbd4ba6226803299a716946694345868a276a961c3090cf94a5634186769bff18cc692c60b1bfd1dee8f0916f1245175e20692c28bab34942ea85d70b3e1dec2524d258f9a34948b09294a587089c01889da8fc34b0c3f052e788fe120c5c252e588fe120c5c352a58c361ef438c876525494b8e2f584609c370bfc70d52b98c5a4ae2752c78d0d2e1ef48af8ea50c394b8620683cd13b534e669c846285870b0c19352df8b7230da96ec5b917fd4b6e2dc8ac4a5b348843de52d5889e180a969c5fd020d4b462278106946703845194cd78c26335a967c5a516954b3600f81e8a5970db492752c999ca071c3d847db8fb6186a963c52d0b721682962c1e10aa14b0e3df8922a583045460452bfa2be0a9295dc6050c122a9295cc78d0f7a248a6b8c0571ae134963178d24971f11f423f8b8ea56f1ef430d52b5834624e2930c60724c14ace3059260a563070c11352af817a089c0168166a55b03f409152ab83522d7a954c5a5186145f6289917ca4c318bc2d29260a54f2b142dc8acea54b1184933c5eb054933ae3198ceaa4c314ac692524b8c5a184c66e5183a4ee1882473c8e70b4a2352530c6330c5e29828bec5111c79435623e847f15052b2e316862f1595427e55f85a51591408e76e9260866f036c19b4fe5889611d26e6c0591b9903ee06d80fa9c3b022484f403f807e499a454c059115121a692590d4831b06344344db58b4a45f26a5c6112305350e0768db49a2f12f468b47d984de1f623ebc0df0fad1f5606e87d48e630fd439847d184e21f423e5c6050f9534fe1f690229a7b065c7f24d33832e1f9a697c0e70139049e02b8126877b03a41de47b7819e1eda66fc0830c6e021c69f914d1a7a02146998d431a5e38746a585f719bd4a0634192808957065c2554f5b8aca3d6a950c67f0c494a7634291208427011c1094523832e148a1eec04d07b94a6e33f8678a533013c05152978ab21a6a94ac5e709494a4e041808519c92076474881d109d337e2ac857b11c120763058cdf0c5e168c41587b5010202142dd823703a2207266fc62f0b4616cc46b8cf919bd4a1e0eb8236a50b0a64159528385fe19e2940c3030cf149ee0e985ad1ac149d6016801b03d149ce016863905d207142258168a4db180415b526b904a01a292dc33106c120ee07380a08d3720ec34d52538826066433a8508859b06d4166524f889614042394d018a0234028e6c6810cf5471e0288122a2ab455462585ab17a145562d385a5178d44b626b846c929f130c4a7511181da1472870c52f0ae9436e074828ea17b451c11d915489570414255509f80ba038c8965099a32e04b2841c0470722084a83fc1b104e607d2655c0e31955079e0de81e6a0ef1114259506f832e0492826c5370065408e19983c5075940862b38894a03f070c1104fe78cee0c3a7f2c40b095a14227b1c01f02353d6e2f885f70bfa3a0e0e281fe9ce7020c07b81892399227691a835c8ffb16ac29f47f98ab24442029c053113a1fe41c0837b1fc91fe602e8e8506f23a0a3f3c4ad02d11d8e0c187e688d3060c23440c7a2820d92029c0c71ce6014c09a889d06f60e04084805d0296493c3fc8d1f09de1fec3fe843f097e117c3b1916102e21282748c17702e23cc23fcc89d07020dec86d4399a49e0e62063c375018e02ec21c8053113a0dfc1bd838121ad014e7398053113a018423c8379018a017423b81710a463a42029ce73113a042402e8f630296014c1f783f51dc23b7c44487fb1d9e0d2c3fc817707b2398a029cf6300ba39cc084814b1eb6014c44e47e781ba363a029c7e70306017402f8ea701e602ec02981270d8e3f9c8e380d101ba398c75b8ecf0662010c4548eaf1fd308fc1464fe780be0174753826704e63adc92d8ec69ec704cc7394f618c020aea7adc05d1eb622749298ec09eb722741bd8381215d39d686590bd0b2e41fa70ac0f324c537960c892629b17092c4f9489d9eb62274739813f01ae031405d806100be008400b817702e238548378fe71ec240840c1809b02ce08a41638de5237a08fc8269083243606c41368d8a9bcb01847f3805f20de427c8118de49c2b227403083891fd23d6c73a8e73113a0e1480f838902ee01847b180c50042) (q (ReplayFast.packedGroup 6 0x3f241019222a883022404783e6a87f022c04784b6a87b21a4773543b88ee503423a543992864b52a1bc475286b180415a409f81c6027aa19c5310a954cfe25f933ea86317fc15a542fa3b61a9a94fc199061d3dbe29981df0a991a7e94f869e846b084411a4e819ede3a0473846958da61a5435f542d85265082a15c6330c5e2c82a14c6310c662c1aa13c44708d950962d785a915d945ae2ef916a9613083c5845423811602348a3541f83320b8a83cc637283d40ce81990791e9208bc81d5033a06608ac1188f44a0673cd41169032a8430bd4167541f92864cb28d9c39f09691a568d98695045a1b42a0ec5ff0a95332e0ca883295c300b46654adf95be2b842418af695bf11fc56f541b877e505e2988550a43f505c90f8e76a833498c0048752a82f04cc09f8e84a82b165c10c4d6d9ada01d21a1c3430771504e7609091040a419a95dc60b257526ae53a89ab03a22802a08c1ff056d503e1899010a81b103c1b95027a04e2952a05c3b707bd1d8e04383f90ec550264a18602a3e316bc11c4b7196e23a748f8902aa8070a4c6f44adf89122b7a9d6c1d10f6148fe0cc8478a19f02f4187502798c208445934a05940e11fc50249438536250a506ca0d147a11f45134b71a75a50224a1c29d006525064a18941091a2dc24a1c48708fe250a5c4d089219e0b24813494780b248fa445cb89128e222c5f853ad840e08047514ceb9d864254102906a973b113ca014b8b973a2e2c9d64b2f8c1633aa594cb29165e2d0423e8b5296532ca4241847f16552e765ce8c0d08fa31125c5c48308fe2e2aa04d05723e23ac2a03cb9b08322f624c3c0ff130d501622683469c8f391c4915403853a180a9a8c41926a150062418aa6a1ab187449190d4a7ff2a4c20c8a80a6a30d2c23e90d68fc31f8490a4bbb97764d429fec45107754fee5058485122d4fe61a79344a6e7075c9b9459b8a56166a9fbc40d23254fd63098c2a980f18b43178c06a7e70bfc63e53f189ee4c329e3d3c70f994fbe342917297cb1a1487d4bb9977212fc2608baa97732f942658bb8884f10bc21380caa7db11fc5fc53998c5e13049cc4813902615029f5c603209b14d482653e98bd612829f3c43f17bf1ef43dd877721e62f7c25053e588fe2a8a3edc6130fb54f8e80f82baa7c3038420e47a7a2c21e9a9efc48d12b14f7610785b70b394f6e1078234a7b34f1c38b5193811e464a96fd2df18854ce60eb933913e14b8e24081110d2e44d43b392e2a6eb4dd42d485a514814f5e1609120a68b18bc9a253d583a623ea9e9c6310c5e28ba9e8c6310c5e306a9e7c6310c5e308a9e6c4130cf54bb6282836908f1109621292eca603181c980527da4fa11d23cdc6390f352de62c192a09117122c5bc405380a6222a925c60524954f2e2058e22a793113430153c7a2c212829e2c2c10c514f0e80f93c1855e0b829dfc78d0fbe19aa9dec62d0c5e3182996c44b0c0543f629790fc8dff137c996469383661a4c37f8956a77719342a9533b890e4cea9dcc52f0a9d4ede15e82b4a1fb0db42ba4a918942288e26f867a942312245bb49eb93d616bc2d38a2293d72e9c2d48a1093cb279454889ea8f4f10fc3d34e0b887e43f26fdc6310c5e304a6f6c5dd1bd933ce3078e0a984f18bc6134cdd99e61c8415185e50bbe337251cc43f1bf5285651c85a70b52285251ccbbf0b5e28e29dad38d0f192e265c48946a76711fc241848712854ec660185a914494ebe318862f17c12e26240848517114eb65f9848916f52ca65948b38a1ab18545634a8384fa0c5253ecc17087e2fc253dca7b15062ae423e8aa494f729f486a848914f529f653e848315352ca62448b28928f25b44a3847d12b50f96044808f0172030c1f250e9a1ce144487453ab85420b82555c6310c5e2aaa9d4c60523052a462d78a90a74f0b8c172808d05414e96045808d05c94e8e22192fc85430a7c1508032a74314cc0e6539f96ba2d248868b34a26b182c89a539d85e619ea679c7c719e54bde97b83e6a7370f9c07384388f370b843cd8602a7331f348b090fca72f0c2415a53958c1e18e414f85330c054e4e9c985a70b5228729c9ca4f0b5e2f529c8cc5f0b52294a9c7c5dd09494dee9bd85a70b5228626b3c52d0b72359c336538d984616a4518538b98ba16a45284a4d949a169c2d48a1a949b29342d78bd2a71315f4314538783a20a8a9c2c5a914754e0e2d89108a70344cc0f14c278c5a18c4613537f85320c24171537d85320c24170533f8c624cfa942cd6305fa4a129bdcbd10b5e292a9bcc67f0ced4dde2218472a6eb312c2d68a4aa57f4afc2ec85e51ef54dce4918ee5a20e1ef42f48ee49027177c4095371821211ba6b0cf271ac14d8631c9360930b075c0ea8984a6df14dc301536d83ae07544c5536b8992130c60b53698442451a9b3c4c909862aa295fc605257d4d9620c8514945716a451553638c0a33729b0c2991a954c2e2698d4ea57f4c2c34b85df257d2f3e3098615179d4d7e0e889cca6bb133c2648bc2a6b313249ac535b821234b29acc4cf17794d5e26484cf17894d5626484cf15154d4e2678a8c9a33134c222805108d92f7e8b881531a312e965ef84c117494d465f384c117594d3e2d385a517454d3626184c917b51a7e34f861ca6970a6417453498b5a1e3287bd0f70f2d4d1e32e8169228d) (ReplayFast.packedGroup 6 0x22c17282e90cba180425b54d1822a5342448c5b11121541e108808f0112023404580931e863c8c1d3815b10cd3dfe7488f7e9163043495f489189b6510242ec6310c662172447c8b1112212f444748b18982131c45851b38c6e030c060808f011646caa82c22f045a3e2a7bac30318f9392e7258f749eef48d4a3a4f2b8b62510274dc29928453a66046808b05320b9a72ccf2b1eed394e74c8e9b1ca608ac72c4e9b845a08bc74d534b8112023477a8ef104563bda755c08d01160c249a54e999cae3a641188eaaaa07112c25c52d983aa4b6449155018b62152a934c4db24d250aaa51c62f0b4e133c3c64af78992133457b4cc5805e114466294a3096153fe2648b38a9fb0bb411f9147032a032aa7dc4c3099a2bd2332c6350cc92bfe26184c915fd30662648c18a9f313242618b44a9ef00cc0b293a689e30ed427884b0a58b16cc96254f584c2039404e54f38a66077ca1554f185be180aa77c5010ced042e14a810b054953ae264878ca9d319543258524a9cf0d448ad54e5870a38329afc36908ed28de307860d0be6539423b49e993222acc0e989e8930b26149af8a36a9c717a41514d658c1e18342c24cbd871616320ced4e30212052c0ce845d1c1a26ee2f986990ee50676a73819d1376144c2f98477197a084c3b994e8997b0e3c1c68e368ee7183c306858c833b538c098819d1ade342c09386cf0ee632f41ba83910922144c6b2419da9c604c42f994ed06ea53ac69381270d9e1dcc2488513033a38daa75c60f009607a40de81e529d65362a76c60f009607a40de81e50cae194c109874704bd1db68e9876ca9d7195c329838f077a084c12f4cbd842605dc65e54e78caa192c292850b0c1e1834a7382130b1a53a60bb8cd8a9cf538c0988375072212443b691cb024e349aa71c14129c526ee307861117d226ec0ea8a9aa9cb0db42c254e3924a184408a895886730ce4a3a54e1a4ee4caa95bc5ad256d537e0d894dd84ce07daa6dd1d30e7d38ce28785131c654d1606d944e986713e428f4bfb8b4a4d125c7cbfb171e30ca5f5c48317d52e0e5c18b8f16e52fae2448be892ab2fac246895492cf11fc24389669fc711fc243896a915718343088fe3115553662f98476a8e3010ca3854d78526084416954d585be148c3cd54d381fa34caa68c4cd2269533e83784b0a56f075c4094d359a6a4adaa1cc21f05cd507e02680a2a0b70754409502f8b661532754d43900653a86283867a8e23065ca0f434388960d0a13fc27f1d523a8213fc27f040a080c81e427fa05e081c82d41db81b209940d9803b0456081c13f871103b553360dd8cc28e273f441038712a6e7184c2d69372a997138490a54c989a205a204fc047013d531e2218474a2970b040a740d38462034c8a554c58b62154a4cac1771329530e13981f8a52f0ff494b4811807a0ccc1e78811019e01aaa60c18501be1b0a9e6c5cb279a1732a5fd049212a080483554bd8c1213343c64f2982e205dc7944f779eee3bfaa56cf251de53dfe78281731f053df60b98f7c9eef05cc7bf4f2582e63dda4cac1711e49262e4ea899503ae262a560c1d103a62b0246dc8db1062075c4294fdd840a3cfa7e8c03b295939fe73f814502723f7273fd4bd1cfd39ee73d81451fa152f609d8eb69cf73a7c09d8e7a8de3081437854bba266330aa5cc1cb044952de1c08fc0a96b070c2b481fea967139c07894b1892e05a2389c71304fd52be30c858ca37309a48dc4fc7830a3f1aa56c20700cd1af607c86bca9571aac3b88490a95300dc03454a7817a032421a54a589ae1492a51c19702cd52860e382cea93f02140418f22893b06cc115849ca93b06c40fb549b809607a40f194998b66152aa4bc0eb072210e4109843308020f9aa4ac6850a49524e297857d0a995246076880d871a01e2009c00d00262032a47d2a30ba13d6e7ad8dd10aa130961be8c24a91b134427984b29dcb134c68048139dca176c4094ee59dca1872952c115099a4a92a45c3ed083952263008474a90f0c041915485889e11daa41c605099e4ae28c1c605099e460a4bfd13112fd35261ec8d48a9031a14312547f8ab242e2a3ec9dd28f7169c4da40158666011400a4d0d80aa343270ac1911c2951e61fd91a8a8ef0fbc8d4547587ea0cd41ae5473832204baa38c33106f251be22e8356a8db039c20083d9013a007c1dc507789a641da7e8c1391fa151ae1798a22a8d3036403554678b664422a32c4c5263545a68b491e0a8c70a4c1675265a4ca01a2a30c0c5004246240b35137a26e1ff2a2fc061249d51762ff82b6a8b73a8c2ac8ebc9b23364403546a18d42186aa2cc57928af17fc15d54558576180423b54538ae607fa161c68705852f9626c8be48b3716942cd534d899a4d32a28c5b52589456e2d2915aa85716c42a84e1d8332387201fc0d3007d350e1c58d429edf16cc7b754298c5a50a297ac62d285549ce30592f4a4671a149eb4e1f8c6e387c8bd914d00e9483614f9272997301649064815830a32e21f1c05724650f861f1865907c11fe62ac88150ff1513e1c2803d00d11bc637886ab00ce00140fb544d81063db29a4c6072691512e14380caa89313dc28e52e7809201da7bdc11523c12fb6149810d1ef50c1618280ca96eb4b9c5ba848917d9511e62e85a717ad51161138260a8873a547fa901b1ffa)))) (q (q (ReplayFast.packedGroup 6 0x2d9a0f9c7c9018e3bcc13981f310491f2677e8da905863c0c0638ef300b205fca2786a523961d4c00492631dd917061bb8c1e882b3bb478282c31e06037cab4841485870b0c78444158276547a161c5c11c9a031c7798cb7196a105477b826701ba0b0a20ac391019202f41468c8308721054a5342c38b8239341c880bd05860f1e098807c858717047268391078e3c1c83f89470106002477781951dda0b0c3e443c79dda065c77781991df6031c77983c70587465c161507f87f6562c77f42c39df6031c77985c11c9a1ccc77881b1072202f483f81fb0402155477c807d1dee48f464182c30b15251e0638ef300b205fc276913f1dda031c77987c91b2a065465c8efa8f9305fc93145c18b823bec0ca8eed1b2a251c89f87c8928f3c242e08efb03323c1c6d48eed032a365406b926b128e3bfcac58eef0106031c779805902fe1aac90d8ef12b1213b2ac5c3ff07ee3c2cac58f00ab13031c779826d04ce56224a3c5c11df60654777808301ae06647838eed1b2a36a40638ef302fe0fec6f289471eda44fc77b826d0d563bd490d95771de149ae1ba8efd007a49ac6f245c18b823bb2ac5c33d204117066d4817f025a031c779827302fe0324366913f067646acac58203040a3bc477b8c9b190608ec1888ef505f6035c04281b5059a19842e085550ba23c2aac5c0c71de605fc911907f1016036477895899dea3bdcabbc23b1935209677d8da92aee209403655878396089aabbc17f032a55dc776558581b23f42ac1c56b03fd55f6aba8eecaaef365493140c79dda031c7268da92aed031eabe85551e1215a42b58f0b1dfe031cabac13b1e09031e1fe8efd2aea3c0c1c880c6aaeb0ff419880df06ee55d41af8efb0e9a06540cc913f1b2a51cc7835581809607a4297949aaafb02f40ff801d0062476403c81312afa3c22abfc3fd1e1555f66b983911e0a3bf477f8f032a3e4504a3b55779dda3be41579576aaf709dcab655798ad23c221b1c6cf0ea20d8a3c1d47909d61e0c3a655779e12393406b8efb196e32d4abb8f0b04ee55d477f856b03fe376c77a8fdd010a3c1c1ff8d70aaef03242b485ccaaeb05fc13b83fd2ae70f8c6b88085001a3bd41b285551bb532be6578efcaae33f44778556f84760a32ab6d5451df555ae13482771dee3c2c0768407036d55a6a9187610d9d559e20885cca3530fbc3af92352351031e075818300f23bf400e833103fe1554063812caacb1bd43a8925aaa4f0d041b9400f831e015c471923b242649bc00781fa91c7002400588e2a93b080ca4e52af904a4a3288dc3f122351fe603087f8a22715c4301499faa8a3bca3fcc40f0332445c16e92ae83ef03ac3fc81f71dfe42644cf85552226549c784499fa33a1ae477841f784ea15640fb948b1df907de3a6874f227e46ac931800f03ed1fe61ba838d1dfe3bf419883fd29161fe43a6800f133d445677681831dfa55941c69114aacb3bf407580790686445677f948b0e9a44fc096434380963bc41008ef71dda03a403e818302623c240d880591dfa007c8108f0b04ea0d0c7818c8d0aaa42640fd43439dda060c03e81311e0a037c88a83830a260fcc7808409289a3bbca0c841b07860d4c1a18474a8331d7c3ad9211283144561f6808701be0e3c03c8efd1b5a007c8108f0b1ae63bcc02c82751e0a3bb42898383030644526b9c38f0ad635cc1b955638032023c05c8f011e1201e41c88f03071e3ddc77f556180ba03a4065555f9dde0b1c0b34809810a09bc91d41f9901207e2903c26704da3bdc9038ef4aabb00f477e4f77aa9a037c7bb875f2a463c12a5ac26504ce09ac77a8ef3296a3c2a140cef7040e03841358ddb050208ac77a555b86363be2aacc3f31e15555e1c78f08aaab15ac7845553872201f2aa8c0db00d5553e0708420aa9b0df478247adaa5a3bcc3d692352a9215546e8554b9df6063c776554986fe551e1fe8362aa8b0abc77c5245810a4912aa1c085010e3bd47808401222d550610082051e123bc4726952d0e663c0aa96c55907fa0384782952306fa54b43af553f81c209d4102929786fe4a5aa9ec4ad229954ee0c18eecaa733bbc0c48eecaa6f3c1ca9ac1911dd954ce077818518ce3beaa98ceed1b524652a97c3131df554b691a8362aa570e047825529858e255aa93c01f1601522e2ac833107fa0d9286bcd1d28c53b867708ecf06fe435a770c37706f63b829d9c62f2915222e445894192824ecc247848912a143d6243848d17d126564ca90f49fbb11c40e24a5596862d5423f8b629453295451f847f14513c4e1768fdc9e1f3c3c117822b1e253c3e787822d1f9d54965a0811514e9279e494895c921f243c086810f13cd243e4878115120d522e318863316053ed66d68fb49f77522c7dd83cf1e05522e1e983c51e01272e06d89cb29150a263078288aa470fbc289837d084154861f99516aa3f060c0964c87819e321aa8ec04d0245546e1e2948b0b2e54663ae91cf075d522e1e2948aaa2f036c1c48421252201a2a8ac19d1c7d544e6ed8dd104c154461ec9308aa1f363c1f1801180220d72a86d04920d6080c7614fdd85ce06541704e659e963f7473251b3832e129c8d24929822a24a27d1c5092366032a7cbcfa31cf208147cb550b8206059a973c0eb25cd0b5e16b90ceaa1303a403e53998b4e4e62172c08f011a) (q (ReplayFast.packedGroup 6 0x160029484831b100c781412f82060414889412b807a037c4e5841d1e020f0c1a940059dda0634078800507d6103c20484031e0e3c047818191010e037c9094005803604bc0028f0302564bbc726412b866e3bdc06e802f025e0dcc2aa818d1b5204ac89f86f10ff10cde0028f03004e003c1d94005805e04bc1b985551dda063406f83371e0e3c145c28e4d104604ac6d483891dee1b3489f875b23561aac7798069000a07ea5c2c13b0829208e095913f1b521aac5c2433781be00bc09783730aaa113c776818d01e232dc65a819107e2484c04188e31dde3bcc0819112825f04bc89f86ab066e39344118ef30eb63bdc5bf8f031b522e1606e80c696ff0e2c784475b805a003c3ad8b7e90470cdc726812f227e1aac36691ab06ea06345c28b971dee02a45bf4337825e1b3c3b08375004e0e347818efd1e0a144c41183371dee2dfc1de9558972f3c241c58da9018e3c0a5c2c205234200140fa412f9dda060c097412b9dda03c46d4812a825f3bb4078812e96ff3bb40c680f1005e0084013800f196e32d40659561019a393409c818324c6363c89f808300021aac7778069020604141ba87dd1e111d6e92294531e151b5eaae8d0c8ac3324477c418d831a1584abd8f0a8ac306340168561044e3bd4137956c8ac3009c010818d005e006c0168cb7196a0a8422781ff09d315bc30142d5a35a407c174418d814e03c4017801b0042009c0078ef304ea09cc133826d1e163bec77b8ef509d2032cab08e4d0dae0b1c15082dd05aa3bbc85e8ef11b0a1734783856108a63bb44ed81391e02486ca17818c8ac332dc65a85611e111b5e779826d1dea00b411344e99de6099c77b82731df6003c27486d7061e0a748f246d784ea3c2c2068f0108263c1c010875b1e0609b477a82731df603c416382dd1dde126c0c686d705ee34fc77e44e984ea3c2c2068f0108263c1c010875b1e0609b477a82731df602d405880f1005a198411382c705ba3bbc24d818d0dae1cd4274475b84ea3c2c0078407240d1a761ba850d07e21d84aa7442180aa14341f880df0ea61d6c36288230786446424b86d4882f32dc65a8fdd1e0e3c142868f0b03863bd4018801d08420dcc1ba8efd082e453422581c4882f0fcc20b8f011f76208c2cb83332a3110867858ef504e2021406f80bf08120da47808597084201e472644218a1a0fcc02a8389170a24646508b9716fe1084272869ca237061c88d526b8b0a3c22922c3f307fa0fe47818eff1e02023c1d9523d81960a3c20991508e5f19840c180cd01723bdc0078063027203bc77c82af1df655ac18982fb1e121cbc2b486a91ba255c28d4c18f0d52015c06f88091dea1a94004875304e63bccabc8dda9153063c09c87b9255e037c19fc33f00d11ee60c7805701be000400380030076498c77886cf242237443a885550f723bfc2b98f0b07e609dc91d468d8d4e32441c58efb1dfe3bf413983312aee3bd40da88a901e21a324abc3fd0ab20d7a346d5771dea324477d86a50d1a003c64d822912ae1f64aaf51a1840a51a23ebceff06ea3c148d487d68dcb023c2058417001e55841ca43378e6a1d4477e833728ee3bfa19bc3750a26037c19b8f0707e2061c20d83c309cf139c88c43379dfa144c19b838f0dca3934785803d028a548219bc33d06ea144c06f84170736553c21183f307863c2c8d09119066e3bc40258061196a41e2372c3750a26037c20b806104f20e3c72680ef1dfa0514a2786ab0d5e1b943b08823011e54cc633952f0359208e06f84171e023eec1f6841a866f105c0308279039e3c241c78efd066e0234047934b04b20f847dd8822866f105c13c9533082e09e472680ef040e0514633952f066d0ef6208800f2ac200641de8f089edb04ec02c8087030e0fc428980df001e099c3618f6d1b1e1cd4a598eee89cf125c273522f81da0e4403e90db057a3be28cbc2011de21ccc7845115807a13b606b814500d100460c3837f01be0ff402d8271010a13b4361913f0ea23bb40089472a13309c4a0a4dad8aaa36b4779828f051a0bbca8985b30b0a0afc77c4dad8aaa156478584130b9932e61398eed031e480c188813905f61cbc9459211245e13b25b3c0eb080a017400795630195251e780808f019522161f1835c882b105400f8f091602209600f83bd1dee52d406e833d1e02021c77e8f0307c23eec1f68f050a260e0c20d88850eb654ec3a94415a81a10543fcd5551de51f26007826b104910567768471281a017465b8cb50f923c0c20a80df1e12158c2b38f0b04ea51343fc8eef0686022ca044825aac23bda3fcd40d0aaa3bb40c188251df6037c922944d1dea1fe477744158f923c0c1f98414904b4264a6147c983ee105678590211e110b0e8d582cc83ef3bb40c1911503ed003e00782c31e063c141c18efc867f0e2478240c7a89e3bf2007cf0505863c0c00783f11e0e066477d8eed032e365406f85130276031c234400f85863c0c0bf800f1df606540cc8eed1b2a3c1caba92630d9e07ce3b087d6801f0b0c78180df03e6003c77640c7817a0c44189828f1ded003e0638ef305863c0c06f8273001d07ce2aa84151dfe07cc7269557067d12e60de823b04410cfe20a8eff05863c0c0638ef3019202f41b98d41003e0cfc78083e100ee021c6d681311dda32e477d819503323bbc25c8f070936) (ReplayFast.packedGroup 6 0x18488b8ef5083a350c1e1801105f60f5c7808efd07f2165c19983af0d861d5a166ceff059a071478583fd002207dc72685611df63c1477e8eed0662063c1b291411b950b361d98eff0022003c78184211e020b3477a808d036e3bcc3728eed03ee39340c180fb04e6139a166ceff002207dc7268f0308423c0495e874f23561ba41668ef28dd30a3c1078eff002207dc7268f0308423c0495e8749239e0ecc784800f0eb606dc6b18f0b011609c42cb87311dde03ec0ae886688433c0c210828e8dcb003c901911688430ecc007808f036e3bcc77f83ef01be00440fb8e4d00aa108478580cb00461b9477a85cf044e198417f8cb91df51b961f781f71c9a037c02a8ef906363becaa588090d8749bc166442187de07dc72680df00aa09d421082031de23be418d8efb030a55bc77a880924de1f421d9c3b31dfd139eaad8efa884307dc72680df252d0ece00883eb03ee393406b8da9195d0bee65b8cb519023be20c6c37f2aa10046147828d00223bcc0fb8e4d00aa003c1d98f0301be063417d8eff00c23bf401e84e71dea021413681b508423c1c20780cb0116023c7778f0107da0ccc7398eec88433bf4782837503ee3934a9a842089cf01840078369222d0bee0c680111de60ecc2aa8f090ab236b47858f0709ce0bec93544e79e060fbc1ba80df045207dc726853b03263bc411d8efd1dea0cc4042955b1df622746e6418d80223bcc2aa8f090b16063477f85591b5a3c2c17dd55b25e6172a0c9c203036200ecaa881dd0dd21ab20c6c55500223bcc1d98f03001e35040c6840f0326104478541939e0e3c041f6808701be0c440fb8e4d00aa09d4aad8efb0cd2064c90b833b05f50636030818d01950ece2aa8f09001e071478585591dfe100c1d9838b031b00ac1b940118aaa37446ed80111e06320c14682ef04c216cc313926a802315547848ddb1dea003c2738f0b2316063477f81f71c9a00446d68f0689cf462c061805f247a172a0c6c1f71c9a1bc40c641f783ee3c2220acdd11de10f1e77b956f1de10ef6135923a86870a34114909885f30be40b341f783ee0ef478583431dfe0e3c412902086870d0c77b94b503ee3c0c06f8eed1e0a0fbc0c1813b06fa0f1c006950e877b0d0c77b94b503ee3c0c06f8eed0306015c1f983bd1dfe3c1409d94192a450f1e09d837d0fd50ef61a18ef7296a3bb40c1838f1df20ef477983c7010e3c046a0855511c50f1e1c78eed078e3c1c5c28f04878f07dc78180df07e63bb402b83431dee52d40c186c30e6a3be41de8ef30a22107c1e183c709ce3c021e3c3431dee07dc7818eed1eda3c121deccb7196a35cc15683408687558c1de83431e150ef60fb8f03001e0ef44118eff1eee3c021a1cefd01d2558c0fb8f030dca01e41e3801f1e0a144c1c187c91dfe10546b9851d06851f260fb8f031e0a0e0c1f980df1dda060c1ad8f77066222143e484788dcb3bf40fb8f03071e3bfc3eb8f771e0e1b9478047c99e02102c3e441f783ee48bc77b41f791520714785839101d60f1c03c801f1ae607da454d4b501ba071478583911dda03ac1e38b671e0e0ffc0c18eff07c63bf4a4595731de50d0e4d683431de5208e20695608fd7060c442425d87de0ddc12e47d59dfe3bcc133805b01be0faca968f0b081a104c7808f07010e0cd4aa6818723a11e0e785840d1e02104c783954d066a021c02d80df07d6070c77a82652a6a4742378c6f108223c2420bc4172b051bc6378800f23150d4e65b8cb506a50be616382f88e5f0e1c78246f181da1a7678181899df20abc77688a91df504ae77e803d071208144e58f010d5e1d8435291cb071208146a08efd0d3a3c1c7768dcb016606240958eee8d1b3bb40c7953083ef07dc77941f98ace17320e2c1c51e0a3c242aa87eb01d639343468ef7080e1cbc779820504ce03740a286f103f201b20e2c7eb01d639343468ef71e12101c77c872f1de6081406e85d10cc21fe4782814500da1ab438a882307163bfc77e87d51df62c5c78381c5030e143c3c148238b160b0447e47f98de23c12397c5690ba21cbc77647eb880e3c2400787f91e0a3c243468ef7104622ec726826700b20374203800f028a3bf401e87eb0196271c04595388fd7052c3f549c7880e003c0659543066e47e245dcb010722007c8108b6708f1208e203800f0eb63bcc10291971c991fe6779875b8ad2462a378c3871df91a367848407196e32d40768ca90d1a10d420e8ef901da320c64085b505191a362b48ef3245e39342aa83751e0a3bf401e8ef919223bec27682730d4a1a348ee949d1de1107621a84d908710f564198eee838b0fec77f838b20fd062e0768a348153393409c818b038a3bdc0308eff07ea3c0405480b500be3bcc77c80bb07d632dc65a89c71de20a346c5824f204614641ea843683170cdc00783a303150cde0028029003200ac0478f011e120fd477f8567071622ea0e2c05f066d062e7268ef7027202a405983eb001e032c3e08ef30de23bec189872f0316142c23481ad1e0a174400186e30ae615a43548eff296e13b20c5c3131c9a02cc1f5800f196e32d4284841d092e112c6ca8eef251a071436386cd23b60cec0af818b058e089c77a441d996e32d420e46f19c9a1f044cf441d9a7a3c041fa8eff0ae60d4e7ee81fe866f1f0477940138ab25504666801306c9))) (q (ReplayFast.packedGroup 6 0x30720c4cee1070a3b5a0aec2930b4a075ca6b8211250e05d4153412b899a0454900846481f716bc04984cf2645031e2d98550816b13342648bf08167039c04d40b18bfe0aca054c0fd02d100ae06e83bc8027004c83d822f2079004e118822d206900461998d9a801f03947f4400581520014779956d002203b478180051de6003c77681f71c9a04e401580b50162033413b87b91e16019c35291a91221001677c8eed03ee393409c8011019a004c778803b005609cc77d826d1dea003c002897d1b863bba009c02b04e63bec1338ef7063609b40098ef4801f00ac0fb8e4d001e3bcc133827304da080c77b8efb1dea3bc477c831b0025003e0158011017207dc726800f2a8a3becab5869c81533bdc01582691df6099c4cf402b805602cc7768011019a07dc72680a91de6031c09c8efd255e513a063ceed002207dc7268f0301da1f0477b40a981663bb400880cd03ee39340638ef101523c0c0768ef7027247147e840a981523bfc1f883f31e0e3c2c2b9835281533bb40fb83ef07fa0fec7818f0b01523c1a063c1bb03fe3c2443685692afe3bfa015c02b1de65514063402b83ee39346d4802b1dda004406681f71c9a060c8ca402b9dda004406681f71c9a01541028ef701da3c0c09c818300561d4c35280fb0006363a015ceed030607dc7268139005503ee00880cd03ee0cfc72640c79df6031c7798efd01f600240008eed031e004406681f71c9a04ac77b80ed1e060e1409c91c2825703ec0418eef00123bb40c781f71c9a0014007813924c61b3419d82f881f73bb40c78011019a07dc72680552476484407d8eed002203340fb8e4d00aa00140078f0301da3bdc42f955f102903ee0fb81891c99031e7768efb031e004406681f71c9a0154abe9223040a3bdc0768f0300561d4c35280c6805700440768f031dda03340fb8e4d0012498c89f8efd0d56513a009c23b051500460098eff01f6004420795368023057478180131dfe01840fb8e4d002200ac779820501ba003c88b8ef50256155492191dd0d4a3c146d48ad48257057478180131dfe07dc726801100563bcc10280dd1e0a36a41c4812b00d903ee0ae8f0301f600440158ef304ce07dc726820501ba3bf401e8385031a3434352800b1389063601e83852aa105760e280131dfe100c03081f71c9a00440158ef3040a003c88b8ef502ba23243ab415d8322004c77f840302ba15541b9832f031a3c04785800f00c2445c77a859701f60b2c1d7415d831a3c0478580131dfe100c007806103220a0488b8ef50b2e00ac77981b501f6004413381f71c9a081400292430dda491c8e7821d058e10d41e183b1092e05741ea4281802200ac779826701ba0634780808703ee393407d82050ff21b5a0c8c01316fe3bfa0c6c0131dfe100c03081f71c9a00440158ef3040a003c88b8ef51e120e2c6a0855524863bf48ee803d0d4a1cbc8d040fb831a03ec781418d831a3c1c008802b1de6099c06e81f71c9a08143468efb00263bfc03083f307da3c2c780808f18cd03ee00780131dfe01840c88f0b07f203ea0c8c18d1e0e00440158ef304ce03740fb8e4d040a1a3477d80131dfe018419b8c66831b004c77f8061001e0fc41fb8f0301f7468c780401381f602cc00940fb80563bcc07d8f03031a004413381f71c9a081406e952b0d3506362ac81c51e15004e008802b1de6099c06e818d1e160ff4009418d81f6071478140fb86b600440158ef304ce07dc726820501ba003ca9f87d506fe0fbc785869b0aaa03ec77a808d01963bb40c887e9031906460c78efb03222c5c78341f5894e05a20c6c05514e103ee0158ef3036a0fbc0fb8e4d06fe00440158ef304ce08140fa86f523ba1a948d08007192500ae02f801101ba07dc7268055001e03ec78191a31e02021c0158eff031a0fd419a8207038a3bc477c8f0b1ba20abc13585551df63bb40c79204805703ec781805f001e100c065802b1e1215ac1c58c8c831b03ec781805f001e06347838405222e032c77a81c507ad06360fb8e4d2a560fd404380fb1e06004406e81f71c9a0714785826b2a6a48e468685550076105207dcf09002207dc726800f196e32d41668eff07de0a042aa85690aca3c2c13582fb031a081c7788ef90f5a0abc2e28efb055a3bb43348603031e3c1c07d8f01081612a48c9418d83ee3934aae818c85f707dc72686a523a65522140c2cd1dfe004413c81f71c9a003c6e88ef10076081c0c686ad0e2a0a040ff878323150b362b584170ad6003c208918a802307dc7268ef71e120b3417d8f0300223bcc2b586f080230bec7818ef7059a0184007834300220fb44a34011878e0ecc77a826d010a07dc72682fb1e06037c77b801100aa1b0c91d43c79df23bdc92f954a86870ecc77a81b504da07dc72682fb1e06037c77b82cd00aa0fac207840908223c1c7808f0b2a6a021490b870306850ece0fb8e4d0766080c1e343b385f63c0c06f8ef7059a0184008800f0842445c1d983eb081e10242088ef11e0e3c047858087233a09d48d584e688430bec78180df1dee0b3403080111e12003c77a808504da490c8d5842101960fac2078f0709cf1c9c77644219dea023c40b8f010ace0f5e785859710310eceab78ef685f73bdc0078f09059a100c1d98ef305f60a3a1d9c56b23150bee78482cd08060e2c0e28f0b001e) (q (ReplayFast.packedGroup 6 0x9346cfd0011fee3f143e08e8a9a873ffc8098fcb0f823a5a126c59115921ecc58e415f9b3e057c64381731d1e3a3474583131ce5057e0af8e511cb6395c16485911639057e06b824d0d4a472c0af8d431e190936034803d1ebd057e0c091cb049a350c0af8f1505923c426cfceeb190e3d9a49dd06f2a1624ec162814b23be11da664c65105de4c2c7f284ef169e197432b86490ca2196ca62825707d125a69c18b4e9277542c3f446e998821204604412f9fca13fc27784df05da15b4985844b0cba50fc17786511fda04bc9eb8477127637d419e89690bfe0eec3748b4fa13e367c2d28c0318762dcc62e49699a8219449eb856d089619246808cf305e6367c6e685a52482317249dc50309fe13bc2b6844b0cae1924256950b172e0d04a06852f1a02433c21c8cc922a904be7f2850308960bb417786570c92194449d950b02ce11dc5cb8341281a04bc2b182b70c4a0b1249dcfe509de4c2c22582ef0cba19446fa893b1dea18942be8d4108ed24ee1778fe509de24e64b4893b0b4a068c0d4893892d32d3c0d089650b4a25a277ac11f058a222c80b81711f553bce52c8da1152d2cee59d85b916793bc655d92a517e53bbe0e78550978b2f145b98bac9ddb299c52c8a971b422a52770ccf30fd1340632b864922260aea2b6c44b0cba195c328850129de3404258840d0ada11ea76bc1a917e52d3e9678b4e9dab2bf45b98b269d9b0454086892c9d973b2457d4e2d9c5a2b22764c11514c539ce2c88b5a9c9b13bc7f24e2d822a2be270ac3ed242515b62b685cc9b9b317c2d28c509b972cd40d48bc29b8714bc2c54dad911235226cdc93b169e06844b44d9592d606a449e4815a5563102095c44b0cba119c095448b93421dec4f1412b8b4e366c56482ed0b4e36546d68b1d091619446ab83c3086620545f7812b170d20562d3881526a22e5240ac5a71805122e3288d571b3620545f78b7709164f5c4ac48159aae2e5423e84851029366e32e86511b35205622593d7102a25aa6d6c44b05da36b46e58dc315f62c8c23f88151615372e2258acd154611fc40a8ab69b8736b42d383c3288e0bbc601847f1fca137c277850116a2310c08a9169239136b66d68da90b4e4a946014dad8786511a153ce2d054d36a62d38ac88dab061c0d286d49b430bd43ed4d0188961404680867b25fa0654a854a5f94be29b48e48aba82570d2c0954d9f96ae2afc5fc8c3116e606ac62793d712dd3656328865d1b2a366e277851e9b2b16ac61882ef03522d5a6c7c5f50bf61804ac34d8b8a0a36826c2c10302d9352608b81190065350e0c1928c998b0edc66242358b5208d269ac3f327c133ee2668cfa9a5f0fd48784431886214722e0c3ef0b81344628582809a1b15ccab34695a3ae1a52278c4d109e133a60448d9e99bb033ca544ccd8802352209bc1371c2932e615e948682ab13640aa44fb8d0213ea65bc081293d175631885d4996b0bbca224caf8c163372654c609261d324e0e1920c992313449a34c8189aa502a5cbc63726592e1626c90fa947312fc51c4b7f85364dba5b9c4cd264105563448154955f18143058aae96cf01448b64b17828e4b9a18ec195222d07d60cb80fd03e90c6618c831d0cbd2c06256913083130624770838106fa0de4766418983122c041c383831da92c0686883891d9106260c490d295ab13642d8842b07bd24ee0d181a9127529c6263835108fe34d251ac53b0b09272e30294ea938f07fc6e885330a9927163a8825c935b376c17041cd83fa07324cfc4d90cc925f614c939692cf130c0ad93c692ab14bca15494786da4dda488c10f0d4123f630292b8919316d467e47f78c1e1fda0c4c18921bd1fe62c08628838307042a28cc28a83150479387f89177056c61548a998ae16e462e489d880e10e2069c20101a5221608a8b4290bf024c2679105047120960e881d3157d208e303860916e5206629b82268df7021437d46698cd23c3c7884817888a2056277847490132b848e347f985260a9a3f5c67f27ad1fa674182b68faf14a41d847d58c1234423e8c2fd0f930a6415a47b98c0a49e23d6c2ff0dad1e0e0ea87568edb14047f247578c161ed432087870e421d5a3adc5ad03ae1e4438c8757a9c6150239acb4127ae24da398c4c526511cbe262860b25c51c9e26393648e0719d467443a5847614e48ae83a48de316949fc46e98c1e514483c44fb89f61b962e386768daf1a0c19346c3a2e21f7c337877727d20b3a34ecfa11ee239dc3e08f9480230fe4008469b9d9a0f2c765468d9e2e3f82334c0911e1e3f341188fd88bc30fa426a89db07c1171634491888acb0fec287835d0eda12422b0c65d0ca2147a29ac6970bc214fa273c10125d112a627a851d080611e2232c5ab0b4e313221ad4cf1be910860268d2e882f013404e433783aa0cdc15444158096461a1f5c63326c50f5e683854e87ab182c88743c7a0e641441018eea877b0bf41d9cddb05750ec61a887fc875f178488343538a5e15fc2a743438c9e0fa219fc2a5067704240a543379e4e150a197c6510cba30ca192c53506de15d217dc0510096053a140c28127e90be6853908105924062166c5d927510ace1b684788503044c60a423b805e3d8a10ec10f021a2a8a0fbc96712a9004e0098f4b1e6e08ac7a341c58c9a196c19241918856449a0c6cbb70b56) (ReplayFast.packedGroup 6 0x13dca1484df05de0e842f5843f168229a40ad84a909460b4c3c68b2f0fbe48542cb8b3c85a70bbc32893d716821c0426f859305a61cb43f292150b1e2cf22c9c595167912a61778a690ca24f5c5a084f70e024aec07882ed2852137c3bf877d0e5a1f8c3e98ce5242a164459e43a18e0219449eb92bb01e20bb427b942909be0bbc1d08b4114d2184c149815b12ce12843bc877f0f421cb4672859316790e8638082ef09be09be539815b04dd0a0e9ec91e084df128408a8d1b0ef1092e0ad84c30d85090e39a8a7516925494281423d80be018423b830f1ec10056328865d002a149210cc2ed1d9506de532811515f9005617680f1065e469400a9017048608f417680f10d3a0cbc8d28251196e005480680ed04960bbc32e82291f923cc47fa81b3026222f4254830f0306034480d812d1efe09bc36381471ae2491c3598e95288608643db81b70742023c81242698246053a121c2ed01e21a7419791a5002a3f2480881310a160bbc114901704d2090c3c48e9501b21c4c3d9818f025a0a0c36647b3a02e406c1578ffd040a26643d9898e8f1304c40a38f8301ba03cc234426984d2099c80d82af1ff9090e17680f10d3a0cbc8d280150cba19441218e95028e147ca078f8302ee406c798946d1c3a1d52121c2ed01e20cbc8d280151f924044121901b055e1f047fe424385da03c419791a5281e0056328865d002a147a07bc38b204100560b980151ea61a7400a865101ee054200ac50b0d3a13e427b8173002a04c417682ef0452060406b87891e3a1fd436386cd242244fc92391ab0dc61aac0d682431e9208f41258f451e6a06cc3ec830f1ead090eac283131e6a3d5c12182af1e8a3cf4102880a8f131a7400a806309f213d40a58fb10112547407380210195005634e817302e2005207bccab170a084a00ac13101e21e243fa913f002a03dc0a38e630492095475781b31d3d03de002824904aa3e740d98f8e802b1e2407b8057010600540a387ce802b398ca3682551dbe3a7c00a8ece8f9f020c0a98f7f28da09547de8f8f002a3eda3c4cf71028e3a123b1c0cf1c411a767d8856109f213d432e86510d3a1492351c6a31d9a246a34ec2ed01e2469408f8f7f01120944073869d01951d567e49025202240a409987628d3b047c02e805f23221a72351c10d021e296a2b6c0eb2aa50a5e17a862d0cde52f4a1082d1052e1d52281d2011c750936149815b23c20bcca50412b8256043c0868aa48257256c08a892681e3393412682ef05da15b409580f10d462b442b68503157606a453b45038a062c3c5748bf28a073b543198d0903522d0a078c0f10a051cc632e8c8a8a070bbc126881481e30bbc09580f10d4624e492582ef01e21a8c281847f167d1c0617682ef15b51a8e32e8d4e8a070bbc5a880f181e2069e0d48ab681e3069c264865d089603c425984df0a06472414984ad0fbe1c640b882a48a070bb458541a78cba112c07884b309be0bb409587cf05ea2c2c225865d01e212cc09584df0c5a1f3c309873105ea19741768c8b15f503c617782ed0ada04ac0a98fe509be41bc599860501e218b40d3878d0fbe140c3518701266634b457d847f16151c060d48a5e8a0704ac599860505de0bb42b680f10c5a054c7f284df20de069c3c687df0a06297c52c847f1a5a29a2281c2ef05da04ac1268fe520de2ccc078815309be069c28186050c5a1e343ef92150c26112c23b8d2d26c62ca423f836d1675140e3168ad70526534438041a785de0bb426484cd0a06069c380cd2d1671140e6968a9a834f069c256d1c90e0250b20d3cd2d15ed03c61768fe520de15b407884c9099a34b45f940f185da3f94837824d0ada03c45328b0f1a5a3b52078cb330c0a0bb47f2850302ce03c4256906f09be054c12682ef0ada04ac31987cd0e462d3c53b8b2f28c609bc4418b550c0a1e343c48d2d14aa22147b885151f7a06140d38e14969f0bb42b68b4f16c706a455d4b4f8c6604ac176856d05263f948378d2d29a23b5a599c2ed049a0bbc2b68b33188a06a45b14b3385da3f9483784df02a60934177812b04522cca351c2f50c5a1f3435187230bbe5082599cd2d0c5a4aec05a878d0d2e1f343ef915f0e462ccc58681a922492cce59982f522d65082599d52523c229d2568cad1164e3034574c63312d12b962648ae8812b034404a4a598992492a126ce4d05de1944126499d8bfe1fa24b4c4cd022a349249cc4cd29fd09369eb815f9b2a04be0d181a116a104ae17786511fca13bc097812b27ae355c49c412b825e3f9427784df05da15b4985812b08960bbc0af824d1b960f045e7899d12d22cc423f8b3292d318743dd90f312d247245e2499d95ca11fc574496994b2472454b424d9b9609344b481a916610936599824d15d125a65b98eec89ff196c884424d9de636845e2415f8cba0bb40978fe50ada196c0af824d07d2025c277850309fe3fb47d1493b8a26310a3aac59104310936225838b08ed057e328865705de0bb4985856d1fca13bc281812f12d21974095844b287e125c324865b0452332449d8df507b22d3c2a9854b039e092c0f082430bfe172c1ba8ee1058a04c47f684771a0e1d54078815f05e60abc1268d431c9e321c7328f1f133a3cfa727c1731caa39944ce8e4e9a87350c0b98e569a87321c79c8f410f823c42126c5cb1a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c0d4877b249a177414084c302b644d41678ce50942129417984df0b2a19ec61f4091812206a4048823d021e005407882ef29f24c6c3988b3e84b30534389802d089e03fc1e0941081230054177825901222cac1778015049608f408784ff169a1854149924c8123096400a823d0496043c07891e10e421f1c048815b16fa13fc9958c108123024400a80f11829024611e810f0496478438b872305260b3c179942d0e3e1b748b08633002a197432884c3226a05f40488c8b052e0f4466784a314462fca14bc23d021e092c8f087170e460a4c16782f3285a458400a865d0ca2322c14b8ba1178a10fc54842978cba32941ce938f2499096611e824b052618cc087801501e20bbc32882591696303c261815b23c244d438b871f22c21c8c36e82cf285a05f41798c350cf6137c25084a3087e0f445f48c651779096612c85a5002a30ea12cc23d04960a4c08780f11bfe4934261828084ab1814752424b85da005458581a90e6203c4176801515fe08f408782ef26362b4a11ec015156e06a434e421989be531a0d2c47f1c75043e12a80150e020bbc0d2810f034608620d2c2ed01e2069411e80150c3209543808a7b0212052c1098e90847b05b4082802f0e6908660d4891c821f2a6c087891e834b095400a80f10e024d9c17782190c0a19441148259047a06949f28a9b08b211740ad824b26562ad427f8ab317f62b22125c7bd0f8619bc3bb87950942137c23c867b0cee0d6c1b682f30b6e2ad416786150bd2156a11ecaa908fe2a620d2c1a508fe29a455382f5047a092a0d2ca9b14da21144208abb02b60bd412584df09ca138c23c836d156a1f2c49185c30f7a0694348829684b3095417780150e02086407882ed04b22a6c5368aa902b61e2477882f51b42343c3d784df0f7a1f1c2db84750cde1ddc39d844f1a56333c482816d04e20e7413c875484b31c0407882ef0f6e1ecc17780f104321c0412a8259035229dc0ad8cd71471096654c8a6904b22a9a3dbc2550e020bbc3db8789035229a23dbc0f10e020bbc3d9c1a914d51e2600a80f10e024d9c10c865102b610fc31993a90c421ef433787770942333c26f867b05e60b442ca8ac88e6b36148d280c9032e11ec0ca8d0106e51c06084865d08de0bbc3808115167d1c0600a81090cba11bc08a86c383522fba27ac57f245512b660185a717510cbe82290910402419a137c52f018d09662708da084331974084846f0431095632e9370847b2a6c2708a9882f313e423a4141828a050409d8e66808f022412c40159f62197445e823d002a19449eb804704de03c412a856109be05c40bc832f09534b04566432f85ea12b43618aac84ab2b3c11e8115181508f607880470ac2137c27b823d1856130c0ad825523c22b3a12ac71722c2128421f8c0a847b0bbc1768015065e158427b865127ae03c48d2804704de197432d82f50a4a1c0412a823d0c020a7415584770952471c3c4838b244d12a60a58faf071e1ccc91342558032009c091830f1bb908f6078826f008e194400a856105de13dc32e82ed065e08f429282f5234a1cd412a84a909ea1e26a8e8789203a05cc7ac478985da0bbc18744f585da0bbc1878fae89530bbc1768015065e13dc11e865127ae43e42c642558cba194429284f50cb612a412a8eb90f12031c399814a895312a42a547358ca213dc32e832f047a149417a84f5234a00bc2278477020e095439a47a18b4e2a4a39ac65d0ca214948d28735219e032a39ac6511a0240741b98173170a10847ac43a19252279c0868aa6802b3ec400a41c7804e046a00ac2ed01e2194432e80150a3e13e48d284f7008e047c0e3897b11760e8456741c781e2011c13781a1038d1a8e55184851501071e4ac892512c60a4c0ad8f7b038e5082023c26f008e19449eb82ed034224ca12ac6570c9211c41c583410fb906de58e85a715dd011e114912f008e0bb42b084f70cba194429280f10cae19240db8d1f0296095435185ff1d7214bc8ef46a38cba0bb407886510a4a095432d80c70e66152c12acecb04a906de2b084f709be13d408480150cba194407882ed0cae192412a8fb1036e1a8c3c483730a5e2e7439a478988ee3ae42278735a38e031a351c02f003e048a0dbd4fb0c0a149421581b711fa2c742d38aef18ca2e1457d848315c5095612a8b130d46297456484c30b4a23f2351d2d9134109564d28a6516422c542d2905a808f0bbc162804684a317fc96942498bba44320dbcb0715fa2c846cc8af28367161413f4159836e0aa2023c65d0ca230cc7d886510cba1cd400a82ed01e24694137811f0d463de40238e710a4a015404182ed0d46047c0d281a102e624b449a892f000a120c0ac946d049209541288fa71f363e347cf8fa5066606cc02282071b21011e08f82ed01e246943518f790f12011c0b980048f131974328852501d6476239ac2ed05de19741978fb10e031c0414e871284d3005c010805d04d11c4e0a681510092048a380c2b5117a0c3a137cfb104dd1b36140924c8d8f503475c469d85de29ca2c9d3d7023509be13785608953341c0f0855285a7173448c426f802a03c417682ef09be13e48d282d3168e047c1378ad314d224dc0ad83a1821a04ec7b4426f95b610fc25f826e8507056c14142d389ee0bbc5b082ef01e22d1c26187010ca24f5c95d80f105da) (ReplayFast.packedGroup 6 0x4748c886691fda1a0c8ff802302ce017418f828d04a611a44d246698366478c7f6433b8366017c15e926d2431018603093188047005c011866903c5094e0d98edd00be094c32f85f519c20cea02ec05f00ba29c43f78e6d040239ba3f7c203040e3e42334c1b305de3b7400b80231976200219dc05f0bea0ada001ca5703660af4401800314ae06cc15e833b002e008408d805d0fde19a47b581391cd51fbe68f918c8cd3005c0d982bd0042046c76e80bb00be017433487ef013a16d48a18c7b0406339a3f7c1b30042031402f846902ce1ede14c82fd057511a600b81b3057a008408d800500be01742344669818a02ec02f805d0042005ca6484d9013a0014234d4ad040621ca19dc01714ae06cc15e80210236000c76e8023197607a42d98d1f228612ec40188f1114a4cec42640038176017c02e828d13e62dc400188f11052235495b884c800702ec14689f313be005c04d81b30d12142c1ba8edd0046183c27a8a7d0cbe4624a308317044a1edc00187ef105d000e0d9831100ba394c334833b01ae11a40d6800324c91fbe0d9881f104e208415e861505261fbc086924c94fb02ec1468021002e12ec26884d709b2048c8cc9191109a29c40e8882f26f64f4c12a4a7180be01747c38e6b040a3e2a4efc0bb051a008c00b81e313be196c04d81b30d120ca453882bd0366031402f805d0042005c08d82fd000a059c4398f2504062692538c1092332347c8c849df80be017400b802316e2277c6754a659f2239bc1018f8a91cf184426b866491bf137432f433b80ba19a409c8e52836706cc53e881b00ba237c74f833b24063ada46fc8df1036081490188e691bf29f47eb88de8367008c029801703d229940d98a7114ad29f60298a6511be06cc52b805d00462a4453e81409523480c46f881b00be017473f8145027639ec1008e7c94fb330c538c5830589239e46f881b00be239c09e903b04064162473c05f1f9e080c7e948df8366200a43ec58329011a7e8ee86a523410ee624b83b8836706cc40d433b80be017410382011d4d06ce011801714ae0cec0f488e7058202ec02f805d051e06ca19dca57058223c447388df00ba4cac3de8719109a1a7c0e7833b05511a7e40d887d0d3e09f44148a71018d1a7e43e884d26561ef438c805d0d3e0cfa532ca6500a529c62fe921891cf014c473857f23d5239e52b82c11036213447388d520b623c234fc05f0522177c34f4a6580c201741cb4a5f8d0219e252ec5ab14e129662d58529226d295e030805f14ab49b423b4a33826201740108017111204847404a23840e3a9a16fc60305be52e23d6c2eb0f5917ae65482a50bca17ac69c4a198b061894326864f1a45281e2c193bb1aad27c629981bb0a9927a60248078930b26144f449a5934a392a4f3c17302e200124d2c17702e23c824ccc1771ea9265e6788d6c931f1a2428f495198824b945f74755802a098a144c1bb1ba20a243899580851306ec025875500f202e4144805d125924e61bb891c926f16cc12f49358102021c796436386c6498a497ca5304fa2d82170c2ed05c124b623b8eb90bf2180448f492b84fa2942494c0850102021c7a14927889211b248ec3311239247e9e48ea8923b016c1fe923692373ae4a4d48bb9a9211aa228c45308a200ca346cf170d1a246c78c47559ba206ec3aa85690ade526a3aac7550e2622ea3aac04b1ba206ec3aa491b87a63faa3aac75503d122ee6e881bb0ae2526a422c5b503212106a1a84769017012c0f441018202471a3f2d1c70aa11f8e32d864d0b460c249be93dd0cf11f6602781e88fa7310c6318acf16e6302a3e7cb2d03522e1a3dbc18303023f1a3d9c60b099a045492c47a78b0618a23c4c16905d11e0696f8c3a8ed7133c2648bc08eab15fc8704735881a0eea389cd730ad600c40ff4701817a032421c45438a5207542a146c78c2231aa358c2eb05c11a76363912a8d23120c23f8a068b874ce44cb81d303aa27c2287c21d022a249227fc3f3146513aea82800489cb45043fa40678072035c09f806689c703b421c44a59152318a22ccd2f23de51d2106d2710419092e255906f236611b2121c243179216bc52142438b5a16ac50d423d8b5a16ac50c419f83aa3584734410f89e64732078c4df221902468b385fd2855005600a809101e2067c087823d05da090c586936b0cba092c6458bf08497305c0ad865108aa3dec38b91610e46092a0cfc10f0352067a121c1a9021d067e07880150cba0bb4645934d021e08f41148c150cba322c585819f0ca24f5c0d08950833f056c21f81151ef6067c38b871f22c21c8c36e8769199e1284a168cfb08c60fdc1e78041012a13ac3c086b0821f00541778b51021e03c41778b46821f1974177810f05de08f4176824315b60f460ad8f7b0a1e1e9c38b424384520bbc17680f1012208f422a865107a204c49eb824322490f461e8876b0e4204548f081a312550f4608a8e3a859f29ac0ad8a56852f181c5fd424ba8c650b40d482f3188a305c53e8a90821f322c59f4091812208f4125810f052e122465f4297852e0244125823d021e005407882ef168a056c5a294f906ea186432e83d108b20a4c32891e1094a1c5c2ee91610e461284a3582ce894b3d748f0445999162ca21e8c77b16a90a5e11e824b052618cc087801501e219448f0871722c2)) (q (ReplayFast.packedGroup 6 0xc2e18587110cf524c631985d90bc618bc57c87cf126127d6319862f13ea336c0498aec860b31b4282830485ff0bfc4524d49a75e11fc6fd4d438c9a194412d4d3991d234dc46b4d2fa54e2b225d8c4cf1761349634485249a471a245c24b9f89862e7a4a1c42912860b4a68dc4cd099e2a1a684c4cd099e2e9a664c4cd1991341e32788a49a0313342648bee99cb4f9455b4cd797ee2dcc6174cc9899e2ea2661cab308fe2a7265fc275036a165c37d4ca9a62e30ba0b0c2ed005e006c3fe816101952ba62668ae8893f10fc24f4c9fa6120e5a635cc01090e25ca634cc39091a25ca61fc62f180e11fc61f4c67980211fc61c4c53a66e2a7a4b2d0f512c9287650e84c7147d2eb626684cf175926c626784c9136131362d48c4c96ab13345aa4c45899a045471a4b6b899e2db2504c4351a59280e5b58a030b4e28225b5c5a90b5e2daa619c4cf09862eda60bd10b13c525ae247848912d52ec62618bb0982318cc3178b1c82ab31f427b81550609117e2f1845e93eb18cc31789f4981b44c433b4af795ee47a25fdc80717e70bbc1944bf18f422b225f4c033103e4f225e4c91925da17325e2cc530b4e2f32508c44f2875254630c88bd12a24b9450847af94c62b3c3d78a72977b0a646b34ba38b66450a5d0cca1261224b25bec9750b52245a5b7cfe327be2fba5b4ca9315920e9c5564b679b3a153a5b2c3270a3e1cbc2924b55899e26ba5a7cc3708fe2ffa5a6c553169319646454b4590020ada5a1c61518b12d068768988967b14bca4c4b3b8912254259cc44302f12cbe64584d3165e11d2599c1990a112cbe0cc927c96570c1c15c4b29942a11fc4f54b219002352a58ac5fd0a6621ba583c5ff160d2c3e298869c820f20040198873089e03e40834b07a82227c415b48cf861a233a57ec5a7074e4c9a57bc289072d1f5608a87d481df028c077496592ca11fc4a949ad853226b2579c4d10cbd26b64d682ba95df376c6e8825a95d3133c5d149118c662442571d4351d052b5e83b840b08692b4e0a6815100924bba21ac44509a610d2568c0bd017e142255dc29915530bf49f18d62953718443018a918c8e11b253ec15b273129c618380ca94bb026497b4a57802a0982519c25b0fb2097a505c177047115d623c8eb9089650d4929857493e712041cd49dfa2a2104c94049a58c664d224a1c36d09ee11e2496c4ef2631217e2d7885e8507130c141433b8d020cec493c4810a49241614e82b68e731ec439c89048cd30c0c33447af85ea1eba48fc62d0c5e3132488c62f162122ee1b688869053113441448b1899a133c5b247cf890e24423d6c4d90a491c36344832c8daf13342618b6e85ab0a640cb82d505751a863038e128a570bfc175915129aa358a27ec4c90f710cee27e851e83670424694415d8f9e05746a28b8d128a2a040d9810d057e0c0c3d686d715c60bbc2958a0a82bb0cec0ae84c909862e1c3508b8082bb1f3c4588a81171a06cc30380c50c821c8438687cd0e460c0c15e87ad0cd22b8c1778a0b02ba2e52458cb8d03660cec5cc88b1150119a615e86d683671f3c33482ef036522c64a288b1221622ea452d3cd0cf106ce3e78683067618d42d186c703651f3e45287ce8d43135c34084f30a3d06ce0d986a116d123c628280ca91ab235447883cb078a3d32478d0ab07a63d3a02ec05d1cc20f141e98e5e91ab3d4485d83cf2159233e27e867a8dcb141437248c399963a8441948bb970e12344a242238446096a452d10b0675028607280a08007000c4934889800624b2228c00308a121ce001891e90df000c45d484d80062d9a18ec00306390f5e00183d689cf000c273482f80064132414c00327d5062e001818a904f000ca7e482380065022410c00329ed207e0018d069037000c9d548078006512a182c0030609200e0019078884f000c21348018006250a212c00308490a8600182a08ffb000c9d347fb8006445a3f7c00318cd1cbe0018c688747000c1d140cb8006032a240c00321f100ce00180328893000c224433b96ee1fbc33f833b171a2e1c5408481018a1a6c39747f189b222f219dc33b0fde19fc9f847ef97321fbc10a833a8fdf2e1c5b98a808d4316ac5b6469b8b4a2e52334c5ad141512d6279948d27fa12d219dc76d0675150664f84b48a0716d48a244698a024542153c4cb06a229742ed85dd21ee1ff2088c4bf087e0444153934286772ddc281846906762e346a28ae30cd2282c2d6894515020444295c1d70a8214ac5ca46698c1a0bbc2da899f170e068c6a289448aef02f41468cb88a0711a433f8b2d034212069eb894488d32ddc5c08b99171a12fc0628b950b4a1ee49d4811325c90cee19d8b6c873311fc9d4433b96ee208c5c68b9506a2132c5fd426982b6024c79042538c2a1ee20d9c5ab171903163168b9b0eda031208ec4f31b0d03163188b808177140497940618b62449a02fc1fd0aed017634d8e5c8007000c02e81b3057e4a7202ec3990005014e1988356804717642f186a08007206c0018052802f169c72240038006008c15e81b28007200c426800300be017444480170976233c452848102224c6c43785031185017e001945f1fda018202ec1b300be1eda011ca330006005c25d88cf111209a43f887fb2642201a00bc889002d00861008c88802f369400181b3018a02ec01080170676) (q (ReplayFast.packedGroup 6 0x3c5465c8b071f62322c2698f0e9e2b0c0c1958c8a9e1f110c93e47b78f6e27963418f0e8f6f27943db8edda6f64bd477c449d853212725f6c95d057511be2218f1508dd279615e8f17160d24364f28edd17da24324d9c9e51dba16a42d793ad13653c5e68f84431e2b08eca1d4f1385fa089a788c5b325e13c3e18188a49e1b4bd49bd8f0ba4962d0c9b14b078c323c2c2c58b070c9a0cb632d832c960f2c1c2a64f0b8c320af408f858b043a3f02784c2fd06511ede14c87b6931b0af438647b785d612764ae87b686470af419141dba066243c7d08e771f1e3e7406c820703b612743bd898c9c8f07447234f07857a053a782c2bd16dd3c0e2b482b89cdb39b44194f018c1e0a645cb49eb924623f43de89eb13ca3b745ddc7191ef5127e5ec8c0b1776317c24f8c2a9b0f361c5644eff890623f45424efd822a095277dc47f16613be63b593a89def03a41314ef5a08a3b0410390909de716cc131412584760492778c4b527513bb655b8ee783462492771c11f043a00125eac6050f1a492c3178bd48ccb12ec332931c97cf2f9c24180c488bf117c3c642239bb6088a770c2271d192dee4bd8487181525766ed93c0929325745bd848712912456501848313d5243648689149dbf162c2a74af38d122bca572c4cf15c93b76a1289f6925724ac4f041f783ee4ea276dc42507d1398673089dc8d1b39a474a868d27d9158e2b18eb883ef094c0fb4e17811a022405c8e169daf0c344524ed58e9611d24e6c8ff03462732768ccab029524ae4958b5e9d9f19342a841f5a35a07d433d4c97a266325a754cea913a53b3631a95869d970c6c4524eaf8212150252cc35114b13aa62d589b48a8334b42a04ea7931216bc4da4e959d2a30c2752c44b25f93a7e62e85a5189d066e0658507061a066a240c481072939fe73f8bd6918b23b443888311136541c4624d099e523df400244218842149258fc6330c5e2c7a5e0cccb095619f20cad1a5032a065c33d4345986216ac5e040b3a5ee0134059809b07be02fc1a244f39a12133427987bc9d2f13ac7c44e7da63a4ea25d9c25311fa31aa5d2cba5097e132c5d94e798bb63a1250fc4cd0986287a346ce950b5a11fc512413584424c0a02ece6700ba04d43464e699cfa294272ace691caa39e274ac5ad14753a4660592dd180525de300897697d7176c8bf4b8f817e17425c1cb8317d62e3a747c62d277d2f9e316863117cd3a36a7a825a92db068c0d08b52927f25b40d4893e9d1725342d5896e95e718dc5794baf898613245d74e858c0e4bfa61fc62d187d3a0623f8bfc8dd31ba44bc4e7f86a2302211ec23d148216bc5e34e7d8b5a313a73dc437072539ce024911c883b0d0423b43e58b1a199a1f0c08907ca023c05c80c3083a0f82738c82f0af5398e0c186c8964343945909088891f120c2478e629cdb065c23c4e6b812647c2734c13f02723dca434c869287920a696a88290065399e7dd8fb51f65399673582011cd9395e72b8e65070e0e0c7714e659da20e2486c4e6391fa2572730c5a513a5397e23386590aa1397658780c69cb7053458c4e57a1ba439c1c28ee69cab04cc7434e5389ae450a728d067027a3f52727cee702723fba511ca2324163a7c102903a94474164511902c973f40ac79d822f20a52c862cb90ea89c7100c2714a1381ae06b2434c8691db51bbe37e86eb06ee1bba4bbc5ff068d253e20c8bd68de3181c37846c78b461b1c9bd46d7a5ca25dc5bb448f929e123c36b4691903e2c822a0d2691122136c2d8942725ee013c00194f3013602fc07389db22b113cea518b9e896b133c348411d899e130c509410f919e134408784f3023a150420683bb096a00bc0b34e4b899a130c54c410f8612043a722c4cd09862f72612c299184a200271ac6150c26319a710c15d15093856a16817123c1384644892692856045c08c881e8a6b18743de87bf0f2214d2702c08d1bf7022470845e78426098a231c5e708c537d61a580c49bbb49a4a7981e10005372e046808904c11a4e1098ea28b3734dc2cd8cd304e21a4a447ce29111d36962d489ec9b2b0bb46ca4d618c5e35826ccc62f0c0a4c1a6cac29f043e451c78980a89b2316c491394c49b0f18bc3dc490d8b52169c48641e780a2079a640c5b1190136162978d4a966f06a44684b3189924ea2478c62f2751143e59883a7166d0876287821d12b11b9e2d489fe8a0f141c47841dd8dce07726b9c15d16f535862d494ea9aaf087c8e04b4ba5f64ad45a54161804e0582587c52f161d353e30594a285ab0c1c16a42a788fe0a9a1d7c5d9075d20860568820940b037c5024d158afe43f266dc57f2291331634494a480bf14dc02f4c2589aa33125c8c15d1721233e34088ce967714c4a804935810624d2575c2db1b1d111e2238aea95af060c68a42178c92191410b82609513182ca704a2185ba5352069c26701a5259e3198966941b18bc70245358c0e14d2471c3ed2a3507e620881f889ff09ac27f48278112209a1d7c63b075d208605588e285cb0b944104a0587de309238dc6330e3510d621a8a0c90374e9440d469189862a2221aca050d2212245104023a752008c9d74125886a0eec064812515ad24c649893a892bb120c247895c92ef186459d4521884e14823e7d4bd17f1178e2f1862f180e1f3c4bb4c1989863062576d2f52751) (ReplayFast.packedGroup 6 0x4c3471692be8047008c9d48aab022a4eba0a4c25926f6052212cd37b1742076e61381930c2618545d68ac71dfa30020c9c6050c3a13cc3dc4125a75217642f28acb180e04946224149a63a052471a8c3f0f7105269bd811d859a0472092c61b0f7a4d8c5ea8df5180d04769b18acb263e301a050c1490142047468a836d0e0611e2050c125023a0c0418182fd0142123a092c125023a0c0c17e80a10646064c31086130c2a2f3c3de8c551a9e2b1a092c11d0292049418d825883274c740c94125823a0bf40ed8124845f17f42fb899c824b047418180a1024a38d498e82fd25ea2ca43dc4125823a0bf4050812503b716cc177888b04b50496181931d05fa3c3208ec14903b60d4c5a68125045e0c84486811c845f0ecc326865b064d0476092814903b64c2c1a980a1063e08bc08e85b3018e0a1c2fe853308d6105c65a411d823a1ef40fcc61d12462d0a092c1db024a1a0c196412583b605240fc846f06a6028409287bd0c3a248c30a8c6888df2d341a982bd07661964a1a8466876726cc2a841f982920d4c4f281f8865b1cc419441f983f205241a980a10ed60cb423785b30766154a237d28510750cb60a48353065a16cc06385531eb6515a196c1f902920d4c05086210f7a049418f876b107608be14c8bec824b05241a9812508de0cb2092c1db0142183c092811d0b660bbc12d80c70bfa17dcac3411da5ea1814117935526ae2b944d88e47023911be1a9829905d62fb20fcc14903b60d4c05082bd169a0cb41d981f90ed63c321d9c5b31366031a0edc14906a6121c05081db08de30fc98e84f5065a0eca27ac0a11e0911be15e82b922ea07fa0edc0a1263a05240ed846f0a5e15fc27a902f0b462aec498446f93ca11ba385c9df0b9911be0ed846f0bc712b49528bf088df11bc2ec87b683b705240ed848709ea196c3344487a5021a0c9e641db81424c740a481db0afe13d472085a32751076e050931d090e3c342d981da890f0af4196cd631bb60ae2117d37b0f19076e15e94310aa102867d8814906a6076c17e8303014208bc191d2f5064633245d9422f854a05220edcfb103b60d4c0a441db8d1224340a480a1065a183c0ed85b305de2bcc6648c27045e0ece5d98323895a2fc4243821d036e1dec4bd41db829202840ed832d0bc6332497a937b0765076e7ba868917e60284191937b1992076a1d9c9eb04a631aa0edc8fd16f502867d880a10b66052427a81db05fa0c0c97a83b30c2a2f143db43b39992064e97a819326c5076e0a480a10b6613d434488a501420bbc34485b30c1e2bcca0d80750fee12ec61381da845f0a641d98d628143052405082fd06064bd49bd8cc924964d8c2ee861506a630043ea8ac6814308bc0508149065a4dec2f191b1121e15fc0dc85cd25024bd43db45e385d63a6c6b19325044200b434492d72992249a196c689057a0c9c32d84f513e908be0a4822f06a60c0c34488a4845f1a2419685b305de08bc1318cab0e161fdc25d85e29117031c29982268bc74bd40ed446f99921edc92585e2865b2e846138aec854b0af412c41f993be4a042e681c58a5e110c72f41498c3205240e2830325020a940fc888b057a0cae8ba82b9286a514c23b42a59eea071630c8f11038907e62218b0f1cbd071615281f9038a4b5c2478b0f26c10a960fc81c509ae1a2464d852483f3052430c891503f20a9444541f983f2071630c8f11038a18641958443065a14bc72f432d888611bc2c58659286650ea195c1c519720cac196848f910e3c3c9848a08886b28542448a02865b0af4942432b857a0cb20e2ce5d038908be34482ef1e11071630c814915761814117931d16ea222c53d843515be0af41498b0f1bd20bcc0e28550845f052448a822f054b2e844a488fd091e22c2117c689057a263432e8ad30a4907e615e849c82930cac29780c70291076e9d48193895a4c7c5f84149865614bc3078619198a052497886590cb619a431087bd0e32442c22193a308da0a4408482a51dd905260ed832b198a326c05092810a5e2aec8d8853b051a03a40a4811f121e07e42b4821d1dc63e3c7ce8e771f7e3e547dc822f06fe064a0a4c6350c1e0af433481490cb6261c3f24cc595764dec97a8ef91f622aec97a8aeda6f61eda24ec14d1ce60542195c6191e2227949bd832b0ed612749428aec893b0cac0ed831f093a3b7241dcaed2726184c41d432b998a3c5c195483ba2de20ea662c9e506563ec49bd876b160e4bd47854b07857a1f42195c6191e220caa487c11f2112413c7b28fc1045e243a4fac3270cb615442a989b39eb602c2486d3cd250120ee4d9890c86574dec0ed832b014218642c589f50f6f33249d4432b8c32358c11085331dbd076e195852f018e0cac41d830325021edc195852f10762aec31a81db26f6186415e86210f7a1c6497881250cb24ecc2218d4b08da0a4408482a51de120ee55d92f510764dec77c483b9f62076a092c1251a590cb65698cc483b70cac0ed832d06064a043dbc1c51e0648aa196cabb26f64bd473e81db0d120cb43db41db8656076c3418303244a196c19441db857a2aec9bd81db263a24c20edc32b15761edc32c93b923621a2415e811f0622149441d856d03b5073614d81cc8f6f4894195c6191e222c1c3db8f151e320c0c195846e9e331edc9428edd160e3c5c78ac7b7160e)))) (q (q (ReplayFast.packedGroup 6 0x22ec53f4125a21623f456140f1824a043c0118ae90c3218140c982f119ae23f431784f327521ee477e8b830bba18545fa876d06da2f74078847885e32b2466188f08327043c01184f50e190496087802315d218142f1812517424f440c987cd0bb61e1477e82f1096a2fda092ca9d024a0bc453f894328910bc647e8bfd11162b0a167c01505e1066e1ce859a82930b3ca22410f821e066c2f1814920b626c43db414982922a4a0cdcfb1021f0524087931d064e066c31785a5052e4ea482d825508ba26ba193ca8715922a2c31785a51df5066e5d38b73177d043e193810f234e2eb2087c149064e043c011915520b6095408a89ae821f20e45438a9715921bc4467810f14f213dc9768ed50862066a193c149064e18fc24f8d1a864f248c3de87650e3223f42d28ac9174e0a1e08a82a90a7a499a0a4c287064e0524184829919160cb469481f58c9e07d2196c61106120a642218c8b0cba1e6a193c4cf064e16ac95b905b02920a1c1848299068a14d41a8898105c2083c10a89bf24c21db428783a703522f6a193cd1b0b560c9c29a4287899e008c143832d0b5623f43028535069a38841d987b90bba1854563930b128e2ac426f910d15910ece318930b15610a1e24785ab11fa416c29a8351138505262678149050e0cb62d587b68293133c14385ab20b60ecc33086050a6a0d44196814913361ee454485dd137e26f49658a7d137112d62ee86050a161a040878281074e1bfc88643b3850e133c487428780462b2453082870f1e0ecc4719355021e12d2471c5ab052e1ee41a6815d221622ec47143b38cc216ac3028d1b052e1ee41a8832d0bba185452d83b3259629f454c478f8b56123c47d930b09690a1e5648a610b560d140119483099e29dc1438a690b56181414b87b9069a177430a815d14de4c2c4a380f114d50a1e56494e7054e1e3c5369161021e0a1a487c5ab20b609540848d290b5614d41a888fd138524363278c8a91f723f47d88b6291c718540d48ab4891f16ac68d88fd091e14d23dbc1b304a914d630285350bb61764709470d9b522a3224ec7b7157d0a961528ad3093a349432e870c91632ec412a488b822a095612a85d90bca4932196c53b065922160178a10839b14dc0e646678c6e453403a8635081e2ccc32186470a4a192431c929f06362d942fd82b700325244333838b253a15ac2c5407b81f201ea413c4bf27cd1f563178afc8aff110c59742d985b2288216fc57f15ed07b60f682de8ccb037c88d461b8666238a295c52b264914fe072882688bf3a0c15d434588be008c302866505de0d14754861b1362221444582d50faa1ed43dc93a904aa1e1c2ed81090a7e117469489c0911726440d1866911f5221633489cc868b008c1a2915520b6117c332861b05de2adc437c6691dcd0d1622f866505de008c7ba935905aa0d1443785d9275230c4334848d12dd21be48887b8868b0d1433481a31d150b564ef915106060bbc3418e9905aa20ee40383288fab18cc4d047b78b562a4a3bdc483263d1cc630893a28ccb008c332861b047a1cc482d876ba56e2622398d355132608f44f681d3075d199622f80230c3619944e98023047a4d6455f8b130e361c9e0e88a408e07361c30a8abc8ccb45441758d63264a19a4510861112ca047c8cd8cfe8c373dd422f4465a6ae2f2c48f8c3508ca2cc43dc84890c2a19945c844f3923e3bf45fe445f8c3613cc22f870320b6278a381c5ab17b1199645d8c488c3713cc0118c508bc7008c8aa44f5995213d45b9934e89eb2dcc5fb44f388be008c8aa84f32906416c4da44f3978e133c309862d22aa1ee224fd05b16aa23f2247c351154d117e22f8ace88df2a4c56486052945117e56489230f7a1814a518a92875f0ebc73c87b887672a3c1a88a9e865b0d441a68d72864f0d4455142d389121c9a0e2cac903aa2762011c0a104de02840e2802284b34c2492b41798ad6495a092c4cb09060d2c0bc4023814214bc2a886590c9a0d4c9bd802312a20b4a011c12500464c7412c42d385a62e8436b42d3a6f62f9c0c985df0c262eb460594d11dfd008e09291a700450496169812517424c720edc3091149047614c830905da0aec4ae897c8143076c08e876d0142322c694864f0cba12ec0848ed701524dfc9d982550f72185456242cf809a3b820edc11d0c0a02846458d29261612ec0848c2704aa1e343de90d48143047422180a10c32183c9bd8e5f1c2e14cc29881db059b110c437428794ce0b3c7058a6a82f318140bc87bd0c3617646f641798eca117a0a4c6330c5e2be208ec14902f2047431a80150b661db426e87f70aa217fc299912b03fe19cc15d411d823a05e430c80a1029230fc98e8e35002a18743dc84ad08fe1f0c3ca868b0b660a1c26e87f70bee1542143cbc50b66112c23b835b0aa2149c3c0855a82f30a1c0bc41db858a08ba0bcc0a1029216cc0ed85510bfa17fc29981ff02f20c3c15d41db82922e8400a85b30aa244ac4d684df05e649040ed8bc50c2a18743de8777093d04760a480150b66183c08e86650bc60b3218fc309135904762f1831f263a0472191c88514ed0c7e66480239742008a169c6050c4213cc011414982921db4143931d26f60b346a4931d0f7218546298efd17fd0b363b68022850f1a0416984f71b1611e212cd3a9004618cc31785011592) (ReplayFast.packedGroup 6 0x4184a9e906282d71d4c094c1831fa903d66828d030cbd03761e38a1504fd02de48181a3139d01ee2fb85b30a9618e403d91bb0bf617dc2fc8a6c80f717dca2886490b6601ec6c0826080f7192432385b3288202dc03d825f194a0fa420080ed019501ee04b80b70bf616cc11480dd00f603d47318289057503d62d980b7012e08a406e807b0c8e0f7c07a91bf231e0a2439240f5a37a05bc31b864707be45341ce80f919be05ac0c082890dd61af436886bb0dde04a407a82c9164a09c20b5c5b70da637046e38dbd02d636e4144805b06620ddca608d770ea2255a03dc6370c8e0f7c8a691bd01f2337c0da917b19e20ea403d8dc11b8e2b5c6de8d770ab2037c49c407ba2f618dc32383df229a17dc31586350bf215ec0c0807b12021644731821308ce160c5c2934d1d2212941cc92de836b18dc9fb41818c6e191c1ef914d246203e466f85f70c6a17e41e185b70af601ec0c0821308ce0dd42c18b851d2213fc25292df08fe38c20c0c6ef09fe1bf206ed1bd235e1ccc03a86bd0da21b4c3798d59030203743928cf10b2e0fe40da86ca816f16cc32380f919be18dc1e180c902fe02dc01792f71ada276c8de819907be1ccc6ac86eb0da21b4c364870f0de61c944cb83a90022037402b928f0cc502de2d986472882077c11489f50c1246f435f817f0bee17e48d78733068e01d437986d10da60d6cac181991ab21b8406e8e1f016e32fc36546bf8c8e0f7c19e91788c13191c2d983e90e661afc0b986bc8bd718242f546a197d61a82231c76908c52836305862f141a17a489a4a6d8c1e1544322860294d72e3c03e4a67a542299c23c4a6983aa1eca533d021089a11d2530c9b7152a074450d44eb89d63a5a52dc08518dd296640f9500947305cc7aa4845908a27ba4eac1e51ade262e4ea898a946b09fc4f049d593aa2b049b689ee93ab27545608a4294133134522469b99ee33ea27ec60f17d10afe10785a0818b2a0415f8b9909fa03c40e78b6b0c0a031434d89458c824cf43dc469b89fa2db42d38b9489fb0afc5cc84fd171a31945bb811516e62e1c26c88bd1736248c3de87190d360aa2224d4f30892459a34dc1cf1b2113f634d82bf173214ec0ae8b9b018a13f45c386130f72130c7268b8089fb031415f853b02ba2e645cd86130d3613f215fc627057e2e1c51a8a09128928d615f8b871a8a06a45964a21921a4f5a50ad2a30b9928462be9480941306ac59642bfa53a282415f8b2c941348cc0d089448b931d9438c94bd050f1334143423584fa074411a85c9275926064c08b56940728c413e89c893eb07840ef803288bf17fc22f42e985420ba2036c0d700d909c604282711239099e133820124b90d661bb86b50e8648d4198825d06b2155451a43438c9a0d0a069c1b101a60804a6e49eb88ee11e42258ad093cf436c13149d98afa40ba4e6c63916fe07f46ab49c3981e068c4af49bf88e21f724dec6130f7121a672b8c8d10d11f5626087d4936b1a244d9c60f132126be3059258931f13bc268898e930f11c48994917930e3672362c3ed078a1b12485c9af122e242a0a0c141243d245e13e89169363289413e8b3e935f09f449e49a7a88a086c12d499d8ada52524cdc7ed1dee01f209ac13502d24da24c8c5b121fd08ee11d8b44814349a4050498da0c20fec83441b580b206d2475c85311da20c43059402913322642d388ea9303274c13e8a40924f3a3c493485f84fa217a4bec9490892356a3f2c21f03991bee3f2814c836b06d413686fa92ef279c6f98f808fd3183c2fe85f70a621fa24b2cb3b110a25467b7803303c253124a7c5b3003a078404c8cb48fd320043f449498b6614cc0ef8550889317f49628448804b08ec0124947910e0d9c6d6494389ae11242334931853a4b4241ccc5718c630a45eb87d518b902d641c80b4924f31848138c5b0a5a283248ac2b922ea0ad40ff856928390d3608a834d22c638ea222c4450c6e184468c93809223160c9e246e78dce2d6a487c6090c162a8a483cadd046a2d7247dc585207923e6176937e91c70a2c2c6903c854b3ec415248b1964e259c6164845822a289a41cd36b1aa24d723dbc1d526011e6e13e89ec83a7074c8fe898883a7074c0eb89928f1f183457182b889d7001427582311f31178e2f188f903aa241a39ec23b088d0f361e683be8e1b181c2658a588e0731044a78b988dff072c746416194e20582378c4cf175d178e0eb93d486574a04181832a8bb7186453d83c118a516ae1b789768b374b6c5644053a9b6014a127c5b5049e03c22bcc819256215e22bac15113d2053229ec2130d7214d607583e88a1f0db42ba83c089eb026442244f3a6022b2225ac60110e5011e046804686d716342c2836b0729127e59090e91875123e1d9884c88cb193419444318b1a38fa1d9c03125990d160f28344869b056c51c432d899a2a8a193c5ad13d90bc639e89a68493130c2648c1483272ab45518ab7034a05c451c410f893a0eba078c10f01e2008c5e341258f7a1c643378e1481e3043c01180f1024a178c0c9935904aa04241248d2d27a1092607881250bc6064c011810f26b223f423282490f724ea430a8489172222ec62342498c0a30bc31794c70eda1ee426f8249181d064e08780231a3e205c08488b0824b03c4087802326a61c340928ab3159218bc38191830912)) (q (ReplayFast.packedGroup 6 0x1047c9814d163208ea02bd067008200dc1ba81b51d4641ac810801f00ad0046834801120da104c0208f93006e054479d808902e205bc7fc40118022417a02bc14d00ed004602b813720c6021c833801120ba061413b80d71d4601047c980d104760dd410940d1826e418c0439067002241740c2827701ae3a8c09480df01a2419479d908320d504a609b9063010e061413b80d71d460ccc0208f9308ba010c91d874306ae0f0c1e78cab1e75035e02a838701ae47dc88a4011a0ce41a409b906300823e4c01b819902d610143fd905320be010c22e833300223a8c02a838701ae445435386a90e820d5c1e78f3b01121fbc836812914b500460208f9320d200448368e1d047705dc79d4011808241a40cc803702d610143fd80110e5e022c0448994802304dc83190530b2e417c01b905720d60e44399902b1afa1c1417b82cb002105ae83380411f2609c4832851302d63a8c01c951682d7054479d906720ca037c834813720c601047c9823b048a418482f83c502d60f14a384245806e02243f7906d033204dc831840f0ff6414c30d905e847701041ba8e5a83e7125c4ed41ed86ee0fbc0f3cde50d9e1d4460f413780823e4c09b81711ff104de09b90691a6600bc580416b8e861d7c502413782a23cec0f3906502d6419c28683f100823e4c65583c320be0e0c0f6841b0ebe484409b41ed83ce037c832416b9d46036c0b541e782a23cec01b840107b2027400f83ba830306046998fe502d10606082953d08e905ae8338ea300823e4c01c827120be0e1c03486a5239604de09b8fd482a301040c040ff824e3f52029d34525221b12020c04101fe0ada020d05f20ce00dc0208375070e05aa020c04100a63fe40a88ea3009241c20a8c06302a205cc1d58f3a80a7079c833805320c2417c020850b04e200dc28e81ed1d46054488a86ab0ee2124422a811e83db012440641e78116014c8308037081e05be0cb80ca80a701047d88fd500a600dc0b78f3b23f616d41ad905f008209c46bc8d7b08f213bc27c8015015214647fc81f320c905be1ad804108f213bc27c81e680a73f54029906307ea00dc20b8f3b20be0f3c833837904e2307c22c874d092e44fc3fa8ff901fa02a4595816c80a700dc20b8f3b06b63f54029898d02e6534c7fc4053a0ce417c1bc80410a1609c460f874d227e1dc43fa84951ff203c407e91c6808308ec0f6803700820f6420b404180823a8c0b781ed072241aa020cf3b008203f47fc816f06ea09c466e86a52396014a020c1ed047610040b78041238e0dd479d827119ba1a9c3598037205610dc1e18c87007e08a45cf905725ae1fea11dd06320be07b40b7837520d60e2c1c8906720c23a8c01e9475045b1d4435784ec83db417c833906502de0dd411690691faa061c06f83f10a1a09c40f6841b18ea1d7a116cfd520ca419c28980df02de0dd40f6822d1ff203f40cb8d33059205a2116d06502de08b4751827103e641841c7906a845b4194833851301be05bc1ba8271268a1abc3b081ed084507ce27285c083db00dc1e183d3082e3cea0b7c16f20be419c75181c9870e03120b5c9e91d4501060208ea303924194833816b08aa417c289827129564d12020c04102df00dc4f44041839241ac0b7906118ca0dd48328455006e105c79d804120bd014e3fa8fd48083170402083d300a505be632837520ca11541388037071e3a8c82f930b007a4d1488c84170d4e418c46a874102dd072663284330392418c1ba905f066611541388c8b07ba3cec02083cf06ae1cfc3a291d30d5e51d466e9061071a3a8a0e4cc65006e100421b416f86660d5a09fce09091d019603280c480db2dbc374403781720b6479d80e31d4600dc098813f1f26013411d403785b23cec0718ea301ca415c1169069006e41940b781ed20a607241228b7100da07cc35741ed80aa0214132866483930b6479d80e31d4601540729057045a41a40c3803720ca14441f882b70bfe18040668d79039208940f682db1ff24174041831323710b660bb8f9305b202f40f3c17303cd0b6616c8ff905e205cc79d42f1845a0adc16c90771ff205c47c980ff2a390b6615b80bd02060a640b3422d856e00dc832905f04e208b475193450d4a1abc8e5876120ce3f543fa8ff90206144c3628d3320c508b6138905f02de00dc83280e901c6415c79d90671faa144c0bb8f93009208b435a92110ede1fd42488ff908aa4ab2116c03720ca35e406a8173045208b47fc905305b241ba138c27120cd0b26831849707da0bc469f427182763f520f3c0a91ff105be01b906520ce05ae1c1905e80af015c7ea4037819a03b407380eb1e763a8c01b816f02d601a43b181b5282505ae0758ea302d6419c0dac38720bd05ae0738f3b02d606060bb8f9282d7419c35291d301ce3cec05e818102d6418482f947920d205cc7fc80fd0fcd05ae0b5906d067a06d4810906a836b0cf40b5906d085a1cd20c0c6a70d6603ac75180e71e7603b482b906306724184062838b19d6417c1e78cb3102200fc114822d0a7640ac0f3905282df03ac7288ea282d7419c82f80ed20ae09ac0758ea300aa039c79d8037010203341c384ed0d4a05ac83483ff030e1d4a0b5c0eb01ce3cec82f8ea3006e0e1c276816b02e63fe20b5c6a501da415c13580eb1d4601540738f3b010203340b583fd07f2) (q (ReplayFast.packedGroup 6 0x6e40628187158a4cac55f817b156e06e40628187158a14a430a810f15461ef43e187910f2a0ec454984d9117a2b3c3168d231c9a29cc55684bf269227b400a81b506b6166c2ad41b9821e2a8c24186210f7a1e446da8ac8830f0db40bd8ab7030e24b455641878c3205ec55b836d030e027c00a8a73036b043c551847908ee137c27b8601159e248c9208827035b0bd45314187925a2ab40c38199857a0a920c3cf75159e184c0878aa3124a087430f417b821e2a8c262847f1592427c478410f98ca2a4c7d88ab7098e03c40e7817b021e2afa0bdcc6502f6061c0629467158a4cac23787bc830f3ec455b8c651526122431087c50f160864169417b98ca03c48c28ae10c2221442218c8b1a52191c426417183521fc455b416f8d061a040b5cab702a306a4539414d8f36264a09bc0d91afa00ec4c1412989b24baa093cec5040a425a08ed45b1d8903fe20a899a81bb077c06bc1e109f902d6489892103a223fa04fc1e50516027c4c08a4113a62afc0e888fb11c6355452081d126ea22ec3d98bf8813f027c0e980b513da204c11e80d70f7a4884084921d022a289206bc23d124618743108a530226319434640b5813e02d40e981e5051616b406b8a7310a21e6c1d788fb11c612ec06e8923159e0cec45d8d0081bb16b43de870702f608e206bd2b7013d034626c80f0816b1dac4c9409f85160794495898b1aaa238c73480b5189e027c52884bb125623d45668b5f13c20cec3ad8c630dee1cdc39c820915062c8c0f782f323e502d605a8c4f05160794495898b1aaa39a404fc7571599019e3ab84f280c74e1461d405793a22d4c61e8a3d161a08d455c40538d064a0a01cc1bf056d004ea628023008627841a98013298a008c01c804300a6015c25d8c8b1771014e30786370896014c03185cb1d060f1a031c44b0c6e1404031828b0e164a52031ce8304fd014e2db84a529de19342a680530a6607fc13f405780265314011804300c616dc2528057008653140118063094a16dc009803904fe4eec33c82af060624ac84a40638072019c13f80631a1a1734209847880cf53140118043002600e414581b90b9a0f1c4e392810cb2322c487883880c74294775820720a1015e940828a80a70a2c4e38c6d06365432009c043298a008c00980391ede005481785b30a5e07fc029806304b603944f080670b6e129402b828e80cf54341e380dd0b960c847654063847e28d2029c5b31ede0054817852f03fe008c053944513c2014c08e84a480a754341e380dd0b960c8417f40398086014ca6280230072004e0468089002616cc52b4013811202346f88013106100e6031804300ce0b14029854f0a6614c42fe806300e201cc0a3847526be00e4065406780c60af402985530cb2322ca6291ed013e010c01183530cb619342a7806300ce4764516801b02560a34194830105fa0c0c0b385cb094a3e12033c5330a62008c05f80eb01d208841dd809f023e04ac73384eb1435018e029855300ce01c402994c50046010c2d9809f0a9e0f5c2fe853126be52141dd838d00c5019e02980670a9e0d4c29981fe814f005477940678fda014ca6280230086336c03391d90aa61964645804902563eb2033cc57017e03ac07485cd297e019c4db930911a9015e182929480a7015c1448cdb014e014c2e68411080e0e4a053c04b051200a40468e25002a16cc6fd949b057a5172029c05700e6014c1448cdb0096010c307881f14b252642a586450c9a196464580d101ae0e3403980a7086e101423c40a7a30a4c4402581e3037e4aec1c6937b00e60a240e78429194211dc23c82bb087a137c1798a71014e315c5d29241158e1c6c58d40a7a6f6029c30a86171161029e9bd80a7094a2ee449340a7984e029a06bc60f0086012c1448cdb00ae01cc0298a59103e52642a586450c9a034432c8c8b07260d9c32686590c8a012c01989870a36340495d81cf2266112c61380d710724dec12940d79a024aec9bd8c570f1a1ef44918d01158e319c65740d1979219dc0f18505130e39ea02bc0530096476405c881f0a961964645864d0c8a52648a98a590512336c05f85cd01d6010c30783930a4a0d9c9848033130e03445b7805681a331040d18978814f33243dc4027804e00b44444067802251fc86640538512014c482406391aa2f5a029c44f005e009c144804b0086014c1b4880108ea0aec0cc806300e6032a031c7ed050a0b140168f13062e24dc57040578a3a127a029c02d1235010e31482c10c4a1a1ca40815e808308747cb40398182065c1288032806f0b741134011a0be00e401b81511e7600448328511026e418c13880530d2500e6008803720ca144406f813720c60fdc0208f9306ea417c0218333078a106c3af874328de419a01bc037026e418c82f801107ee061c043906701ae3a8c068813720c6021c82f801107ee061c01b80d71d4601047c9845d066609c41ba838d0aca418201bcfd520be01047c98011024e00dc75181511e76084c0208f9301e604dc83183f704e20dd41c681e720c100de89f86ab24221b8c05380411f26417c0218011030e09c401b806300d2019c8a78375080610e428581ad062209ec6419056802304dc83180411f26419c00883f507f24184836805702523a8c01c84ed0d4a472c07f4129826e418c00883f520c20fb4832838d01a3) (ReplayFast.packedGroup 6 0x11d423b876d0a0e0d9c03988010c0615141cd84250ce6151c16788de87e30fac036830316f218d43078111122d0fae036830316f218d43078d29088644cc16c89470eb2094a088c1cf02220bd495d8d0107d64e2c09582a90e4219043178d9a87d70f7416982550c5e2a821eed3b126762df2088c52f03c20b143f4406d80da14bc2ff8dd1057501b61ee801d0096014469483eb08d23c1c5bc81cf0c1e0b640ff8f6125fa0a441f882f500da25e4604811118510fc61488b6f0c421ef438c82a3028224921f5c0511a5207840e78b7907e20fdc16282b516de0faa1fbc0510096052a1f8c28b00a2012c495814b058a42448458f9f1d6211740a1895a87d718843de871905220fc21eec3eb07b90fc6151815087d70d9c226847687d3277c3418bfa87bb18d43078b9d100200cc0dd82ba87b3088c15d43d792561ed488785bb120e280216cc36d05b10f56025839487a306ec3ec43cf828a3a1a1e3c1d503a2285a1e2c44b0e95027604d809d002a16621c4c38901890eee1c080c4876349d46ce43af83aa4cd21d5c4bb08ce34021d4c2d315910e6624480c481671cf405943938ada05021c6ca651cca081c1028f8686d3362ca9343578f622c2a1a6ce2b19f10d2e266811503aa0aa419b84630e3d0d1e1e8834c867b182c1ea871b0c8209e40e7872d1612096a19dc57d16790ce60ea80b6866716944de43178122008a05bc0b7049b0c844c9824d139e132418b810913c251944e0825518ca3a9a190c137062e04244c9824d139e0bbc0d189031a8a27843348b0709150c5e6948993016e278412689cf16e6270205bc1371a8a02da09bc24d139e06a44d440b7849a02da013c207026d006e00d8026860b184472942ff870e445217bc52f13b109c6448827085eb054456642e5911e3402171c44d08390b7e7d8857e845f17c411742ad855a257216dc10517810b6616f8352849b393416c89c1049a305a16cc993049a278c34089c9059608544d042cb822a10fc0ad828328d6435a126c9c9049a26a416589a102b60bd44c990d70212045468f89c08597272426182d913c2248c47e87bd0b461c643b289930596137ca63912b13820a1c08a89d31dde0aa2165c9c909860a6416c89e1124623f492082f305b6209c17182cb13810b6e00a8b4085b348cc481824d034226a2126c99305ca0b6412689c12216263c4f189c909860b6a126c4cd131e272417282d9022a093416d89e2849b4fcc63e824d13410bc61a580c485cb398417882e503722d02178c4d928f90b964ee8b4100f651ea16dc60b0f1a1ef4491862713c10b66316863113c644044e442d38c0a251203dc64300f5099e01d869f04cd0b2e59c80a91a3d0b26680877b17dd005e2968016854b19fc0ed428d8c1e203a142c52329e109fe49789e284f7242c481407d963214d403e420d841a1ec2138c4db1bb9099663182f516bd094e162941084a350ac011424595fe4ea2021c583008508ee26c88c884730bb45de42358052006479781e2843304542f541e7947240620dac8b51092224c43184c10e3506967569075040e40c20c9d0972096081c762417b899e16bc34b41718b86275c52281d1158502d62f180b482df06746b4409985da098c6a18099043e00ca0b5c4af0e95054656481710326298c0878aa302a22ab425f843f02f605bc0ad816b0c3a1ef43378777199e12842ca84df273a0b420b5cda502e2044c55b816b002a21ba0bdc171021e2a8c0a88aad097e18c49d487b9022633920b8c10f1546054455684bf0c622b3c0b88ac91b4a26f20b8c17b159e248c3dd90f302a22ab4a658ab7002a06d40b8417b959e2b240bd85b30c26064c531810f1546054455684bf0b3644245408483034a163c1f54171959e05443e582f300ea05c45b481a482e3064c0bd860f02e2264434487ae836b0e740d2cacf0c26064c5318151155a043c551815b199e1de43df861c83272b240f382eb021e06d46728ab71546054455686210f7a1d943bb81a5032608743348ace83cf05ac0dac639021e2a8c0a88aad097e10fc0bd860f10a20a640da85b305da079c567892317be137c23c912b06822e744fa80c683cf0544556863102f6183c0878aa30226267c30e87a1037f52f43de41b5821e2a8c0a88aad097e18c46d281b48373183c5d1415183722b24317815117e2043c5518a93099633949d441b9959218bc0a88bf1021e2a8c54984cb036b23f43dc8113159d05c60bd810f1546120c6728ad50189054608781511c9a33920a8cac909aa05ec2d8860f0c321814428815102e217148c48ab702de2b3c68787bd1ac227b40c3c4d50c6e0a649928d6302ca058c10f84fd0b62007c04c945112a23b6c6e14171821e05ec0a8832d159218bc26a860f0c3221449d48da5119205bc3458acf02e2058c18391b482e30bb414c817105c2087c2138c8105ca0264030417185322b2426a86370c1e0bcc3ed92f9084e137c2978cf319024c54a28845113ea27320a8cac909aa05ec307810f065a061c6d28171156e06d4567850302a106d60b88ab71592043c19681871b4a05ec42881a914e6253c61281b505e6068c9db8924836b2b2431b817b25f2112c67941719592043c531832d030e369426a817b0b6218dc24b860f1096213c285914314e605c456787af1b4216f42df86d4830f23c4564417b957e))))) (q (q (q (ReplayFast.packedGroup 6 0x69c41b40bb81f223dc0be88f32202085c58583090175085e479867f02fa096410b885703560b9210bc4c9103a23cc33f860d05da33f49bf84a7261905f607c817d042e0a3c696810905bd0a3e8808ab726b60a3a10bc17d0106020410b9101156e0d4c5f7421781f2020c04088ad042e1cac36e82b599f6215210bc0f9056905f607c81a9092e09640418081042e132441b92930e561b7467d817d26b621d21a9c69b25250c9626892ea81f323a407c8259064a0d4c1ab435b810602144358d2b10fd0d5e0418085106a34ac41b4353864a03e4949886a864b03e404380850e521e7c69b92c711c2213c43588d711e6020c04285b32926073c96440f986560c9447482ed0352225c479833f01f2021c04288d1099e134493087f711ad0cfe34288d0867b169c44b432b84b221fa192c25910fe23cc26a80f905da16d49758b3685cb4f5c3f940e5861a01fc0658083010a32dc80180e301ca0abc6cf42df851e215215ad29310a903e607c8cde8537333c3ba8cfa851f347494942598c4e23ca10bc8771106440443c41f78c32027a0e3c619256e0bd20dac2bd065505a600c81c682930a4489a82f4827f49fc131411985520bd205cc16900660a84a1c402580da070405c8d4b074a00940e080b90886184423686470766325a03bc02500ee014469440778886184450781c115b20092036c025038202e4221806d00ee046432384668233221c1b784430c2244cc70482cc80ef531c443840f0c22322c1b98647068101b6a638887081e00940e080b90886184463283c106ce325c32186350bee18dc32386671ada06d454d402598ca009405c8015088618446948467023219643238dcb1d1a0b8c0e58dac804b110c23380251a5231940e080b9002a110c30886590c8e134c6a5813f1b2a22ec1718538804b00946944037926200dc15d40259692070401280b9002a110c308806d003a007c0268a57288a085c9b08539110e444ca2e82bb1e260b12036c1f70292005403b888704b202e46a581c10a720dc42218611227600547d8806d1cae0312036c4330e02138c0364259817205246a581f70a6e1a720fbc0b9029218441714149802a01dc0e0802507c904fe09f81488383070405c8a0f161e352a0e0c0b9141e352c2218cf30c22356c00982df08bd06d6599842123ad04fe00e86fe804b02e42218c8b1a52193c323862527ae352c0e08025027e158c1d2413f99e6281c34e40b98bfe0a7409f92c50172322c32785931a5105e69e58e23081a05e205cc13f0bfe4b140da81f70bfe04fc2d9854b258a221c00a858b06de200405c8e05057a15d20fbc5ff027e4b147d8829d053634a408d81f7128d04fe14e829b053217ec00a84430c2231946948467027e19640a442538b0e18a20fbce29018202e400a84431e1e0f0479789e5051d05e614d829d00660dbc19281791ce106d614e811b1a5101de58c8ef700ed041e43480c48203074c52040c7853a00b412940b192da24fa053ce4f02760f3a036c5b504c628cc04b87fa80272de40098eab1c02029c179830310ba02c4172889900da2204429887111d600542d9833c81634e0c2d888911e56197447a80b11c0a20b2058cd010f72185446681a910f5029e00980a72706341c79540a796f2004c7008eab11ea01b644c82d905ca217401181cf0f7218540da401380da0d4c4f2801280af190489a872105260aa44d181d113f1004e5bc8013058a015c3e4806d00262de41628057014e15442d186590b62322c01182b51a022c7c17a8291025644d2053c06d06a6004c5bc82c500ae14cc0ff80b080af004c036835316f20bcc18480570b66252411380c680af0b1402b8c651a02029c0808c1103ed04065be806303561b9a02bc28b0046015c49580a7206e131c53040c7802a269a053cb1f051624ac6d88100802701b41a980a7018e041c32686510aa226b4009912a820f01b41a980a7018e19ec0ed8012818f3ae42a8864d1149004e0368353014e031c3b693b300262de41ad8367229a0e2c1c784710756096495d81070aa229b42d185b105221904011872105ea0a8c05b81d114a1041e3b693b316f2149c2ff88a50576193c0f7843b00464dec62b87b50c821e54390855f0bbe0cfc56640c7802a031c2d985ff07b1029e976806d06a62de43078309061a032c2e68073014e0e541b3839b08e2041c766835705150e6e8958ecf1fcd041e3b6830927660bcc31a860f08e23b347418259020e0d5e00a85b31292269a12ccb151cbd041e1d592bb0202052c08481072762018c5a0847f1445041e3dc93a904aa18542ed4101a71624ac1eb910f1355029e03692ed061a032c009876d06124ecc1798b790716109464180e708ee11e44438023014e10f426f8d0125764e2c495910f273d01b60368303020e2de414d81bb056e0b14307863522660fac08083f082230d5c55b41078c6a183c5bc83eb00da0c0c1cd830907e204445ce830d02ce0fdc08385011d4a0964a8143f786062de430793830b62094c18182c5061a10941848635173a059ca4485050a0e0fdc00f804f0bc10fde0f180971329041e03683090c6a183c5bc83eb06060e6c1f88111173a0c340b383f709fa041c3008367280a4f2c23d43f7809e0b144ca43f180da0c3497680cb00e6052a1cdc3eb00da0c3418483030c6a183c02884e707e2) (ReplayFast.packedGroup 6 0x8546118c150b4a092400140d1817602bc06293831842185430e87bd0c0a4e349e794eb182a1a045c240af815e03140fb8023039e0c2414c8a31176e2d1c2d780131a22233c30e87bd0e0e2b8450193db0f1102ee5568a31256e3072057c0c5015e085460e8c15176e0a9c03b8be2815f085400940ab98262dcc5f040a98c3a1ef438c80a505523abc04a40a58c3a1ef438c87b100de2bd204ac61d0f7a1c643d88b031a9e2b9a042c6810c1e18d412880230bfe14c456a92e11819000e176937d043e0c249d285b504aa416c084808509b6000c2238a5c810b2dcc4dc40839a22004a037c11516e60aa41408dea800f084c7aa80a5017a033407580e92186425404180af00de021405590c70a263d540f380a90302125c85f83ed0796001c3ae9128800f473c35983ad000e0252057c2131eaa46040bb8fac810742e405280eb010502b61be80c4815708a4118912324524122052c079009202161098084810f0de4062408593323eb2041d0c321620ddc0624081827e202a03fd42b0b09006e24280c4801b2a5404989ee801704ec0a28e8880135004542400191d2002400080bb01f2073c0784009800202ec041808711d234dc3d287a90f7e1df4491861d18ca002406888ad199e39346884009810e02146809260800323a400080bb00121e943df892311ed002605d81870622000400488e10106021c46b88f712461ef4337877706b618e414c8cf3089622fc6678d85114d00260438085258e23da000c083010a00043de866f00120bcc18482d110d5002600488e100021ef43d1866f030e00340be800b0b6e19e43408b36801b002447080010f7a1e8c38386db030e23a44278237051e14b441587e305da239c59b400b810e021414d400980021ef431a800905320c2415d800b001a14049278d0d258500363bb8083010e0b9445f400b8c22221c22191128013002405d80010f7a19bc0408085046614bc00581c104a231946d792991e89002e30786350a5e2e7400582171a0214049278b97103a0dc42a585670cfa0c34575816701c9002e880800a801300043de876d0012002e45e84d7042a085a004c0bb001600241cc88ca801302ec3b685550c6a183c2978b9d001a0704486936104a236bc4618008801b1b5c05d40018c6a02ec30e86210c2a2384068876d00020a64005800d1b0a1b5a006c0bb018a43bc465400b8176004c45d88cb08fe227a000c0bb030e0c4430e861511c21864052800d015e02ac0568083010a01fc00081cd001605e400d9003200e0b141b28fc502620f8a00dc2590c96006a0bcc087010a4534ac19084801702ec30e8615010e021400582590c96006c8a68fdb10424152005c00b015a020c0438081010a3c8c8048ff7229a51b40fd9005200e402c4e286f48003000495882271b1e00b466582ba80034ac403f80bb0c3a185447091b1103200048a685d70af50006114800b000202b40418087126a3fcc7fd823f03f6403c376820103b901fe0bc91d501a202ec30e861511c2188431a807f010e021412b864b0012006c1b7914d210a24a42b18567009e0b6c411401b803639b2004c0bb030e0c4430c8009015e02ac0418087010202148018f23201233348a682c5200a402c803813107060d8c7e242578176187430a88e10c6a020c0438081010a1b9412c8d311e46402412b918513b5096605d861d0c2a23843728635010e02144618103290a00bc227914d06da368c3ee908482f3193c8ea81950caa02ec30e861511c218d403f8083010e02040428f232012013c1ed81790799034605d861d0c2a23848808c7d119e22f410a84fb234a03448ea80e4830f061c05d861911ae213c12c81d5049909660c388d701f223a20c3c259030e02ec491861d022623da12cc18701762344877932b018a0b64470418790fe1ef43d181871a7108ce423929310c1085e3bb866f0106021c11982172526096210bc7770cde21649498232830f0ad43de87a30eee1c6438386db109e23a411b882b030e073c04180870102021467d82a30552229c2f481090b3e09c419e418785d618e405d861900fe020c0438023136a0b5446888f7030e085a11bc0bb0c32020404285a9046e074412642b590d61ef4337929302a202ea14dc52d0b410966667885a8467020c043883d199e20fa0becac92526219207cd22d0f2634da05dc25910fe03e405d882a81f303e442781d1016d03e642780f9021b09f405b40f991e6020404282330e12457c15481a9021a0cfc9eb8804817701dc15a825901f20ad405d825902fa0a6c5f781a910e90a6e14d88af10ee06ac3ff417d91e61fac0be429b8106021c040829a856b05f48d3817d221623cc0be8083010e0a3c36c91610e460ad466784a3107a137c94992f30612216215ac17d017620fc949821510b50a3e453808301020b7a0bec0bb0106021c040817d118e01dc4568ccf0efe1b7c15a417d82fa0a3c46842df99f6213a147c8f30d0a02ec0438085051e1eac3d4872d0efa0b7c195835309864aca1a9c0bb11e6183412c8083010e021443b88b31a56498442d84bb099e2324446432b817622fc2d988f30d0a0a3c3d4877d0f561cb430682590106021c66788a709ae33f41ad42e5999e229a16fc083010e22dc667807711410a3e69c88e911e6021c04292c71422238210bcd17117d05f60d4832a81f3)) (q (ReplayFast.packedGroup 6 0x262c671424f9c6e32b4a7280c4846f4ffc55b4219899a086203fc43f00fd03760ca8d0100e21ef438c8765046e03741278ac9022a0a1c12a424f832a08dc03887bd1a023662122ccd7159108de0ca823701ba0544952801325c903760ca800301b908de0a88bf9032a34045b98115185e4aa412a423385922ada0bcc78d0c7618bc0bc8ac882ef120c0bb41b9837227da113d3b32769085650f8e4b256e39120cac0710f7a1c648808605042a4ecc3f880f1039e05548d3878c82ab2fc43d881b681671364a20407f897e3c6a001cf750005002630c802300fe40ba001c0b300060024146846903821372059c3030d063a840018013001216cc1f083e88013000c234815500124ecc18192811eea004c2d88c6501660af448a40b39a0218644a093a907ba0bd2031c06308fe4ec2050c5b112aa094470884db016602820aec483254905567ba846900124dec9d986f10c0a49dc03840098006183c29540078cf6104c33c400393ca0c0c3418ea10d0619e42e3800305de20ec7978e09049e372a001c15d0cba196c1a29441068a4dd434186790b8e11a4330800706ea000c318860502aa3194680878d0f7a00220aed3750d0619e42e3815d068a08dc2348661000e0dd4001863102aa31940a8846900e219a43de8b6f043a1c648f0824482bb1a0c6f88328800f0c0c2438f75295e0574234868306064a0411b8195000e343415d82b91b1e0af44b58226800f1a0c23494af046e06540ae80710f8a1e2c8a884df060651649588233057a42e400382f91d862c2c57f837f0702145211bc2d5157508ce0ae896b032a15e4113cb891616068c4994217941626ba108c5310b6627d42a941fb956e06a453a41598f62056207ec63118e1035e17685b303f603f406b88f9236a0bcc603863901ba0c942568e912576089c3c687cb175903763618b3e81af037410780fd03f60bb431c85b301ae008c1088527042e301c11383251a022fbc1198ac90c1612b4a754233980e12b43d1878d0b3a182c54f85b9154d085e06b802303f60a9411342119e0203f206bc0fd02ca037410f82991d3218e406b40dd81fa0a6474c863905ce059406e82e105da16cc12d8261254614fa07ec0fd03c2008c10840fd81fa08469d782ed0c7216cc11384ad042e4bac25d8210844f2eac60292bb2945085e6808211921e1e3207ece990422207c29985fd03f60a642d98b3f0c3201c401187c70a8a1cec0ff91f5018e1fa415d82f3060e0c5413c80fd1262051c44289f324f903f617680fd05ba3b4412f421185323a6431c860f129221ca0fdc19f03f60cec55241fb833e182c0fd81e105ee2eaca518c0483f718e414c81cd0a5e3a643078828833f073429782991d3218e4307819f10e5079e31a938083bb4dec0bc41cd83be1f920dcc5a91639061e26c807b0371044e20a8550821f01c43de86050f1a23f43188c2a80e301c47d88923021e310c08980710c42122445d80c48227043c038807708861844310861d0c2a248c4728a491872071c244848d18922e4c4b98317141e34a48998946821f044c087807100ee18442958b0b0c3a18142ee84690502454426f806312cd044e087807100ee188424480c5002631941a2410f80e2043c310807102260c5c0e7801318ca01dc3b686f1086a05e2089c07100ee07da038c187022618840e680710dad073631081871a0205440e6847f1862188423f8619049a1edc61d41cd82a234045fc8619049a06063db8c028227060430e81130c3a18545a78620830f061c0c0c61d0c2a248c62c86211246060460584830189067e0f09451004506361b694d8830305440c08071124618641268dcd20b50606038892318a101c6a3380098c42187430a89230c3206340c0818d124600247268c2b097e302a004c18d0c3a18544918c59001206340388621124618640cf85a31816120c0629109013d00260c680710c42248c30c90d500120b6404f419f8c3a1764302869722be063430e85df1246186452993870499063630e811300e2188430c86d70026027a0c3c1130c3906065c58c6714520b640e38e81030101c60c682bd030e188430e8615124618640da8b8b18ce0db428783c105b211e4a42844b089a50d49368b3303fa101489c807106d506360c38b6f0c41061e0cc89231eea2dec3104181986a071c51f417d8c2244cc8b2846a82f30b4c2ec85e524a905de2448bee80030004904416780022472015c0010055051600084fe826f000420f40f9800235c2074c0010d1d03965e98a1b04222bc2068c44d06ce11ca05dc67f0c6a18341b440af933a197407f408389ee299c48c40039856000c614808301890296154863f0e3a1e1c989408381062ab49f78c2116f230744e48215160a067c3f8818c8107189c60a8b470cfe44840d582c112c5000e0418002810b2dcc5f140839eea30540d181b512c5000e0018085155a2c1406280831a22029405d8c1d015e2ab205dc023039e0342052cd1111822edc0c685af004628c40e7897d0149020e5828aad0176063401181cf010603466f587b081772edc60a84c70e36073c0118c1d015f416c09b4085800602145568b0501760a4c03b8be316e60454366408580062ab458280c52706308430a861d0f7a1c643d881cf010a004a001c0d1015e000c062938312920c240ff91f2800703440578aad183a) (q (ReplayFast.packedGroup 6 0x4d1435291d304ba0db46c1402b8056001c307803b008a009c3068dc51b2e35d46e7858d1b761554003836d1b7e0974161874e8057009c003860f00aa07940de9251045232ec028802b1b8a323c6638dbb19da0f4c1c28c8702863722015c02b00aa06f465d8051006a183c0f2822924a2011401d80270c1a01ac1028d89198235fc6738d9301aa0f4c1c286b706b2321c3b08d83028634d42b38e4280d7009c02a9251037a32ec01a860f03ca08a4022860d194631dc64c80d507a632b435b83590b1a1d8464e83751a6a159c65840558c1a00ec126802180aa008464282051a990086103802080ab001c6478d53040635d2022c03b000e183c3068585195a373c6c98205049900ee003860f0cae1834329803b0b0a376c6568dcf008a01546b7825b040e262202ac0070c1e195c32981bb03150116307822903ca001c6e78d6f045636aa01fc2f5016e074c393403ba9b200ec013860f0ad615cc6568e371c92015405b82071bce35bca7283d1055e383466c8dfd1a4e0f4c0c781448077155401380071b9e3714647856b0ad2036c6df8dd306fe36cc1578db71a2609dc0c781671b7500ae306824c804f17cc0138403241d009e07c81850c1e18340138e3f1ad20e2c0eb8584804f01fc07c8185011a009c022802b06ea13b435291d323ba00fc1ba8007007636fc6ba8dbb0662080c0d8403b86ea081ca6f803b24b635fa015c18501f200ac03f808d004e01141ba82af09da1a948e98dd924b6375a01fc3751abe496c6ae4027811a01fc07c837500560614003838b1b9e35bc022820701b201ac35286a72396477435994df1b26029c6d580271a1a00fc72485971c4d029e00386570ca6070c05380e704c633646b581731a8d029e18e8d27014e1fd46a3403f800e0e2c6e78c9f2a220f0c01f8cd8811b03e41ba8185011a011403f838b1ade001c6e7820701b201ac35386b30aaa00ac32a86570c96194c0ce80f50266013406641339ade001c6e7860f0cae1834329826319b2027c4c58345078600fa066c0cd04ce364a066c1ff005a0abc924408d81f20e5c2aa8d6480ff18343078133195900ee0038dbf29be360a015c07f0aaa061404681c506ea00ac6428d5f1ad201146ae80cd000e354c06c8069027a342a015c1c506ea023403f8555000e00ec6478cad192a327402d8c9906620634100802b1911063601d81c5195a326403f808d193a001c64783750aaa0634644956529bd063664e8c990662016c64a83750aaa00ae2b48cb107fa0d7c91a8007191e00ac0c78c7e807707141ba808d000e183c32b864b0c1a00ec0f78dbf1bde081c06c806b0d5a1c54194818c83df00ec03f808d038a075c1ba8555000e0e5c0f78dbb040e036403586a523a64774a6f8d7f0ad2551c70741ef80760dd42aa8007066207bc10482031aea15a46e983fd045a0d7a104c03b06ea155400382090d4a474c8ee835f03620ff46ba85691ba508261ba84ec83df0cc401d83750aaa081c06c806b0d4a474c1b041d786ea15540038e3f194e372470c803b040e0364703806b06621a948e991dd06be0ff472185691b1a06c60d88dd4838b0234307860d086203140e28c9d06f232620e2c0c5070e0e04701408d80fe0234307860d197902366568e3f06da023406240b3833a03d2023c6570bea508c00380470caa17cca1f860d0ca602cc07888c480ff001c6b28dcf195a06146b782071bfa383430786570c961834194807f0d5a1c540c6c5570452027a03fc2ff1c7d011603f8c99008a32120c2c0f90caa195c3258653030a0e2c656818d01ea001c6e78d270c1e53343e08d92831b03e40c2838b2a29061607c8185072d062e51981e4830b183430781338b0a063407c412d994e183c93a8611033a471c63d40f98ee60314656808d1c7d033635291d324b502361c38e0c80ff00f401d8d5c800334847178d8d1bee386467f80df04e60fbc000400f9bee0abc6f14007800e003c2fa8ce1056d001e00385f300fe15ac23b407f83de003c18882790c1e18343088de706360af46fe8d27030a01fc4bc8925016e04b403892110f861b8c37c8209041607545098b7312a501fe32a86570c96194c09c8133195a31e407a400f800e320c86d818d0c1a183c062858d1c6e539465640078c1e18342c280cd1bce0c6c007864b000e3a840464007819a003c07c8de7063601fc3258807000e023207cc60f0c1a2752066c07f0c1a4a246f382c50262349c0e28183025a44fc35580cd0316436c10d824f195a33641ba8cdc819b192c72486790cee0abc1d185071b2638dc066827507e603e20e2c00f011b18342e584a51c91003e30880dd0c1e172c7248e91011a12e46b7800f018601c43de87910f461f5c0e28ac903aa12620e2c529041e195432985b90b4a167c5678bd9073a075c1f3823f14a5030e62585b918a1003e3078c47097235bc107861101ba172c7248e910caa194c03887bd0f221e8c0e294e719a62f341ce800f07cd023630880dd0b9639247488c73011a183c623861101ba3a4430680710f7a172417a408d9b56184406e860f0c1a02342dc859118a22b3c03887bd0f224c4c126408d8c1e312c6398ac900e217243de407f8caa183c2fa86570c1a1844046808f018637e4a118c731b56389c2e688d91c92165c46e88ed11462b2443388b911a61854149807e84ab) (ReplayFast.packedGroup 6 0x51e14e9410828b054c10785d4827b045486b4135825204ce03b8bf8825304cc1768299038204a41ba813517de519c5ff852d027a302403880dd0c2a1ef43e187bb18163a443d1879521e61f2c6b3855b29960bcc2d38459057e0b8209ec1c1026a2fbc3138b3f1222051209ac1c110fa30240cf81c117fe0bb414c8c0900e203743de87bb18163a443d190f30f96359c17984ad05c22b54107839d258d04a609981c10b660bb431c890f026a04f45ff8129181203746058e9102871f2c17989ac8253020c094832518162ea43ea8006827b067c19d8c08826b04cc0e081350c5e04f419d8bef167e03dc0a18145835625620a1c2990582504209ecbef1a020bb431c8c0900e2067c06e86d727521eec6058e910d1612b487994cb0ba6001a09ac1c11d320bb414c8627181201c40cf80030f7a1eec5ff858b18161e8c8798d6712ca12b207bc5b305da0a6407b41339896070460140f783be087c9d08d63044501fe2da84d900fd0346726800681074a8427b89190106034423c80f70a3904b60c48395018903a6074874881f3440400340018002079a07ac001050903ce00089be81d700044c340e380022bca070c00105c5036e000899e81b3000428140d5800221ca069c0010631033600085c4816700047ee40ab8002444a054c00109d1029e000882281430004a5d409580023a0a047c001173902360008802810b0004649407f8002450a03ec001039501ce000834080df00048a2406d800244ca035c0010c05015600085fd0969011e9d8878c804f031424180dd1815003e26a8007800e30a40139233001d009e013896280430d3c0624007955a01c400380dd1856011c3de862d00423072023c00717c62ab400792a500de120c0e780c501e201161288ad50bfa14c44bf403b8bfa25fa003c03b00ee001c29d81f680772ab401d8045008e22442244047808a003c07881e103be23044a1404598ca03c40e780710f7a1efc38c82a30bca1814518817b176d00ee0038619013e009c036895e804f001c0d08b46804317245f1400f800e2d1c0d48c14800f001c60a8045155a003c3138c2900e21ef455780270042467c11340278076003c3138c29000630ac013810f1f620852022c0450d122ab400786271852000c615863905d626cc0234045955a003c3138c2900e21ef438c80031856184c07881cf0546025414882eb1ac606f45708134807700ec00786271852000c615862d00e21efc5578a2f02f62ed201dcaad001e189c61480710f7a1c640018c2b008a00ea023ca3126e63072022c00109b216c4518824d0b8a4eb4582403b945e4dcc60d4035800208ea007c077000e189c6148c15155a467c5f181992676258a003c6271852054428586271852000c0038249021d001e28586271852000c61580710f7a18fc003800f00ee00840138b03145e269460d40278c7e18b41998a2a8043189c61480031856184c05481cf014203c2007c627010a30a2003c6271852000c615862d05320bf41758b070fa20aec15693c300ee067c055833313850016881912c8003000432a86570c9618443298005023e02cc4dd8020800b001401085f30d3200840078147000d003e02280058ee600ec0108005162e001e00086550cae192c32980b2800b031400087731c1a0e0c71b40019c7e1dcc1ba80011c86001c6e4826b1a42008430785f10c1a38fc1c783911c32381c71780e10b0a15542bd8167031e003a000c5f308ea008432986570002183c0f2804b1976001c09f80e31c120a242fa87ef0575000601a819d004e00d44558109000a0084003860f0cae18343298d691c7e0e441c78e2f1c32381c4c5826301c61fb40988d21030603cc0f68e3d0fde00042b48aee806b001401085f30d32184401a811f0ca6001c32b804704c6009c307860d04a9011e01a87ed004100d601a80210caa195c3258653028e03d2002c021000e195c32980470bce0012023d4ed004100160108213004200d40238147004e0154002816f004e183c306898a800b001c6718ced0462001202ac0c50c1e18343088a43144e21141a78cf4808f009c01a8021000e183c32b860d0c22194c20a8b1904c604ac03f8254804f184406e85b700aa137c03587e107420154209861101ba001c32b8073046a011c013407380aa01ac03e8035057a008403985b709be1f8430880dd0fde0c8c0ce80071bee0c4c6e4407d80d6067401080070c1e18346e48e3f0b12084ca7685550ad233546b480d31b1901ae01a80210caa183c32b864b0c1a194c035807d028e163407a407d80421954329841500fa03c2035c03500fe008432a86570c96194c2f9869901e9015601085f300aa46dc01a807f00aa01ac308808d011e029c717917d17de045455b40a78c2211747198bee811f01fc01086550cae192c32985f308e60e3c07a408d9c0e067467a407f804218440a3811e80ab01ac06280550c2205dc717917d0465015602a802080d71954325851e806b00d4022ca371bcd00d602280211bce01546ef806b1bb200d46f1406b9bbe03141bb8dd680ab03ac44e4045a9d2008401d83911bcd00ee307860d0b1a379a01ac021071e375c015c3830189009e32a85ef0116023c060839e8043183412680450076009c010802b025a183c3068611040a36246c9858d006a04c41d88ce70286363201ac5551afe)))) (q (q (ReplayFast.packedGroup 6 0x6c42618006836306dc40b81b0836f133403841b1899203820d5c2130ea9067e55b8b0b130a1c6a0cec501000d036e2da80da821f106406240f1821e06a407840018002313a0cac00103f5039600080e4801b00040064191800225e202bc00100ad063e0008264831b00049ae40b1800202c20c5c001095106260008c56830f0004960418380021c0a0bcc0011cfd05de000892a82df000440a41678002090a095c0010255058600084a482bb000445441598002236a0aac00127790546000938a82970004526414780023a7a0a1c001225d04d6000889a8267000447a4129800223ba092c001092504660008adc822300045af410f80022cd207ec00117ad03c60008bc281c7000441840e18002310206ec00118c5035e0008af0818700044fc40b980022c8a054c00110e1024600089a2810300044f7407180023022031c001288d01161848a5f119e1a0488082990c6a46b48f9874b0152229201dc00118b9009e0008a50804b16c4a0b40238186311a004c639053201aa002c2130e8e0202001ca4704fa2d62000c001004e002400180050a5e09440e7803b01724bd40e080710f7a1c6430284450222001c25e804502a223f43d881b8800b002400181c10012008c00280028047008c00080271832018c0129393021d00966328008804700240118639004a035a011c001184e01c43de87190012009c0018619062e073c088809100463abc08c40d7957600ea031c0090382000a004c03b0006002403180b9833e2aea031c03b0012011e6b182990779002601380710f7a1c640a88009017211fc7bd8b0a801301c43de80271a02000497a8605008e000c0a8871915f61ec48f081cf043a09bc01d800300c6002205cd2a502a1018e15e822e80ab00b40a34045a7221e3201dc03b00e21ef438c86190002009c00182f500c6011456d818300aa2cfa011c023039e0552031c0010006186417a80710f7a19bc38c805500c638540c18c0a80c7000400180270076011407840558002000c013803b008a186417a84550fa603f476494651615011630c82f502de0bb40cf813508aa1f4c5b98781028500ee30c802700760bd40228063254a4ec2022c189007700ec01388fd008a340405c86f0808b009c022403b804e01c43de87190002000c05b8605272209fc01d80e10f1a01166328d0080774e4403887bd0c0a008c0e781790046073c50e80d717b1009e06e8c6500020154001803b2722037405b8605008a009c3de87190f1a03862f2862f149e4e1c565402783f218849c18026808b01143de8070808b18f49c894bd181500ee06e800300e21ef438c81c10002186402a82f5181600ec726800301ba061c0e0800100aa16c400a8e0501c201c43de87190c3205640e780450012162c442821081c3037400181c10002186402a9383018a0bd40ae8c0a81bb000403887bd00aa2f6462f8d4f159d035e03887bd0e0e39aa02ac62d0c26015472680d726f630cc3dc40d79c9a015400185b109b2037406b8191085610eca2089fb009e026c8a680bd0901035e02a80dd09b2000c2d88e4d000e1864632880901ae12fc0b382f507ba14f40a540dd9c9a000c30c80451b21035e9d8919f11f9015649187bd0e32000c2d98055030e008c0e780d70c72033418284bb01ba12b447e40d7800601540c38023039e16cc17780e312461ef438c862d02aa008c0e7815118660b4a02ac00300aa16cc49187bd0e3218640a880d701c203f476481b7023205740e78177018903f64918bbb0f790386001815112461ef4337871901c206dc6328afa81af000c0a8805512461ef4337871901ae0384078c1c115f503860c18e15167d035e31681bf12450156001816f0252054449180d70f7a1c6401dc003033e03dc14c8e990c7216cc30c815d022a031408c84f515aa06440e7805509fa505c04b803b09e2058206bce9912461ef438c8023039e25f406b80dd8c32046408a82f48173000c0e08005888a0c5a001c0dd000a000c00080b881bb000c002937511f9001626484c3000e00140b78817186102e603887bf02de247c3028a090d2d00160b7800501ba133447e80b881bb05bc5fc4005a6ea000e001807702de02e2001c00102de247c49187bd000601dc122816f17ee133400280f122aa073c1d4400582de2fdc56484d90e3205bc0ae8f7b018a2c4421586390532393428e80e122620f22001c00102de247c30c8003000a037406282f502ba04d206ec16f12461ef403b81350f9e4554215829905da034441384df0a3900160b78b13000600540b789230f7a1c6430c860505ea0374a518f7b23c21a245e38bf90212001206ec16f0c320bd40928b568123248c4e587bc8007000c30c809116e60bd2048c16f0265000e0b78c30800303740008619000601dc04f400181ba01dc00080dd062e073c0488445000e065455b84c303b9000606e83170a82014403b84430001024606e807700e21efc06e86050122001c07e818998ca4dea048c0dd0006186422280f10122027a0c2cee5000d060e3d881cf062d05de726941715aa00ee2d8803b0aa105be0b7807702ed05ee14a85ec82df054403887bd0eca1c643c8817706420754916816f180505de0e380710f7a1e440e9922d149505ce258800682df0a1c266888a82cf115406e8497097e043a05cc0dd18a10236417808d0171) (q (ReplayFast.packedGroup 6 0x8a408881b1000e061c6ff80b9028600fc00080db0352038201bc2f5030e06c40038dff008d009668084bf01f1001e00380628027009401f4007828e0bd401b8071030e001c21f80130172056c141813d02de137c17991cd031d004e0a88037008a05ba003c151002a01ec01b800f01e61fdc00380b9007e06e418f400781e601c4009818f0d1604f40e68006806f054417a8071007600dc34182d5059602e201dc0dd00f601fc07082f500e204cc01d80250172253c7bd83470e2e003c07990f3009a06240ae93410cda137c179817303ba20040d193b703210136079852f009a029c0ee85aa808b00fc340803480030004009c19d01e611d2000c0530a160bd4022818d00c618cc149913d01fa0024038815300260ce4000401380a6142c009405381c200240ed88bc808b0114023c0270171011605c8025001200ec022818b05da4df4107830905ea018c0d88a0d0b6e067433e40458076011402383a701e1011e03181b105da23e40a2937c806f003c06c402f92de4c044ba402585da0a6431393251ac60bf410f804700120094123802f00de386c0298683061607d40eb80f5296215bc01b40258012011c3138d63264a0bb474d82d5004a2c1c0c8811f00ba52c40cb805704820184159858d01fe3952030c26f008d015e31382ed00122c1c08f819105fa015c3f6814080bb011c99282fd053218e408282bb015611da02bc46504c500be01f8d63043e0bb474d82990c7200bc0f4852f01a900be01781cf05ea07840a3812b02aa030a017cb07007d009601f802502c64c92012c03f004a07140174025853200fc17a81b105da18e406e862d0076038402b8001004a018c69d81c10f3e1f7c6b3804d031100962d982ed0c72003c01287f700ba034c40386b103ce08fc652405d801e0bb41318099012e05940e580cb03ce07b202bc2f5007618b42d2800900e229a405b404d81e633ca01fc03f028e055401d80010c0e06c411482c7025204443da86970f3e457c3b382f5021600240c38071035226bc93380e103b200840bc83490b6a10ac26c819b07bd00fe17a80090c1606c401d815500e200fc3c687cd0fbe1e1406e87b30472073c1378188807f018c01f80f705da3a6c14c8639009a14bc4d6404da8a2035201fc06305da3a6c183816f084e13642d9806107be025c065840b081211e2017c0cd004e1a2400a8d6305fa0904194402785322aa417a81b1005e009c05b817703a20aa438e85bb02de082c0a88216805f00240c54019a08a0e2474e40179ea240540ba8fa8801b00b414f9157037a4c0ca58400b9efe210c1c4897680130024510800d00122864005857d110a322c694865902362c3c0ab400b8012243431240098016531c443840f001201dc0cc81b51916071c2bb81fa80172d242218077001a005c00c85510aa614bc6948fb1002e0644006811b290a2214009838f02c2172c005401995c2078c08d8a9100d9005e7d8800d003e01dc0d8801918ca322c16c80130c9e191c32e81c70312055436381f9007605842e580fd002e0e9c1a6401980320074004807701150066006801900a236447d881b100ee0544084804d007618bc2198183036e015c17a401980ee00741128fb1001a007c0c88443243a11b42198659038e07e400c852f0aa203f494c811300b900662c580e48013002400e8019003e3ec416680b0801334a4a638443005e00345878009049601dc63281b1021200fc0c28731029618c40a4403f9f6200bc0068b0f0886055408481b118ca01dc72f81cf029626bc0ca402f801a110c6ad8d291916004c32381c7005e531c4438117081e0d9c0fd80c10d2100be00682d91a52031c08d400d80ee322c25d81c709b6003411e81d30c62019a006cc8b09ae0034313864f27ae2d2a006c077013e00bc016801d0886322c323807709b6028c036807d038e358c0b6800c805f322c03b8647088605f46458077038e135c32e8443007e020404782990162531c0178711296100be044802f0599023e8d994c68103191c040808b236605b423d8103011e0aec2b88094811708846b1408185fa0c040fb403f9916136c03b800d283e34a2006c077007e322c26d807702ce071c31884d7097619740068081036626ba006d2730c6200340458299264a451c10780fb01e1022e3188b0b0126035c79981a303220af4048885f023100360b3815b1e421c6c00640899916136c0e3865d00ee022c014801901123a6c0f5816901c602a409a815904d105a6645864f08864f5c0b4846a841718b431880f901b9076e038818b05ea03f403184bb0c9e196410c8dff06a20bc405c80012212076a0a9c2f102a5039601d81830866421c87183a701c9054e100933e818706c44d740938186024c06b41399ea2423c11890428017002c7f881391dd1001e0a9800684131364290406986ea01a2092c3750249081e1ba835c818b0dec062420586fe0312101c3850189080623e80c483f7125c28441f9892e0efa0fbc497234907be24b883282db125c0b640078966001a0f6c4b7000d079e1da800682c7058c00341df895e001a0eec3b7000d075e2538006839b13bc003416582ca001a0e5c453000d071e2698006838b134400340f38896001a039c07301e5070630594ea81ef073407b40f58c7203d20dfc661093106e62978008836f182c0068cd08363) (ReplayFast.packedGroup 6 0x66017801d006200a440080bb06e60324006802d01f24e5407b83c500a6026c03c81210015003e2e58045002e018c05b80191a86064c77a81a51d22003c1158201147500be006801d00f204b2007c01707123ac2006c00d003a00bc00780310052200401b8713056d00de022804913d500be01c800d003a003e0499186801b002402f802f0b0e0074014802d103e00342a88659005e00ec02f80bf00620dcc0968073006e10cc28f865b00da00b400e8123006202dc007881b01ea1ff2007c0ab008a0874157838c801b00bc01d805f017e00c41b9812d01ce0074014802d054218e405e81bd0a92048c00680011922027c00780c7007d003e018801d005200ec0de802d017a0ba4a5880d0801b00bc05f803106e604b402f8549007610cc006807d0025003632e800d001d01f605f803103e600b400e803b005e0dcc096812301ce4e540ef803e80e70074014802d103e02fc05e864d0c9e194404785510026455c0b5939480db02fc018802f06e603b4096405f805e00c4083403b806200ec01781068083010405b403b817e00c40178373025a00b4018801d005200bc2c3881f00da00240248093024200ec05f837301da039c2198037019e04fc2a881cf0726017a036c02f017e00c401d837313d500ee00e80310052200405f802f000202a46b6803b012a01f403693a10b0d00ee05e802d01a207bc00e80090156048404780bf006200bc1b980290bfa01cc28f85610412444428e86590772039c2c3813f0aa2073c02f80b700ca00ec046821d1ced023600d808701ba025a039c031017e00bc1b980730a2e04b2039c0ab003a00b40048121005e02fc0188373017a03440f780b101ce00fa02fc069124a02dc49980e5012e083404c80c5214100be02f8029005a00744178031100207f405c80ed01ce03bc34a806b016a00bc054804900e615ec33a8478805f00242178d0103fa00740188029100201c401680bd056e024c090808d072600ba05ac0f3001201c4014802d003a02f40188433000202ac05481210726130c05a40ef83fa0074018802910020aea05cc1fd003a00c4014880100be04b415b810301720aec05480bd006200b4014801d011a01a407740b980520074018880103fa0adc02f812d0172040e31a8072817300b4004801d024605040fe80310052200415d805f01221eb468080b900e202f405480b5811a00be05a802e81433a540cf4099810e072475a40979d66426c1dd909c80bf026405f85cf00bd020ea038c4280e7159c050809706e20aac03940378b62161a000c0830001000e01b800281fb21f400040bb8176000207dd3c5000103e601b9176815f02bc00040f1a2e60002075c03704fd039601b827a81c700dc4c040e1806e4a8a06ec0371361036e01b890a81b300dc94440d7a712000206ac0371905034e3c78000819f00dc16740cd806e04ba065c7a70001031e01b82d6818700dc86d40c1806e523a05cd14b000102c6a4a8000815748cc00040a9806e433a053cbe50001028e9f7800081434de4000409fa5d6000204cd2a10001025e94d800081270b0400040918c460002047c6850001022e01b8b3e811300dc1874081806e2d5a03fc037127901ee01b8b5a80ef00dc5ac40718afa0002037c581000101a601b828a80cf160c0004063a2420002030c03713f9017601b89fe80af00dc5a84051806e2d82027c6250001010e0218000807b5204000402380420a5a00fc03714e5005e000801f0072160c00b904312c202dc011803d03aa314201ec00112c22b3c011c001003e258401c85810046172c86240238002007c01c8581002e410c05b802303aa166a011c001003e258401c85830b0200f401190c4807b000400f8961007216042e540398c52000200bc00112c2430c01c84790012007c8618017071e42b475f803d255a430402b8fa9029e11744ac403d807a007c8608057009e01447a88fa9019e11740348da7024900e6000801f2242193c32690c1253a00242c180171bc2015c69e90bb007203ac23890ad07be07a4050804f05f63ea446a894a807307941148017003e378485a83d507ea0cd40f48207035e06f40dd806d0e9241f400884ab248e09b4a944017800218a405b8001002e410c00f858312c21fe42e590c5004607546974033806e088a00bc001003e160c70492750766005c01981bb0071005e0278051002d01264b08000803f000401b801f2712448432686510092084c00289e7000200dc00f9389009244843268651000a410c109929d21820a2c4c28139040200245124005800a0792024c0492181007e860801f00933afc0e490ac803f012402e801f0002448432680bf06e6505c1294049800201746a080092182258494e91210c521934327890907be084c5c788d5218a3a4410092df177d007e000805d001243044b08079215a007c02488951f52431422e8e9080bb42d486080872159015e860813b1fbd01360268d0109860342026c04d17f200dc59f805303422562029c00100860b049eb864d2712221411786fa809b2a8c0c080b6808f00dc0af4045a53a000201fcd091cb20314421403b9db23b4c24d8e92806f189c0004027821e28ea009d39b0865001e76090af018a42da000c0090002001c00980dd05aa009a009c661000e004c013400785ea02e40388633000e25a2000c2f5006e))) (q (ReplayFast.packedGroup 6 0x24045801b00fd000e0048007001a0004001811f001e00140d0896e800b00240268115000a06844bd4005808616cc0118047015e1b042aa8017000a002e2e58fc2800b0014305801b002a03444d9894d0faa25d2001c0b70012002c006800280170174004800b008601340348001022a003408f801127f63e82008c1a101b5002e006800700c206844894007800e009a002c0050045001e0008115000202dc00c81d5244214a4305800f000e002c00e93130a8648b431d834906aa115c154871718be185c0bd8010803b00041d780b680330754052400b800e075491085290016150c916834906aa38e4154871f0ed211842208c5f00231f7c3ce80170cd6156c2ae83fb00b607c4074820680171e5c3cc87690e424cba003c52900420cda000c0b70002008c008807115890006003800100862afa000c039156e00040058017159d002e004802500722adc0008555003e001c0118abf154600642d9800d124a02bc032802b1dd2002c00e8ec6804b00e455b80010aaa007c5678017001a24940328025018254247744025a14629ac75b401f804600440048067001a1a8c4924011957e001e004802f0062004419380690a76079400f814d004600140038acf207635540008025156e00a40788200805f00c400880690a76079400f814d00460014003802f01e2008481c402f803e00440a680690a760794003903b0c5a00c4193802908b640e2008c009005e004400b8033158900460048aa3005e19843168023000a181c29d8035003a00dc07880210022127454984cb0d4100460048aa3004214ec0088ab709b200fc26f86710fbe1e448ad8ac88023002455184c5002100de004802f1546007c31680230a76161c562870d1526029c0d3403580122a8c3168023000a00dc562870d152600d455b8039834600344924037801200ce5518023000a03c40108ac9065a0a5a018c009154500be0078ace805b01bc011402b85da008c03385b300ca006c07f85cb1dd1009e004804c8047003401e8046803b2b3c0d6801e80331e6c00f40178b72003403d81a112e9004e006807e800b024400240119592008c55f400f800a024c0008046801b024c0024003823e08a410e8003001a003c034810d016e00440f280071f15004611480fd00ca39bc1099187082a13ac00e8220801f0334006c9250452087405b800304fa047c0348cef009a07441148b7d0f65000e03f80cd016e047c10e801f04520744154871d0f0e003405180fd00d207947c5800324f6038a006c2a90e3e1da4045801b1c760342005c0f90ba1001e4128100800b004400780630ca2190c0248027290a00140168018800b001c00580d703ca0012005c027290a004400780630ca2190c01c8045001201240ff8587001a002c88f8013286d00160038027008a01240028041002d001606b8069000a02b4846805f2081001e00780630ca2193401c802b00de001c0618289035500ae6e88032800f001c013c039001e15ac02a801100c6194432180490033034c009cddb012a0ac404480f32962451a008c00f00c61944321864d009201140048d010072004c06480d9002215ac43695830e2602cc2e88ddb012a01ac117855100624c1407980b70b0e07cc0508ef5007601b2008d23f1081003e00c80d902fe032401c8049008a0024009862d016e004402c800f005a032c2e880272826049c13a802b002e0e2c52a402b81be144c1f98bef186e30c43868136804f006405b800f00720e3c91f9454801f006406c80bd00c61934022870100a6005c0078213004e1ae43aa40299d0a1e0c2948ac4800f00a4003402780c6193401c864f008a525c004802703ca012c00581e2804f002402280630c9a00e43279497002e00ac0878027005e015c05b827d211500ae02280630c9a00e43279497002e084c1a18237006e035c05b832f078e00ac81f4037808a018c32680390c9e525c00b8213068601242e58073006d00ee26f84e10a1a03cc00b838b08e50066024803a802701240098019005a0364070806900c60054326803b19d2544a01dc2b92662022200cc01301aa005c061801880270124009803900de018c047800901ae314401d8c0b004242ba009c04918b20124009806b1ba2011401c804f01d6425c848903702e2019c621800904023a42009c039002601d402280091a02012403380b7159e31443db8c5e80eb02dc03a832f00920024022803a80eb084c0248733002e011403183430105004e02780b7282633ac03a8049008a018c326864f1276005c1c5801280eb0044093811d0ab2479a039cbd117b216e45e6406da196424c0248ddb00d6374473a80eb208e166c0df81d1149501ae6ed8dd11a86018a016c06f0071001603186510c9a00e403780d7016e001401694130ad642da002d09104260014822826300bf074c0714053a8261ae4197404f8092172a009c4031a82004a020c9eb223e11e201fc08f0a3d00ee6218201181500de864802b216500be178810f17dd00b605682051d8100a60148ebd039242a2014c08707763aea00cc00f1d82080c857400f80560e2475d400b801a007403c8533005a002c7b7804f01f62d9c034864d13e20102005c01d006200a4400802f001a01e4299802d00e20dcc05d8d410192038400c8075057601ac43681c3010a03cc00781ef0126048403c809d0015) (q (ReplayFast.packedGroup 2 0x60068001004601c400189710002008c0388003034201da000c001000a0684006896e8003002400080b7000e0132002c001010202dc00280230012022c037800780420d2a002c077000700140038003010100160078003000a04c4009400580120004001808b022a010c2aa811f000a002c00b8050800b) (ReplayFast.packedGroup 0 0x5000200b400181a1001a25c2002c0050086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36590 : (runProg 6 (evenMask 217) (s36590,get4 s36590 0) p36590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h52 h56 h64 h75 h78 h84 h87 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4022,Z7332,(R u1 Z4 1)⟩,⟨Z971,Z5245,Z971,Z971⟩,⟨(R u71 Z2007 71),Z5782,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4464,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2255,(R Z5964 u75 75),Z2255,Z2255⟩,⟨(R u126 Z3293 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1585 91),Z5561,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2439 107),Z6160,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5063 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1827,(R (R Z5684 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2700,(R Z6420 u98 98),Z2700,Z2700⟩,⟨Z3750,Z7063,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4198,Z7378,(R u65 Z25 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5270,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2055 u56 56),(R (R Z5829 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6656,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4575 u117 117),(R Z7714 u108 108),(R Z297 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5378 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3337,(R Z6804 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u90 90),(R Z4793 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1650,(R Z5583 u117 117),Z1650,Z1650⟩,⟨(R Z2504 u80 80),(R (R Z6218 u75 75) u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3570,Z6918,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1874,Z5710,Z1874,Z1874⟩,⟨Z2745,Z6468,Z2745,Z2745⟩,⟨Z3801,(R Z7124 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4285 u90 90),(R Z7524 u28 28),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z5300 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u57 Z2093 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6695 u52 52) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4640 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u91 Z1430 91),(R Z5406 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 Z2356 62),Z6050,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R (R Z6844 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z559 16),Z4839,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u52 52),Z6276,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3633,Z6971,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),(R (R Z5735 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2842,Z6508,Z2842,Z2842⟩,⟨Z3861,(R (R Z7168 u52 52) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4399,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R Z5336 u90 90) u117 117),Z1127,Z1127⟩,⟨Z2159,(R Z5871 u117 117),Z2159,Z2159⟩,⟨Z3211,Z6726,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4699 u56 56) u120 120),(R (R Z7828 u52 52) u108 108),(R u7 Z344 7)⟩,⟨Z1495,Z5525,Z1495,Z1495⟩,⟨Z2404,Z6108,Z2404,Z2404⟩,⟨Z3469,(R Z6874 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z637,(R Z4879 u117 117),Z637,Z637⟩,⟨(R Z1789 u43 43),(R (R Z5651 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2640,Z6376,Z2640,Z2640⟩,⟨Z3696,Z7017,Z3696,Z3696⟩⟩,⟨⟨Z909,(R (R (R Z5190 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨(R Z1972 u98 98),(R Z5764 u117 117),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2942 57),(R Z6552 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3883,(R (R Z7266 u75 75) u98 98),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4121 u84 84),Z7337,(R u1 Z12 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5254 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6616 u98 98) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4486,(R (R Z7683 u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5365 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨(R u126 Z3306 126),(R Z6763 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,Z4770,Z440,Z440⟩,⟨(R u91 Z1592 91),(R Z5568 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,(R Z6172 u75 75),Z2451,Z2451⟩,⟨Z3530,(R Z6899 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5691,Z1836,Z1836⟩,⟨(R Z2716 u84 84),Z6430,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3759,Z7083,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4242 u56 56) u120 120),(R Z7394 u108 108),(R u65 Z29 65)⟩,⟨Z1076,Z5276,Z1076,Z1076⟩,⟨Z2061,(R (R Z5835 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6668 u52 52),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,(R (R Z7741 u28 28) u98 98),(R u7 Z306 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,(R Z6016 u108 108),Z2332,Z2332⟩,⟨Z3353,(R Z6816 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z515 u43 43),(R Z4798 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1656 u80 80),Z5588,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2509 57),(R (R Z6228 u52 52) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R Z6924 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1885,(R (R Z5714 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u62 Z2781 62),Z6484,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3808,(R Z7132 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4296 u90 90),(R (R Z7529 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z1110,Z5306,Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z5856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6710 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4648,(R (R Z7765 u28 28) u108 108),(R u71 Z331 71)⟩,⟨Z1461,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1461,Z1461⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6060,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3425,(R Z6856 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4848,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1720,Z5630,Z1720,Z1720⟩,⟨Z2599,(R Z6288 u52 52),Z2599,Z2599⟩,⟨Z3644,(R Z6988 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1927,Z5741,Z1927,Z1927⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6518 u108 108),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3866,(R (R Z7184 u75 75) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4410 u56 56) u120 120),(R Z7594 u28 28),Z163⟩,⟨(R u7 Z1137 7),(R Z5342 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u108 108),Z5910,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,Z6732,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R Z7849 u52 52) u108 108),(R u71 Z366 71)⟩,⟨Z1499,Z5535,Z1499,Z1499⟩,⟨Z2425,Z6120,Z2425,Z2425⟩,⟨Z3495,(R Z6880 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z647 u78 78),(R Z4885 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 Z1796 107),Z5657,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2646,(R Z6386 u108 108),Z2646,Z2646⟩,⟨Z3713,(R Z7037 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u98 98),Z5768,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2946 57),(R (R Z6564 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3903 u84 84),(R (R Z7274 u75 75) u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u84 84),(R Z7349 u108 108),(R u1 Z16 1)⟩,⟨Z1032,Z5258,Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z5818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6628 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,Z4528,(R (R Z7693 u28 28) u108 108),Z247⟩,⟨Z1235,(R (R Z5369 u90 90) u117 117),Z1235,Z1235⟩,⟨(R Z2264 u43 43),Z5988,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3320,(R Z6771 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z456,Z4776,Z456,Z456⟩,⟨Z1606,(R Z5573 u117 117),Z1606,Z1606⟩,⟨(R u16 Z2463 16),(R Z6188 u75 75),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3546,(R Z6905 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5081 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1863,Z5697,Z1863,Z1863⟩,⟨Z2723,Z6440,Z2723,Z2723⟩,⟨Z3776,Z7096,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5289 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2074,(R (R Z5840 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6676 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4624,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 Z314 7)⟩,⟨(R u91 Z1378 91),(R Z5396 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6026,Z2342,Z2342⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z546,(R Z4822 u117 117),Z546,Z546⟩,⟨(R u1 Z1663 1),Z5598,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6246,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z6928 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R Z5141 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z5726,Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z6493 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3824,(R Z7145 u98 98),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7566 u52 52),(R u65 Z69 65)⟩,⟨Z1116,(R (R Z5310 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R (R Z5861 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6715,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4663 u56 56) u120 120),(R Z7798 u98 98),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1471 u30 30),(R Z5417 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),Z6081,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R (R Z6861 u52 52) u98 98),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4861,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1729,(R (R Z5635 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2611 u98 98),Z6356,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3651,(R Z6996 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z875,(R Z5176 u84 84),Z875,Z875⟩,⟨Z1934,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1934,Z1934⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6528 u52 52),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨Z3875,(R (R Z7211 u75 75) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z182,Z4416,(R Z7614 u108 108),Z182⟩,⟨(R u7 Z1145 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2226 107),Z5942,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),(R Z6738 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4722 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1547 u78 78) u90 90),Z5540,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2429,(R Z6132 u28 28),Z2429,Z2429⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z4895 u56 56) u120 120),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u107 Z1808 107),Z5665,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6400,Z2655,Z2655⟩,⟨Z3729,(R (R Z7049 u75 75) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z921,(R Z5207 u90 90),Z921,Z921⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3986 u90 90),(R (R Z7289 u75 75) u108 108),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4176 u84 84) u117 117),(R (R Z7360 u28 28) u52 52),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5265 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2041,Z5822,Z2041,Z2041⟩,⟨Z3071,(R Z6638 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z292,(R (R Z4544 u56 56) u120 120),Z7698,Z292⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5374 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2304,(R Z5998 u98 98),Z2304,Z2304⟩,⟨Z3324,Z6794,Z3324,Z3324⟩⟩,⟨⟨Z481,Z4783,Z481,Z481⟩,⟨Z1634,(R (R Z5578 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2488,(R Z6200 u75 75),Z2488,Z2488⟩,⟨Z3564,(R Z6911 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z5102 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1869 u108 108),(R (R Z5705 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2738,Z6452,Z2738,Z2738⟩,⟨Z3783,Z7107,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4272 u90 90),(R Z7514 u98 98),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R Z5294 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2081 u120 120),Z5846,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6684 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),(R (R Z7752 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5401 u90 90),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2347,(R Z6036 u75 75),Z2347,Z2347⟩,⟨Z3382,(R Z6837 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z551 16),Z4832,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1677 1),Z5610,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2556 u117 117),Z6260,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z6959,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z830 1),(R Z5149 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨Z2836,Z6500,Z2836,Z2836⟩,⟨Z3854,(R Z7154 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4383,(R Z7584 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5329 u90 90),Z1123,Z1123⟩,⟨Z2140,(R (R Z5867 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u126 Z3207 126),Z6720,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4684 u56 56) u120 120),(R (R Z7810 u52 52) u98 98),(R u7 Z340 7)⟩,⟨Z1481,(R Z5517 u117 117),Z1481,Z1481⟩,⟨(R u126 Z2388 126),(R Z6094 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4865 u56 56) u120 120),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1735,(R (R Z5644 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,⟨Z3670,(R Z7007 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z884,(R (R Z5183 u84 84) u117 117),Z884,Z884⟩,⟨Z1954,(R (R Z5751 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2938 57),(R Z6542 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,(R Z7227 u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4443,(R Z7639 u108 108),(R Z190 u84 84)⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z5956,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R Z3259 u123 123),(R Z6746 u52 52),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4751 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1574 u27 27),(R Z5547 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u107 Z2434 107),Z6144,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R Z6891 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4901 u56 56) u120 120),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨(R Z2663 u123 123),(R Z6410 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3737,(R Z7058 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z942 u27 27),Z5233,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1993 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6588 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4006,(R Z7322 u28 28),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u56 56) u120 120),(R Z7333 u28 28),(R u1 Z5 1)⟩,⟨Z973,Z5247,Z973,Z973⟩,⟨(R u71 Z2010 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6602 u98 98),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,Z7668,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5361 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2256,Z5968,Z2256,Z2256⟩,⟨(R u126 Z3294 126),(R (R Z6756 u75 75) u98 98),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1586 91),(R Z5562 u117 117),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2440 107),(R Z6162 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5065 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1829,Z5687,Z1829,Z1829⟩,⟨Z2706,Z6422,Z2706,Z2706⟩,⟨Z3754,(R Z7064 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4212,(R Z7379 u108 108),(R u65 Z26 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5273 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2056 u56 56),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3115,(R Z6660 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z298 u78 78),(R Z4576 u117 117),(R Z7729 u108 108),(R Z298 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2319,Z6010,Z2319,Z2319⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4795 u90 90) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1653 u80 80),(R (R Z5584 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6220 u75 75) u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5113 u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨Z2772,Z6470,Z2772,Z2772⟩,⟨Z3803,(R Z7126 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4286 u90 90),(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5851 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6698 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4642,(R (R Z7761 u28 28) u52 52),(R u71 Z326 71)⟩,⟨Z1439,(R Z5407 u90 90),Z1439,Z1439⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6052,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3390,(R (R Z6846 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z561,Z4842,Z561,Z561⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u52 52),(R Z6280 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R Z5156 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5736,Z1924,Z1924⟩,⟨Z2843,Z6512,Z2843,Z2843⟩,⟨Z3862,(R Z7169 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4404,(R Z7591 u28 28),Z141⟩,⟨Z1128,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1128,Z1128⟩,⟨Z2161,(R (R Z5872 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3228,(R Z6727 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z361 71),Z4707,(R Z7835 u52 52),(R u71 Z361 71)⟩,⟨Z1496,(R (R Z5529 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2415,Z6114,Z2415,Z2415⟩,⟨Z3471,(R Z6876 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z641,(R (R Z4880 u56 56) u120 120),Z641,Z641⟩,⟨(R Z1790 u43 43),Z5652,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2642,Z6380,Z2642,Z2642⟩,⟨Z3707,(R Z7018 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u98 98),(R (R Z5765 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2943 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3885,(R (R Z7267 u75 75) u98 98),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),Z7338,(R u1 Z13 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5255 u56 56) u120 120),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R (R Z5787 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6620 u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4502 u56 56) u120 120),(R (R Z7689 u28 28) u98 98),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5366 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2260,Z5980,Z2260,Z2260⟩,⟨(R Z3315 u120 120),Z6767,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u14 Z446 14),Z4771,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1595,(R (R Z5569 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2454,(R Z6178 u75 75),Z2454,Z2454⟩,⟨Z3531,Z6900,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1850,Z5692,Z1850,Z1850⟩,⟨(R (R Z2717 u84 84) u120 120),Z6432,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3762,Z7084,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4243 u56 56) u120 120),(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨Z2067,(R (R Z5836 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3124,Z6669,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z308 7),Z4584,(R (R Z7742 u28 28) u98 98),(R u7 Z308 7)⟩,⟨(R u91 Z1368 91),(R (R Z5393 u90 90) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,Z6020,Z2334,Z2334⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4813,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1657 u80 80),Z5591,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2512 57),(R Z6232 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z6925,Z3595,Z3595⟩⟩,⟨⟨(R u16 Z777 16),(R Z5125 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨(R u62 Z2789 62),(R Z6486 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3809,(R (R Z7133 u28 28) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7530 u28 28),(R u65 Z64 65)⟩,⟨Z1113,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6712 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4651,(R Z7767 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1464,(R (R Z5414 u90 90) u117 117),Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6068,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R Z6857 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4849,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1723,Z5632,Z1723,Z1723⟩,⟨(R Z2607 u98 98),Z6292,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3645,(R Z6990 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R Z5171 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z6520 u108 108),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨Z3868,(R Z7187 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4411 u56 56) u120 120),(R (R Z7595 u28 28) u52 52),Z164⟩,⟨(R u7 Z1139 7),(R Z5344 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5918,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3232 u64 64),Z6734,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7851 u52 52) u108 108),(R u71 Z367 71)⟩,⟨(R u126 Z1530 126),Z5537,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2426 u43 43),Z6124,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3498,(R Z6883 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4886 u56 56) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1797,(R Z5659 u117 117),Z1797,Z1797⟩,⟨Z2649,(R Z6388 u108 108),Z2649,Z2649⟩,⟨Z3715,(R Z7039 u75 75),Z3715,Z3715⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5204 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3978 u84 84),(R Z7278 u75 75),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),Z7352,(R u1 Z17 1)⟩,⟨Z1038,Z5260,Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R Z5819 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6632,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4536,(R Z7694 u28 28),(R u14 Z267 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u43 43),(R Z5992 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z458 14),Z4778,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u16 Z1614 16),(R (R Z5574 u56 56) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2472 16),(R Z6190 u75 75),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3547,(R Z6906 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5701,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2726,(R Z6442 u52 52),Z2726,Z2726⟩,⟨Z3778,(R Z7097 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4252,(R Z7508 u108 108),(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),Z5290,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2077 u120 120),Z5841,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6678,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4627,(R (R Z7747 u28 28) u98 98),(R u7 Z315 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5397 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2344,Z6028,Z2344,Z2344⟩,⟨Z3373,(R Z6831 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4823 u56 56) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z6949 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5144 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6494 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,(R Z7146 u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u90 90),(R Z7568 u28 28),Z88⟩,⟨Z1118,(R (R Z5311 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6717,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4680 u117 117),(R (R Z7799 u98 98) u108 108),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),Z5511,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2380 126),Z6084,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z6863,Z3443,Z3443⟩⟩,⟨⟨Z599,Z4862,Z599,Z599⟩,⟨Z1730,Z5636,Z1730,Z1730⟩,⟨(R Z2612 u98 98),Z6358,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3661,(R (R Z6997 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z877,(R (R (R Z5180 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1937,(R Z5748 u117 117),Z1937,Z1937⟩,⟨(R (R Z2877 u87 87) u117 117),Z6530,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3876,(R Z7216 u75 75),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z185,Z4422,(R Z7632 u52 52),Z185⟩,⟨(R u7 Z1146 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5947 u52 52),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3247,(R Z6740 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4723 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨Z2430,Z6136,Z2430,Z2430⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4897,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨Z2658,Z6404,Z2658,Z2658⟩,⟨Z3732,(R (R Z7051 u52 52) u75 75),Z3732,Z3732⟩⟩,⟨⟨Z924,Z5222,Z924,Z924⟩,⟨(R u7 Z1987 7),Z5773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3995,Z7314,Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7366 u108 108),(R u65 Z21 65)⟩,⟨Z1047,Z5266,Z1047,Z1047⟩,⟨Z2052,(R Z5824 u117 117),Z2052,Z2052⟩,⟨(R (R Z3092 u52 52) u64 64),Z6644,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4548,(R Z7705 u98 98),(R Z294 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5375 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2310,(R Z6000 u98 98),Z2310,Z2310⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4785 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1637,Z5580,Z1637,Z1637⟩,⟨(R Z2501 u108 108),(R Z6208 u75 75),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,(R Z6912 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5105 u84 84),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5706 u56 56) u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2740,(R Z6456 u28 28),Z2740,Z2740⟩,⟨Z3784,(R Z7108 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4274 u90 90),(R Z7518 u108 108),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5295 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2082 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),Z6688,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4637 u56 56) u120 120),(R Z7754 u28 28),(R u71 Z319 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5402 u90 90),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3384,(R (R Z6840 u28 28) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z553 16),(R Z4834 u117 117),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1678 1),Z5612,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2560,(R Z6264 u98 98),Z2560,Z2560⟩,⟨Z3619,(R Z6961 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R Z5150 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z5731,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,(R Z6502 u98 98),Z2837,Z2837⟩,⟨Z3858,Z7158,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4391,(R Z7586 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5330 u90 90),Z1124,Z1124⟩,⟨Z2147,Z5868,Z2147,Z2147⟩,⟨(R u126 Z3208 126),Z6722,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4688,(R (R Z7812 u98 98) u108 108),(R u7 Z341 7)⟩,⟨Z1484,(R (R Z5518 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u126 Z2391 126),(R Z6095 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z6867 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z609 14),Z4866,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1765,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6368,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,(R Z7009 u98 98),Z3689,Z3689⟩⟩,⟨⟨Z885,(R (R (R Z5184 u56 56) u84 84) u120 120),Z885,Z885⟩,⟨Z1959,Z5761,Z1959,Z1959⟩,⟨(R u57 Z2939 57),(R Z6544 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R Z7232 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4452,(R Z7641 u52 52),(R Z191 u84 84)⟩,⟨Z1187,(R Z5353 u90 90),Z1187,Z1187⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5958,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R Z3260 u123 123),(R Z6750 u75 75),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4752 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1578 u27 27),(R (R Z5548 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3517,Z6892,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z4902 u56 56) u120 120),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R Z2665 u123 123),(R Z6412 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3738,Z7059,Z3738,Z3738⟩⟩,⟨⟨(R Z943 u27 27),Z5234,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6592,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4010,Z7326,Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4039 u56 56) u120 120),(R Z7335 u98 98),(R u1 Z6 1)⟩,⟨Z976,Z5248,Z976,Z976⟩,⟨(R u71 Z2012 71),(R Z5784 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6604 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4469,(R Z7676 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5362 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2257,Z5974,Z2257,Z2257⟩,⟨(R u126 Z3302 126),(R (R Z6760 u75 75) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4767 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R (R Z5563 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u107 Z2444 107),(R Z6164 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3525,(R Z6897 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1831,(R Z5689 u117 117),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),Z6424,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3756,Z7067,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4224,(R Z7384 u108 108),(R u65 Z27 65)⟩,⟨(R Z1074 u117 117),(R (R Z5274 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2057,(R Z5833 u117 117),Z2057,Z2057⟩,⟨(R (R Z3118 u108 108) u123 123),Z6664,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4578 u56 56) u120 120),(R Z7732 u52 52),(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,Z6012,Z2320,Z2320⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4796 u56 56) u90 90) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1654,(R (R Z5585 u56 56) u120 120),Z1654,Z1654⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6224 u75 75),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3591,(R Z6922 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5114 u84 84),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1877,Z5712,Z1877,Z1877⟩,⟨(R u62 Z2777 62),Z6472,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R (R Z7129 u28 28) u98 98),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4287 u90 90),(R (R Z7527 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1108,Z5302,Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z6700 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4644,(R Z7762 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6056,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R Z6847 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z4846 u56 56) u120 120),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,Z6284,Z2590,Z2590⟩,⟨Z3641,(R Z6978 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),(R Z5167 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5737,Z1925,Z1925⟩,⟨(R Z2850 u56 56),Z6514,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3863,(R Z7176 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z161,(R Z4407 u117 117),(R Z7592 u28 28),Z161⟩,⟨(R u7 Z1132 7),(R Z5339 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,Z5878,Z2162,Z2162⟩,⟨Z3229,(R Z6729 u52 52),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z363 71),Z4708,(R (R Z7838 u52 52) u108 108),(R u71 Z363 71)⟩,⟨Z1497,Z5532,Z1497,Z1497⟩,⟨Z2417,Z6116,Z2417,Z2417⟩,⟨Z3472,(R Z6878 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z644,Z4883,Z644,Z644⟩,⟨(R Z1791 u43 43),Z5653,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2643,Z6382,Z2643,Z2643⟩,⟨Z3708,(R (R Z7032 u52 52) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5197 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1974,Z5766,Z1974,Z1974⟩,⟨(R u57 Z2944 57),(R Z6560 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3886,(R (R (R Z7268 u75 75) u98 98) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4124 u84 84),(R Z7339 u108 108),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5256,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6622 u52 52) u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4523,(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5367 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2261,Z5984,Z2261,Z2261⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z452 14),Z4773,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u91 Z1598 91),Z5570,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2459,(R Z6180 u75 75),Z2459,Z2459⟩,⟨Z3534,(R Z6901 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z5072 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1851,(R (R Z5695 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6434 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3763,(R Z7085 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4244 u56 56) u120 120),(R Z7497 u108 108),(R u65 Z31 65)⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨Z2069,Z5837,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6672,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4587,(R (R Z7743 u28 28) u98 98),(R u7 Z309 7)⟩,⟨(R u91 Z1369 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2336,(R Z6022 u52 52),Z2336,Z2336⟩,⟨Z3357,(R Z6819 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4816,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1658 u80 80),(R (R Z5595 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z6926,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z783 16),(R Z5131 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1893,Z5716,Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z6488 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3821,(R (R Z7135 u28 28) u52 52),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7547,(R u65 Z66 65)⟩,⟨Z1114,(R Z5308 u117 117),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5859 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z6713,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z334,Z4656,(R (R Z7768 u28 28) u52 52),Z334⟩,⟨(R Z1469 u30 30),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6076,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3428,(R Z6858 u98 98),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z4856 u56 56) u120 120),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1724,Z5633,Z1724,Z1724⟩,⟨Z2608,Z6350,Z2608,Z2608⟩,⟨Z3647,(R (R Z6993 u28 28) u98 98),Z3647,Z3647⟩⟩,⟨⟨Z859,(R Z5172 u84 84),Z859,Z859⟩,⟨Z1930,(R (R Z5744 u56 56) u120 120),Z1930,Z1930⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6524,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3873,(R Z7203 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4412 u56 56) u120 120),(R Z7596 u28 28),Z166⟩,⟨(R u7 Z1141 7),(R Z5345 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u98 98),Z5926,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3233 u64 64),Z6735,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),(R Z5538 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u43 43),Z6126,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,(R Z6884 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u78 78),Z4887,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u107 Z1799 107),(R (R Z5660 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6392,Z2651,Z2651⟩,⟨Z3725,(R Z7040 u75 75),Z3725,Z3725⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5770 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),(R Z6572 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3979 u84 84),(R (R Z7283 u75 75) u108 108),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4171 u84 84),(R Z7357 u28 28),(R u1 Z18 1)⟩,⟨Z1041,Z5261,Z1041,Z1041⟩,⟨Z2024,(R (R Z5820 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z6634,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,(R (R Z4542 u56 56) u120 120),(R (R Z7695 u28 28) u52 52),Z270⟩,⟨(R u57 Z1245 57),(R Z5371 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2267 u43 43),Z5994,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3322,(R Z6775 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z459 14),(R Z4780 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5576,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6192 u75 75),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,(R Z6908 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2729,Z6448,Z2729,Z2729⟩,⟨Z3780,(R Z7103 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4259 u90 90),(R Z7510 u52 52),Z35⟩,⟨(R Z1098 u30 30),Z5291,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2079 u120 120),Z5842,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6680,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4632,(R Z7749 u28 28),(R u7 Z316 7)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5398 u90 90),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩,⟨⟨Z548,Z4824,Z548,Z548⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z6955 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z5728 u117 117),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z6496 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z7147 u98 98),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4311 u90 90),Z7572,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,Z5312,Z1119,Z1119⟩,⟨Z2136,(R Z5865 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6718,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4682 u56 56) u120 120),(R (R Z7801 u52 52) u98 98),(R u7 Z338 7)⟩,⟨Z1475,Z5513,Z1475,Z1475⟩,⟨(R u126 Z2382 126),(R Z6086 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6864,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z602 14),Z4863,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1732,Z5637,Z1732,Z1732⟩,⟨Z2613,Z6359,Z2613,Z2613⟩,⟨Z3663,(R (R Z6999 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨Z879,(R Z5181 u84 84),Z879,Z879⟩,⟨Z1952,(R Z5749 u117 117),Z1952,Z1952⟩,⟨(R u57 Z2935 57),Z6532,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3877,(R (R Z7217 u28 28) u75 75),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4431,(R Z7633 u28 28),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5350 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z5950,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3257,Z6741,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4724 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z5543,Z1557,Z1557⟩,⟨(R u107 Z2432 107),(R Z6138 u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1818,(R Z5668 u117 117),Z1818,Z1818⟩,⟨(R Z2660 u123 123),Z6406,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3733,Z7054,Z3733,Z3733⟩⟩,⟨⟨(R Z938 u27 27),(R Z5231 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6584,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3996,(R Z7316 u108 108),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7368 u52 52),(R u65 Z22 65)⟩,⟨Z1049,Z5267,Z1049,Z1049⟩,⟨(R Z2053 u56 56),(R (R Z5825 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6648 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4562,(R (R Z7708 u98 98) u108 108),(R Z295 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5376 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2313,Z6002,Z2313,Z2313⟩,⟨Z3328,(R Z6796 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z488 u78 78),(R Z4786 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1641,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1641,Z1641⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6212 u75 75),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3568,(R (R Z6913 u75 75) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z5107 u84 84),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨Z2741,Z6460,Z2741,Z2741⟩,⟨Z3786,(R Z7114 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4275 u90 90),(R Z7520 u52 52),(R u1 Z39 1)⟩,⟨Z1104,Z5296,Z1104,Z1104⟩,⟨Z2083,(R Z5848 u117 117),Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z6690 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4638 u56 56) u120 120),(R Z7756 u28 28),(R u71 Z320 71)⟩,⟨(R u91 Z1426 91),(R Z5403 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 Z2351 62),Z6046,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R Z6841 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z555,(R (R Z4835 u56 56) u120 120),Z555,Z555⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z6268,Z2579,Z2579⟩,⟨Z3620,(R Z6967 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z5152 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z5732,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,(R Z6504 u98 98),Z2839,Z2839⟩,⟨Z3859,(R Z7159 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4392,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R Z5332 u90 90),Z1125,Z1125⟩,⟨Z2151,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2151,Z2151⟩,⟨(R u126 Z3209 126),(R Z6723 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4696 u117 117),(R (R (R Z7813 u52 52) u98 98) u108 108),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨(R Z2396 u78 78),Z6100,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩,⟨⟨Z615,Z4867,Z615,Z615⟩,⟨(R Z1787 u43 43),(R Z5648 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2635 u52 52),(R Z6370 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,(R (R Z7012 u98 98) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z887,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z887,Z887⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨(R u57 Z2940 57),(R Z6548 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R (R Z7244 u75 75) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4458 u56 56) u120 120),(R Z7647 u28 28),(R Z192 u84 84)⟩,⟨Z1193,(R Z5356 u90 90),Z1193,Z1193⟩,⟨Z2253,Z5960,Z2253,Z2253⟩,⟨(R Z3263 u123 123),(R Z6751 u75 75),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4756 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1580 91),Z5550,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z6152,Z2437,Z2437⟩,⟨Z3519,(R Z6893 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5057 u84 84) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1823,Z5680,Z1823,Z1823⟩,⟨Z2694,Z6416,Z2694,Z2694⟩,⟨Z3739,(R Z7060 u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u91 Z958 91),Z5241,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1996 7),Z5778,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6594 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4018,(R Z7328 u108 108),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4042,Z7336,(R u1 Z7 1)⟩,⟨Z982,Z5251,Z982,Z982⟩,⟨(R u71 Z2013 71),(R Z5785 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6614 u98 98) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4474,(R Z7680 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5363 u90 90),Z1222,Z1222⟩,⟨Z2258,Z5976,Z2258,Z2258⟩,⟨(R u126 Z3303 126),(R (R Z6762 u52 52) u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4768 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u91 Z1591 91),Z5565,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2446 107),Z6168,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3528,Z6898,Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5069 u84 84) u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1833,(R (R Z5690 u56 56) u120 120),Z1833,Z1833⟩,⟨(R (R Z2715 u84 84) u120 120),Z6428,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3757,Z7082,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4234,(R (R Z7393 u52 52) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5275,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2058,(R Z5834 u117 117),Z2058,Z2058⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6666 u52 52),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4579 u56 56) u120 120),(R (R Z7739 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),(R Z5381 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,(R Z6014 u108 108),Z2325,Z2325⟩,⟨Z3352,(R Z6814 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u27 27),(R Z4797 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1655 u80 80),Z5586,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2507,(R (R Z6226 u52 52) u75 75),Z2507,Z2507⟩,⟨Z3593,Z6923,Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5119 u84 84),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1879,(R Z5713 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6476,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,(R Z7131 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4291 u90 90),(R Z7528 u28 28),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5304 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u121 Z2117 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6708,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4647,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u71 Z329 71)⟩,⟨Z1447,(R Z5411 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6058,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z6852 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z586,Z4847,Z586,Z586⟩,⟨(R Z1706 u98 98),(R (R Z5629 u56 56) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2593,(R Z6286 u52 52),Z2593,Z2593⟩,⟨Z3642,(R Z6980 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5168 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,(R (R Z5740 u56 56) u120 120),Z1926,Z1926⟩,⟨Z2868,Z6516,Z2868,Z2868⟩,⟨Z3864,(R Z7179 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z162,(R Z4408 u117 117),(R (R Z7593 u28 28) u108 108),Z162⟩,⟨(R u7 Z1135 7),(R Z5341 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5898,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3230,(R Z6731 u75 75),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z7844 u52 52) u108 108),(R u71 Z364 71)⟩,⟨Z1498,Z5534,Z1498,Z1498⟩,⟨(R Z2423 u43 43),Z6118,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,(R (R Z6879 u52 52) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z646 u78 78),Z4884,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u107 Z1793 107),Z5655,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2645,Z6384,Z2645,Z2645⟩,⟨Z3710,(R Z7036 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R Z5198 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1975 u98 98),Z5767,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2945 57),(R (R Z6562 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3895,(R Z7273 u75 75),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4138 u84 84),Z7347,(R u1 Z15 1)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5817,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6626 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5368 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2262,Z5986,Z2262,Z2262⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z453 14),Z4774,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1603 u87 87),Z5571,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u16 Z2461 16),(R Z6184 u75 75),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3545,(R Z6903 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5075 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1854,Z5696,Z1854,Z1854⟩,⟨Z2722,(R Z6436 u108 108),Z2722,Z2722⟩,⟨Z3775,(R Z7091 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R Z7499 u52 52),(R u65 Z32 65)⟩,⟨Z1082,(R Z5288 u117 117),Z1082,Z1082⟩,⟨Z2071,(R Z5839 u117 117),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6674 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4623,(R (R (R Z7744 u28 28) u98 98) u108 108),(R u7 Z310 7)⟩,⟨(R u91 Z1372 91),(R Z5395 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2339,(R Z6024 u52 52),Z2339,Z2339⟩,⟨Z3359,(R Z6825 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4818,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z6927,Z3609,Z3609⟩⟩,⟨⟨Z811,(R Z5138 u84 84),Z811,Z811⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6492,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3823,(R Z7143 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7562 u52 52) u108 108),(R u65 Z67 65)⟩,⟨Z1115,(R Z5309 u117 117),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),(R Z6714 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4662 u56 56) u120 120),(R (R Z7792 u52 52) u108 108),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6080,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3430,(R (R Z6859 u98 98) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4860,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨(R Z2610 u98 98),Z6352,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3649,(R Z6995 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R (R Z5175 u56 56) u84 84) u120 120),Z864,Z864⟩,⟨Z1931,Z5746,Z1931,Z1931⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6526 u52 52),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,⟨Z3874,(R Z7204 u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z178,Z4414,Z7613,Z178⟩,⟨(R u7 Z1143 7),(R Z5347 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5930,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3234 u64 64),Z6737,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4721 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1541 126),(R (R Z5539 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z6127,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨Z651,(R (R Z4891 u56 56) u120 120),Z651,Z651⟩,⟨(R u107 Z1805 107),Z5664,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,(R Z6394 u52 52),Z2652,Z2652⟩,⟨Z3727,(R (R Z7043 u28 28) u75 75),Z3727,Z3727⟩⟩,⟨⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨(R u7 Z1984 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6574,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3982,(R (R (R Z7288 u52 52) u75 75) u108 108),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4172 u84 84),(R (R Z7358 u28 28) u108 108),(R u65 Z19 65)⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6636,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z289,(R (R Z4543 u56 56) u120 120),(R Z7696 u28 28),Z289⟩,⟨(R u57 Z1253 57),(R Z5372 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3323,Z6778,Z3323,Z3323⟩⟩,⟨⟨Z470,(R (R Z4781 u56 56) u120 120),Z470,Z470⟩,⟨Z1633,(R Z5577 u117 117),Z1633,Z1633⟩,⟨Z2482,(R (R Z6196 u28 28) u75 75),Z2482,Z2482⟩,⟨Z3563,(R (R Z6909 u75 75) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5087 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5704 u117 117),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2735,Z6450,Z2735,Z2735⟩,⟨Z3782,(R Z7105 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u90 90),(R Z7512 u28 28),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2080 u120 120),(R (R Z5844 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6682 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4635 u117 117),(R (R Z7750 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2346,Z6032,Z2346,Z2346⟩,⟨Z3380,(R Z6835 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z550,Z4828,Z550,Z550⟩,⟨(R u1 Z1674 1),Z5609,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z6957 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z828 1),(R Z5146 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1902,(R (R Z5729 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2825,Z6498,Z2825,Z2825⟩,⟨Z3837,(R (R Z7148 u98 98) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4371,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5327 u90 90),Z1121,Z1121⟩,⟨Z2138,(R (R Z5866 u56 56) u120 120),Z2138,Z2138⟩,⟨(R u126 Z3206 126),Z6719,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4683 u56 56) u120 120),(R (R Z7808 u98 98) u108 108),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1476,Z5514,Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,(R Z6865 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u14 Z605 14),(R Z4864 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1734,(R (R Z5640 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2630,Z6360,Z2630,Z2630⟩,⟨Z3665,(R Z7005 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z882,(R Z5182 u84 84),Z882,Z882⟩,⟨Z1953,(R (R Z5750 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u57 Z2936 57),(R (R Z6538 u28 28) u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3878,(R (R Z7223 u75 75) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z189,Z4439,Z7636,Z189⟩,⟨(R u7 Z1149 7),(R Z5351 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z5954,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R Z3258 u123 123),(R Z6744 u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4727 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1568,Z5544,Z1568,Z1568⟩,⟨(R u107 Z2433 107),(R Z6140 u98 98),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3509,Z6890,Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4900 u117 117),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1819,(R (R Z5669 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2661 u123 123),Z6408,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3735,Z7055,Z3735,Z3735⟩⟩,⟨⟨Z940,(R (R Z5232 u56 56) u120 120),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z5775 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6586 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4002,Z7320,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4190 u90 90),(R Z7370 u98 98),(R u65 Z23 65)⟩,⟨Z1054,Z5269,Z1054,Z1054⟩,⟨(R Z2054 u56 56),(R Z5828 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6652,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,Z4567,Z7713,Z296⟩,⟨(R u121 Z1279 121),(R Z5377 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,Z6004,Z2316,Z2316⟩,⟨Z3333,(R Z6802 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4792 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1643,(R Z5582 u117 117),Z1643,Z1643⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6216 u75 75),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3569,(R (R Z6915 u52 52) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z5111 u84 84) u117 117),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨Z2744,(R Z6464 u98 98),Z2744,Z2744⟩,⟨Z3789,(R Z7118 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4283 u90 90),(R (R Z7523 u28 28) u98 98),(R u1 Z41 1)⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z5849 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R (R Z6694 u52 52) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4639 u56 56) u120 120),(R (R Z7757 u28 28) u52 52),(R u71 Z322 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2354 62),Z6048,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R Z6843 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z557 16),Z4836,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1700 65),(R (R Z5614 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u52 52),Z6272,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3632,(R Z6969 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5153 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),(R Z5734 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2840,Z6506,Z2840,Z2840⟩,⟨Z3860,(R Z7163 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4393,(R (R Z7589 u28 28) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5333 u90 90),Z1126,Z1126⟩,⟨Z2157,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2157,Z2157⟩,⟨(R u126 Z3210 126),Z6725,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4698 u56 56) u120 120),(R Z7823 u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1490,Z5522,Z1490,Z1490⟩,⟨Z2401,(R Z6104 u75 75),Z2401,Z2401⟩,⟨Z3458,(R Z6870 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z625,Z4877,Z625,Z625⟩,⟨Z1788,(R (R Z5650 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2637 u52 52),Z6374,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,(R (R Z7014 u52 52) u98 98),Z3691,Z3691⟩⟩,⟨⟨Z897,(R (R Z5189 u84 84) u117 117),Z897,Z897⟩,⟨(R Z1971 u98 98),Z5763,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2941 57),(R Z6550 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3882,(R (R Z7252 u28 28) u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4459 u56 56) u120 120),(R Z7649 u28 28),Z194⟩,⟨Z1203,(R Z5357 u90 90),Z1203,Z1203⟩,⟨Z2254,(R Z5962 u75 75),Z2254,Z2254⟩,⟨(R u126 Z3291 126),(R Z6753 u75 75),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4762 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1583,Z5559,Z1583,Z1583⟩,⟨(R u107 Z2438 107),(R Z6154 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z5059 u84 84),Z705,Z705⟩,⟨Z1825,(R Z5683 u117 117),Z1825,Z1825⟩,⟨Z2695,(R Z6418 u98 98),Z2695,Z2695⟩,⟨Z3741,Z7061,Z3741,Z3741⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5244 u56 56) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6596 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4019,Z7331,Z4019,Z4019⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36590 ok36590)
