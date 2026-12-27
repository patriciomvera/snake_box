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
private def s25562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83569997578264) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 6051198665889813790732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826975227967)) (node (node (lf 221195) (lf 1008918473160097832) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 1130534357749841932) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 828752501322055700) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326247)) (node (node (lf 945853788618653843) (lf 1035951066443415604) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691389105) (lf 138001058709546) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 828759099599880230) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 4228112407) (lf 8486511185782886891584) (lf 4228112407) (lf 4228112407)) (node (lf 114362699792520) (lf 828743704423596040) (lf 114362699792520) (lf 114362699792520)) (lf 17047609574) (lf 327687))) (node (node (node (lf 1204359) (lf 7822284261949826400280) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 126459138850916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 855760899175268364) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249018081)) (node (node (lf 918828891447050372) (lf 139646433312808) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12752191654) (lf 138000118136854) (lf 12752191654) (lf 12752191654)) (node (lf 794717) (lf 81369766592532) (lf 794717) (lf 794717)) (lf 3473717)) (node (node (lf 116558434312324) (lf 9150449853951027707962) (lf 116558434312324) (lf 116558434312324)) (node (lf 13624729795) (lf 138001998348358) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7305703380186586021930) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 1335331) (lf 8412670170690432434248) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 693629115311538184) (lf 120410282221763) (lf 120410282221763)) (lf 2056437) (lf 125353654517812))) (node (node (node (lf 4630683653) (lf 1008889886529028120) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 138002266234954) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 6272640659568023879692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211529)) (node (node (lf 1695879) (lf 1116987273641803820) (lf 1695879) (lf 1695879)) (node (lf 105015911211163) (lf 137999044608026) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 936859778536783894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205)) (node (node (lf 5972893705) (lf 981886980462428218) (lf 5972893705) (lf 5972893705)) (node (lf 12027736546106405347334) (lf 138004682096708) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8120999977) (lf 114361558040656) (lf 8120999977) (lf 8120999977)) (lf 3473789)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 7453232278088559411208) (lf 121510062301325) (lf 121510062301325)) (lf 8523817079) (lf 1035933476740448320))) (node (node (node (lf 1122313) (lf 1116987273641295912) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 666609718516678668) (lf 4228243495) (lf 4228243495)) (node (lf 48933972287513) (lf 855760900920426508) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 14026940557) (lf 1144019866924613684) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070832476190) (lf 137999715860516) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510338137) (lf 891797394520850458) (lf 6510338137) (lf 6510338137)) (lf 3260753)) (node (node (lf 981886983952621706) (lf 8265042170506912530496) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 44535120453641) (lf 630578716099051528) (lf 44535120453641) (lf 44535120453641)) (lf 7315742797) (lf 954846692946640920)) (node (node (lf 88859811084653856798556166) (lf 8412724220483030745172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 101164197117960) (lf 6375989319) (lf 6375989319)) (lf 2056379) (lf 14630871130)))) (node (node (node (node (lf 155659) (lf 864774695634239512) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 1144034160576118874) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632368042000) (lf 828743704692031500) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 14093884496544902529086)) (node (node (lf 1269899) (lf 1008926169741606952) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 1130496974890811412) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 747678907909849108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260715)) (node (node (lf 3556974613) (lf 15301640244) (lf 3556974613) (lf 3556974613)) (node (lf 869299194305118384) (lf 1130514568553513002) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 101166210383910) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 14966579355) (lf 9371954901322555981888) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 666607517547266056) (lf 1663051) (lf 1663051)) (lf 139654017630414) (lf 139647305891880))) (node (node (node (lf 1335435) (lf 9371810764144247308312) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 15435907174) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 76971719704588) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 647179) (lf 1116987273641361452) (lf 647179) (lf 647179)) (node (lf 16711622809) (lf 138001997414422) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 1071938082557329428) (lf 15101305051) (lf 15101305051)) (lf 3391803)) (node (node (lf 1252017190694215686) (lf 8265060181606887161914) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1017928978064261315) (lf 138004682702958) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 101166881636400) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 3422904355) (lf 119860189937736) (lf 3422904355) (lf 3422904355)) (node (lf 981896882577490058) (lf 6493992579054663139336) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056371) (lf 139647305891892))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1130488177992351752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364884) (lf 7305658327697637818380) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326217)) (node (node (lf 1140957193) (lf 918836583665713204) (lf 1140957193) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 137999044771866) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321423) (lf 828753601236353050) (lf 15101321423) (lf 15101321423)) (lf 3211591)) (node (node (lf 101165338624136) (lf 123157785346106) (lf 101165338624136) (lf 101165338624136)) (node (lf 127007486189767) (lf 1130525565549002822) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843396739112) (lf 8781650089261079969866) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3383707)) (node (node (lf 55528894341157) (lf 9150566957436944203852) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697804) (lf 6494019600652427411464) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147481) (lf 13422911560))) (node (node (node (lf 79791760605864921497911300) (lf 136347495333928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 137998104707084) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 7674737324360576057356) (lf 66526963769369) (lf 66526963769369)) (lf 3162395)) (node (node (lf 936845489248239752) (lf 1117002666804314164) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 17114341567) (lf 1130500274633703462) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 828753601907441700) (lf 123710025212113) (lf 123710025212113)) (lf 3391829)) (node (node (lf 221197) (lf 8265060184905422045248) (lf 221197) (lf 221197)) (node (lf 48933703852101) (lf 6272523563778688778248) (lf 48933703852101) (lf 48933703852101)) (lf 7315497005) (lf 10201686040)) (node (node (lf 126455045701766) (lf 125358553464916) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448519) (lf 855758701897170952) (lf 14027448519) (lf 14027448519)) (lf 2056413) (lf 15301959780)))) (node (node (node (node (lf 548883) (lf 10200973336) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 125359358771296) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085556937) (lf 7453151215494289850380) (lf 123709085556937) (lf 123709085556937)) (lf 140203773386943)) (node (node (lf 5167751181) (lf 1144034160575987752) (lf 5167751181) (lf 5167751181)) (node (lf 1387172460461703204) (lf 1130512368053829652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956382669815962) (lf 828759098391920660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801)) (node (node (lf 5704687637) (lf 16643981364) (lf 5704687637) (lf 5704687637)) (node (lf 1153027620096901296) (lf 138001058758704) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134155788370084) (lf 101166210547750) (lf 134155788370084) (lf 134155788370084)) (lf 3514795)) (node (node (lf 532511) (lf 139650862661696) (lf 532511) (lf 532511)) (node (lf 58829979623499) (lf 74772696449032) (lf 58829979623499) (lf 58829979623499)) (lf 974931) (lf 1035922481624170540))) (node (node (node (lf 1597603) (lf 9150485864056349065240) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 16643981418) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 828747003226963980) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 138003608223766) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 792723697592205334) (lf 15101305037) (lf 15101305037)) (lf 3211583)) (node (node (lf 13745439023113) (lf 9150503897146556252218) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1130517868430622782) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387475110) (lf 7674737344151785357360) (lf 130857387475110) (lf 130857387475110)) (lf 3506553)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140427) (lf 738665111585325064) (lf 51132727140427) (lf 51132727140427)) (lf 1126034062429536434) (lf 1008908580441292858))) (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 138001058430984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1818834) (lf 765688908372852748) (lf 1818834) (lf 1818834)) (lf 3162383)) (node (node (lf 139273) (lf 1144016568389681204) (lf 139273) (lf 139273)) (node (lf 12953559213) (lf 1130496975964553252) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 6494019610548032061466) (lf 14967070927) (lf 14967070927)) (lf 3342663)) (node (node (lf 6107127827) (lf 1035930175990972474) (lf 6107127827) (lf 6107127827)) (node (lf 8486430125394151096454) (lf 1130525565817438282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 59930564976683) (lf 83571943604235)) (node (node (lf 94569074278532) (lf 125358016593996) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 8191120055436793167880) (lf 1695823) (lf 1695823)) (lf 16712106168) (lf 112159515033676))) (node (node (node (lf 110511187435657) (lf 102261695397928) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215908654132681342992) (lf 1130496974353940492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900407449987383320) (lf 6272586620770541846548) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3490077)) (node (node (lf 1812127763) (lf 1144026463994478644) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866527) (lf 137999849914406) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589668572) (lf 7010555471708161441828) (lf 140752589668572) (lf 140752589668572)) (lf 3178841)) (node (node (lf 1302559) (lf 954868681233039424) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 7305541231908302716936) (lf 48933166948361) (lf 48933166948361)) (lf 1957999) (lf 9328558120)) (node (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 74772696825864) (lf 14966972619) (lf 14966972619)) (lf 2105533) (lf 15436177510)))) (node (node (node (node (lf 1138821) (lf 8043618169236979400728) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1144037459111002208) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 8781316788803793485836) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1148555359906676926)) (node (node (lf 774698310208405636) (lf 15301640232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416606375) (lf 1130534358286712852) (lf 12416606375) (lf 12416606375)) (node (lf 6241869901) (lf 101165002588180) (lf 6241869901) (lf 6241869901)) (lf 3309873)) (node (node (lf 954846693886673028) (lf 8043645209526441345082) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033746499) (lf 1130517867491098672) (lf 5033746499) (lf 5033746499)) (node (lf 7449927751) (lf 7674737338654227218470) (lf 7449927751) (lf 7449927751)) (lf 3162479)) (node (node (lf 794641) (lf 8412634141893413404744) (lf 794641) (lf 794641)) (node (lf 99740291179273090748661770) (lf 6493947543058389352456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091) (lf 105562444922932))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 137998105485324) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 8781343810401557757964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 11585104749883086422042) (lf 1130496975293464602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 114354578554902) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 48929945346057) (lf 116560715481146) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 134703462531140) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 936857586492899398) (lf 8121016393) (lf 8121016393)) (lf 3375485)) (node (node (lf 15235080355) (lf 139651399532616) (lf 15235080355) (lf 15235080355)) (node (lf 59928551710733) (lf 828753600028393480) (lf 59928551710733) (lf 59928551710733)) (lf 958517) (lf 12483387450))) (node (node (node (lf 581639) (lf 1008900880973791272) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1130517864806744072) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 101164465553420) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 663569) (lf 1008911876090232884) (lf 663569) (lf 663569)) (node (lf 69823350956063) (lf 1130507971080994852) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587295) (lf 101165405241370) (lf 17114587295) (lf 17114587295)) (lf 3342667)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (node (lf 4899528773) (lf 1130534362313244752) (lf 4899528773) (lf 4899528773)) (lf 109412288176133265261609002) (lf 83571943833624)) (node (node (lf 1026915284114751620) (lf 1117004865827848268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 7305703361494888349704) (lf 7449747535) (lf 7449747535)) (lf 1007707) (lf 1008922873824018516))) (node (node (node (lf 900803497552822404) (lf 1008911876090232872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886352044) (lf 1130514566540247052) (lf 12886352044) (lf 12886352044)) (node (lf 50033349713947) (lf 693635712381304852) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 12013707411) (lf 1117009263874179124) (lf 12013707411) (lf 12013707411)) (node (lf 4362592305) (lf 137999850078246) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 7674737337554715590692) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 778271) (lf 8265123235300205346880) (lf 778271) (lf 778271)) (node (lf 5436416009) (lf 8781280757807751200776) (lf 5436416009) (lf 5436416009)) (lf 69826438291535) (lf 123154362794024)) (node (node (lf 3288670245) (lf 1008926170412744794) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 909801897425715208) (lf 16040845519) (lf 16040845519)) (lf 1810621) (lf 1138794))))) (node (node (node (node (node (lf 155653) (lf 10200875032) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 1035947768177016922) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396576851988690042896) (lf 6124985642184786214924) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 69826975096895)) (node (node (lf 352267) (lf 13690830888) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 137998641578004) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350171) (lf 738671708655091732) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 1220629) (lf 15033172020) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 1130507971483648042) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 7305703377987562766374) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 6375596055) (lf 1008911876761583680) (lf 6375596055) (lf 6375596055)) (node (lf 13490503816) (lf 7010429355525432049672) (lf 13490503816) (lf 13490503816)) (lf 16040902862) (lf 327691))) (node (node (node (lf 1335431) (lf 864774698452910104) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 15301689444) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229187940496) (lf 76970377527308) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249018049)) (node (node (lf 253969) (lf 16643981352) (lf 253969) (lf 253969)) (node (lf 12752142502) (lf 138000520839190) (lf 12752142502) (lf 12752142502)) (node (lf 6241820749) (lf 891794095985967124) (lf 6241820749) (lf 6241820749)) (lf 3506485)) (node (node (lf 10256524826167014998022) (lf 7822320309438543102010) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161600707) (lf 138002266783818) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7674737340853250474026) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 2617548835) (lf 116561655005256) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 8781343808202534502408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007251) (lf 126453166161972))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 138003608412254) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 6494001588452941152268) (lf 134155184283858) (lf 134155184283858)) (lf 3227913)) (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (node (lf 102816351084699) (lf 1130512368456482842) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357932668928030) (lf 6493992588950267789338) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227973)) (node (node (lf 101715094446217) (lf 119859250413626) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106338197510) (lf 1130514570432561222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778593321) (lf 114355115524164) (lf 6778593321) (lf 6778593321)) (lf 3506557)) (node (node (lf 29140078370853) (lf 9150539935839179931724) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 747672310840082440) (lf 130306155323533) (lf 130306155323533)) (lf 8121147495) (lf 12886040640))) (node (node (node (lf 40134926082057) (lf 105557411659816) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468967) (lf 1103463281961631756) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 891789696731480076) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 11879456905) (lf 954873077803057204) (lf 11879456905) (lf 11879456905)) (node (lf 12953575611) (lf 1130525563267301412) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 909811793030365210) (lf 6510338129) (lf 6510338129)) (lf 3293521)) (node (node (lf 981886983751221386) (lf 109964048269376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 5682227753418909384712) (lf 5973286983) (lf 5973286983)) (lf 7315742765) (lf 954846693215076376)) (node (node (lf 10847144907794660253702) (lf 123159530176596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731143) (lf 891813890416492552) (lf 7449731143) (lf 7449731143)) (lf 1711434936395595868) (lf 1144034161448697946)))) (node (node (node (node (lf 286731) (lf 954846689523826712) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858317001) (lf 7010429357724455305228) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902398014)) (node (node (lf 1400971) (lf 1035947767908483112) (lf 1400971) (lf 1400971)) (node (lf 1466515) (lf 138001058529300) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 6494019607249497178132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867)) (node (node (lf 5704458261) (lf 1117018059967332404) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620231151800) (lf 1130517867088445482) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 891813892429758502) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (node (lf 50033081294923) (lf 8781316786604770230280) (lf 50033081294923) (lf 50033081294923)) (lf 958563) (lf 900814492802809900))) (node (node (node (lf 1597579) (lf 7822320290746845429784) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 1071933684510277644) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 385055) (lf 7084387488397454164012) (lf 385055) (lf 385055)) (node (lf 136902151184537) (lf 138002265882646) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853205) (lf 765696601867108374) (lf 14832853205) (lf 14832853205)) (lf 3440955)) (node (node (lf 1252017190627065862) (lf 8486421110491804434490) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55531042021443) (lf 138001460527166) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857387704518) (lf 7305766433879904206896) (lf 130857387704518) (lf 130857387704518)) (lf 3408249)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (node (lf 981897982089117834) (lf 828752500516749320) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859795) (lf 864793392365174842))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1130493675550572552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134155184283796) (lf 747674509863337996) (lf 134155184283796) (lf 134155184283796)) (lf 3178765)) (node (node (lf 139277) (lf 954865381221548084) (lf 139277) (lf 139277)) (node (lf 9224227823600260169882) (lf 1130525562596212762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 7305658335394219212826) (lf 17114603743) (lf 17114603743)) (lf 3227975)) (node (node (lf 12349284488) (lf 9150593969139103825978) (lf 12349284488) (lf 12349284488)) (node (lf 15503794375) (lf 1130534361642156102) (lf 15503794375) (lf 15503794375)) (lf 61030211084363) (lf 3408255)) (node (node (lf 55528894275589) (lf 8412724216084984234060) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898132620) (lf 7010528434717234380808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693419988264583256) (lf 1117002668079775816))) (node (node (node (lf 79791760605869319544422404) (lf 864793387331960872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416605737) (lf 1130488178260787212) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 891789697939456012) (lf 66526426767385) (lf 66526426767385)) (lf 3195163)) (node (node (lf 1204243) (lf 1008918473160097844) (lf 1204243) (lf 1204243)) (node (lf 140200686117023) (lf 134702523793446) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490641) (lf 8781397866791225835556) (lf 141302345490641) (lf 141302345490641)) (lf 3424597)) (node (node (lf 172045) (lf 9150503900445091135552) (lf 172045) (lf 172045)) (node (lf 5436416069) (lf 6493884492663606050824) (lf 5436416069) (lf 5436416069)) (lf 15906676941) (lf 94560953106439)) (node (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 891787497708224520) (lf 14966989007) (lf 14966989007)) (lf 2056381) (lf 1117018061242564708)))) (node (node (node (node (lf 548899) (lf 1116976278525083672) (lf 548899) (lf 548899)) (node (lf 102266125508746) (lf 9371972933313251541088) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724066449) (lf 7674512144379207122956) (lf 114912724066449) (lf 114912724066449)) (lf 1153061709118554334)) (node (node (lf 81000834017446539126980612) (lf 1026943867054456872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 1130514567077117972) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 792714904183635988) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 117108257235091) (lf 17046683700) (lf 117108257235091) (lf 117108257235091)) (node (lf 1597507) (lf 1130507971886301232) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 999900283486847014) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309929)) (node (node (lf 532505) (lf 9372062987713613070400) (lf 532505) (lf 532505)) (node (lf 58829979639883) (lf 6051225685288554807304) (lf 58829979639883) (lf 58829979639883)) (lf 974899) (lf 94567328989228))) (node (node (node (lf 7158066364012550996100) (lf 8265096191712208519192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 17046683754) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 1187979) (lf 112161729380396) (lf 1187979) (lf 1187979)) (node (lf 32439015923739) (lf 138004682096662) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 101166210138134) (lf 14832804045) (lf 14832804045)) (lf 3277119)) (node (node (lf 48929945346069) (lf 9371864826031473524794) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926090784102505085681668) (lf 138001460691006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 111063023042628) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162635) (lf 8781388844198808289288) (lf 59928820162635) (lf 59928820162635)) (lf 991349) (lf 1026922978950807610))) (node (node (node (lf 73735) (lf 139648178307096) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1130507969201946632) (lf 3288719403) (lf 3288719403)) (node (lf 1720518) (lf 792710504794947596) (lf 1720518) (lf 1720518)) (lf 3211535)) (node (node (lf 3288473609) (lf 918839882200645684) (lf 3288473609) (lf 3288473609)) (node (lf 105565801365676) (lf 792723702625468452) (lf 105565801365676) (lf 105565801365676)) (node (lf 17114587355) (lf 765696604954247194) (lf 17114587355) (lf 17114587355)) (lf 3162443)) (node (node (lf 6107389979) (lf 126456320278586) (lf 6107389979) (lf 6107389979)) (node (lf 1646665) (lf 1071967769841221706) (lf 1646665) (lf 1646665)) (lf 61030076604459) (lf 83565568262155)) (node (node (lf 125355869642914) (lf 9150611993433217990732) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 8781415865796572561416) (lf 5436465227) (lf 5436465227)) (lf 2056315) (lf 13691347020))) (node (node (node (lf 684626317392527492) (lf 12482723880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681310224) (lf 1130500272888872972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 828747003763834900) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 3422773267) (lf 981901273039798324) (lf 3422773267) (lf 3422773267)) (node (lf 17114325151) (lf 1130512369261789222) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 7305703376888051138596) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227993)) (node (node (lf 253979) (lf 116561118134336) (lf 253979) (lf 253979)) (node (lf 4899512329) (lf 7453115184498247565320) (lf 4899512329) (lf 4899512329)) (lf 69826438324327) (lf 102263909990440)) (node (node (lf 3288670247) (lf 9372062998708729348180) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 891787498916200456) (lf 16040714443) (lf 16040714443)) (lf 2007229) (lf 1117019160754192486)))) (node (node (node (node (lf 1204357) (lf 837753100688637976) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 8265082710607389065360) (lf 693631310174011404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249067257)) (node (node (lf 918813498284261508) (lf 1117018059967332392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308711) (lf 137999044263958) (lf 12819308711) (lf 12819308711)) (node (lf 761947) (lf 891794094777991188) (lf 761947) (lf 761947)) (lf 3375413)) (node (node (lf 116558434312338) (lf 8265006138411358617658) (lf 116558434312338) (lf 116558434312338)) (node (lf 5570617411) (lf 138000521166896) (lf 5570617411) (lf 5570617411)) (node (lf 7449927719) (lf 891803991590617126) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 794689) (lf 112163608428616) (lf 794689) (lf 794689)) (node (lf 99740291233317385855918090) (lf 7010456377123196321800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811059) (lf 116557292929076))) (node (node (node (lf 4630585349) (lf 981868288764755992) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 137999716098084) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 6493992581253686394892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 1302667) (lf 9150611975841031946284) (lf 1302667) (lf 1302667)) (node (lf 105016045559979) (lf 1130500273828397082) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 5906137110) (lf 69825498701855) (lf 69825498701855)) (lf 3522881)) (node (node (lf 1677893641) (lf 9371900854828492554298) (lf 1677893641) (lf 1677893641)) (node (lf 12027628456416746422278) (lf 138001997414468) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121016361) (lf 108863999901766) (lf 8121016361) (lf 8121016361)) (lf 3391869)) (node (node (lf 12013887651) (lf 9372062992111659581512) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 7010510420318724866056) (lf 44535388872717) (lf 44535388872717)) (lf 2040053) (lf 1116994971498381370))) (node (node (node (lf 1122439) (lf 1026915279751708712) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 137997836812296) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 909828289194442764) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 5436219409) (lf 105560230330420) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705583) (lf 1130512369127571492) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161129118) (lf 855768597501820954) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178833)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (node (lf 40136939708425) (lf 138004682096728) (lf 40136939708425) (lf 40136939708425)) (lf 109412288167125515646877738) (lf 83572212269080)) (node (node (lf 125355869642884) (lf 136353133035596) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 792708307113869320) (lf 5302214727) (lf 5302214727)) (lf 1007675) (lf 14228217940))) (node (node (node (lf 900803498022609030) (lf 12885426216) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879678096) (lf 936825696159399948) (lf 11879678096) (lf 11879678096)) (node (lf 104576584825608357357961290) (lf 8781343814799604269076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227943)) (node (node (lf 14161191059) (lf 1144030862041055284) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 1130525563401519142) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (node (lf 5973286921) (lf 666607513118081032) (lf 5973286921) (lf 5973286921)) (lf 13503516619794991923246) (lf 125353654517800)) (node (node (lf 2751766537) (lf 123159932829786) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125297862) (lf 936823495189987336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445858999802391134396) (lf 16643981319))))) (node (node (node (node (node (lf 286725) (lf 1143997876691861528) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 126458467762266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 6272559594774731063308) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438225983)) (node (node (lf 614411) (lf 1117004865827602472) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 1130488178797658132) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 6494001592850987663380) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 3556941843) (lf 1117015860944044084) (lf 3556941843) (lf 3556941843)) (node (lf 106115557171377) (lf 138000118349866) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 8191147093527231856678) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (node (lf 114362699792520) (lf 666607516205088776) (lf 114362699792520) (lf 114362699792520)) (lf 17047609550) (lf 1138728))) (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 136354743648356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 909804095509020684) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 385041) (lf 17046683688) (lf 385041) (lf 385041)) (node (lf 12953526425) (lf 16845832214) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 7674755343157132083220) (lf 761941) (lf 761941)) (lf 3522869)) (node (node (lf 10256524826167014998022) (lf 8265042167208377647162) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 138002669437008) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8781541985277836836906) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 2885984291) (lf 9150539933640156676168) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 6125057697579801018376) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056419) (lf 1138740))) (node (node (node (lf 9463472261) (lf 9150593950447406153752) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1130480481410842632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 828753600296828940) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 927828394321723526) (lf 139649520484396) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9224227824150620029098) (lf 1130514567479771162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357382577569822) (lf 738675007189975066) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342661)) (node (node (lf 10268868744) (lf 9371927876426256826426) (lf 10268868744) (lf 10268868744)) (node (lf 13490512067) (lf 1103496271203270726) (lf 13490512067) (lf 13490512067)) (node (lf 8120770601) (lf 122052099637316) (lf 8120770601) (lf 8120770601)) (lf 3539325)) (node (node (lf 55528357437477) (lf 9371900864724097204300) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472298815690) (lf 8191102041038283653128) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8523800679) (lf 1144019866924613643))) (node (node (node (lf 79790579942186610048679940) (lf 123151745187880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 666609718919331852) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 76971720081420) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 14026940553) (lf 1008916274136809524) (lf 14026940553) (lf 14026940553)) (node (lf 140200686117051) (lf 1130534359360454692) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510288977) (lf 1071941381092212762) (lf 6510288977) (lf 6510288977)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 9150485886046581620800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166964745) (lf 6051162634893771505672) (lf 48933166964745) (lf 48933166964745)) (lf 7315693645) (lf 981868290710913048)) (node (node (lf 10847144907794593103878) (lf 9150593983432754987092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 936849886690279432) (lf 7449862223) (lf 7449862223)) (lf 2105595) (lf 15033524320)))) (node (node (node (node (lf 548875) (lf 1008889885857579032) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 666609715228344332) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544365527102)) (node (node (lf 1663115) (lf 119853881704488) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 1130507970007253012) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 828755799856988180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325)) (node (node (lf 46732801155093) (lf 15435874356) (lf 46732801155093) (lf 46732801155093)) (node (lf 1153027620231151792) (lf 1130525563669954602) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307497681061) (lf 909828290939273254) (lf 130307497681061) (lf 130307497681061)) (lf 3342687)) (node (node (lf 122058542669978) (lf 12885770304) (lf 122058542669978) (lf 122058542669978)) (node (lf 58829174317131) (lf 747672307484508168) (lf 58829174317131) (lf 58829174317131)) (lf 958547) (lf 981879286095626284))) (node (node (node (lf 1335443) (lf 8265042148516679974936) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 139653412798566) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 6051225687487578062860) (lf 1794259) (lf 1794259)) (lf 3219847)) (node (node (lf 647199) (lf 9150422824656682041388) (lf 647199) (lf 647199)) (node (lf 136352328261784) (lf 138002668584982) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 84668301131798) (lf 14832853197) (lf 14832853197)) (lf 3522875)) (node (node (lf 1253401) (lf 918836585679126586) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1130512370872401982) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704486) (lf 891809487940780080) (lf 130857387704486) (lf 130857387704486)) (lf 3424633)) (node (node (lf 11208532131) (lf 9150593976835685220424) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 7010501413119470108680) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 981886982677020730))) (node (node (node (lf 11074117765) (lf 10201415704) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1130496974085505032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967005383) (lf 6494019602851450667020) (lf 14967005383) (lf 14967005383)) (lf 3195149)) (node (node (lf 3288473613) (lf 1008908577555300404) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 1130534358689366042) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 747682206444732442) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 1269787) (lf 9371954898024021098554) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 1130517869235929162) (lf 15503777987) (lf 15503777987)) (lf 61030211084331) (lf 3506559)) (node (node (lf 125905692565667) (lf 9150593979034708475980) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464460) (lf 7305676339897124077576) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17181909236) (lf 954875280517398604))) (node (node (node (lf 79791760605869320014209030) (lf 981886979388424232) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91880723694654925561987088) (lf 1130493675819008012) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691792317210304249880) (lf 693635708220522516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244315)) (node (node (lf 1543675923) (lf 13690830900) (lf 1543675923) (lf 1543675923)) (node (lf 12819325087) (lf 138001058676774) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 6494019616045590200356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490133)) (node (node (lf 761877) (lf 8265096213702441074752) (lf 761877) (lf 761877)) (node (lf 44535120437257) (lf 7010393326728413020168) (lf 44535120437257) (lf 44535120437257)) (lf 15906676909) (lf 94560953106443)) (node (node (lf 22542605918217) (lf 14227947604) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 909801896486141960) (lf 16040730831) (lf 16040730831)) (lf 2105581) (lf 1144039659006836836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084387477402337886232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837764100167843978) (lf 126458870415456) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556881) (lf 666609716570521612) (lf 123709085556881) (lf 123709085556881)) (lf 1153061709118554302)) (node (node (lf 112711552868493) (lf 1035951066443415592) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716796102272647188) (lf 1130517865612050452) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 101165002424340) (lf 6510321755) (lf 6510321755)) (lf 3244337)) (node (node (lf 117108257235077) (lf 1144050653250650164) (lf 117108257235077) (lf 117108257235077)) (node (lf 4765294659) (lf 1130512369932877872) (lf 4765294659) (lf 4765294659)) (node (lf 134156258156708) (lf 1071957877524906022) (lf 134156258156708) (lf 134156258156708)) (lf 3359083)) (node (node (lf 794649) (lf 7822338331533634011208) (lf 794649) (lf 794649)) (node (lf 58829979607107) (lf 6125012661583527231496) (lf 58829979607107) (lf 58829979607107)) (lf 1007699) (lf 11543863340))) (node (node (node (lf 872488965) (lf 954846691000483864) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 1144050653250650218) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 7453178237092054122508) (lf 1744981) (lf 1744981)) (lf 3285391)) (node (node (lf 1187975) (lf 9150503889449974857772) (lf 1187975) (lf 1187975)) (node (lf 11585104751532957909018) (lf 1130493676758532122) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008927827197329612) (lf 91265370996758) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3309887)) (node (node (lf 1677910025) (lf 8043735281518988918842) (lf 1677910025) (lf 1677910025)) (node (lf 97926681079912863791333380) (lf 1130525565012131902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121016421) (lf 114361557975108) (lf 8121016421) (lf 8121016421)) (lf 3187075)) (node (node (lf 11476983971) (lf 13422641224) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 6272640657369000624136) (lf 44535388921869) (lf 44535388921869)) (lf 958565) (lf 1035930178205564986))) (node (node (node (lf 188423) (lf 837764092583575592) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1130512367248523272) (lf 3288719399) (lf 3288719399)) (node (lf 1818822) (lf 7453277316283856453644) (lf 1818822) (lf 1818822)) (lf 3244303)) (node (node (lf 5435957257) (lf 954868679756480564) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 1130500274499485732) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 792718202718519322) (lf 14967070879) (lf 14967070879)) (lf 3195211)) (node (node (lf 50031738740763) (lf 12483117114) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453701) (lf 1130534361910591562) (lf 44535120453701) (lf 44535120453701)) (lf 58830516477995) (lf 83572212170776)) (node (node (lf 1026915284114751620) (lf 126457528238156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 828759097586614280) (lf 5436465223) (lf 5436465223)) (lf 1040507) (lf 1117004867103031372))) (node (node (node (lf 7379382255801213173892) (lf 1116994970222805032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 1130507969470382092) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 7010456383720266088468) (lf 51133398212635) (lf 51133398212635)) (lf 3244321)) (node (node (lf 5570256915) (lf 1008922871206674484) (lf 5570256915) (lf 5570256915)) (node (lf 1144019871287689374) (lf 1130514568285077542) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140752589668560) (lf 7453277329477995986980) (lf 140752589668560) (lf 140752589668560)) (lf 3277145)) (node (node (lf 253975) (lf 9150539929242110165056) (lf 253975) (lf 253975)) (node (lf 5973352521) (lf 7674476113383164837896) (lf 5973352521) (lf 5973352521)) (lf 61030076833871) (lf 105562176487464)) (node (node (lf 2751782921) (lf 8412724223781565628506) (lf 2751782921) (lf 2751782921)) (node (lf 14966972615) (lf 8781541966586139164680) (lf 14966972615) (lf 14966972615)) (lf 1941725) (lf 1144040757645852683)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (node (lf 941365585509941392) (lf 747674506507763724) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249067233)) (node (node (lf 7527046280383705464964) (lf 15435874344) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12752191666) (lf 137999715434518) (lf 12752191666) (lf 12752191666)) (node (lf 6510321749) (lf 909808493555908628) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 954846693886673028) (lf 864793390150582330) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5570650179) (lf 1130525564072607792) (lf 5570650179) (lf 5570650179)) (node (lf 6912794663) (lf 8781541983078813581350) (lf 6912794663) (lf 6912794663)) (lf 3309935)) (node (node (lf 6510092313) (lf 9371864833728054919240) (lf 6510092313) (lf 6510092313)) (node (lf 99740291233317385788735498) (lf 693629113969360904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 679987) (lf 116557561364532))) (node (node (node (lf 2483134469) (lf 119856968712216) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 138001460928574) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 828752500785184780) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3383707)) (node (node (lf 1695883) (lf 126455380754476) (lf 1695883) (lf 1695883)) (node (lf 103916399583387) (lf 138001058578458) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451359) (lf 936857579513495574) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 5972893717) (lf 8265123232001670463546) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 16845045828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 1071965575314260038) (lf 6912811049) (lf 6912811049)) (lf 3416479)) (node (node (lf 15235113123) (lf 8043735291414593568844) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 747672309497905160) (lf 121510062301387) (lf 121510062301387)) (lf 2007269) (lf 1144016569262653498))) (node (node (node (lf 1368199) (lf 94565113888808) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1130525561388253192) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 936849886958714892) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 9731940489) (lf 12885426228) (lf 9731940489) (lf 9731940489)) (node (lf 11732417495893935505438) (lf 1130514568150859812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 891797393312874522) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 837756402512576650) (lf 9372062984415078187066) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 48933703852103) (lf 1130534363252768862) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 837753102903230488)) (node (node (lf 1368103) (lf 8265123246295321624660) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 8191147077034557440008) (lf 6375989323) (lf 6375989323)) (lf 2089211) (lf 1117009264881107028))) (node (node (node (lf 1138699) (lf 13422362664) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 1130517865075179532) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357961242) (lf 6272631656766815633428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260711)) (node (node (lf 12013756563) (lf 1008926169741606964) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 1130534359494672422) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 7305676356389798494246) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 4228112411) (lf 9150566950839874437184) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614601) (lf 5682263782215928414216) (lf 114912455614601) (lf 114912455614601)) (lf 13503584176538181550126) (lf 126450682626059)) (node (node (lf 3288670217) (lf 9150593986731289870426) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 666609712141336588) (lf 1712209) (lf 1712209)) (lf 2089087) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 837753097467363352) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 6493920523659648335884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14093884496544902529118)) (node (node (lf 1155211) (lf 14227767336) (lf 1155211) (lf 1155211)) (node (lf 1532083) (lf 1130493676355878932) (lf 1532083) (lf 1532083)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 5704425491) (lf 1144037459110920244) (lf 5704425491) (lf 5704425491)) (node (lf 141300197695665) (lf 1130512369530224682) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 855785095410728998) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244383)) (node (node (lf 12819095707) (lf 9150593972437638709312) (lf 12819095707) (lf 12819095707)) (node (lf 13960290440) (lf 7305577260705321746440) (lf 13960290440) (lf 13960290440)) (lf 139654017630414) (lf 136348770959400))) (node (node (node (lf 1204363) (lf 9150449835259330035736) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786243596) (lf 139653278580836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 936825693675896844) (lf 6107603027) (lf 6107603027)) (lf 1157564758855778496)) (node (node (lf 647185) (lf 11543150636) (lf 647185) (lf 647185)) (node (lf 16711688377) (lf 138001460477974) (lf 16711688377) (lf 16711688377)) (node (lf 761933) (lf 909808494495481876) (lf 761933) (lf 761933)) (lf 3359035)) (node (node (lf 1252013892092182534) (lf 109963645616186) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 15235375299) (lf 138003608961118) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 101166881472560) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 2886000675) (lf 9371900862525073948744) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 6272631650169745866760) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056403) (lf 136348770959412))) (node (node (node (lf 10000343173) (lf 9371954879332323426328) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 137997836271624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154714497172) (lf 747674508521160716) (lf 134154714497172) (lf 134154714497172)) (lf 3293449)) (node (node (lf 1187857) (lf 9372062976718496792620) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 1130517866014703642) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 6272640667264605274138) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 12349284500) (lf 1008908578226700346) (lf 12349284500) (lf 12349284500)) (node (lf 13893181639) (lf 1130517868967493702) (lf 13893181639) (lf 13893181639)) (node (lf 1621351947657871400) (lf 8781560015069509140550) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359103)) (node (node (lf 55528894308389) (lf 8265123241897275113548) (lf 55528894308389) (lf 55528894308389)) (node (lf 990906280989769868) (lf 8781397851398063046664) (lf 990906280989769868) (lf 990906280989769868)) (lf 2039929) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 426024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1130484879725854732) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 1071933684510654476) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 14027202705) (lf 13422362676) (lf 14027202705) (lf 14027202705)) (node (lf 12953575583) (lf 1130496976098770982) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 6494001601647080685604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375445)) (node (node (lf 221205) (lf 7822338327135587500096) (lf 221205) (lf 221205)) (node (lf 4899528713) (lf 6124949611188743929864) (lf 4899528713) (lf 4899528713)) (lf 7315693613) (lf 10201653272)) (node (node (lf 15503515811) (lf 9371954912317672259668) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 101164197281800) (lf 14027448523) (lf 14027448523)) (lf 2056429) (lf 1035953267949748324)))) (node (node (node (node (lf 286739) (lf 83569997676568) (lf 286739) (lf 286739)) (node (lf 837764100167843978) (lf 9372063002007264231514) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 7305577262904345001996) (lf 123709085573321) (lf 123709085573321)) (lf 141304358756543)) (node (node (lf 1155085) (lf 14630469672) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 137998641954836) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 765693306419363860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522861)) (node (node (lf 5704425477) (lf 868404) (lf 5704425477) (lf 5704425477)) (node (lf 1153027620231119024) (lf 1130534359763107882) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134156258156770) (lf 936849888703545382) (lf 134156258156770) (lf 134156258156770)) (lf 3408225)) (node (node (lf 253977) (lf 136352327729216) (lf 253977) (lf 253977)) (node (lf 50032947060803) (lf 74771354271752) (lf 50032947060803) (lf 50032947060803)) (lf 1007735) (lf 1026915282369413164))) (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 9372063008604333998182) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 6272586616372495335436) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 647215) (lf 9150449846254446313516) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 16845045782) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1071941381091704854) (lf 15101305045) (lf 15101305045)) (lf 3162431)) (node (node (lf 1677910037) (lf 112162668904506) (lf 1677910037) (lf 1677910037)) (node (lf 55531042054213) (lf 1130514569895690302) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008761233574) (lf 96762929381424) (lf 127008761233574) (lf 127008761233574)) (lf 3449251)) (node (node (lf 11476967587) (lf 9371954905720602493000) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 7305649318299359805448) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 1008908577555300359))) (node (node (node (lf 11074183301) (lf 1143997876692402200) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1130500272620437512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899888326) (lf 7453250294686092181516) (lf 14899888326) (lf 14899888326)) (lf 3244301)) (node (node (lf 5435957261) (lf 12482723892) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 1130494776941264932) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862815) (lf 8781397861293667696666) (lf 140202833862815) (lf 140202833862815)) (lf 3293511)) (node (node (lf 3959644179) (lf 125356808634426) (lf 3959644179) (lf 3959644179)) (node (lf 15503843527) (lf 138002265997386) (lf 15503843527) (lf 15503843527)) (lf 59930565173291) (lf 3539327)) (node (node (lf 125905692565637) (lf 9371954907919625748556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472298815628) (lf 765686709349597192) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 140754200461496) (lf 981896878281670732))) (node (node (node (lf 110511187370117) (lf 1008908577555300392) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215841098488869093392) (lf 1130494775330652172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601361141784) (lf 81369766215700) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326235)) (node (node (lf 1812111379) (lf 1117004865827602484) (lf 1812111379) (lf 1812111379)) (node (lf 17114325179) (lf 1130507971215212582) (lf 17114325179) (lf 17114325179)) (node (lf 123709958095056) (lf 828759099465662500) (lf 123709958095056) (lf 123709958095056)) (lf 3539285)) (node (node (lf 1279072873453092876) (lf 8486457142587358347328) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5973286981) (lf 630578719186059272) (lf 5973286981) (lf 5973286981)) (lf 15906480301) (lf 94567328481320)) (node (node (lf 2751782949) (lf 136353669906516) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 936823494653018120) (lf 13893198023) (lf 13893198023)) (lf 2105565) (lf 15435874315)))) (node (node (node (node (lf 1106053) (lf 7822257240352062128152) (lf 1106053) (lf 1106053)) (node (lf 102266058326154) (lf 15033253984) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085524113) (lf 8191020978444014092300) (lf 123709085524113) (lf 123709085524113)) (lf 1153061709118423230)) (node (node (lf 112711552835717) (lf 15033172008) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 1130525562193559572) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 909828289731313684) (lf 6241869909) (lf 6241869909)) (lf 3260721)) (node (node (lf 83572884127876) (lf 7822284280641524072506) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033730115) (lf 1130514568956166192) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7453376409769309945894) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 532497) (lf 8265060189303468556360) (lf 532497) (lf 532497)) (node (lf 99739700883462732043010058) (lf 6272586614173472079880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007667) (lf 1116987274916986924))) (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 139654620758136) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 693631314334793740) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 1302673) (lf 8486484153190006341676) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957843482) (lf 1130494776270176282) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 111055641018390) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 5972893719) (lf 8265096210403906191418) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 1130534361105285182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040425) (lf 12348751940) (lf 6913040425) (lf 6913040425)) (lf 3219847)) (node (node (lf 12013854883) (lf 136352864600136) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 6494001586253917896712) (lf 42336231399437) (lf 42336231399437)) (lf 958549) (lf 102263910383674))) (node (node (node (lf 319495) (lf 981879282806915112) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1130514566271811592) (lf 4228259887) (lf 4228259887)) (node (lf 14899888326) (lf 792710506137124876) (lf 14899888326) (lf 14899888326)) (lf 3260687)) (node (node (lf 401425) (lf 981890277923356724) (lf 401425) (lf 401425)) (node (lf 69823350956091) (lf 138001058660388) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587343) (lf 8781442897289941483546) (lf 17114587343) (lf 17114587343)) (lf 3293515)) (node (node (lf 85232590957989897410068490) (lf 1144016568390074426) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 1130525566220091472) (lf 48933166964805) (lf 48933166964805)) (lf 109412288176133265261609034) (lf 774702708119928856)) (node (node (lf 125355399856260) (lf 13691076684) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 7010555456314998652936) (lf 6376005711) (lf 6376005711)) (lf 1007723) (lf 981901276328181844))) (node (node (node (lf 900799099506311300) (lf 981890277923356712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995944592) (lf 1130512367516958732) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 7453178241490100633620) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 10403094675) (lf 14227767348) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1130517866820010022) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 8781442902787499622436) (lf 140752589652176) (lf 140752589652176)) (lf 3342681)) (node (node (lf 516127) (lf 9371900858127027437632) (lf 516127) (lf 516127)) (node (lf 48933703852041) (lf 630578720528236552) (lf 48933703852041) (lf 48933703852041)) (lf 69826438324303) (lf 105562444922920)) (node (node (lf 26940786647049) (lf 8486511200076538052698) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 7674755336560062316552) (lf 16040714439) (lf 16040714439)) (lf 1941693) (lf 1144040758518464614)))) (node (node (node (node (lf 1597573) (lf 9150422813661565763608) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 9372063005305799114848) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 765688905285681164) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249067201)) (node (node (lf 918828891648401546) (lf 868392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12349489318) (lf 137999849668630) (lf 12349489318) (lf 12349489318)) (node (lf 6510321741) (lf 936830091722784788) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 116558232961156) (lf 105565599039546) (lf 116558232961156) (lf 116558232961156)) (node (lf 6644392003) (lf 1130534360165761072) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780423) (lf 8781559997477323096102) (lf 65428391780423) (lf 65428391780423)) (lf 3342703)) (node (node (lf 10625756967207314849808) (lf 8265096218100487585864) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 120410416455883) (lf 7305604282303086018568) (lf 120410416455883) (lf 120410416455883)) (lf 111830139851395718072385586) (lf 123154631229492))) (node (node (node (lf 4630618117) (lf 8412724187497681911832) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 138001997799494) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726246480931749908) (lf 738667310608580620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 1302663) (lf 11543593004) (lf 1302663) (lf 1302663)) (node (lf 105015911276715) (lf 1130507970409906202) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 108857557303318) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178821)) (node (node (lf 48929945329673) (lf 8486484160886587736122) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736542807803314182) (lf 138003608223812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121000009) (lf 936859785516154954) (lf 8121000009) (lf 8121000009)) (lf 3441021)) (node (node (lf 8338730055520019054755) (lf 8265096220299510841420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7305658325498614562824) (lf 114912724082829) (lf 114912724082829)) (lf 2007253) (lf 1026926277485690944))) (node (node (node (lf 1630343) (lf 11543085096) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1130534357481406472) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 101164465717260) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 11879456909) (lf 1116998268757737524) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719620923834398) (lf 1130517866685792292) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690018385) (lf 7674737332057157451802) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 7822320312737077985344) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436416071) (lf 5460866824533992112136) (lf 5436416071) (lf 5436416071)) (lf 7315742821) (lf 918817895927611416)) (node (node (lf 10846892702916925472774) (lf 9150566961834990714964) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731147) (lf 8781442887394336833544) (lf 7449731147) (lf 7449731147)) (lf 2056411) (lf 119856096428122))) (node (node (node (lf 106507) (lf 1117002666804314152) (lf 106507) (lf 106507)) (node (lf 12886352016) (lf 1130525561656688652) (lf 12886352016) (lf 12886352016)) (node (lf 104576584825608357357895706) (lf 6493992585651732906004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863)) (node (node (lf 14161240211) (lf 14630469684) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 1130500274902138922) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 8781415882289246978086) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 6375596059) (lf 8412724209487914467392) (lf 6375596059) (lf 6375596059)) (node (lf 13960290502) (lf 6124985639985762959368) (lf 13960290502) (lf 13960290502)) (lf 139654017630414) (lf 126453166161960)) (node (node (lf 1400875) (lf 9371954915616207143002) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 5682263784414951669772) (lf 53331750395977) (lf 53331750395977)) (lf 69826975227999) (lf 17046790270))))))
set_option maxRecDepth 524288 in
private def p25562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0b8818b030e3784041825f150e382414d8daf1c23011404c48a7838e229a543c05d15aa2a7455a8ae301ae0f946f4812d025e04d45438a4b009601ca704c76b010e2ca46f0825f0106061c0c58171016e17ac2f382490bbe382455d8aa3163a0f947078a4f008a02747088de901b22c641df8b170aa611dc4464de980aa37a2708c05d025a01ca707c0550072034409a80651c1b02c46e0cdc10c7d38263b58087165237840c5817104360a6c06b825f0106382434886290ca2382e5528b2700aa0f940584e0984be09ba6f0c29b1601375e00e8dc98bd6179c0438b2904920a6c6d180989b7f2b5c6d7cb1103ee29426d1c5eb0bca17842ee80b71b5d2ca62f081b5042d1dae6d181608c6b069404183bf16822d540218317002905865948ae515fa07bc6e48b2915ca2bf40d180571bae021c6df81610bc217746f08b1f045a2c3c041825b0c6a382417a830103be19ec393876b0caa03141e880b09c1305846eb822d161e096c041805703162d746da8e078162381632a8e038c6219ec6e3463595fa05846eb8de1163e08b4587825b16522b940d18dbf01a2297c0228e03030e2acc56680f100b6015c0ef867d00e618d409686630245380e2f085dd0b52380617a8dff86020a7a6f0cb2915ca2bf40d18dd7010e05842f585e70bc2099c1248217005a377c56680811bc2035c6ed4de18bc2375c0438217004636fc1e88db5018a062c5ae4ddb84aa015c6de80b09653375c6df8161046608ec0268b0f163e020c1298b29017e05c40c5818716ba2acc5668db500aa035c05886550c6219ec6d18afd1b8e07c452f8073025a3782594cdd702c208ec2f585e50bc2177459482f505360c42594cb291bb6297a3c6c78d0cf12ca66eb8dcd159a01346df8b2900b601cc0a18167153137f60bd81229bf718a432e81249bb72bf46eb816104762c7c0f88233161e069c1298ddb156536061368d8103bd37e639a86789beb016c0394dd79502375c0c38df49baf05846f985e10bba375c17a4df78e6e19aa6fac169159937ce2f585e70bc209341288df1811637c26dfc1610bd6179c2f085dd016602dc17a82751b7e09341288df1835e085a6dfc1610bc202dc2ee82f504ea2c7c17b80b9016608642f585e50bbe025407080dd074e2d641888a5f16aa372414d8053010a2bf412a81f11b7d37be39a86c69bdb02c432a8deb8c621b2c19d416182c22ca26f0c0f100aa37926decdbd0cb137666e086729b7336e40b4808715011dae2d4805d053d05862f085dd02c22c7c18082f5016e09da0b0cdd5161e1dac10d8ae5043a2a04026808704a617842ef8dc91bc2297c04c80b702c20a6c5668ab315fa03c40d38dd89bd303c46f3c0b11bcb19546f1c6310cc204926f0c04d010e037404c4ddf830e369a6eec04d0131376e02b81df0cf218a431f80d31b92376409a800300c9376602b813503e2048c0ef8dbb8cc61c6c33e4dad8246019442bc65d0f1b1cd431f476b8f1a2ca41808b1f0ed636b40e98ae503d60a6c57e478d8f1a17842ee82f48f1b215c2ef878d016e061c6dd4dd786022ca26eac5e11ba7022c1094dd1877e0e9a6b8c08d1ae136f60ef885d8c6e19fa42bc5df0b4e21723b5c5df0b4e215c3b5885d8316061c5ae8acd08ee2d5442acd8508ad1dae2f085dd0ed60bd23b6c04500e51dae59482f710ba178442a876f03b62c3c101876b0eda177c42b8dc90bba0c0458f8dbf01ae2d646e283d11b6a0e4c6de8b5d16aa136c20a83a69b9f19fc05886370cb1076e2f0821283a7074c00e81da9b9b17842ef8dcb811205826e4c1751565371e0d381de9b8b09b46e1c0b10d22370639a86509b7f177c06d826d0d2218a432880b107a60f546d94dbd8bc2177c6dc8161159936ee5668db982ce05a454c8a811b6f012c04c4db58bbe0f841ee8db3969636145aa4db18b4e114203cc05b00f136be18882f49b5b179c2d285a10a1d36ae00f803103a118f63a3863d0e731ce42f14da98bd2169c2d084429b4f17842ef8da5811205926d1c29b165136862d384529b3f0a94144829c9b2b16fc25984428e633654353463b836e06e42d845cd8b7617322e5c43b0dda172c31d87309b3b17046cc469d8e7a1a722e7c5bb0c460a9c2e74d9b836600ca6ccc5d50c15365e3a38d958e921a6a6b9c2930d3f178c6b9869e9b2716cc2e547258e4a167a375c72f0dd518562ee86149b23013c0ea4d8f8dce1be63a486f89b1b1cbc34f4423837a084220cc4190172108a697c5bd0a1e17d42214c6598ca08846974d8b9afe022c0d78210841f06bc118820e9b13016c07180729b0f03e408b4d61864235826c2c08d07de0c841d54d8384de360633c87350d210b262f082cf059135fe2f082c88d5f1cd43574d7d8bba187c6bdc2d10bf535e63668d778e36198a6bac0bd018200ca6b9c72f0e7d06ce0d881b30b6135c61f883aa9adf230c16789589adb0fe40624d6b8b561142382c7350e0935a625883ce915f22bc16789209acf16ec2e74d6580b6038c03b4d638e6a1b6a6b0c08d07de0e8a6afc5e50bd213da275c4eb09d217ea6aeca5708ee29726acc3e91ab1356e02d83e906fa0d426acc37d0841355e24c85d90722158423dc47b0bc61be46aac7490e71354e2f1868d0e421d026a8c49508f9105e20784170189353e3948d4d8e921d1a6a5c0ff02bd) (q (ReplayFast.packedGroup 6 0x38fe2ee8e2987f216126f9c3ed0189377e129825515cd2a2e02a8b0d1516060c09548c5808e23126edc3e107ba396a6dbc52908ad31962ee858495c302dc05d8db69497292c533816714d5292e0b58169150920062dc8800918b016c2ee8073112b02e42c248058bba1602400c2831cb11d4e0ba817315351a0e0ba8aa08c8714cc6c28e428c63048c07880ed150918b639a86828c53190c7278a708aeb15d43b58e250c6218b402b80d704b2021405886510c521a4436d8da100b6035c712876b04b229442f385e10bba16942d0875300e602dc06e82f51be614b428782f71baa231413981d30c8607ac53647539c4a29443b5801b1bbe20043a985a506fa14b4563851b1c7d20060228df30092035c528876b0b4a1d4c1a98407080614b427283af118a31945704753803e016c52885a500f602e429683508c5b15d43b58e2514a21d4c31683fd0bbe36142d2852d1abe2d3c0f9851b09ca22523a9c05b14a21dac2f485e70bbe169429987531002201404683ab074e007c1e780dd00e520165558d55109604dc5a7480180b617a42f385df017202f4039801f008a01246f983cf0752395c462475394a21694299805b0ed6177c07280730032007c02280491be6231472b83e7075518c62d383d907be114c316c05b0bbe36145a680e506fa01ea2bac76b1c4a15d431683df07c63952316c76b1c4a15d452380d700ae09645288753149a020c05886530caa18b431886850cf6200412c88051496295c2a9884d026e296a525c5df0b4a0e246c28e550a6614847144805834e020c2ef85a5040e154c52b8d850a662312400c1a70106015c12c8219040e154c7348e548ea717840458213042e37cc119802d0342292c6ef8ddb010229222bac0d70bc207c42ba808b0426085c6f98023005a00c46ef88011cda02043a98135153520062ef83d107b20f7c1f283ab169a2d44070818b018915d60f880d700ae17747388e6f07a20f641ef83e31ce615d4314863f1cea2aac09a88050aee200273ac5df1b0a394c5548035026a0192739c5df161236145834e7181061d4c09a8aa09cdf07c406b805704b2177405886510caa18a4318863f0cf6381c550813500ca201440080050ae60782703c05704b2381a736c08b0bc2085c0d08dda9cd7069c734c52103c9399e393867a9ccb03c470e4e6395422a245268e618262048a72bce5715b9292e0f581f11495190e110821d15a115e639386428aeb015c12c85dd0ca219e405883df07c639540f88e2d0aea15e44504e558bbe295c6c28a549c4b294471280d7153e39540b8817b1b9a2ada712c5e100fa02040418ab715ce061c7124e5594a22a7c72a876b1cba096470e4e5f80aa049272ec5df07be0f8c72dcaf51b0a2bca70ec0551c39395607580f11ca93966148873105691a9e3a486a69caf086410d8dd5161139566ef8ab69ca7177c0468d85074e29dc1df8b468d271a14349826e9ca3146c5144e4f843629b26aacaf50a422d0a326c7370c991c8e6e1826e8b3f167c2f18d550e4518f631e860a9c9b16cc31e8d9c9c9703846ee4e4981621954318867b03c5391e39b86849c8b015c7164e298bc238a45144e4395ea295c71680d31b05390632887350c9538460438e109c7f17842ef8a0502a6254a71ec0350c6e01a40f0863f002618a4363833c9ba30f9c6e84e3b87be0f8c5a14e398da218e605886390cb518de33c867f0c5218dc31f86cf1b5d38de32a80b094b3296412c85e10bbe35d455c8b07149a0f8c502895302aa38d605886510caa18a4318863f0d9636be6d780689c671c9c3654e318cfe1c2c3674e2f810609642f085df1c5e0f645148a0512a6080413786910c52194433c80b11c5a055455b4e2f95ee2d1c71683e30cfe18dc36783409c5b069c0f04e2b8a42389a6e8c0870bbe3742714c20112a5389e18c83429c4b369c711c02d042d388602b85e103be371c0d0821715fd382e2ef83df07c62c4658b8d85162923162ee88bd117e15cc4624a879b0a2d22528ca871be6375414d8a5116012a2e07580f11bbe2ae2528c76b053601742f585e50bc217740418b1106220bd405b81710316061c5528e0b14a204b40978073008e2a2a6f2c89f040221ca6d1c0650006048a349c7370d252c4614d8b1095af02341f380c4950f0a6c543876b1b462b5c0b8818b030e379270fce150161386e39386609bcb021c5948d7516223794026805d00e604b4705c259154a2af402a80f101ae048c7058e158cc21c9c32a4de59aea2a94528ca5100aa09640698abd1c1604d40788de495af368c54381ad009a021c594805d0ed617842ee82f5018a0bdc6e68ad7043235d40f48e1516220f4402e85a50a560fa41a48077154a015470d4e1d8162195431886610255386e12c8a591c3302c432c8e1784e21a6631b86989c2b2a940bd8abc9baf05ec0bf8ab09b5f001c19e4d758102020c55c4a5981b6034c52c4ad7835a01340e84a87810e2ca402e876b0bd6179c2f085dd0b52169c1248dd7150e0bd417b829b1b4603146e68daf1c12040456b8b01154a2c4455e825f02f602041e885a70b4a01546e280db01a62c94528804507ce0fa41948d749c272aec0bd8aa29b932ae40bd8aa095af2c446e48ad69c13021c6db4dc984362c026dfc7350cb936be14d8dc9008a36fa543c5eb0bce021c59482490ed6) (ReplayFast.packedGroup 6 0x17742f08e191322247c4c68577152e2cda738c0c305f22cdc75583d907be0f8c7384eab85f2077455f8e99118a35d40b88053016219543938aa70cc23aa609a883a9c7738ec5a583db16a93a9e32880b091570be415888aa9d4b3a4c12b8b029d4735d455c81a71b9d3a86158893c9d3f3a7c131826515dd3a7e57e8261166d2a1e5438b509d3b08641374e958c7e3a52170c2b105c13a6e2a989409d333a646d84dcf9b9e078274cc5a903160a8a74bc55316053a561a8835300d13a4610c82049bf7014c0f6803900c9378e0618c649bb715e434a4db580a6019c6fd863e9ac72cac42ac371166519b66f1866c903704d406881f104aa368a344cb0f109e2b920eec0bb0bbe17840c481dd0d122bec6ed8ae7042e00b40b146898312030c2ee88c51d22206c6da86889037177c2d38083010a21545844689918a06240c3817100a63a5458180d10d12206c0584689918a030c2ee85a704ca1a24587481b9036358a74acd63026a03446b1818702e2030c05f80bb00a6177c2f08163005a00bc07583ab0246198c38d86570d9a02c412e825f03d22cbc59b85170a52389c5964e9384ba094c5894e91918a358c0c4818702e2014c59a8b0d01a2020c12e8e910162206e32a87270cc2206a748c1890186177c2ee8e8f16a236145a483e30b0a2d72747c0c30bba0f6c1ef8b4916ba3a2e29485889bb707746ed818715de03440a6844502e2030c02985dd0106097405886550e4e1b2c7458af50aa6161457e4e8d80a600ec1b980669d1707746ed80c30176014c2ef8d8507562bcc1898e8786762bc61ad8af09bb7177c6ed4db587ca16146da4e8384ca2c3a72dc2f904e536be29481fb15b5358e0c48ab11ac6061c55381dd153e2314550825d01a205c402980830162195c38d86b30caa1c9c36586510e6a18fc7418daf1566181416f82f91cb62a8a742c51703d136be06180530bba1624294851715520d9c6d74e839d0607f45514e8383122ac46b18187154e077454f88c515420974068817100a6020c05886570e361acc06185dd1cb63a1273fc4e3080d396e0b880b70c0a0b7c6d6c2f704fd07760c385a903ba0a8a6d1c0530c8e1c2c33f81df001e00146d6464780a6191c3328da29caf0f946da4df180a604d4094481b82e202ec02985df0bc204d440d81229bb302c46ec819e9b6f0bdc10c82769ac7177c1ee83e1155636145544ad587ba02c2345c70b0d152b262f08ad51be22bfa54bca971599213e0d7884e952f0ac458746c38e4e1b0a368c6b70da12a16180827e9493021c2f0822d0425286632980b0928f02c42038d630ca1236e57f82b1162523160458b28909f17840458229042921362bc864e907703c4091483585620812407c08304091aa616b82fa888b063c03084451cb60512222c18f0112177c2f08445027604d472b8a828d1336dc2c44445831e1a240c4818702e2111417b85df0bba213c41d880f0d522a9c55884b90c0a21047438ab28d5317840c780890bbe1aa440dc0eb02c51aa606885df107617842ee884f00a6063c04485e90b42169c091865d0e6a19cc0cf84b902c603dc41a8a968d1337340c746318e96182e39e86a88aeb386c33a4445913e11144a388230aea0bec0fb8e8d101d15d62ef883b0bc2206c2ee884f0bd2174c2f286b90d761cf435e86a90e9e0ad42c9860b096e12e42788840888b0184523418f913e17ac2f28689157618c40c78a4903e22af455b829b157e0c3454d8135128d063e31886891576111454285eb0bca23144268193031e26342ba830c8c6311145428689025a2aec54d875300aa04a432e87350c7e236c5248ac90c6200ec56048db82862af2344c445150a17a42ef85a90bba17942d3868900b6011c071807700e6050c14e88db05ce39fc5658453068e0df4740468994921a2473b86890b522a6c14e82a5026a21324a3c5dd0bc23a3a344c68911b717742f085a71d060bd2344cabf04fe2b242f485dd0bca17840738ac709ee13944a38a1905ae260a318c0d300ce0dc456044458ea6111455d8103157a3a2c1528a4b1bba2ad406f8087025a236c55f8e7915362ca413b80550c622ae46ba82190cc609740d2871b0d11236e2228abb02062af474582a51496377455a80df025a0a6c55b8a9b04ee015c0d18631043208b43318ab91aea1c6c12d86898d12081a222c5e902063a2c55e82a5113e16842d3844511b60be455f829b03e62ada46dc8db022225c26eec08701be08ec6ee46398c721b92746c5d30bba1784427881b10460b5c4004e8b9d1a3a2a747c84f10360b5c4114e8d820617a42d085a7106b111441a4e8b901e2a6c0998ac8906b042408888349d13136c1fa84529b83178c395873d0e752abe2d3844e94b702c46e08066948f296c09b8141148d296e557813514b53a1e2f485dd0bca393c2794e858b0a2aca2e5c5b3084e118c24b85ca9d07062c2284e8189ee136a712ce2515d11bee39e86fa9cff169c25b84508e5b1cbc39646e98e7a1ba273ec5b905060a4a73dc3ab165d39e62d482a29cef0c0455e457f9c5a145c2bf4e7585060a42738ce53165d39be59783df166d076e04481da9cd3068410a4e5b8112177c2f08e569cb302242ef85e1006e2a3472bc0f702c539562ee8e4f87da16123a3c7490e8e3672721cab90aa62b126aecd5d149112f60aa84bd1595))) (q (q (ReplayFast.packedGroup 6 0x14c2ef80b10ca2194c39a87370c7e19ac34286d515c236bc6c28db301e2055c1588b2f1ac604d41ce800700cd36ce5538aab072a0e726d7cb2d0562383a6d6cde301863a640a7818d031618d44628a691b65063674c88c5031a378c061814f0c6a1dac12f8de0831b378c74c814f1b5a07740c6829b0ed6077474c88c51aea05c402980b10ca61cdc36a838b0bbe36bc6dc8d851c320044078839d155538660ee8e191d3136e60a78b209b5f3a64572c8c516012b8659b8db9056208640ab800f0409196e32d80b09487126c15885d30bba17842a9847708f20e544ab820904160e6452186011d612a76558847715552a0655983df155519b607881350cd9198e4628b071d1629a231ac63504ba097c5968e8b166d18d64628b03160e3a2c741438b8cc6378c74c88c5029e29a4057815102a637940ee8d7502e2030c05b805302ce05a41c583d907be394c5558a9314f237745708add0432069410286870e4e1984761438b82d202bc0a881530bc22a3c6dc8a8107a60e4c1c5821904762d64496820915ca18d434387270c5d29a673983df161d198e331818b1d3223146d78a6915073a0c7684a6983ba3a644628d7502e2014c05886530caa1cdc39386850cc205440a98de503ba3a644628d7502e2059c0b48ec3150629a46ee8a9c9c1f059c0b48a9114ee37745708e9115b536ce0ee8e99118a35d40b880530162195439386611d7d36be0a78de503ba3a644628d7502e2030c2ee85891d162aa45838b2d02d2097453b8ddd1b5e383c56d4663829e077474c88c51aea05c402986631b5a06346d9876b04be02c432a87270cc239c47548ab09ce33a64462814f0cc607740c68db30ed6097c6d68d7502e2177c23b8e8f1b0a39c45554e8f829e077474c88c51aea05c45548e71826a37a26d9ce9903ba063414d814f01863a2c5904dad8186177c6328e5716923a3c7384a8f8bbe36ca41dc5df165a2cd46c28477165d198e73984771619053e0ee8e99118a35d40b880531bc63ae40a78acd15722a3c12f80b0829f20ec6f18e99118a177c2f0814f0cc6250475d818b16062cdc7668553165d198e75c8de302a236b40c586631d953b46581825f166d198e74c88c503ba05c406180bb00a6177c0c6876b04be2a8458684771d862c2433183ab0e360c4c3668b0586760d6c5824ecd83ba3a644628d751d7205c4029883b1bc62cdc581825f0162030c05f80bb0bbe3a161d58e851655053e0a78dad03163aea765cdad1d320a6c75c81dd1c3323146ba817100a602c432a87270cc23b0c5524dad90763ae46f18de503ba3a644628d7502e2014c5818b3704be059c0b480b1151a29d43298ddd15c21cdc56c82190c561a1470c4ad18c0a131241dce991bc607744628d751d7205c40298e83016220ec547ceb91bc63a640ee80c3017e02ec2ef8ec907563a145604a89875a0e9a41dc1dd1d3223146ba8eb902e2014c6f18e830162194c39b866b1bca02dc05f8dad10762a241588ecb02ae03bc5474a8982ce2a2241dcdad03ba3a644628d751d7205c40298de31d0602c432987370d0a19ac41d82b102ae003c10282191d9920ee41d81dd1d3223146ba8eb902e2014c6f18e830162194439a86db0c7e379405b80bb16160d840b48a711bba012c04d8ad1075a00e4200819500cd36b674c88c503ba35d46f18e831d7205c402980b102a6379432b871b0d6636b254ecaa114d22a745708e91834a3a42761c053026a04926d6ce99118a3a0c0b880b71b5920ee0ee8e99118a35d475c817100a6378c74180b10caa1c9c3308ec31bc620ec76482b103ba3a644628d751d7205c40298e830162195c38d86b31bca02dc4628e831b5b36b416e4ecf816e09ea766c1dd1d3223146ba8eb902e2014c6f18e830162195c38d86b31bca02dc13b82f705b93b2e02980b10cae1c6c35986550e4e1b2c32987370d0a0d6c18a833d0a2e07a40d08db7840a36dc16e4ec99d3223140ee8ec7888a3b167218acc873b154c1ce4ec383ba3a644628ab902e23b060298ebf9d522a82741c25d1d0520ee75c8de303ba3a644628d7502e2030c05f80bb00a6177c1d58dd110762c3c58282651d0a02c275ec4b71d770ce45574e858caa1c9c36583130062014c1ad8e85067920ee0ee883b14d205a454d483b83ba3a644628d751d7205c4029825d0162195439386610ca21cd431f813510762b0401d835b00cd3ae66f1833903ba0f8c1ea8e3b159a3ade5ac8dd102d22a0275ac4e3128d3ace14d8b269d5f15e436f4de59d3207740b880c300a617746f28abb1d5e2c4c0c58a5115462c742c48e8b026a03c428b8b1506ce0f840928d7906813abe6f280c30bba3abc7058585163d3ac60d581a90ad2167a745c5dd1d150e5612e82b10022004c0ab839504153abe0ee8e99118a35d46f28aff04ba05c402980b10caa1c9c33081dd1bca2aec0b880531d522a8a756c1fd06ce38d60298e349d5702c432b871b0d660b7273dc35b168139967328aa09ce336145a84e199d32231458181dd1aea030c05d80530bbe00e40d28015040e0c4c2a98e7a9bcb17942f58e99018617742c28a51061a23140ee85df0bc238646f2897b123e263410081531571379646285e105f209ac6f28b029c333a6446280c30bba16145288ea50bca17ac18681dd02e2014c70c82f91ce205a455f4e199aea) (ReplayFast.packedGroup 6 0x1c9c330818d08f2319423dc053156603c4092813916b511e61fa83f916950c6e56e825d010205f402980b10caa1c9c36586530e6e1b54342866b0562063425b85d315e206a4520847906360cea23cc365169d0c6e342808100260c6c105849b0a9a11ea0d5c0b904f506a6158825d02fa02042e985dd0bc211e423a83950aa60e6410587b70412255c1d68569034a06ac0d482190c0202442cf8a39147601340504af99aaa254a578c18d0bba2bc47148b5495e32b7412e808102fa014c05886550e4e1b2c32987370d0a19ac0c6839515e2014c2ee8af906760d0c1b285170b122d6a57cc3eb07f22d62578c05315e12b760be818d0102177c2f08add011a0fc41d5803115f2085c1c48e7307aa2c2c6e88b1b82d229c257cc5df07e202341d580310bc2085c2ef83f1011a0eac189838900a639cc57c86cb0e4e19540588db31d052b760be818d029e38fc6eb8add07c638ec1ef8a6900be022c5948a811cba206c53b8b1695bb375c132817d0102014c05886550e4e198456e88c51d7d2c16462831915f3014c5824af186c20cea56ecdd704ca05f470c838f02fa0994040805301621954393866115ba2a7e0298a9f01e2049409c8af895bb022c13280530162195439386610ca21cd434885e1154607c456e8e9d04292b7632a87270cf6014c7714aa380a62c6c5518139025129b604080530162195439386cb063229b47434adb8116194439a863f00a6178410b81af159e00e40fb8af100d129b618c80530162195439386cb1dd10e3e045808100a602c40c6814f0bc2213c5248213042e086401181a114da29dc1c78b4294ef17a42ef85dd0bca0fd426d80c501ce13da1c7c6530e6e18ac32887350c9602040298adb14ee00e41c74a6d8102014c05886530e6e18ac536803915ba2bd418c8ede95bb014c29081ed1b9d29b632987370c5602040298add14da0c6401a8ede9c330994040817d1cc9381e0298e2a9baf063471f82d50b522c3c59fc08b16520a8a571c3191cf6014c19d46898caa1c9c33d8b0f01162ca457e82d51d3e014c34481ed0346077a570c1f11b452a7672a8b4c9487095c1308ae8897b014c2f08af3160e2c54045821703e206840f041dd9caa2b820c6c5df1c322a7425e8d85169206340ee88a1166a375c438cb5d10e2097c1f1808100a6069c57185211486373a450c1dd010205f415888a083bb032406a81dc91432d7412f88a10bbe36145a483e3167e256e2ee85e112b615cc4aa4b3f80a602c432a87270d960cf418a8b3e964f0ea41d68402831b386454e8b5d0bbe12f46c28b4907c62c3433f818d0979290e0f88b1c9143177c6c28b4906b62cfa25ec0d11c322a745ae8b5107be290c59a867f161a154c25e88719d662bea25ece19153a2d7433f8b0d010205342ee85e115c62c740f888a11c0e12f44384ae3829e17742f08b2705e919fe04080530bc2022c5948afb042e098c0d081af15c607b40ef867f0e1619640b980b09487386454e8b5d07be0204029817d04ca02c432987370cd61a1436a8ee1118a290c5864ee19c322a745ae83df010205f402982650162194c39b868515f63b8458685530562069c1054ee1953a2bec70c8b5d07be02040be805304ca02c47708b1d03e23b9a774c52106853b9e04582651dcb02c432a87270cf617843918219042a3b8e0d081de9dc3022c32987370c56194439a864b153a020402985e11492084c10b8a7f0432068401a838f9da20e3c76fc15100293b6e10e8eda9dbb02c432887350db6195439386cb011a177c1b08403075a0cec18983a89db72a247684ed9965a0bd41808b209daf053c2ee85e11da72bbc76982f49b7302342ef8db89dab037c1e74db987ce039c6dc83aa9da70c045764b378ed62cda545c66115162a8254ec5df153a3614557418d811a053c2f080c701a6032406a818d042e008c06283e71632292453e4ed1806a024a6dec4dd09852a7670c847716aa395c0bf808100a636f4584825f01a22a7274ac0b904fd36f670c847716aa395c0bf80811da236f474a4ed181a6032458b8a4914f12a7605886550e4e198454e4e9580a617840458b29042e2bd40118031034206bc1318add016207b401c86511b9e1cd428b8e951aa93b3614d8b229d97014c6e381f116460c0458b4dbd817a386423b8b551cae05fc04080530bc22ca410b8af5034206bc1318add016207b46de4ec98af21a1a761c0d307b63ab2758c3d300a60c647584eb980a63ac61b0833c9d33371c7478636964f0c045934a9d9d522a72748c0b10caa1c9c365833d1d1f145c2c0466d8cda02c2738c6db080538662ee85851c1f169c1fb84569b5f17840458217004636ba6f2c21d115536be2f585e70bc2022c1098217018a06bc6d74de380a60d841a04db9804a03126d9c3f318c936be07082509b5b178404582170062177c1f983aa95c3014c2f08b09169a03440458b29042e0d8457a81af04c22b7405881ed007219b632a857900d1077653f8dd116ad06365868a71161611dc6e88b08829f034474c81dd0186177c0a7818d158636147458ec887170ac40ab418d9bc606340c5838b029e077474c88c51aea05c406180530bbe36b45708d631b0a2a0473780f1056219b40ab4d63969638ec1ec81691ca52b866d68de301863a640a7818d031618d41c58de503ba23146ba8171016e)) (q (ReplayFast.packedGroup 6 0x49404080530bbe174c2ee85e10162194c39b86d50d1228f45818b2d166e36141fa8b2f166a0ace2a98a47128228241cd831d063e0acc2ff83b10766167a344cd55118a0b6c541808100a602c432b871b0e121acc09285df0bc21a245688d630562250a6b1cb0d07ea2c1a359c6b3164705f40bd8aa68d67355446282db15060494040805301623af432987370daa1acc59a8b3707e22cbc18c8a468d67355446282db1506020402980b10cae1c6c35986530e6e1a143358ebd0172049459182b102ae003c6db4b23918a2c341f88b058caa1c9c36588c5160a2c2216dcd55118a049404080530bbe174c2ee85e107f20fcc1fb8d5f05b62cb451f8b0716922d0c158825d1282251405885510aaa180c32987370cd61a1436a8157072a2c8c1cb4d5f82fa05fc59a420387fa17a42f284e309e6080a16dc3f307f20ff46aa88c5024a020402985e90bca13cc6af80b10406138c59a825d1619080e2ef85dd0bc224f44ff89f904060b6c5814d5f8bba055674786550e4e1b2c32987370cd63ac475c8155165d35560a785a90bba17847008e78969f161459b467f8cfe2c3259ec25b1b8d2cee2ef808b1d2e1f7a599c3d11ac52c960738adc9647129c07a80f30b3d2be63648af18e6e1b5256ec08b01892a7604683a68ce7014c1b086729503177c1eb83d3150d29b602980b10ca21cd431f8069000a373a52cc3b10b3d291e1ce839716060ed45248a748d13194c39b86850cd605f40408a8f0d120e5432987370daa0f440928081151e0e5c1d78b4094830ff42f285e909e604942ef85e116ba1a2451dc4e31d4119ce19c833b06820c4c18c89331aaa2d520eece8f1d61063602986530caa1cdc393866b0d960cec0aac17d024a0204008831902ae0ac40ee412581a206343398a41024a38fc5284125948219cc4628a3302aa04942ef8b2d162636147458ea51cde28ea520c6730bbe06342ee814f02aa136c03085e114820a6c6af80e7148e052c0d481530eb929060aa8a330ce631940a785df031a177426d8025024a39bc52c46738bbe06342ee814f02aa136c26e814d00c229b42b88a41153a19746d08d850ea6291c71286731c16206c54046738102014c05886510e6a19cc0a785dd0bc20bd417b819e953b29042ee814f0b5217847004a4194da15c451981250bbe2cb45208d851cdd29b60928a6d166d29c66328b3694db05546324a598c6a28ea23ac5a50bba2bcc23a8b1494833a7c51dc1250102014c5538b3301e205ec09c8de6947302c432886550e6a1c9c31f86cb00ce001c19d4a33867236824adc14d0ea5082e28b820a9267177c28fc08d0755082e1a086c70e6a1b6c2034155824a06342d285dd07ea0fe459b8155165a082c58a8a5115e611d629981f1071f227444f85731149082e0a785dd0bc204940c683f51db20556092818d07f22cdc1fa83eb0b4a0554598820b1632294457b85330a4207c444e420b829e17742f08125031a0fac0aa8b3105ea0c045924155824a06341fc8b3707e20f4425b808100a6174c2ee85e106c20e3c12f820b126629445978a3d08ea154c4aa8a3302aa02c432886550e6a1c9c36d86cb08063ac41d9851f0c7924ce0c683f907d6082c0928b37071e097c1b083f107ea0f44040814d00a616942f085331266154c49680b102aa2552499c053162e2bd46aa81f11c5d24b632a87270d960d840298932841704940c683f1125a082c7668b2e8417054c4968125031a0fe459b838f04be0d841e880b90182020402983190aa6256c0f481a1041637ac343495b8a2e3ac4364827b0e6e0864342820892a302c432a87270d960d84499c319067524b6092818d071e0fc40a785dd0bc224b44998b2f05ea0c045914933831a0fe41fa85a50a66049459b814f0bba17842a989510a423b4a496c125031a0fe459b838f04be0f44040805302aa02c432a87270cf639ac76b438f831a0fe4092838f125a23145288b02925b06341fc83eb071e0d840928b3707e20fd41e880bd029a16942f085330796084c10c868302aa256c2f089528d071974040805314da2c5c57a81f10e45197612c826315d10f2e029806115fe2b9c0f8852114b10e3e092838f118a3784581438f824a06341fc8b3707e20fd41f583d10102014c2d2853302a624ac1e5838f14922b9c1318e070d0638e21c7c173071d0f2e2f485e7011e0ed41e5865c9257178457c465d8bba178449689330ae624aa1c7c125031a0fe459b83f107a229c45378263071d0496068812487270fac1fa8b46835301740624125824a06a41c9818d07e231942ef83f11b0a358a1c9c1a9031a04941f183d51d6e0fc463241a98bbe06342ee814f024a0fc426d84dd011a0eac18983a7075a361456e825d02fa020402980b10ca2195439a87270c961b6c36581a9167600ec0128b150636394c10e809286370db42004025811a177c1d58025074e179c6dc80c501be35a20d4c05306760d941ad8b3c824b05f40c6814f00a6177c2ee81a907a2136c26e831b07262d0c02f8aab169e03c409c81250cba1cd4339819f02d20be453c8b17010e29da1c9cadd03520ac42f0839312a9180617c891c86370ce41ed83d5153a38ea0d4cadd04ba05f404080530162194c32a87370e4e19ac34286d50cc20c6c0d48aab01e2049409c8b4e86370c6c56e825d010205f402980b10caa) (ReplayFast.packedGroup 6 0x319475283f907e60fdc6af8a3f16862d245968b0701620ac43298941128a1cdc2a885550c0619ac34286d5072a055c1cb80f501e6296218ec5dd02aa0acc2c280250102014c2ee83f907ee357c5798b2d04c207c405886550e4e19ec7478af300a638b425e42b3804a082e58a83f718c9055601281250b4a0ce4159815514a20584299838a82ab0acc0aa8361024a053c02985df0bba0c740be8d5f166e136c1c584dd04150c76159831d118a2a0c092815506c2020402985df0162194432987350e6e1b6c36a8393166e2c0c2cf87e108062a24597439385660c744628a830102014c05886510e6a1b6c092815506c2053c1c983cb85620f2a1c9c5df0bba2c3c50684070c0a137426d8b0c863b0acc0aa8339024a020402985a51d3e14cc18e839301610c7632a87270d9619ca159cc6502ab009409285df02aa231418e8a51056605f46af8b3716060fc42bbcb2f08f7154c50342b3824a00940aa88c5063a294454183610102014c2ef85dd0162195439386cb05660f2c1588b37141a281c2b98340879704941d9c5df0bc2250a159c5df0bba2c0c5878a0d140e18142b98b0d1d620fc45844155867204942d281550a660acc1c9c17d166e0e2e2ef85dd141a281c2b98a04856700940aa82db0102014c05882b30caa1c9c33d838b02c239ac712438b804a055416d82b303fe020402980b1067216942998361024a0e2c1d9839315f62bbc57e83f1056224b449543b38672169429985df0bc22ba446d8b1f0a4224fa1c5c1ff004a0b6c092838b07262bbc4508afc8727020402980b10ca61cdc33586510e6a18fc092814d03e229b4034852100062cdc54b815687172c4c4508b1e85b73a7c32e81608567009405e85e1029a0ff41b081550566084c10b82190062020402980b10ca2195439a87270db61b2c16d868315c62d5216dc3610bbe2c9a159c3390b4a14cc1e58b0e82ab0d84012814f00a617742f083f902aa02ac0bf8d5f15f62c7417a81f105ee077474c8b0c83bb02f42f082170426068410c8d8082ab00940ee81ff02aa377c12d8ae882ab07740a785dd0bc2055417a83f30102014c05886550e4e19ec1598ecb15e90ace040805312a107762f085dd02aa0fcc05e8361004a020402982b3042e06bc16d838b04aa2bd4567803903ee01a431f87350d8e07721c5c02500a62ba458b8ac9063200e40f680690c7e1cd4363833a85b702f42f08361029e177417a82f70566084c10c83f300a602c432a87270d9619ec16d88051b8a145c0f88eb115e90b6e05e8ae9159207b471042b38bba2bfc573825503e23a3c536418d856221b20aac3f3017a0d84012808100a617840aa82b3042e06bc0c68aef16262b6412a81f1007219b20c6c361004a02040298a43031905561f980250102014c2ee8e9302aa02c2159c3f3004a02040298aff1606095c0c6c18d01610096092814f0bbe17746aa805d118a0acc1e882db0716198c6328e5707262cdc1ef802501ce03143f185770fbd0e4e72b8125029e177c2f0868905622ccc3d68a7687170b6c1e8833907b60f840128db918ca38ea012c5df0bba2d5c5a6802509b50b6e1e885df0bba0f541ec83d315022a3c26d8e8b004a2d0a159c95b05663554462805d024a02040a780530bbe28cc16d839318ca1dac1d9825f0162195439386610716039c6dc80c5010e1f7c2a9816914f10ece0a78b0b01ce03140438b1a8727020402983b310e2097c05886550e4e19841c583e90bfd0e2e0298ea915590b6e51982b31aaa231402e81250102053c029838b18ca18d405886550e4e1984359847b05b60e4a359cb31166e039c6dc86b301890b6e2ef85e1056222843d682da8727177c2ee8b0f16062c2c30280e70fc603121c5c39307160ecc4388a0911421a22504cb3107d22cb2450c5df0bba17841588605128921c61c58b5907d22d2a1d9cb0b07d22c1a1c5c3ed07ee2d1a16dc0c501ce2d62159c95b056635542ee829b05aa0b6c46283b3169d0ace16d8d5500ba0494040814f00a6177c1c586350162195439386610566319423d8b37166a2cb46c28a770d672cec597447b918a0174092814f0bbe17742f0868909b611ec0128ec1056225043d6855314ee2d0a344c5df0bc22d245868b5d1b0a0ac474d8b508567020402982db1aaa0e2c31a80b10ca61cdc36a88c5024a177c2e985dd0bc21a243598a3d16062cdc5968d8505662cba1c5c2db1aaa23140928081029e014c2ef85dd06c221c46328a830162194c39b86d507162c0c59b8b350b3e136c0128b2e8717195439386cb0ca61cdc36a866b1aaa23140928081029e014c2ef85dd1142136c012833b160a00441c548a1824a02045ae8b0d1142167c5a8487185b63554462805d024a020402985df0d122a0c05886530e6e1b543598b03166e167c597808d1d091ace32b871b0e1212dc0928a410c0a130627184c08d130b6c632431f896e080c75a42db9aaa231416d829b12b60c7c1d883b30ed517fe7548aa8876702040298b0104be02c432a87270cc23aa455243b187ee2c8218fc2db1aaa256c462808100a60d8418e876b1d7a0c7c1f883b104be02c432a87270d9619841d9459f86320e721d9c33b00220c640958aaa8763355414d8ae4863f21c4586431d8b4e0ce41fc845685b71acc16d817d1abe0fd459642db8d66355446282db1506)))) (q (q (ReplayFast.packedGroup 6 0xace2ee8b0f161a18141bc89b8824b03bc0aa80f3013e3a7c0924155818202f40128445029e11e453b83f102aa154c5a1412581aa0f4405e814f00a6177c2f0820b02ca00b407580f7042e0494109c3891b0a39cc5548a91010604c46f3412587a200942228053024a020c05886550e4e1984109855315563984549421380a62acc7308a98824b0f4405e805300c2049404280b11c2a398a105c0d507a202f4012844500a6177c2f08ac3159a36147218ac5109e29241098085156a29ac10c80b100720ed4720809281df030405e809f004a11140a785df0bc2082c0b2802d01ee085c7418e7903d2145c75d83f105660d8406a83d1017a014c077812515562a4c04180370262296a159c18115662aac2a98aa0841703541e88025088a014c5668265041623146ba8e4307e203cc76e420b804a2b34132836101aa0f442228ab70a420acc72183f104150ace0128053109e292455a8a6b03da38f2105c025159a2adc29083390b4a14cc13280d507a2014c2ee80f3159618143fa80b10caa1c9c3658de2813f177404f858483bb00940a780d51b9a2b1a0c6cdef0c7d03d6012814f0bbe178455f8b03011203d20aac025029e177c2f08ac301ea2c1a092c025029e177c2f08ac5161203d6711816481e706040c28ab081df014c0428e391d6100960688024813f0fe47074025824a053c012809f07a202bc0aa80ef0ed6294407a80f307c639746d78a6903e206320aac09f004a04942f585df0bca17840aa80ef01ea0774158830d040b0be448c41dd813e03bc2ef8e6f166e36141f18b3282ab027c01281250b5203bc07a815507c62cfc53441618bbe2a1a0aac5eb0bbe179459b8b0f01162ca457e830d03e20be443b40f3813e03cc2ef8b5907c60f7c5998d85169903d67058b1e81df027c1e88c64813f009409280f5013e05543b58a5105b603bc0b0818d80a601842ef85a50bba17844368891111a15cc10085530c86222a077c025013e055452882db0ed603d40798125010205340a780530bbe1774077818d1b5e2b9c0f88891111a15cc6e48e48831b03cc07a809f01de00940aa8a5105b61dac040805307d60634058817f0cfd06360a785dd013e178417a82f701e603d407783e907d600940aa8a5105b619543938a8b031a2b6c579418d80a607c40ee41558bba03cc07a815504a6393c0408aad01e205ec70e415581ea03cc04f8e5501df053c2ee85e105ea0bdc0298b0b01162ca46ea821715ee08640d081f104aa360204fc0f501e60094092808100a6177c0b98155118a3a9405886530e6e1a1436a80ef031a082c1028b31166e2cb46c28b2f1676154c1ce839b00260eb41038219043a29d4070809e8417063407780f302e6020402980f5004a05544628ea50162194c39b86d50ca21cd432581250bbe082c5988b370b3e2cbc0468dd107ce3b6c53a420b87960632102c2b1076506360aa88c502e603d40128ea5118a020473240ef81e605cc040805301ea00940aa88c51d4a02c432987370d0a19ac2ee818d01de2cc41f685891d16145c7568b2c81df03cc09280810bbe178415887ad02ae003c07782050432087410d8e55152a29f456f8c65009e02e404c418d918a177458583ed0b123a2c28b8ead160d05560b9808100a6055474f80b10ca21cd431f80f5031a2bbc0f88b2b00762154034418d82e6020402981551d3e02c432a87270cc22a7c0b9808100a6055474f80b10ca21cd434880f5024a177c2ee81f11c92063444885df0bc215cc4a082d704e5063607a81f10102014c05886510e6a18fc18e806916820dc45ad415582e606340aa80251d2603d4092808100a6177c2f080b10ca61cdc335868504162bbc15887ad02ae003c1028219043a086c5378e4b159d082e32a87270cf60fb402985dd03e215fa0aac0f501e604942ef85e115ee0554598418d9caa03d407985e115ee2c2c59882610116085c0be81a1041503d60798025024a053c2ef8b19031a0acc58f8a5115d20e2c58a80f507d236bc57f855303ea22321c5ca5115d22c7c2f585df0b4a179c2f083390a4214cc501893f111607b456481ff0aa6080458b88b71ba20932159c18d05aa03cc0128b190ae20fb4538418d804a02040298b1302fa063458f8265016219543938661162605f4551418d804a03cc72a8b1881e703cc1e883d507b20f4c6328a8e82ab07c40c640f58bbe2c42079c025024a177c07980f514a20554447816183e238920aac155004a03cc07a8a5102c211d416d8081029a014c57482b31c2602c2159c0530bc21954393867b05662bfc0458217159206840f681de8567177c6c28b17024a11ea07ac0f302aa049404080530bbe178407a88c515060acc0be80b10caa1c9c330894305623b0207acb2301e63a7c07a8155024a020402985e107262cdc57782b3071607c404585170e46373c10c8e68872703cc74f808100a602c432a87270cc2194439a869101ea04942ef85dd0bc228344a182d704e607c454f431d800a082a159c5df166e2cb45818d850aed082e040805301621954393867b03e2077a07ac02501e602040298b13163e05f413280b10caa1c9c3308aa281e7055407980f518ca0a6c1d840f5804a082c632808100a60fe41fb8af3169207c412a817f1cda02c47028b0681e7055401281250102014c2ef85d30bba1784159831d118a) (q (ReplayFast.packedGroup 6 0xe921d4c08d075107a602e81e8842f022c10b42118116084210ac08b042911d62ee8618858f1784163444f8bba184a225c5dd0c2d11262ef848a888f177c24644458bbe123a221c5df09110d4602f835080eb016c03a407b80b601ea04dc08701350266043809887f716f428743cb8b7a14521d8c5bd0a210eae2de8512874f16fc225439d8b7e111a1cac5bf08850e4e2df844880ef016c03b431f8b761742165c5e105950b162f082c4863b02246a5415f8112057a0aec08902b9058e0448162861f177c248430980923592012c02514a90b6e30e85fa85671c84346420582d2059c60842038096045a0c7c4db085a123a0b2c64702c31c2c35a4155861e17c4184414f8d6e1b62092c0491b11048e39a86688163169c0588dcc813f027c09181891b61048e6e6809e81eb03b4097812280e7017407180ef00e503ce12780df04fd03be152827e81630624228409f813e2b1473c88c502aa0fec561831907b62afc55c825d1aea3954563835f00b217740bb80d91d21027e0928b2f1cf223145818d7501de027c59b85530bbe17844aa8153140d027e2ee8e4f01ea05cc58980d7118a03cc1fd8b2d00b202c432b871b0e122cc463283f9013e2cd2092c5e50bd603bc1868e79118a17840928b1716120be41d341259cf203bc2f285eb061a080c0b0812502ca063c0a78203031e039446285eb0b4216942f3850f040a09247084205835a075a0a7c5eb118a179c12682b10b4216942f0850f040a053c2f585e7049a178458f8629115508160d681d482cb0394462805d1b420df40b28b1a824b39e407785e50bd60c3410188c502c2063c092805d0bd2177c2d485dd0bce081403b80731b420fd427b83c509b60d2c05d81e9035a0a741248143013a292a102c5e90bbe17742f280b701723a02092c2b3024a0ac458e82f9075505862ee8e4f1cf20fec07785e50bd60c34101817d118a03cc6ba805d0bba319405e80b901860fe410282b3088a0e4c02282db0ca6195439b87270cd61a1436583950b0223141fd844502fa017428b816106a601da0b0c161067a2d245a3847701b60c7a101c8c5004a293c18e8e3f073903be0778e79004a0f2c52940ef81de009452b83cb1cf103be73c80ef0796080a109c34b08a5080e0128a5f004a23141d840ef9c7e03ba0b0c3db07a62d1a077ce79118a35d401285a71abe084c5298b2f16062cd4071847701de2cdc2a98161089d03be59a83dd118a39541fd8b3101de2cb410184e300b202c432b871b0e1212fa109ce7908ea084c1e5c0e304fe038c46285eb0bca179c18583cb08f2093c13d447981c60174152876c88eb39e41fd8aae888b17942f484f30bc201645838b49168e0ac427187ae87f70fdc74543cb80920a946c443b380b6012403b43b18bc22934158814e8757177c2f08919123a11dc2a98b5c874f0ac448f439d804a178452f8a4d0aa60ac43004393804a17a42ef85dd0bca17845278b1d01ba11dc06283ed09e62c642718979127a0b5c4ff438b8cae02c2102c5eb0bce17841268b1b05620e2c10284771bca29fa102c5df0bc208121c5c16914e50c7601285df0bc229345278d5d0562081216dc2db16322d5c06b8ad485b70f4c06c80b0856717942f484f30bbe2bfc5868b0b05f211dc27189788427009452f8d5d14ba22845268a4902d22912092c47711420492105c0e707d203120eec0e707d603120b0c02514a60ce402f883b02c20df403b818f808e01145254165808a01da0b0cb350bd2177c2f284f31662138c4fc412596ba17a42f284f3024a2d620aacec5031d053e2a98954824b177c2f08a3a81df0364598409f88ee138c25f4025804a04943a94025829e373404f80d102c204940aa8d550bbe361404f802500a6169455b8ac3157607c412a80ef0ed614cc1f185211d461df47364155829e373404f815502c30a6c0128abc82ab03440a781551b9a178404f814f0bba0bd40128ab704aa39dc55d4155824a355404f82d5004a2aec5628ab702aa0f441ef8a7082ab07c40128ac5010a014c0588e6d0caa380c55c40f587a20f6c7458b2c813f009404f8125157d027e2ef809f1b0a3682077c5df1b0a00940a780530bba0fcc6d68933005e369c5608abb15862adc55c803b06b6034c0f880690c7e1cd433c857e813f027c07a809f01de053c74f8dcd004a2b340aa8abb158a2adc04283df02c2060454d416183e2034c04580531dc903d6462812502a903ce7498ea515fd03be0128445029e014c2ef85e1013e03bc55f8aa7166e02240b28e59005e03dc546813101e6020c12f8553165e36141d58b2d07a20f9c1f881dd16622cd41b0818314b503ce07a80ef813e053c2f485df0bce03bc0b088c51b9a03cc0aa83fd011a0e9c76a81a882c303bc012814f0bbe17845198161011a36141d58ac3005e05920b0ca33013e053c6e68025029e17745618acd156e055402f808b109e29dc55a8acb03da18144524155804a3b1a077c0ef1cf2027c46280f3024b053c6e640f3804a11140a78ac7159a36e472140ef87a2030405e809f029e014c2ef85e101aa03bc0aa80f3024a2314741820b02ca00b407580f703d2084c28b88c51d06009407980d507fa0f44222805307f60d2415980830162194432c87350e1618fc38e82db0aa60584302857c85b703540298ab3153200dc098837900cd) (ReplayFast.packedGroup 6 0xd6c6854a8d89fa0d2c2974a8b8a1e3634148471b8e3601a2544ca89184e0ebc6114a89876a0edc65c4a8789961142541c41109ed1f462b487d0950331cc0b48c088aeb15d40cf4a7f852618ac3998d928f2715843c94a7d810e022c12682470ada296a3f4c7850a821fa234fc69f09111e863b187e08ef71e840e181c90ef51e863b881c50f4129a6534816914d2021c045816718091cb624e85b308b6145428786170e591f462b187d094eb0e442ab479d884e10ea3b1c08d011212ac53a475b8f3a1d6c08887628f3b042c084879c94f310ec1498a778c561bba53ac42b088929ce01481d094e300d40324a6f8c3e112a535c27f048d29a6043808b011230bc0b58c7094bf0934059827e8e870f6c3a14a5d89fa16c252dc0190052075a2acc7f50ab129460468089085a134c1874a4f810e02245278a5094b30a0c6b94a57897211f252ac42d0889213601a8067109a1972529c88d0871294663a816b1865293e0b38169181529360da81e88d1b1a3474641bd837606f42d84a4b8b6206f46bf4a49835a07a2523c3a50a3e12b440d4a4584c2061471b4a43827204a2520c1870582057251fc5c50c111d1e11481af04291ca63a38728947b0ed41d78c0c8e6b1cd419d4a3b982a04e45fe4a3380be11520c6c18d06811a4e2a986929413013c08e4a0781da03c45ff4a03897a19024ffc0551bcd27e6764880e92b702e4308858492a30f8c28c833c928702e40f4801d00ed22861f788a0928305d470f8128927f0b0410a492d8ab20b540ff82c49257037c04e491d85c60a1c16249199222236e4338541121123162578394824303dc0ae411b8242006c08d48b788563652455c42b07290aae31182ab1acd22861908350912316e4288488d8c2e1452445c4ab11151ebe2af87ae911710ac1c942b785ae0ada43bc429073921c628886030ab521b62d583fa90ab12bc1d346ab8d56213e6c68e7c907717046c9472d8e5a10ec2c88d92906b140427f8032903710b42244805859e17ea3b6c4970ed92006088816e8feb180c288458f8a66163c6c947e38e720a0c35382b88fbf0a0c15c47af810a020c3be47ad9b82364a3c6c6fd0e5a364a3bec4f90ab51db621384808ed7015c3678e3310ba38dc00581e08ea702141ef86468e93006c0e847458bee17e41e2474386320d9c3a0c33d031b0634034466b80aa19ac6bc812a85bb095c17c82dc8e7f00ec06981fd06e601a239ec25705f23aaa39dc0cd076e00fc049473780760d6c19e8735831a019a397c04501351c9e1f685828e4b15bc1e64721890a0c7227ac5190af513be27a85ef09dd1c7e21684a9098e110a067c0cf007e0eec049469384361a4a38ec5230b610c8e19283230b611c6e3c681e0878710a41ca424184820f0a35ec1a30d7a37ea38cc0e704fd0c1618285fa8e2f1874265844a8d8b011c36247159c3604a2389c25f1c6d1c4630f86148e1b12cc2fd470b850e35fa384c18b1ad91c062148d948def139420046f5862a0cea379c1e100260cf2376cdbb03c51ae6259839285f71ae417d46e58366075a122c245048617ea36cc0e10782026a36ace1b09191b4e1bb806c8aeb15d472f46cb84aa146c6c181e08d8f191c73846c5828637d2011c02303a11b062bc80688d7b18fc35dcdf903bd1ade18a833c87870f0c04e424b87ee0312123c24b0bee091a35ac6db08011ace2478dbb09191ac607d85b08d27094c0d28693040d1ab6032885709191a9630e84cb089d1a3e032868d8c7e1a266df8e5e8d0b19f46bb812a8d0704d4246467f9c8e1ac233dc0571b9d18f62ea863c8cf30214761463780b218da33bc08310690c6e06a831a8ce70f5c73f467184ae396a335c3dd1c4d19a62ea8e4c81eb05d407a420b80be082a331c175103519861ea8eb88cbb01fc76846598bb6200232bc04f03a101a6029806880cb014c032406b80a601aa033c05300cd01b6029806c8ab7175c2ad45598bae15622abc5d70aad11fe2ec847e83bf015c0ef409380fe024a103c083040d055e0408156867f016419f433d80b20cf21ccc08507310cee02c833a868701641a1434180b20d020f2c05703c9078602b81e083c7015c0f1412b80aa04aa093c055024d04a602a8128872f02141cb439b810a0e6a14ac5b905290a4e2dc8292852f16e414b443d8b6e10f2220c5b7088110fe2db843e887716dc21d42918b720a42303c5d50c0d12062ec848088fb176423e46558bb2354215cc5db05710ade2ed82b6856b176c15a44398b6e10e2304c5d50c1118362ea860c8413020c10446538e5e1c92289c73d0a2513ce39384f28ca31c9c37946478e6a3a9a321c7350e3118d639a86d28c671af435d462f8d7a1ab2315c6bd0d4918a635e868e8c331c4438046178e221bb2309c7110ce1180e39087168c031d2438a45ff8d6e1c7a2f1c6b70e19174e35b86f68ba31adc37245a78d6e1b122d0c70b0e39167e38587128b131c6c384457f8e361bd22bbc71b0ced12f639b84bc8aab1cdc36045338e8a178a28ac7430bc5144e39d85e28a231d042f1450f8e7e178a00ac633002913ce3178014897b18ac00a4491856205f412e82dc891f015c59e448d81e201546fe448b81ba01146fa44898b7239d2211c08b084511ee0278d86841f022c107447981ca35621d1c08d0745028604380a0813b021c04e43a5811a))) (q (q (ReplayFast.packedGroup 6 0x1a743748b1894df0b94537488d911a10fa599c57312192b6e56d872a966310c42d84b2f8b560402596c43102011e362e0878c8b97042c2e54b2b803e075a394c7291b252ca60e783aa964f04444f74b238b6616dc47c494180aa2502438c5d710e12c8616b8658963f02dc10b802d02b92c7607b811e9637066c4c74b1988762c5e2ce82928fc7176c3f14b158baa17043d64b1388b2116c4744af79212157c487430595ee0c12555c0d515552c461f98a46961f10b42284a4581b609ca3ecc057148919ae0c1866a85c3097417044f587c613d2365c1f30d9518e604387d8807b00f431c479b86ce1e6a553c17f154d2a562df8a948cef097433b467381b219ca338c0d70ce10e5e1e983968dcf06243734b07831210e2120c0e1048103d602a80f48cbb032432e4a398c3e28e2242c18909092c163108d668f2715a43c94a9f808a2a7a390c1890e411b6602586d895ff013405045998b321202577c2e50c2928e617486148e6b28e4000800d0e692b9e09a8ade867f0c5419f474187e6160a31bc7410c6d2b861fc818b0c22136a551c1a71545206e269881a956b18742254a23809e047a4e8c9d1144615944eb49d18ac2157c4e84a3389fa14aa4fcc0e304fd1f766bf82291b15121607f84848fb3016c06e8d6c8ecb36ec094472f81ba1cba3b0c1af03a91d7e2158448824306240904397862e0ebc1cb4751836a084219ac04306d6142c19a46e787e2121c26d4575803e045a1adc63b03d1014612b80db128d005e02880170aea0d941ad8cba8aeb016c5c88357171d12f60d18ab48873121c0af420f8576083a060c175097902fe0ba857480a302fc57780510262005c1ad83650206016c0a28a330182215426387610eca109c24b84390dce1be40b3847c823b05ac0b38c368183005c1b2835b1a8902fe1a980c1016a1084028801706c20d6c1b28d4280a32bbc028801700be11541ab80bf00b6114c0b387211739014657780170206016c3ec814500a20f541ed8bfb17f22b2c3b08bf1065a1d7c0b583bf16ed01463ec805b15de040c0a2811d00a2005a25ec0d713fd01463a8817500b601745e180ed016a014407a865f0fba379c06580d716ee2f6c5f88315008212f45e7822d04f51f7602e805b178609541308bdb161e2fa23ecc12f15dd1d9e2d782a2823b016c08e8017160e2f9a08ec01706b60d9469b409981da397a012c1831cbd008e11c8022802f1f6408e8aef0276034405f80b500be0174010801702d6059c0128d19197a31a466f81750132057410c82af0ece37741168cf91a4637ec0d1825b13f11d9e02f8cbd00ba34646988ae715c1009608e805f06ee32fc3ec876715de04741b687dd06ee05ac02f8c6b017e00840af87d9023a02d400b809b013215bc5888aff095a017c02d8025160a0c12588c36d00be198c6964ae780be008412a826104b634ac5208d208fbb059c02f8cdc8fb30d4c06080b50fb21082011c01700451f6602f8aef023a1f640b58c6306e231aa3ecc167017e02d4010801701360efc3ec871f02bd1f6602f8cdd06e2338208ec05f00b62bbc08e8bf2897b020c0d384bc823b016c02f811d086e2faa08ec05b00be040c05f8021023a059c0af8b9e823b017c4458455098e04743ec84650fb914be02f805d0a5d1e6e1af8ae68c730884049443d8dd210f2182c79b060e0c12202c63908092c3e180879a961b16ac22b4b0b8c560a5a584c5af08ad2c1e1b2835717c128ce25b8a3295ff017c57f8b0706ca0d846a04b079a760ddc69c4b05968a0db459c4b03834e19ea580c25b1c891af60f686bc95ff017c02d8be317ce0d745f24ab583d62ad257ec11f15f710a44624af780be368257ac13702ea067a577caef1596008400b811e95e72fdc1db8b748f3b125c3ce476780be017468d87671a312bbe02d805f15de2e1c651837119352bbe577835b06ca3282577c05b15de0d5c5c24aef80b62e22574c6cd1c6635dc71b80091cbd2b9e1ac8bee95cb13f41d54ae38b56114a56fc2611b452b6e34e82968d7310a435c4ad98b82181a56ac2d71b392b4618c8396959f05ec6f44acd96be05a45be4ac782d6059c5b14741802600143a04779866a155432047758ada17ea30dc61b0b991cde18a87368ecf017c02e805b06ba0ddc5df411d958e0aa408e8766827b030405f805f0ef10476566805b0042005c3ba8141026e04f408e8b7a8eeb2b3c56881f50ee92b4656780b500b61dd40f9827f17b52b3e02e805b178604d465a411d95960472566c2a7158d2b2e02f8ac98852114a563ca33018202fc02f8d670c361de626d842d08a51a1634281e48eeb1de40ce8774958b07cc5d4479b816a09fa3acc79b0eb12b0e53b8e7c95830a1c1514abf83e207b46774abd8ada0f2a55dc4fd0a5d0b760bb82dc95730c8c6ad4ab790ae04a255ac2550cf518de31b81e09567085c108828715630b3c1634aaf862a0d5c19d4aad8346098c0f04aab88021b0636086de9553011406e8074890b12146d24aa788ee055a552c4871ac12a8e12d81e4954306040954a9f81ba01da54dc4cb0c3a13c2543c42d150d2a661f9832707491bfe30186fe923b0b3448e47598ec204443ac479b821604243cd4a978bc20b342fd4a95885216c253cc6251af516462c8859314f12a4e1748a6e952313f41fd469f8b721a7a547cbb91a12) (ReplayFast.packedGroup 6 0x75c0e88d758ada0fea423c37d00ed20a63b5833d00270034009867a8def1bdc4c4819510511bde0cd8193108d15ee1ae86f68ac7158c2bd4b5796ae15ea6b9c463094a2e126b6c4ab1035220e0888591894a164236bc3d308050c9e2d58449088a0c9c407468b8b5e11420aac2e702a918b621884528737158444142098aa609641ef83b50412087400380050732081c34586d684130ed410e855304b2036c1ef80930c9618b431a820902a60e6a00ac31700860052336c0530cd9358e0458087048e1dba19ac3af066902660c18098955f0f845574d5f87aa2aba6aec3db06320cea6acc31506ae355621b8332874703841f383bf0136007c1d1475f89561d7a6a8c2d51359353e06980689a9715b45484d499b2e39f26a2c28305692d762d6829e9407280c0344a458a5207a2170c259148905f60be82e089f3157c27c4b29894a2d7231cc56f165103360c58638807b033401e4d1b8ada346a4a2c5d51289255e2ea895694b316e452c4ae98c42318a39ec1770e790f2602a8ae8878f0f242fa83c69a8738c40f14d4186da00ec0334acf81022b3a69dc0491b352d662da8b5884eb09d40624d39822239f2175c2eb018934de518856113b534c610b824e9a5b2e846628cdb199a32b40f68ade879b021c04683cc9a5702240468444966320b45984d238b5e0a7204ec0dd0139348627f83fa8f9f125c25187ce93af125c4eb49979bee19022c7c58f093a128c4cb4d1b8a0207341d54d0583a206b414f4cf98506337a4abc5db0bae255a4a2c5d90bb625123c5c5931b311d5e044808b1afd018e3ab876f00c61e2a670c18b058d32fe2ef8cbe99bf0b5c15a4cdd816609da65fc82d138d111e0c78446997b02e413b49258b5a0fea3a4c02d0e91248e491892508be24da491c45b124532e627f83aa97cf397c5eec0090c8d24ce2a98206813f24cc04f4b2397ce34a40f88d10957f16e459149bb83d20a7a4d7c2f919a9231e1fa8350906320c446340c1810a0f7c060499f905a16c20f5c1eb17562afc674492388ca248a4b2c0b705e920c651a820112b920b6144882c83d707ac65e482d851600ca20dc3eb083520ae4158d0503fa2f12415c1f303ea2f72304c609105611a44cf460988c6116c41644678b821822230c4611062119c4f241eb83ee07ac5dc4961886232e2482c9bb135e24123f1c5b90fc523a6474896512ea11644c348e991d2117c22d8960937726ec4f98459143d26be22f845b135d32f66808abf17a91cd602c87348d6303e43584cb5996a34040fa8bd4997710bc1944cb9851616c265ac1f303fa2ee2651c4cd09dd155e2138497139113e627c8556984f14fc2a0887c93bf0d2c1c149c9984e1ce24e1c6210b99105620a84970932270a20ac9df09462722206c415081a031264dc59d08f931ee22d88f68e5317043944c758ea20a8a638c0db0805195637c865498d711a441b4c69984e1a6a632c88109322222525c5e114962e3a631c2a91acd26961fc844a8efb135c1a384548817102c3be424b80be092a3e3ce8908a1108e2f084228c13364c6a7860888cf119c4d24017802e1f1a58ac5b316292a761f88a9c986710bc2d84c278df211f2611c2a9063d2fee14d82c48c0f144c3a58606962717542eb8a348c1b144c3a5860c938f10b42d8480f87e20e92343c4fd138d0e161a5838489e706942798687101d29762f683ca94af13f41d849dd854a0a724e3c34b0a5526f623e89ad896e112a24ac9c70929265623289a28cab109c32a4495932a127c24a89bc932b26fc24c89dc8f5b16f452e458f932a127c4cf42918b1e18ac14885970b261eb24d3c42714ad1186230883092bf116c22f84631059118622e8461135924164f38465134d23a64af896c91cb27f421389e491c7238c474890508b223e2471c8e51626119447148e591ca117c47a495f88ca257a418c8451062116441c4bf790ce15144734bf38a7624325f5c4b90ae60e446a44be988522cda147c28d051e00ca5f2c501037d2f8e2dc8d728b1f1ccc2c74b35966a0f32211c2c5084616c25f0c2ef053922fe45f85610ac622ca496c4fb0ae624b451f49d99462158c46148c1918215842b188b4918323042b489d897b715ac5484bc3850e0bbc1634a53850e0bbc16249d78bb2294a45fc9d70ad222fa5dfc103074d2df60e18b7c973f07240e38860973b128424d89fc971f08446bf4b858b661eb25bec5c115b52dee25588aa96eb129c25089cc96bb126c25089dc96b70a1c1654b598ace144a5abc5a10d9d1cb6088872c8877043421d4b558ae617143034a53884e294a4e3c497094612744e34b518b722a2a59dc5d50b822cea529c5b714a5030607680c0969f116c59d4b0b961614ca5a6c5110c0613ec2b9855696970b3414382e3058d08966a982249693116c5a3c1110b212d1625284a1094e26fa374c45b0b2316443744b43885a115a5a0c1110b222b6a59fcc7b02d2306259ec3e707491656351862b0c2e14cc2ca843e962f2c5c21f4b3b8b721eb259cc32107de0e92385c15f0e1520162f08804966f17742d84adb95b6364a59ac51f07ce0f3a52cc5b30b6a242a438c0e500ed1df620980c48dff10bc01945998abe1df22c6c61f089d162e2ed855b8b722962240c5990b1616342ad86ff0901166639c88710df2166258cc45b08be26aa374cd930e56)) (q (ReplayFast.packedGroup 6 0x1d8c3f085d900fa1a6c31586a70e6620ec3ff817d0f720a0c3b187e10ed2054c15a819505aa1c5c3f2407d8166009c00c808b011239f414b82930f720704140859300fa0b2413e8795170a045c111861083ab1da43ed8463021a16420c7c5450f090466084876880eb1f443c988b280c71f3c3eb84990f9900ae3fe82fb017a02ec046808900560c7c2e6861b0bca17bc223818f00ea0aa403140758e020752031c0bb003200a4013802b017a186c2e686230bca111c04585f105f61c2c17a80b3011a161c04485ef031e0c7c08c875b0dee1c1c0f487711bea01d44158b8b0c0a2e0a015cc2305f602ec01587630852186c3e3402b8b9e02cc13f8019004e04643ad8a69005600a403181d1013e29f203ac1f503fa3212031c019016601d4043808b048e1d5c03187550c211d5e0438089159900ae1a5802a8eab087c10e8c7e85f7270c3fe42778222304203ec2cd0ead00ae01580b30ffa173c04f807d04fe29f203ec7850b9e02cc13b81fb03fa014c046808700fa006404580290112074417d8cef19ea330c6798c3b19da07a414d83db06320d9c0648517196233c419e817b04ba38e2383c2a90eaa064c3bb42fb81660064014827703a208260fa81fd03f6339a015c75d0ee200ac3fe89c305f602f42c1802903d2021c0138019011608243bd8db10966074408f87070ede1e423bdc56b0799082601481e9017a02cc20f87f104121dec5e3477f850e1d5a104c08b0efe023468b80870112146c28c820919951dfe3bf851b0a3233f23bfcd250a3a33fa3bdc51d17e91dce0458089050e0b223b8c0b304fe173c3fe475d80561d74519476f810e02243b7851d158e2e1a3b7c08701122b1c5bf467f810e022c2b6867e8e0f021c0458baf0e0e2d9410d8b6a8e0f087410f8ba88cff0b3c1264611810e022c6028c010436301a29bcc010a163032223c0bd0176023404489c30b9a17bc22341d58b020752015c02b0ffa0bee0598019184637d20eac7f10fa602343ff87e50ff22fac3f0417d811602240be402b8116022429b802b02fb0bbc5ad402b8a6e00ac53582fb0a3214742fe80870032022c014808903d2075c5d28bb5172a2d9c5e381a5043e07545dd817d0cfe19da0eac5fd0c222e340ea8bc485f70064045802901121f9c3f987b50b9e1f040f4877f03ae1e8c0e3848917262e9c5d2869d056207cc17d4537805602ec38385370fe61fdc3da85cf05ea1f0416b8019005207a43bf81d7177607bc5d645378e0e00ac535851d0ede14dc3c380bb0052173c17a81e90f121dcc3de8bba8edf02ec01487eb0fda1ecc2e782f50f7e0b5c0f48bba8e0f00ac5358019011600a4044828705920764383851d0ede1e3c3bd81e917491dbe535851d003200a40ec802b0a6e00a40f487710ede07245d24707803200a40458089050e0b240ec891d01661f9c3d18791039207a43bf8277098b2b145d241d581122e540bd808d17820c641ed8477098a1c1c719833b06b22ef2015c02b03aa1d74586852a8ebb2f343ae402b811a02241878bcd00561ea42ef8a6b017a02ec059808d0112063c2f784ad16e2107c2c2879b0a621f2c14d8d668f53023404484a9088a16ac295875d817a16120eacbcd03aa1ff2015cbcd00561ff2310ce330679075605e80bb1386136a04fc5f10b9900ae05e802b013e02ec059808d010e006404580290112173c5ad875d1ace17b42f785f10c4216140c7827f049a07545e48bcb17a22f4c30287a88ebb02240458b5b0b9e0aa45eb87a90f7a1d743d589c3033a1ec23dec0190052075c045808905ae1efc3cc8bd90eed1ea600c802903ae022c04487ed0f7a1e243d48bd9838e2f625ebc0190052075c045808716da2f2c5d6821f19ba2eb405981f904fe2f5a66ec0b304fe358a5eccb9305622e9a5e6c61b0ff92f26043808b048e08063ca87f904021ee25d7cb69174e08845e44b71817a02cc25484ad083e0e02535c7fd010e02cc00c808b0052173c0eb8baf14d6021c5b8808b179a087c66e876f03f22f62187c42d061d373e2b583fa926f128425289369b9b12844b649358936129449a42db8bba0b6a49ec49b094224f24bcc4a1093625e2127c24f01be026a6e4c2c30b610a16269844e820b0a1408282929b8f12842894dc5868e114a6e1c0670c7e36fc09346f19bde1bc26e0c0d51a8136ee26684f09b73116c23188428b47168c2294db78b7a16ec29a4d59808235626c0c0db1b01108e1618721084536ce07b8b069a3b12945f14d1980960282681c56d1b5533862b683aa96632cc40194c4983123382104cd191a3a340c1048c4884db36540fb826c9b6317d42fc824c813b011404e4daf885211426d6c56b079528860b58a209a8f09840f1477980760c5c1db8779019201a24d2c581134a160a68fcd1f03f207bc6804d1f99de07cc6744d179a8e345c28c8d1e9a8f147428d8d469b4f007c03b4c31982a05a463c4a2182ce30c229ac5351b4e228a434c89b10d20724430490b8386071448545359442226429a889c944314ec2a08a209b4f289429b8a2a8a87150c51247a78fd61e5c0e487a69b2b00e46ca4da583fa01b26d0c1bd04293666239815e84db376c1364d9784ae37626cac1f700c9362e322857f08d9362601a8066883b02dc061841c9b0f1a643384d83810602046174d8184b2370c1704d7b8092) (ReplayFast.packedGroup 6 0x1cd2347c2650edd0d8e0f48a45181e145c0b88c1506c62ff409486670da20cfc60643c996be05c40d68c0100720f243c28c0b030e2ff450380d10d1d1e1616a873517f90f260fd8c00801b05c413283e307922504041800d180a0d0c28b8a4c8e6b2d7c0688c0b02e21e1460c878903f630043c88c0f0e6a305c0c48a070f0d1e265af80d102e21e2460080390eb601923c4c78518322d7c0688c0b0f22303c1b3873500da305c31f81891b7e1a0c5ff478596be03443c48bff0312305c1f2878502e2014c6068e8d0d1a2f7431f416581a20be40fe816505bd1e462948a488e6b03440b880b706ce0f8439a825704ba301c602878f845209ea3c4c0f102e22d7c3c3c68d18191e165af80a504be099412c8c051816301c0c38bfd17fe04d43c28c01007207ec356478585da1d1a3bdc05f0eef00ac06244bb84c607d41e883f507d20fbc2be8c17182630441bc80d504e212ec2034771805601ec3b7c549181513160da807280f7095c1328c071832039c1f681a880e7038c0f4807b1bea01cc0a340ef89121744333407b97fa038c024853714ae30243b780ef01c601ec609802b00ba30541bf84e5026e14a41a4883f1832031427783d9031213145ff476f981a145c0718c1506de04dc3b4807b06fa303c20d8d79067d1da607180ee8ec70fdc2c1475d86fa369c6ad46ed8dda04a2007c18100aa1a1471b8e1d1cce003c0f246858012002c342475b90ae37c23abc26707fa03a43858bfc8e370f5c75a46dd80be1b7238bc5270b611c2e0718c070dee07cc383c54918051bde0388c15026e200a36ec3f503162b741608b1e8d971b346bb81288d8f1b7c36d8e1b17cd1aae02d80e30189158e5ff82af02b9111e041825d1c6d091e12a825b180e2c9460241b7836a06b41238c1307aa016410c80d90d560b440db8301181106de0da8c05010606dc0d0802d18160b142b1825d02ba28642238bfe8d5706d40d689f9048d19ee1ec8c18837300a40d68c010b42007403b81b9076214dc0d4837d182630542728ca3112518266028c01180e091c10d86088b4306d40e080e501c6301c12385a08c1307e442d45a1836a301410d8c15182613945338a630daa13bc0fc88588b3f035403440db81b6101a1aec35d1829158e0c08bfc8a930a6c604454781062c0a27ac52107c6036c60a848906ba11ae23586de897b035c0bc820e893f121c6c242d982ea2ff2107c51b03e6083c0418081001630145ff86cb058208646e9420f84aa015c33d84bd0e4606840d38c0104323014107893f042a0afc5c7427d8a360b6413e4313982e0b860c18bfc85b30004005871a84e302141e98a6c84df2ff451d8da280a3096406d83d500b20d7c304826f05c207cc6048c030536302c0bb827112a20c4c006831900a21b1c60884e3075a203c60b42718c1209bc1708c0903e6300c14d8c0b02ee036c12c827104320f5402c8e331c6e020c3a88c0484df09bc0f98c0918060a6c17c8c0a84df182428c835f04b2036c1ea805914c2299413786ab067a1b3c719859f0b421b7c2a3854909ea15f42b18c71080e127c5ac87390e9618043d78e3705b212ec6ce46ab84b2036c304826f0a320d7c1ea8059001a0d043678e330b3e168436f8e370a9215f42b18c71080e0b6425d849f0cd1182628c835f07aa1a54235ce3306810d961b28c1488cb1aac6a2446188c218244af846b08ca20ca36bca2115011b56226863a8d8325dc4c4845b1325080616782008cff25d408888de8c2328f464f45e58bca32941db8c128bcb0eec1d78c108b23035436082fa898b036409b84e506ea101c36a86de89330c544a8448987aa13941ae840688d3007c1a844479c8e19da20dc17502510f36064884c8783012c08f4399875e0bec2a9830b8dba2bc41cc42fb875e1b5a164c605133909f613181f514d909de06a8377080e3abc0334209841207d40f78baa841333a40fd8bb884030b240c382c483ab07545b581f316cd07560fa81fd1885063e0c484831b9505f607083c1083504660f781f5176502f607e815c80c7018c10484c480fb07a415140758a162682031c1f903f607bc5db402b80561fa40ea807500c601f43fc83910f2a1f6c0468087004e00643d2811f012209da03ec7d317b60462031c02b00fa01d40ea85d908e616cc0598087011609fc08c82470cfe2f6c0e080630fa61fe42b0850f1b1a1e9424487b880fb063c03e811905a20a9405e834b1466161430f82e90615046601587850a761fc203ac07d017a02cc014811900ea15b40c7817d10ee107c1c382fb1522050c2d689ba80eb01d43e1811903aa02245a5820080eb0bdc03a80b3010e022c1e1827f1b6101d643b810300560bdc08c81d50bb216cc059808d010e022c03a827d0f4a1f4c3fc879509320e44048850f18aa313c6c6821b052d063e3e4818f00550756013801903aa1e8408f42fb876235ec1c341d58fc21d8c0438089017a1e943fc87db14d207540888553167e29442c242238222347203ec07d0f4908063ca820104461f4a08cc56b0231088e0468087011602240488c4f185e0e440a987b6840b047461841d5811a021c044820503aa05ac61a41d5811a021c044820518ed05f643688c4823312cc1e6407d8056009c00c876903aa01f423487e5022e215203ec1190056075403e876309361f8203ec02b03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3460644c1805a003426085e283bf106c5af812b1aee1914332885d06a6053c33081df180e029c2f1441b8256199c2e88353004e0df46098c0d182a1394357841b180e178c25f867a83bf0d4c0a781f503be01a2330c1f10d2e077e00281de82572ff40ba812a8bff2ff40758a3b024d04ae5fe80eb0255178e5fe814f01d60084013800d018a082c35580c718262d7c09a81751cbe27fc6bb80010c8a0de403344c182ca291460c428f801a07cc0fa8c070d562d7a0a7c14f051e1a3c60c4477825635e46ae42cb8cd62ff2147c14f005a0a3c10b8c0504ba1dba147c0270042053c017801b005a299c531828f086207a415dc5250b61091e55887510595053e05280eb005e006c0108027001a300c131826104aa096c60c8c0b180e30141238c13029e03143558b5f08ee0abc14782c105762ffc3ee8c0112b6160c01c81ed182e138c260843317fa147c09a8c111bf6265c55344c18a2e02bc0528a6714c616c438e8c0f06c21d0c5558c11075a2a6223bcc0304b630140168216829f300c12a8c0704c2302c00684c1029e0bd41458dfe829f098c60c83f318220fe460b8021048e304c12d8c0504c2302c07582af05822ffc23b8aa70cde053c1cb8c0c8983098c60c83f318220fe460b8021048e304c12d8c0504c2302c05780ab01d600b42fe8217055e0b045ff8477154e19bc2f184c0848f098c60c800d07da091a1fec35309be0f5c2e880da86170f641fe8c110bca1abc2a98317061512ee0bc871a888f146c13181f503c21a042e885ff097505961ec83e307be304c6078c11011a082a074c5fd02ea02cc603800d00c204d40748c090536302c03d8164802306042bc805501b2111c602863f1bde0024008864704c2095c6018c07098a2d7c52685170a52198460746db830204d4003875b01b205c60b88066800f060402a80d90002001c00180391cbe30043338e1b14921b4428b8661181e14a460c83d904ca38da34bc1f11a9d106e2f186d1181a106c6af8c0e88370d4c27280d90812305c1eb817908020eb420d8d6088130c841a984e501b20ff41c380db08120f641d68c191532358434b8c010092017c5318cbe8d5f03641fe8c110bca0f4c200469783f200ac02f869718161d5c384469789ca036417c86710d2e15dc57a8bfc897f0fdc20ec00d00561aaa20dc473097d0f2601d814181a20504033438b84be24ca16fc0e507d606e602d800d0eed06be0d78321181a06e41e385e518260dac4cd41b9835e03946d341af87ea231c60a8bfd035e300c2948c1900560cd40dc82df182506e61ec81b8866b003412c836285bf00ac00680e5035106e60ba805501b213941ba86c7080d06be19a81af18260fd4006802b03720b7c12a83638d56301a16fc8c70a2e2ff40ba82df181603642a38acf180a1b745ff433597fa05d44638517015e06e437642df8eca351a0dcc1ef03e630041848c06835f0fd402d800d01ca1dda006c00d0372304c60a8369181905c61bb8c14801f3504606400d982a06e4609800d07ae305c0c58c0b17fa062450380d909ca04dc00780be801b06e46098171001a302c0c3818b17fa281c60b87871cbe199c077c5d10ce500360dc8c1301b203bc0068bfc801f02dc17b82f904fe301a006c00d180606e460980d904c2003a077c5170372304c0068c03181a305428d84e518320b7c0778c0f0372304c0068c0300ae05c40d783350716191c2c486db08020eb46b0847309aa12fc60b433581de303c190800d18060984605818703162c420d7c1b918260034601805702e230442f2831708021b7c36d86c30c8e0cd412d82551802301460381af0452084216fc08504fb1d04608427386aa1bd2077cbfd182a06e460980d901de0b7a0dcc00d180602dc0dc8b5f04e607bc60083b3182a09f45fe833f8d9a35dc16f4273982a09cc3338bfd05bf04dc20d42738da209cc13ec1b916be0034601835306fa303c606851d067d09ce0dc8b5f016e0ecc29b841d1b5a22620dcc0d104e6003460181f502e209f4607851d06ce20a41308c0b147606e442b806c84fb28ec13e8c11010a09cc60a800d180607d416f8c1706f601b431f85791b7e1f640dc8c0a84fb0034601827302e20d8c1a9827d18320d2c393427d83ea098c13e43638642003460181f505be030c5338a631142145c606803b06e601a431f8df9160230146c28a47085a05640de821684e7003460181f504e50b7e0068c0302e2062c5fe8ae7181509ce05380af001a300c0b8826e837305c40c3878517f901ce0698d94801b1cd40398c0f0f120032039c3630ed2030c0dc81e900e6149c6038c09183209643b4817114ce298c14d8299181616c417c86710d221abc16f8605089a305a006c36318322ff41398073180e035c006876e84e702dc00e827286c70f241b187898f0e2ff21e4c0b7003a0f24139c2731be90f265af8bfd026a0f223c2ca071cbd09ce0968bfd0ed205c406181470536302c3c281b906c630640398265180e035c17c82730e2a1a523c2c147025a2ff420d866502c2115414c829b0ed206243c281b515651e160c48bff1816301416582b10922066c266886e8ed31da439acb5f14761cd23b4c7850ed11e1e09b8c148f0b079c0398c0703f2300402481d709fa35ea3b4c0b7149207a4600801d1bea07e46048769180d1cd65fe8c090536) (q (ReplayFast.packedGroup 6 0x36a02cc057181e00ac02c8c03015202e407180e5051e301c609835506e902a602b8c0f00b2300c28e81a1183200ac02d800d037202a460341b980ae068460c802b00b6003406283ed060a304a0dbc057181e068460c802b00b60034054c0b506ba304c0628c1101b20f541af83f90632305c19e84e31c661b7c51e840080b3015c60781a1183200ac02d800d149a07a452482d9180a007460080a9018a37d403b83ed025a0d4c0db81a118320fb460983f9182e138c06c83d10106015c6078059080e1c6c37082530aee301c0cf82f7197902a60418057181e016406380e301ca301c6098253043607e41ea872280af06e40f08057180202a40f18c028153068460c84bf0152301a02bc1e10342306425f8c070372039460980d700922924601805704aa07cc16f86e30d3219c46058bfd02ea1c2c4508079182204b41e986c685bf07840d08c19097e301c0dc80e51826035c1fb82df06a21bdc5fe42df86423034608836b05f507860d08c19097e301c2948c03015307cc0dc80e518262ff460a84e5015106e60d08c1907ee06e20d0c1a10a2e146c60181e1041f292460041e183421464607851b1806145c0f081e38b4207a20f0c1a10a2e146460781af1826146c6018a4d180a00ac00681e106a6303460a84e506160fbc0d441e180ee250c23441af81ca1d720d0c1af1826068460783e3181a0d6418a833d0d9e21740f08c0304c603940f18aa303e607bc6028c070f1e30020f0c20f0fde068460783e3035e304c6068359062a0cf436880e500b22934602825f05b2196c06b8c07149207a40f08d1b04f5083e0d085710056016c0028531041e01240d680330a0614aa107c571034214c460783e3181a0d6418a833d1c6601646008a5703c2131460380d703f21e0c16c82591c6d07860d78c130a6e30040d08c0f07c630341ac8315067a1b2472380e5005600346028609034a06a41f38c1104f608641c541af982a0684607835f01b20f8c2358488834306841f483ef182630440d78c0703c20d241848c0d078e28f452b853706d626620f0c1a107d2304c1fa8c1709c613bc50a41af83420fbc608808507ea305c0bc83e91826138c06c83d104b206bc3c08a3d080906be13380b903e607e46018c01036a0d241d941a18056016c00281a1083a301c0f981f91806300402481ad00660c946bd41a1805600340d08c03035e301c07181a8835f068460181af182e1524605817705f20b7c60983d918261e0c3c08d80835f00ac19a876f07ca1814338857d0c861a420d0c02b066a06bc60b817903c2302c1078c0701ae0684338420f835e305c0f08c0b0c0a05e41f2802b066a016c00680e315ba301458085470cfa03642c48c1306fa36f421041e187ca00ac00684bd06c506be16c802b066a107460380d7034219c46058bfd041e0f646098c1506fa06ba0d0c0570056016c00286950d22399c3a981e1155a30440d08c0106420124019426f84de05721bac25507aa0d7c28e80db0dbe38cc73386f2815302a40ba825500ae035c015805b06ea1c6c60b81af0dee0dec1ec83d31832304438484091816361c371437b84aa015c4a340a982ea095402b80d7015230541ba81370d8e036a1aec3f30d550d562728c1486870f541aa86b686830f541fc8c1706ba138c06d4305981e300c12a805901b20f4427a8c1907e60fe46088c17010a0c641ae81791bd906d660380d707ee0fbc60c8c1103d206b40da8c01180a07e434942dd83ca305c1eb80d91492300401c837903f601a432485d1080e137c60a41e594ce298c0f2423d801a08f40d4426f855e0b7211ec0e703bf304c0bdcc0905362ff436d8c0a8257303401d837703e2164460886490ba218fc6df837703e2228460683fd182e2ff452180ad02f604ac5ff40a797fa060413740a394762ff401580d7180e0364609800d0416303c1b380a701461b2c074834100ba147460140e9801a031c06c8c130056035c6038df31832082c0628c0f07ce03a418c8c1083bb37bc6ae40e986ce254205ac0e71be5008e5af813501d2077c603805f181e0f6c60880a7015e01746018c09016a0f445338a630d7a300413d8023047a0c1427583bd083d03a6015800d03ba03a20efc05d03bd03a65af8c07026a029c05683d1001a03143318c0306f6302c17c80e90686137405f819f182a161c00186750a5215e4607836702810d0e17c8b5f015a0f440068a6714c6136c1a18473085a281c5ff8df10c76197c3328df702c2055c24882af042e30121a1ca6714c60d0a1bdcb5f0cc61c1a1a1c6e718220f6c607852903cb1b540f441df8cc6300a009c52103e61dac0098342800b0014316418387d2304a0a7c0fd01fe1c5a095c03b01b216442018c11075a2a92002cbfd029e03ac00283d107ea0fbc1f48c171822304c0c1808501b23872002c01b0256001460981df10e22d7a0efc1df180e035c60a8a3b0bfe35dc322837b1b49077e0028c13004e00341054005805e04ac1a8851717fa053c06c81df182e30540d78b5f083617fc51d8377180e19946bb84c110ba19146018067000a07920d7c137035d106e2ff8d771476191433041df81b200bc09583510a2e10c45fe814f01d6299c531818307ae3874040868517fe300c07e8716825704ac6bb864508362d7c0ef8c030982301c06b85e28cc3035c00745e39476) (ReplayFast.packedGroup 6 0x324c6378b890cc63222057cbef076a2fb2056ca89196d02ae1e784ad0a3e0f1a054c625152d029e1f084e106761bc423640a38bf217c4278407b81f61bfa03cc4c909de0fa422a405987f613fc59a40578096026a028c04900f100e641a83b0804704645e381fb19d5004e1718a4d054500462f885f91b75003e0278049029100361a58454801700bc2ba40098ad202442538224800f129425089e4800b17642db8556800703dc0af400180060014601876f0016039c6098005180600245fe805716be04d400080af0156031c13280071832019431f80110d1100166048bfd00ae2d7c09a800b018e0034600803900020984605825b180a002400286ad14822ffa006c00104c2302c12a8c070602096c0098c048013000402b8b5f0012300c12a826104b607b46038c0b180a3004604830100250026000800b0166015c5af800d0a92302c03d81de8007301c0008257181609543834001800202b45fe800b018e015c5af80031806002409a8c0d0eb63502004cbfd0016015c5af8c1301ce198c6034003815a2ff400580c700ae2d7c0018c010012304c0738c07026a2adc6ca40098012303c1eb83d9182e306429481e48007000c02b8b5f14760514401400997fa015c1ea83e307c2304c60c8023182d000e0d6805716be07a400181fd180d000e005800d01ce05946098c1907aa14a460740018006300c2a480008007015c5af8a3b00062ff400580c700ae2d7c0ba8da280072ff400580c700ae2d7c02981f1180e039c609813502ea003c323863f0012000c4ff400f97fa05d402b8b5f026a0142004c00b018e015c0b88b5e8003302c0078c03181a0164004800117fa060400580c700ae2d7c0518c0701ce304c1b681351b69028e02c808117fe00245fe818100ae2d7c002800d026a397c332816104dd01665fe81810016031c02b8b5f00a638dc70d805917fa002c063805716be014c002800d1826039c60386830ac61cf202cc05702f62d7a007cbfd1816060400580c700ae2d7c029878915be07c460380e718260144323863f001d014600580e718262ff4063805716be002472f8d77181a19146a04013845209e2005c013181e002c02883f5062501460538c130026303c02f805716be01640288c0303e2035c0068add180a028c28b8b011bf218fc60a8a3b0da5028e0538c130026303c02b8b5f00b2014460181f101ae305451d8377025601b2005c0a71826028c02c80511806095402b8b5f03e2035c606803b06da02a4336863f00161aea054c03b06da167a053c013181e0fa4006877a8147029c0518c12814f02a460b805900a2300c12a80d700ae2d7c0f880a71816004c607805f07b20f4c60c8c11011a1c22051c00d0026303c02f80b518320f7c05140b58152305c02c80511806095406b805716be07c40538c0b0026303c02f802b0e1102a60098c0f00be00341eb83dd1826028e56b8c108027028c056801281470144601851d00b2095402b8b5f03e2035c1b2863680270ce402c80511806095402b8b5f03e2035c5fe80a30a2e004c60c802b06ce036c1f08c170152302c3848ae30a5d02a60f88d470cfa37e46bb863f1542000c34b401380b20144601825501ae004a051c05900a2300c12a80d701463064009c3e30025028e02c80511806095402b8b5f0a3a19e413e40698906057a028c05d001a01446098ad71822028c0348c0e81470144609805d001a0fa43bb406980a2304c02e800d00d2305c1f5877680d30144609805d00b2015c5af800d005603141f68c190a320964170867880a3017402c826700ae2d7c006802b03fa0de406280a3036a303c0288c1907f20fcc60b8c1105c22ff423b8d5d00061b4432480688147015c5af837900b207f40518c0f069221f2051c51700ae2d7c1bc805900a230641fc83f3182e30447588e330dbe19ca02cc059180d01a61b0859e80b3015c5af802b00b2145c05480a3180608f45248185180200e405a8c0f0a320d9c60c806907e618fc0ee8c10816b015c5af82dd0305028e02c802b001a146c28e8c190496303a02ccc0900b22a1402b8b5f00ba300c0fa80a31816098405340598056015c5af800d00b202d40fa80a9180630240d4829b07a2028c606837301d2303c51d873681d330346058c1907ea0fbc1f48349182e11d41e385e5059102d602c8c190056003407480b5180503a6074802b001a06a41e8834f181e05fc60983e707d61dc46088c1700ae2d7c042836705c2028c71a417f80ae2d7c1b38c0d068600ec36886490b3d03a6015805716be00340748c03047a2924600818502fe303c10582dd1825061602b80a316bd05fe02b8b5f06ce00e41e8818c81d3016460c802b001a02d606282630056015c5af800d07a202d406d8c0f04160fd41f78c13182e30441bc8271088e05fc0c281a717fe302c60282c10e8e068c60040db86ce18da05ac05716be350c07440598056003402c80c48153015c5af81f503f6083c6014059801a00ac05a8c1300ae2d7c1f98c1107ee303c75886d10c920fe460b837901b2016451d806680b3000c165405780b2145c0548057036e301a02bc0a903423064015805b001a015c6f98c1280af02a402c851700ae303c0d08c190056016c00683d506be03141f9834118221b7c18c8620815301640718c0701ca304c02b8c0f06be0f5428b835508d6))) (q (q (ReplayFast.packedGroup 6 0x27c2fb85b3000e0464093850f1b1a1bac075815712e62374088844102e2070428583cb131503ae1688007023203ac22d897282af0b3c168891e823317e445540eb85a22614003c0070336240a003c0eb094217e42168007089212dc08c8ad5050606643a5869d02ce0a4a08cc2cf129103ae2fc842d000e112425b82cf013e19a416b8949085a17e40038449013e12dc2ea86690b82046416b85f9059e0f0c49c400785a20b3c170809f029a2c3c25b8121000e16cc07585d5030a144c3a58157048a088c59d888b1272116c4a4422383360b7a0abc09f000e16cc16882cf05c203ac2ea814d161e12dc09081850a261d2c11182df02ae116c44588d484470b44167809f01d22c3c090800701d6053425b8185044616cc2ea85130e962b642e0842d08a6222c5c288e908b60d2c1ae42238baa246c14182230591061616882cf0942129415881850593222c4b642b1911623d20c2c18503332b543188cf8830b222c49b40eb859e2c3c09082e101d61284252888b13cd03ae1678b0f024203a417080eb11a22534445833c81d7001c2d982cf161e13540ae80eb090e048425b814d01d20b44170809f0bb61ce435382b111c21f8c6a2825d0f8a26242d985130e1e222c360818518de139c653817703320c52158c2cf05c20ac40cd89068563176c04f82cf05c20a0c58781211116088c1a04007859e03a416882e1000e287c0cd8992800f0b3c5878121096e053407482d1013e0864003424585ae175439c863d0d4e164c66f40079116175455f80070a26143c39c874b1b1a1a9c122894b033622ba122c24505ae1e2c66f42458cfe39f446f423d922a25744f981d58bb604f2049c0cb0125055e2508b1481d30c6416885f101d104f625281110ab5049e2528dcc81d3318c05ec2ff032a064c4c2409f8be2173405e8b0f098e12dc16782e116f6027c2fc82d10be617dc074892504520c9c0a68d370796070409389c108b60d0c11e835e824f25a449488eb1642273a091c5f7152103a64e880bd8be217cc16882cf16f60b8458784c709aa03a41b185f9013e10b469584730bd617dc10c8245017a29541df82db07960fec0e08239039e08c42d6858106a60d24156812d027a114c41a847901d6048c16a829b02ae0ac416483cd03aa049c6158c1d0a9a3942093c1270d6635dc6238c430c8a1cfa164c16916ce07543598b6085630ac40b48b6885630f346208c4d0cc6307a0abc5810562055c6688cc71956198c5cb42b1999e335c65786631745055e2a6890f0cb22552091c36102460f340b48b9b17322e5c17c83248247048c5b18b6d16d20ac42a68954824703440ab863f1b7e048c1658c1a82af019c01d82c918a5048e0b98dbf02460b2c0ab8c210562307a1b0c36116f230e46158c6701a205cc3464361879a05a45d140bd824202f41b082ad028a2ae422942458be20b445bd8b0f098e0b6c2fc85f30bd617c42fb8dad048a0f3a1b1cbdb05b50d8605e8164829f286c22e89ee81d32c3c26884c7059e0b845bd842d0bf234ac16885f1027a053c631845306c2295419083630b5a0e9407482db95ee0b6c2af89ed142e083c5184363914217c4631842d0bd61eb416d855f136a14fc518436189aa134426382e1085a17cc2f58487017a08a419188c709fa0c4c4b284210e8a27420a7cb0f09aa10b416782d10be617ac2f88361017a05742298323118e053c14f85cd05590d8658784c716f60b442f885cd02360ab42308cd902ce32621afc8c905f623c21aec96f0ae625c21acc9071106279a1aac9cf041e27121a4c7ad02c90d0e4b3888311a50c4e2f985eb0e2e0a8a170c42d0bf217cc2f884d3050a0b8422183f30626115a1a0c19b13cd0cf649d820f12b90cee0888109102d0cd649c8111119d0c962a6898c8633131c587431587a63872189c5230b050c2e1568164860b2b2c08a41e383c6260c0c9884085ff210c0cd882482f72c6c50d409f885a17e41ca809f085a0b3c17f830b060a24e44ac845b02f62522185c42d122223dc22d817b12050c1617f8561075a34dc16889ed08b62c3c25b84c709a6261450e81110607352456a42ff86060bfc2b0888313d90c0e1d68d36852b29dc14a42ff8ac2243a17dc2d70e510b8621684d31036112c59b818701790b7e46688d915aa241a16ec90913d22d1c51242db931624244f48a11041e06745128c6310910b6607e8162822b044c08a8032859705d46f842c981a63692148c4a510010a3e1ed8ad084e70f54139427d8a521d8a0bec4e902f904ce0648d88813304cc04c4155854a0552138c07f1b0509be02d8d3a84c71764240426185a234c212dc5b90521092e2db8594847b12945a042298bbe271a112c4b11505086e24b89a6841f12945a4420b809e366a034c18901ee01a20fac2ff060617ea0f9c4871ae107b61ac849883cb12c42b584110789078e0ca819b104507860f48a490a020eaa0efca4d0589077627e8e290a5506fe0f381be837312c416d41b7850e2f820dac49b02a627220d3c56f1009068e2de87748343054c506418d945615cc5184185822225da0c1c091094e354c113417f885605ee263845082e30a0c14a416586b60a7a0b0c2e3050e0a72007cdab001e20b4682413589a62c3a095c97518c6208208cc49d169d03a62de8639197d036e6ce874b0c161bec64d82b4816b) (ReplayFast.packedGroup 6 0x440518021000e0b3c02e88f511b223f40a980d306b20b5c17d883b08ce12dc39587330ae2114430586fb0c6610c415b876d0d52058c12f838904ce030202ec0a3000e0b44087810705a2001c01080a3008601740cd88e102a61e3410d405d91e6235402e88fa821f010c05182d1021e034c0cd88d4821f001c05182d1020f066c46b40d38efa001c0518021059e17dc087810702a6236c68d8123124a01f4096835305e603146e580c700e232b46e18ba081870b646e580c30312115c0c3831306a1028e08185f9074e0b44051811112e5028e00881030bf20e9c088819b13c501e627e8ce080bb12e417d40218bf2040c1d38020808717e45df4015899a1142008cafb0bf22a6c00880150be2318c0218079000e017405184b702ce05b406980db964e2442069c2d70332036c47f405d9226004408889f08023001c02180a3096e132c0088a0d0936054c02e8e7d1225017634d86f908fa109c4f8401185a20b3c00a80110146132c02e85f118c612dc003804300f20b5c08f81290516034a08fc019004e047c17a8a4e8253001c03c80430be2005463180a3096e0b4426582cf0022017409480d38bee04ac48c80d307f504ae141830305261a6c3538cf902a6282a094c5f1096e132c00882d70bb600bc2188453025604a446382f5062504a66318abf044a084c094412b85ae12dc6318abf0bb60c0c5fb82250426243c47b8b33094a18342b088ec825310540c68d370c19042625b84f0802b2bec00a40bf804e045a00ac2cf000e17c42fc801509e213346e584cb0086046c0848853034202fc4894109800e010c03c8193106e204441e828302a634e43988cde808701e402185f118c60b3c0c9881c808708646b78043059e17e42f884f70be617ac0948145021204ac2d68ae309fa2ae2095c2cf0bee0fec08441298146132c08180150be2001c16785f702122bec49a89450252233c43985b30a6618ac29d829712a60704572412992aa15844978701044a24e422f89268213253c2a0887280870b44156804281d716b459740438bf217c46dd8afb0be217e40848015059e001c6e58079023603ac6398129170213dc0298081059e03ac08d8197032605a440b881f1032000422f8151074608dc121823f192e32346408c91192a0c5c0d2804303ee280a094c11b059e001c6e580eb18e604a40228169000104a62fc85f109ee03946fa4109859e0b442fc801115f604241458119828e052c023811e82130a7454d82f480f32bec03c40f1918e2b8a074c2d111b901e603c80a281a720d40e783ca816b160c3524079802a001c16782d1096e13346e580b512f6046c03c891711aa20840a980bf821204dc6364079923e109c24b8078811b054c04640b589960b444c882d1000e25ec24d81570be2318c55f8007059e132c4a284b705a202d42ce842712ea23540a980bf08fe034c28987e30e962b642a9897081a70b442f88c6312ea055c25b80d3057218bc3a78ad90a9625c2069c55112e102fe16888d50be2318c4ba84cb02ae2afc00382cf128a12dc38186190c5e1d3428a87df15b215344b840b582ae17c46318abf000e0b3c2658945096e0b4405a897511aa17041418153036a11f437e87030ca618bc3ef854f12e102d60ab82d1096e01e646e815300f102366348e7c80f311f4088884f0df901ce09588df12fa19fc074405d80ba017c22982f50ecd00562f885f9002a13da010c2cf0669005616780070022372c00a8cd9004208ac1678007016a00446e5823f04e2005466980e704720b442fc8219195a30dc66281a5025a2a6c03c82f502ea032c66d8129040a097432f81431282391c3268ba11a5a081c32e81a9071a02346714021859e001c05a80111b9600546568cd5025a1374168821919b201cc01080bf1742034c13680f1030204a470b866481e3336466d829b199a07c4435865910c502fe096814318f2035c07680be80e7095c12a8cdb05363332010c2cf000e02d40088dcb002a17e42f880211742050c27889af18f205ac66d8c37074603340604021859e001c0088dcb002a32b466a802119b60a6c3318ccc80430b3c00380111b9626bc00ac5f10bf213c40b4801518be02d400a85f101e2052a00ac4dd016a13342658169002a04b416782d1043205cc06880211852123432f86651c3635dc723885d0cea19140cf807318ae08ac11c8c51187e069433b82f518c101ce03982f9187e3184118829b18a2312c0f8848e804302d400a8061099a13240a28afb010e0f0407080210189005605a816902ce0052078c72f044a2a7a00ac12d000e04642468d77002a03c40a18b77046e090c5e781a5176103c600082370486323c0d28c82802b04640788055010200540a1812e802b2ddc1d1824317f22ec400a8bf0825f02040a682050746090c6538c83002a328208ccc6f02862e42064c0c914e102d657d80a3099a13242fc85f1016a13da075c0eb0676201a05ac2cf000e372c08d8205010e08fc07080b5018903066568ce319aa339409780c0816b046c02d805d0eb202d2075c1090216232a074cac30f39027e04f810b021223e204fc8390222204a003c31901d20b4416782e1013e001c08c823d05c203ac483819b11c103ae075894d03aa279a075c33d0bb61cb40cd8976800f001c07541278bf20f0a075c2d101d205ea003c5d505a2)) (q (ReplayFast.packedGroup 6 0xa4614c8290856322941c78466853b066414f42918522221a14cc2990a7627ac24e8a148533225c24e88868523225c5a4886684b7096c43e853b1365096e2a28539113907761188291048e077212bc0491bea041c44a852c848f13f41a58abb048e0ec20eec1dd1a9608c20eec23109fa0a543a48dab03ba10a411fc5bd00560fec2f385f5047d07760ee82950b8e11840e08bf7046213f4114c3fb1b9e157412d82570b1d077611882930bea0f0c0ee823109fa08a42c2852c84af151412b888684530a540158293046213f45fb81c10ad617dc2ae85c70ea208a4482800f0baa0a6414d82c5168a1a7c4914229846215ac5fb85bd0382157414e8229092a096a14ecbf7046215ac2ae85b305020a1c4ab8b45151507761a781dd08a90a5652b823085272a44118429184620a4c1488bdb083e2254343429387d20fb4519429197b61062147c3c3095611440c587c684eb0bb4150427183322a52136cd2100560fec2d585010229030627f80c0816306640198017086202c4080411d85e60472133c56107222d320efc28703be0a8a12ec1470296011c4384257893a128c440425585c631d448e424d8bd20e4a123c1070701090e17680c4847f07dc1c9423d82d6089a118c5c70a6a08c42a085c702520d2c11e8ac9110d08f61188541047e171c0948243114a170411e880308c6091c48c424b88aa2b8c2168d2315c214aa11fc5c7025208c42a08897046e08fc4434247821a364c56d8a7f0e56142c2ce843c848b2a4c1fc8a38847f083c48c42318b8e14d42e3812904620d2c0c28243047e21245138a010b82172c56489e884870d2c2658454847f131c5a1423d82520616015834b08aa133426480c5030a01c41c241838ad2060a046c49b011908e6145829e8463171c09482310b8e14d411bc34b159108c64f484a51422171c22d82dc845718941884225850e062412382a28447040c43b420b934a1852103c4d7018908161028207076a0ebc62c42079a660eec62d40af815e2bcc1d783bb16e5081662e8d3f076e34d208ec4cf089503ce0798248802f005c08e4115802e04520fbc0170415003e00b800e8073005c01c407b802e01ea0f8c017133d075600b88348353005c13a41a5802e0baa0d0c0170819066600b882c832f005c2054191802e2b720c3c0170e11031600b80c4830b005c20b4033802e00ca0c0c56f1af905ce2698a9282e3125c213810d052a10ea0aac0b704f605520b7c153012230b20b6c56b1ad102be0578b6e82af158453a405f85d20a8a02dc4b50bf5005e00b805f00b60e0a0a8c61d0c2904be2d882c31b4104ae12582930b2e16744464077808e01da094c129184e26c42a28898825326dc2a188a2824f286c58c89e2824715b4126411f84d6230a08ecc33166104665718d7a822b04541ce410f886e010419b410b88b6221a056ca89015a043c6124107949206b408385251af5041e0838049149206b4085410f87763302085ca3303ad041e52481ad0a4e35ea07dc0fb144503c62dc84a502222c2a074c3f30749034e2df870c81870b3416240c181e235aa049c7550001023e6bc848c80cb00dc068813b00c901ce0c68a3680b30a3c57c8d5c80871214090818f0725004600889d30ad222ea008c5670aca22d2003c0110042001c039805900860b3c049894b173a17e404783c313c9023e4fe81530be210d469c869b0df21a9c047407380b2066c039409383360162039c007002217e416783c316520164021821913f617e41e1894900e617c46318193106501ce0a98427022234e40c8869b0d461be435386130c2e1db423e8cf9052210fc1ee83b7007e024c26187050c95016600882d1130a016400382d112f501662fc82d100b20b4402182cf00e6247c051c1531a72138432a869a80e7086416882cf000e008402184350be2028c0968c6300e622ba051c0a30dde18ac0888e7d032a2052051c1110f39023e6a28cf903360b5450f89fd11ca26f202cc3c312e5008602c819b00b2010c0108011000e0b444bc86e9024e25ca02ec147023200b421880f9042626ea02cc0a300b20b44008812313020b4429d887880b3028c008805d000e01640a9812313ee14ec444405980b2004400389fa80b3010c010805d1cfa1a6c3538283056a0b5467c86a30c261be405185db002217e42f8849b17c605bc04783c300b20ee43b6847f135a279a02cc0430042017473e869b0d4e0a0c15a82d519f21be400880070bf217c41e18059137e0d5421389bc80b317e42fb80588147010c02e82830bb60084008800705a217c4051897f13ea126c0a98e7d17c61a6c35186f90d4e184c15a8cf902de0b54509844b096e11f423f84270772278438089ca8147028c2af8011142d028e021805d0506176c0108011000e15045f18b290e02319202ec2cf002225240cd8127000e0b3c008893d0086008416886e9122d010e0088903033603a2010c01101460b44010879f03361e62010c0430022028c168802100ba06540604021859e001c01080c30022171c02180a311c6040c0a28a9f0239030e0b180ff005e030a010c0430206008402d81450eb1008606980110146010c010805d05a223540ce880a81a70044051804300420174168810b0183066c404405d91ea042c406402180860044051802118f6219429d89010246236a010c04305a2) (ReplayFast.packedGroup 6 0x18fc0738d0104b203945dc805301c2311403f80c705fe0f8c1ef8d0b093e343217fc64702eb05d465942c980460b2403142fb8b4a35d2095c5b70255079e2dc85d703ce166c5f140af838e03c2049c093015d0bd6041871285e307546e742a7854e21a2155c06311450a9e153890b173e22a2153c89b121622ea010c5bd004106760ce8005136d06762e782a713560aac0ce882e85570a9c4d582ab0336258a164ce950b0506760ce8962854f2c1416482a712c50b265748193105d09162d6824480db034403641ef83de0b22169c5b916150b3622681b285871ac4504429d87a60ebc18d400b80160a72149cd0b07c2344a135c2c30525060e1358182837f08340df41658b7a16ac2d284ff02c909862b6801d039e025c13041658332059215ecac9068a0c12150c28b1659099e5158a371416276c1338a30852728d44188a2f09f6079a10dc1110436363c3ce42218b6e16e447b41f7859e2f0a02ecafb00b9072629a81f7025106d64ae81b5141d07160e288a710bd07160e281c910cd024e00080930442322a147c49b141509b625389da84b7286c12d89b6849f06f4127424b94720ba41504213869a09b20fbc34b0496084a018c1f700622caa10dc1530435097631a86b48463001c169422b871208c2080c2cd1a6101a62f7806880bb017412e8293020217e411541bf8a0a06fa133c5d704cd083e214828e83b70af4107412f83b604ba168c0d90975079618b81e4848b0d6c1514225848a2a4c17482d10c3e1dcc11281a906190bae2df8be885cb070c45c42e196722c22165c2ef041506de14382ef059e0a8c16581b6859b012c16641158852045216fc2ef03bd0b76122858280bb0a9402e42a19b3e0a846918a4508a50a4e0a38293029505861528160837f0a240df42db85c6085a0a4c2a502910b662b6825081e7293407942cd842e093a165ca4d17f5047e08f88a2859322140488860823f047c4c74069956201a42254109809a0422163c30104150b162168b36856328c42af8a2482630ac44ed40af812631f2056c28d015e04c405642998532230a136c5af04d90b0e2ea8606849f093c12442b9832a064c4c342b7908a066c413414f829e2142158c33113dd0a662b38a24852b107c1bf4293808e3592148c32308a50a362f28611193909c61ca85f5075509be0a38aa88273344409c8cb2843f33a4622821f19f509b62d6832884b70ffc4ed42579a7a147468a40d38aba034c45f424783aa09c211fc08714bd08ee54f8bb884631ebc27c859904be13ca100c2cf051a08346bf8201000508a60278760840f136410340c189fa0302112c2ed0449077606c81dc823b187408e420f8582108a0dac5db0369079e2eb855883cb0f4c1cc41dd87aa15ea0d7c5db0d3d06961788c490895061638884d70349049e172820a821b17b42f88248821308ec49541018c4a13da02fc4a50942278a010c03303aa30ca002c00500422fcc433402182022fdc002c0050bba08c42de85c7004210a41e182b71a5e17d40d985ad09fa09b40f4805e816b1a943be85828043042401080050efa02d4084810b052214ec14c410980420406118807d89fa0d2c55d81e714ae35ec1c140218042096a02fc5dd00be0c2a010c0050bba08c42de84fd12c2008421484fd14ae0fec681823e8043001411884fd07f617d401085c71536049c58c8994804308c427e83fb000a17d454d823109fa295c0e08228802b0a1c496400f9b7231ac4f1400580fa2bec03e8231000a14ec00789eb121a28b42ea80150aba15b445e81c301e1005612d853b046216cc18c8a05084e00544ea8021096e355c51440219ad60fea00ac41103ca36141bf400f800a151403e8231001e0a4c2b680150042239a00ac54500fa08c400a80218696091c519840f0b0900564d1882f137222c4231810d16f9003e002854500fa08c42d9818513460c644d48427152217b42fa856b136a266c0848d56800b07744338887000a200c231810d0b020e3c08d8ca8800b083c0ee8867002a003c118889f0a0213fc2d285ab04b601f42de802b15c635ac4dd83191b0a12dc15281e510f60e6c010814504de001408040218056195c0fb802104ad003e00a81dd04b601f410782310b7a00ac14a855d0bce17b42fa856d0b62003c158807d0b6605142788107035d0ac60a18383089a13c214ac3fb046106be15184b7035d00561188abd0029095e44f839b0b66040c07b8257058e06be16a82b10b92229444384a50c7900560ee807d04620a542f685f5002a0ec45718145035e13da00ac1dd10ce083c14a85f70bce005411885bd0056040c15c85ab1ad607540b284b701ee0a94525825710f50ae61d88230852b0f2c1184005829a221c002888e802b01f412d8319046216f400e806f13760ec41e582a50b5635ac2fb887b002a051425b81030006292c12bc8a5060621ca107c2310b7a00ac2d785a90b5a0a2414589250aba15b41d88d7b1b5607dc0a2820f1005077611884fd052a077415c825713bd0ae60ee818500f907760ee8bf71106221a107c8a5110e17542e08d7283bb21f422f888682170774085889683bb14ec50a845b13d501f60ee8231041e0ae416185bd085221dc6d481b308f60a3c03e42c3856a09b215cc231041e0ade1e582b58bea0f0a14cc88313d5083e0ee82910a762854486820f13d5)))) (q (q (ReplayFast.packedGroup 6 0xf6c68583d31a1e0df402ac003190e051c5548076808b34441b78d088077344c0228d1507f2000c643800b00ae3114043816700763322022cd0900aa016468680851a2201ac683817704ca014c5dc8003190e011403b8353153d011602c8d0d010a34440358d0702ee09940298bb90006321c21b8d1300da036406580d71a1e31146808045048201fc35f8def03da342c1be830902fa33a41e583a700e901fe02c8d0d062e000c64384370082043c199850b075a0424674406d80b23434042817704ca014c5dc83170006321c21b80411c6e1b0c19983ad076e1cbc622405380a60dc40688e0d079101ae6888d1300b234340018c870016062c03583eb032233ec6848041086e0c5c0368bb900a60dc406883c90c8215e42aa8333076e311404381871a2a05d417a406d8006321c689806d1a2a033403bc16b188901b6689818b001601ac1f5819119f6097c02c8d0d0aa63444684836f00da342c1be819c80db07b428c8b5680d734440018c8701ce343c272806b177200dc13b406b80ae31146888d0f01b2344c02c8d0d0006321c03680771a1634241d7806b075e356203bc00b010e061c68a818b00b234341fa819119f60794684406d80060d4c1374025804a199c36886f480b3000c643805902ce332202cc0591a262c1c01781f280d71b0c36f81dc80b3015c622806d1a1e01ac68884df07ae000c643872f075a34241b4807708021b7c70d805880ef01b406c8d0e80d72ee406a806a80db015c622800b07ce0efc04d801f074901ae6888bb90006321c01b80e71a120dc4033863f1b7e016604c8cb280af000c074403d81ea32ca01acdc11d5e0a72001c00301f20a7a001cd091a22002c001835306e201da001c0350006332401e8bb9008e2bf201ec061029605a41018c44800700f468880031a16342401a84dd01ce002c27780571772052c1e486450afe11b421a811a80af011c423403d8112000c685800b07ea00ee0c480c4800732cc01d800b007a3114704856f0672342401a80e715d62bb422a84c7099a001c00184eb1992023c687403d867200d422a84c7099a038201dccb3007634341ed800b00ae311468483b71a220d5c07386f500b21b342398d77091a332407b800304ea058a01dc00b00ae311419c803b052605a46d98cc8807734446848357006a137407386f50d9a15fc0028470806b00ec041800b006a0efc02b4035806a2ee4005807f01060df401d83e7083e0c7c5718dcf039100d6622803501ee332403f835301ce04cc31f8dbf010100d6041803b07ce01fc01a8a2306a6311407381330c8219340058ce9083e0eb41e6803d0432087c6808ecf032100ee6868d0900fe0d4c688803b0096011c0278c45177233a4104850b0ef100ee6598d0d007601fc1a9808306fa342c19f8d5c807732cc684807f06a600d40738bb9007601ac31f8dbf091a01b2035cbb901ce01ac0998cb50412377462240839a123444687807f06a602dc6898cb302f203641eb84df01ce020c20087150dbd02de6598d0f1a22139406c807f06a6020c05b8cc901ee0624583813702bd02de687807f1a2213941a9803501ce123404786671a16174c1a5810b08e1023e04782728107002c1d683bb00ae311203fc0831a1234445dc8371033901de03b8bb880db2c74664403580da2ee401a8d0f1a2201fc21a8d0909ca039c6c58dc080db01b4041c00b00ed02062468cb280db0d4c68880351a1e10d4073800b0e020c7c02b8c4506fe02042bf864502662ee45bd84e500d90206073800508dd01b63978d61040a00fe00289cc806b1c0420c80351a1a0d4c6848317086a039c1e186d9188a00fc1db83330d7e169c6f786491aba04cc685837d177100d6380800b07ce107a018ca5b0061003e007814e801702cc05b8c4501ba2ee401a812d0276321c025800a806b02dc62280dd1772037c68080cf1a2600d468780c9010633ec040823303d601b407786488107014c041825305a1020605b8c4501ba2ee402980df1a02033c6898179006a343c27183d7053e16b42d780c715d606ec10a812f057e3324683808105f2365a05bc16b190e048405b80e182d20382090c121199204e40b48c448273033c14f81210ebe33240b38c8701f20f02090c29f016e03f4143815c819f0a7c01a8d0f1a12039c0678bb91b8218fc3248dbf0ba23444659848d199203f4272829d160e3432067c0e71a12032401a8d0f01c603746808c451a2232cc272816b190e011c067864f1c361944246846d199210d458e40cf806a343c57580cf02d2086410e8cc919f6076c09040e781ce344209bcd0d08e60f4c12e839681cf04dc65940e180063322064c0351a1e344403fc3691a11015602a8cb2806b031c07380e101ca31145dc8035027201fc03380c904522c8a03fc0e5177201fc688822986e2342203fc0e1188a01fc074c16b190d01fe688863f1bde038462280b7045201fc6858d09155e344c0b48cc901ee10e203fc0e501ce01fc18f8cb5000a21fa03fc32100fe345420980e88453190432680e51772038462280e71a02343465a8d09076e1cec3bc803d043208742848ce9045233ea09cc0e502722ee203fcd111a12039c680825901ca2ee402980e1188a00d403f80c706e2050431f82ff1a260f940bc864685ff03940708c451a122ee401a837102820bfc0b48cc885ff) (q (ReplayFast.packedGroup 6 0x16fc2fa85e909562a5401c8201046e0174283400b8542002c151404d809200cc094403980720402024c049006236a40608a94809300c46d48a9508521eb42df88c5000201641224039803a093a019c3c30bde1732018c5ad1aea0a2c14482870b52001c21485bf0e0221dc1ca80310bea0402015c28b005a00e2010c2b9056d00060158000801f14cc5f1862b05060a5c43a81c311590006000800f05d2008430d8289035a0a7c15685bd0bba06cc02480fb00bd00862ee85bd0c36012400782e900b60bbc02f803312c20bcc0ae804d0042134c16282e1061d0136174861b0b7a2f6c2b5803905d20ab4179819705de17744b0815d0d16135c1038067003e0134055406783a2025436b4021801e0bbc2ee85bd0c360124174805b00be00cc4b082f302ba019c01080b10b5e0d1465d8a9d08ad019e02682ad0dad017e00782f30efa0314038814480b7012400782f305de0ba42ee85bd009e01ec02f845108a604d4103834500e206642d88387032e183c286823100b5017e024800f05d2186c2ee85bd00660b0a024c00f05d2186c2ee85bd10ee10a40d9807d057a11ec01c4033838200cc0308abf00be00144ec809f052e18ac29985d703c500ce27e81cf055a0592007c00f09fa16b452482a2801f00cc00e8049009e21dc03381730292186c0e085bd00fa07a43b38b3705020014030800f10a227bc0b88a0a80cf013c43b81cf0c36001413c804f0092047c0a282ad1a52349c6488bd5086e04fc41c403380660d142178452806717742de8961033200cc0d682a280cb2d4c3fa40638146086a02ac1c7008f011c02a8897033621ea030c00512210176217829080b32bec10740578222109c0a9808d1aa2119202ac055000a228a02acae91006011c0c9887a80a70cb40ce4047800a173c451404189f6055a01ec7211b9100ee51b82d7131d00e615689ba806f12c40d34015859e0052013c111025500961678251021a025c106803280470a9402e401b800a230c13c811f03a60a9c48c8ad30532296400d826d051e129445b89ee803714cc314862b044e05ac14b40038c3e2bba000c005006a228c52b80031b5a001400080350036009424983c30829006e2de85df085a006c013858106b6008a013c42d0bbe134c013827905ba1632013c35b00c5006e2b88073050a17b41d5801b0a0207a403140258006001401a80270ae201cc0128035000a009c0398571000600040318a5d0c2a0a6c174811f17aa07ec6774027800200dc031802704fa160c1fc8454806f36b400280350006000413c81ab0b06008c0f08a390bea0f0c1108266804f009c0fe81f91765009e5ef81fb19ed009651c8278803709e40f0871106020822001c035000a00ac0008d1b000e33842b684fd03d2000c00d824901be228c012857100e600f413f40258412008c1648581060e0b1a00dc22d0555000e2b68d1b000e338427e81e9000a000c69888a3003606dc039401b8412008c1648581060e049a000c02b000200d400d82ad004e0ec428084ff0b5600040378071028611446e280250189006e00082a5004e0f2c2fa83c31b5a2af404e8035000a295c2fb85ed0762000401b8df50d8a006c04f827b061a0b9c17182e902ba16040398b3e806f140427f8005017203940718211074a027408d809f051a024c45a4001804e0f2c000806f004e36b400280350ada02741d880390b5613fc6e2862d074a0df401b4001804e00041d88a570a0207a2001c00705b1000624580271b5a001401a8a8d000600ec6fa83cb157a17d41e18047013e00040f78c80807728ac05c80e501c6160c68f803b110a2ce4102403d830a1632013c03d020e2a3402080270b060fdc1f6837e808301240838029011629cc003856d047e35ec1528b5c804f00f40388027020e2a3402480350b7a07541788d7507f6179c2f685f507860104029837d00e2015420f83eb08a901566d58b3d009207440d88abf06fa01c4083840f0e3e114c22a82a3084a12dc1218045117e01542e185c50369015645f800500e6105413540538b7a00d40248107151a00f4038802705e207546ba83fb0bce17b402085f507860dfc1a285ed0bea179c0248033059a13b402f8abf036610b40028266808b00145154041816a113c0e884d7059a0a5201ec027009237d405981d507f617d42f680e5006a13dc0028a1b032a214201dc0030a36095a013c107004e08e201bc20513b5009e218802f004e041c0248035006e0d1c0cc84510546062c01d8071018900ee2458125055a00b416d82fd02461d2201bc02d023100d618f82a90b9a188c4e180bc804b02ec0c480eb0065002e160821680073424001800b00ae311401b8d0f09c6016468680e7006a08ea001c0370016343c27180d900b234341ee8003190e0d4c6848041062e0ebc20086df0d863554688400b801601646868d09006e0f740bc80851a22014c5dc805500b234340428d09006e0f740bc800b00a62ee40018c87086e0c5c073835306fa029c685400b996634240018c87006e03d40058bb900ae311454f8003190e03b402c8d0d07ba039c1a9837d004a342a005cd770c8a386c33a80a50006321c6848041006e05e4073800b00c2019c0328a8f06a60fa421084dd033e0bdc13487191a0100de0018c871a22011401d8bb9006e050431f8dbf007900ee02c8d0d0076) (ReplayFast.packedGroup 6 0x3411a801700fe29bc001861f034a01a4093803d1b321494005400d8026173c5a582cf0efe0894008801b1b32062400e800d0251007603c80128037004c5a582e3050e178407f82a3012e114a00bc015123a0834167877f050e178400d81d709fa005a00dc01b038201840e780eb013e03cc066401b82c20052008c015002204b45a54011802a006c08e801080370a1c00a8061021e0b3c2f080d10baa02e406a801b000a007405e8891014a180c3a5892d0032011200ec56d059e178403880b50346007404d81a9018604bc1168724803b01c41678251004a02540918121018a04bc098401b80c202e42ea855f0012029c05780468033046c3d64015802a03ac07980b9000a16d40878219055e038c06f85110a1e180c6c686eb00c204140048109014e066c1698b1701aa072c03a8101065615bc20884b104560f1200ac061001216e408780b901e6029c00c85130e721d2c30080d101e200540e080790089006605e801900be0b3c3bf82870bc2006c27e81de803718e400b4019817a0b3c3bf82ed01f20684258856d02da0f1404a80c507e20fbc22a40118132003c3128007123a0b8c117830c801f0a1c12a8061021e003c05b804701f6070c14b86a1056603e402e80ef00d5003e06d8009806600246d78ac907ea00440188023009a0f0c08f81550271002615a84290062002400783cb0e92074408b824d00f5003e57d8009003e00c4087800f0e020f0c03e80010bde17a42fc811f008a03cc0698137017201cc2c080d900820e44032400f801e0074008803100b1003e0048019009e36b457d810f006203bc081804b0172175c20c81070222003c030401980622bec004801f021a10a435c8393083217d408f8137027e13f41d580d915fe014405640118022007400c801f15f60454010401190ee36bc21480110012030403b804300621c040878103003602cc17580ed0bb200e200dcafb00220024060842901e6040c0878701006209c40e080ed05a6019a008c0090852231443b83c3000217a408f80111b5e2b2408983f5068a04e405d82468023002403e88770056045a004c3c30bde1734018801b002200b400e8429078617a401884b3014201ec040811f123a04cc0044011878600c42f4842900b60f0c018811f095e17e42148011009201b414380211b5e00a46248d98805300a4017811480db063c6d740498bd2012402c818f0266115c07e80850546149c045405984222472024c2e305ce04d2008c3c3096600c40048d1910ed0026018806d078612cc0188011023e176425784930bf2002405f822305a5002652c85d9009201641438b4b1afe07fc004803e80b317644a48091019e30f40ca810d054a031c0c180e0809300440a98c2d035e0162014c3c30966047c2fc8031011200a400c80870efe076402480d70192039c07a816e80930f0c2f7842918c601241ce405d8baa176402e80d0804f029c06d806101b202f424985ef0bea009c2c583310196001454882ca80a7014c09d89d6819b043c1694091819a0244067413f827e28540ca884a827f04fc023406f829a01ba09fc53d033904ee22c819c827311cc26d413788e60ea209ac4731b9504ce239816280df11240374131888a01ba097c39f00dd04b60ac806e82570e840374127890601ba092c4c700dd048e0ad806e824310cc037411f895601ba08ec4a900dd046e216806e814b16e46e3405f80be029201ec5e10079046627e8076822316e402c8a7a821f043c24d806e821f04440bf810e82231294053410f8942035206ec4d300dd028e2b780a2807f03740cd803e800b00145124067800a019a02cc00500b104360028850801f0014007403b800a00ea085c00516e90086002802081b7001406d4109800a2c9a083c00504b50406002813081f7001408f40f9800a05ea008c0050021027e002809e80e7001403940f7800a063207ac0050f4d03ce0028b1281df00144ec40ed800a2302075c005056103a60028d6e81cf00143ea40e5800a1ff2071c0050ff50386002892081bf00144c740dd800a25aa06cc00513b5035e002879681ab001450d40d1800a28da067c0051261033600288ac819700144ac40c9800a1eea063c00510e902fe00288a8817b001469b409385de054408e861d150e0a1c2ee8ab115820c74049820a8173001451840b7800a230a05ac56b197101de2f0828700ed004e48e8287002502ce6b6806e8163110c03740ab829a07fc13140a982221192053c00513dd02962b682cf050e07341068be5123a03ca041c56f0962020a02eca8700dd00f602e803c814701740dc409d80ba060200bc05d002d026e02e81f481330174054409780ba1c5a049c05d0575023e02e81f0811701741ad408580ba2582041c05d14f1020602e81bc80ff01746be407b80ba06ca03bc05d0b6101c6256806f800a282c0378ae900e101be037883c80eb0cbc0ce406f80de064c4bd407180de25ec0cd89fa806f017401b406f8b9e0014505406d80c2011c0e282e480bb36dc02e85bb0b7a04a2013c4a5004d01ae11e82d280cf240c0cd88de80bf07340df405180a20eaa02ec34b0b45016e2df81b31b220e7202cc8ef012222a2026c2a50495012600c80be80730a045f18060806300c401c804f10ed00e621485bf1b520124372803188520e5402688770e02012401880070852))) (q (q (ReplayFast.packedGroup 3 0x2c30f822500ae032a009c0d105f6020c06a8061014e039405c80030196098469c80630d3601c408d8d4d0026011407b8b55147e12dc16a80b1025606640ca89dd0219004e08d84fd0032023c0958212801b005430e803680030004002c0dd02361142000c01309ba0184006810b017a176c1418b5101b20024053805300020154002400180261374000401381aa00240138a9a801b0034008c00f019500360658003001202e400680db059e294c0ff82ef00c202f408781e70ae2037423a400d8172024c0068391007d003605e810f059e07dc0558a52801701c404e4003859e0a1c2e78b4b123a0b8c10680130012) (ReplayFast.packedGroup 2 0x352003c0610212043c002858b0021001600280bc8007000c00a400581d6018400580a70212001421380070196054c04680a901f212dc16a8ab50075001e077800b001a03e2002c0ef000e0bec00580710236068c00280cb002a046416f40058236029c002803b0c4e02a4092806e801703bc03080a70026)) (q (ReplayFast.packedGroup 1 0x1400180d1044a003a001c5fd000a000c007400580c2032c05385db000a04f2000c061000e086406f810f000a04242c580cb01d2005400080a30336) (ReplayFast.packedGroup 0 0x1a80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25562 : (runProg 6 (evenMask 217) (s25562,get4 s25562 0) p25562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h52 h56 h64 h75 h78 h84 h87 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4764 u84 84) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R (R Z5825 u56 56) u120 120),Z1032,Z1032⟩,⟨Z2052,Z6887,Z2052,Z2052⟩,Z3229⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5141 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z6100,Z1235,Z1235⟩,⟨Z2320,(R Z7085 u28 28),Z2320,Z2320⟩,Z3506⟩,⟨⟨(R Z436 u75 75),(R Z5398 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1637,(R Z6456 u28 28),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z7578 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R u7 Z722 7),Z5633,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6738 u28 28),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5854 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z2081 u120 120),(R Z6908 u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z298 u78 78),(R (R Z5189 u84 84) u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z6188 u75 75),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7148 u98 98) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3568⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5519,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z6544 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7636,Z2632,Z2632⟩,Z3830⟩,⟨⟨Z811,Z5666,Z811,Z811⟩,⟨Z1902,(R Z6775 u108 108),Z1902,Z1902⟩,(R u121 Z2950 121),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4885 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z5930,Z1118,Z1118⟩,⟨Z2162,Z6959,Z2162,Z2162⟩,Z3352⟩,⟨⟨(R u71 Z329 71),(R Z5308 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1487,(R Z6264 u98 98),Z1487,Z1487⟩,⟨Z2425,(R Z7278 u75 75),Z2425,Z2425⟩,Z3633⟩,⟨⟨(R u16 Z564 16),(R Z5562 u117 117),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1790 u43 43),(R Z6628 u98 98),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2681 52),(R (R Z7759 u28 28) u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3877⟩,⟨⟨Z864,(R (R Z5714 u56 56) u120 120),Z864,Z864⟩,⟨Z1965,Z6812,Z1965,Z1965⟩,(R u57 Z3019 57),Z4452⟩⟩,⟨⟨⟨Z141,(R Z5071 u84 84),Z141,Z141⟩,⟨(R u7 Z1146 7),Z6029,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2257,(R Z7005 u108 108),Z2257,Z2257⟩,Z3425⟩,⟨⟨(R u71 Z364 71),(R Z5351 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u27 27),(R Z6388 u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u16 Z2461 16),(R Z7379 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3692⟩,⟨⟨(R Z649 u78 78),Z5591,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1825,(R Z6714 u75 75),Z1825,Z1825⟩,(R u62 Z2780 62),Z4010⟩,⟨⟨Z940,Z5768,Z940,Z940⟩,⟨(R u7 Z1995 7),(R (R Z6840 u28 28) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4786 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,(R Z5834 u117 117),Z1047,Z1047⟩,⟨(R Z2056 u56 56),(R Z6891 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6124,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2342,(R Z7103 u108 108),Z2342,Z2342⟩,Z3522⟩,⟨⟨(R u14 Z452 14),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1653 u80 80),Z6472,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,(R (R Z7589 u28 28) u98 98),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u71 Z746 71),Z5637,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6744 u108 108),Z1871,Z1871⟩,(R (R Z2877 u87 87) u117 117),(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6913 u75 75) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3318⟩,⟨⟨(R u7 Z310 7),(R Z5206 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u91 Z1430 91),(R Z6208 u75 75),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2377 126),(R Z7169 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3591⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5535,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1706 u98 98),(R Z6568 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,(R (R Z7693 u28 28) u108 108),Z2658,Z2658⟩,Z3858⟩,⟨⟨(R u1 Z828 1),(R (R Z5684 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1922 u117 117),Z6795,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2960 121),(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4891 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,Z5968,Z1124,Z1124⟩,⟨(R Z2187 u98 98),Z6964,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3359⟩,⟨⟨(R u7 Z335 7),(R Z5329 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1498,(R Z6280 u108 108),Z1498,Z1498⟩,⟨(R u107 Z2432 107),(R Z7322 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3644⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5569 u56 56) u120 120),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1797,Z6644,Z1797,Z1797⟩,⟨(R (R u52 Z2691 52) u56 56),Z7841,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,Z3881⟩,⟨⟨Z882,Z5730,Z882,Z882⟩,⟨(R Z1973 u98 98),Z6818,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u52 Z3079 52),(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5086 u84 84) u90 90),Z164,Z164⟩,⟨Z1187,(R Z6036 u75 75),Z1187,Z1187⟩,⟨Z2261,Z7017,Z2261,Z2261⟩,Z3441⟩,⟨⟨(R Z386 u80 80),(R Z5361 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1586 91),Z6408,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2482,(R Z7491 u28 28),Z2482,Z2482⟩,Z3708⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5601,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1829,Z6719,Z1829,Z1829⟩,(R u62 Z2792 62),(R (R Z4040 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5776 u56 56) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2010 71),(R Z6852 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3198 126),(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5840 u56 56) u120 120),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2067,Z6895,Z2067,Z2067⟩,Z3257⟩,⟨⟨(R u14 Z267 14),(R Z5171 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6144,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2347,(R Z7118 u28 28),Z2347,Z2347⟩,Z3545⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1658 u80 80),(R Z6496 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2610 u98 98) u116 116),(R (R Z7593 u28 28) u108 108),(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,Z3763⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z5651 u56 56) u120 120),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1879,(R (R Z6760 u75 75) u108 108),Z1879,Z1879⟩,(R u57 Z2940 57),Z4236⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4847,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6922 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322⟩,⟨⟨(R u7 Z317 7),(R (R Z5255 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R Z6224 u75 75),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z7204 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3608⟩,⟨⟨Z548,Z5540,Z548,Z548⟩,⟨Z1729,Z6584,Z1729,Z1729⟩,⟨(R (R Z2664 u116 116) u123 123),Z7713,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3863⟩,⟨⟨(R u65 Z845 65),(R (R Z5695 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1926,(R Z6802 u108 108),Z1926,Z1926⟩,(R (R u121 Z2964 121) u123 123),Z4396⟩⟩,⟨⟨⟨Z88,(R (R Z4901 u56 56) u120 120),Z88,Z88⟩,⟨Z1128,(R Z5992 u28 28),Z1128,Z1128⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6978 u108 108),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3382⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5339 u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u126 Z1541 126),Z6356,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2438 107),Z7332,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3651⟩,⟨⟨(R u14 Z606 14),(R Z5577 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1814,Z6664,Z1814,Z1814⟩,Z2729,Z3895⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5740 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z6826,Z1977,Z1977⟩,(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z185,(R (R Z5111 u84 84) u117 117),Z185,Z185⟩,⟨(R Z1206 u56 56),Z6056,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2267 u43 43),Z7056,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R Z5372 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1595,(R Z6420 u98 98),Z1595,Z1595⟩,⟨(R (R Z2503 u80 80) u108 108),Z7513,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3725⟩,⟨⟨Z705,(R Z5613 u117 117),Z705,Z705⟩,⟨Z1833,Z6724,Z1833,Z1833⟩,Z2825,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z976,(R (R Z5787 u56 56) u120 120),Z976,Z976⟩,⟨(R u71 Z2018 71),(R (R Z6859 u98 98) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3203 126),(R (R Z4700 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5849 u117 117),Z1076,Z1076⟩,⟨(R Z2077 u120 120),Z6900,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1369 91),Z6168,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2356 62),(R (R Z7133 u28 28) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3550⟩,⟨⟨(R Z488 u78 78),Z5513,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1672 1),Z6516,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2619 52),Z7613,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3818⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5657,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1894,Z6768,Z1894,Z1894⟩,(R u57 Z2945 57),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,Z5878,Z1113,Z1113⟩,⟨Z2157,Z6931,Z2157,Z2157⟩,Z3328⟩,⟨⟨(R u71 Z322 71),(R (R Z5300 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1472 u30 30),Z6248,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,(R (R Z7267 u75 75) u98 98),Z2404,Z2404⟩,Z3615⟩,⟨⟨Z555,(R (R Z5548 u56 56) u120 120),Z555,Z555⟩,⟨Z1765,(R Z6602 u98 98),Z1765,Z1765⟩,⟨(R u52 Z2674 52),(R Z7749 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3873⟩,⟨⟨(R u65 Z853 65),(R (R Z5706 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1934,(R Z6808 u28 28),Z1934,Z1934⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z6012,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,(R (R Z6993 u28 28) u98 98),Z2253,Z2253⟩,Z3388⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5345 u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1563,Z6368,Z1563,Z1563⟩,⟨(R u107 Z2446 107),(R (R Z7358 u28 28) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3670⟩,⟨⟨Z641,(R (R Z5584 u56 56) u120 120),Z641,Z641⟩,⟨(R u52 Z1821 52),Z6688,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2741,(R Z3986 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5748 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),Z6832,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4562⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5120 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6080,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2313,(R Z7064 u108 108),Z2313,Z2313⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R Z5380 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u16 Z1614 16),(R Z6436 u108 108),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2512 57),Z7547,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5625,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u52 Z1837 52),Z6730,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2842,(R Z4162 u84 84)⟩,⟨⟨(R u52 Z983 52),(R Z5819 u117 117),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2023 71),(R Z6870 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5828 u117 117),Z1038,Z1038⟩,⟨(R Z2053 u56 56),Z6888,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3230⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z6104 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2325,(R Z7091 u108 108),Z2325,Z2325⟩,Z3517⟩,⟨⟨Z440,(R (R (R Z5400 u56 56) u90 90) u120 120),Z440,Z440⟩,⟨Z1641,Z6460,Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z7581,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨(R u7 Z723 7),(R Z5634 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6739,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4834 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1095,Z1095⟩,⟨(R Z2082 u120 120),(R (R Z6909 u75 75) u98 98),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z6192 u75 75),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u62 Z2365 62),(R Z7154 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3569⟩,⟨⟨(R Z514 u27 27),Z5522,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1700 65),(R Z6548 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7668,Z2651,Z2651⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R (R Z5669 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z6778,Z1919,Z1919⟩,(R u121 Z2952 121),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4886 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z5942,Z1119,Z1119⟩,⟨(R (R Z2183 u98 98) u108 108),Z6960,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R Z5310 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1490,Z6268,Z1490,Z1490⟩,⟨(R Z2426 u43 43),Z7309,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3635⟩,⟨⟨Z586,(R (R Z5563 u56 56) u120 120),Z586,Z586⟩,⟨(R Z1791 u43 43),Z6632,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2682 52),(R (R Z7808 u98 98) u108 108),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3878⟩,⟨⟨Z875,Z5715,Z875,Z875⟩,⟨Z1966,(R Z6814 u108 108),Z1966,Z1966⟩,(R u57 Z3020 57),(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z5075 u84 84) u90 90),Z161,Z161⟩,⟨(R u7 Z1148 7),Z6030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,(R Z7009 u98 98),Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u71 Z366 71),(R Z5353 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1580 91),Z6392,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2463 16),(R Z7384 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3694⟩,⟨⟨(R Z650 u78 78),(R (R Z5595 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u52 Z1826 52),Z6715,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u62 Z2781 62),Z4012⟩,⟨⟨(R Z942 u27 27),(R (R Z5771 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1996 7),(R Z6841 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4789 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R (R Z5835 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2057,Z6892,Z2057,Z2057⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5167 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6132 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2344,Z7107,Z2344,Z2344⟩,Z3524⟩,⟨⟨(R u14 Z453 14),(R Z5406 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1655 u80 80),Z6476,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2576 52),(R Z7590 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R (R Z5640 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1873,Z6747,Z1873,Z1873⟩,(R u57 Z2935 57),Z4208⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z5866 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u121 Z2115 121),(R Z6916 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R u7 Z314 7),Z5222,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1439,(R Z6212 u75 75),Z1439,Z1439⟩,⟨(R u126 Z2380 126),(R Z7176 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3593⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5537,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1720,(R Z6572 u98 98),Z1720,Z1720⟩,⟨(R (R Z2660 u116 116) u123 123),Z7698,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3859⟩,⟨⟨(R u1 Z830 1),(R (R Z5690 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1923 u117 117),(R Z6796 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2961 121),Z4372⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4895 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z5976,Z1125,Z1125⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6967 u108 108),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3372⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5330 u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1499,Z6284,Z1499,Z1499⟩,⟨(R u107 Z2433 107),Z7325,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3645⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5570,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u107 Z1799 107),Z6652,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2722,Z3882⟩,⟨⟨Z884,Z5732,Z884,Z884⟩,⟨Z1974,Z6820,Z1974,Z1974⟩,(R (R Z3094 u28 28) u64 64),Z4508⟩⟩,⟨⟨⟨Z165,(R Z5102 u84 84),Z165,Z165⟩,⟨Z1193,Z6040,Z1193,Z1193⟩,⟨Z2262,(R Z7018 u108 108),Z2262,Z2262⟩,Z3443⟩,⟨⟨Z387,(R Z5366 u90 90),Z387,Z387⟩,⟨Z1589,(R Z6410 u28 28),Z1589,Z1589⟩,⟨Z2488,Z7500,Z2488,Z2488⟩,Z3710⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5606,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u52 Z1830 52),Z6720,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u126 Z2815 126),(R Z4121 u84 84)⟩,⟨⟨Z971,(R (R Z5780 u56 56) u120 120),Z971,Z971⟩,⟨(R u71 Z2012 71),(R Z6856 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3199 126),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4797 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5842,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2069,Z6896,Z2069,Z2069⟩,(R Z3258 u123 123)⟩,⟨⟨Z270,(R Z5172 u84 84),Z270,Z270⟩,⟨(R (R Z1311 u28 28) u30 30),Z6148,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,(R Z7124 u108 108),Z2348,Z2348⟩,Z3546⟩,⟨⟨Z470,(R (R (R Z5416 u56 56) u90 90) u120 120),Z470,Z470⟩,⟨Z1659,Z6500,Z1659,Z1659⟩,⟨(R Z2611 u98 98),(R Z7594 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3799⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5652,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1885,Z6765,Z1885,Z1885⟩,(R u57 Z2941 57),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨(R u71 Z318 71),(R (R Z5265 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1464,(R Z6232 u75 75),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R (R Z7217 u28 28) u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3610⟩,⟨⟨Z550,Z5541,Z550,Z550⟩,⟨Z1734,(R Z6588 u108 108),Z1734,Z1734⟩,⟨(R Z2665 u123 123),(R (R Z7742 u28 28) u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R (R Z5699 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1927,Z6805,Z1927,Z1927⟩,(R u62 (R u57 Z2966 57) 62),Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4902 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5996,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6984 u98 98),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R Z5341 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6359,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2439 107),(R Z7339 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3661⟩,⟨⟨(R u14 Z609 14),(R (R Z5578 u56 56) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1818,Z6669,Z1818,Z1818⟩,Z2735,(R Z3979 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5741,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6828,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3124,(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1207 u56 56),Z6060,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,(R Z7058 u28 28),Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u1 Z404 1),(R Z5374 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1598 91),Z6424,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2504 u80 80),Z7515,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3727⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5614 u56 56) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u52 Z1834 52),Z6725,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2836,(R Z4136 u84 84)⟩,⟨⟨(R u52 Z977 52),Z5788,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u71 Z2019 71),(R Z6865 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3206 126),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4822 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5850 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2078,(R Z6901 u75 75),Z2078,Z2078⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z295 u78 78),(R Z5181 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1372 91),(R Z6172 u75 75),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7145 u98 98),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3563⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5514,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1674 1),(R Z6520 u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u52 Z2620 52),(R Z7614 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3823⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5660 u56 56) u120 120),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1895,Z6770,Z1895,Z1895⟩,(R u57 Z2946 57),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4879 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5898,Z1114,Z1114⟩,⟨Z2159,Z6948,Z2159,Z2159⟩,Z3337⟩,⟨⟨(R u71 Z324 71),Z5301,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1475,Z6252,Z1475,Z1475⟩,⟨Z2411,(R (R (R Z7268 u75 75) u98 98) u108 108),Z2411,Z2411⟩,Z3619⟩,⟨⟨(R u16 Z557 16),Z5550,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1787 u43 43),(R Z6604 u98 98),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2675 52),(R (R Z7750 u28 28) u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3874⟩,⟨⟨(R u65 Z854 65),Z5707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z6809,Z1937,Z1937⟩,(R u126 (R u121 Z2992 121) 126),Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6016 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z6995 u28 28),Z2254,Z2254⟩,Z3390⟩,⟨⟨(R u7 Z344 7),(R (R Z5348 u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1568,Z6376,Z1568,Z1568⟩,⟨Z2451,(R Z7366 u108 108),Z2451,Z2451⟩,Z3689⟩,⟨⟨Z644,(R (R Z5585 u56 56) u120 120),Z644,Z644⟩,⟨Z1822,(R Z6700 u108 108),Z1822,Z1822⟩,Z2744,(R Z3988 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5750 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6835 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4580 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6081,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2316,Z7067,Z2316,Z2316⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R Z5381 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6440,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R (R Z5629 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1838 52),(R Z6731 u75 75),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2848 u56 56),(R Z4168 u84 84)⟩,⟨⟨(R u52 Z986 52),(R (R Z5820 u56 56) u120 120),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2024,(R Z6874 u108 108),Z2024,Z2024⟩,(R u126 Z3210 126),(R (R Z4721 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4767 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,(R (R Z5829 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z2054 u56 56),Z6889,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3231⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),Z6108,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z7096,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u14 Z446 14),(R Z5401 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1643,(R Z6464 u98 98),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z7585,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨(R u7 Z725 7),(R (R Z5635 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6740 u98 98),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4835 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R (R Z5860 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z6911 u75 75),Z2083,Z2083⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1426 91),(R (R Z6196 u28 28) u75 75),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7158,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3570⟩,⟨⟨(R Z515 u43 43),Z5525,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1701 65),(R Z6552 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7672,Z2652,Z2652⟩,Z3837⟩,⟨⟨(R u1 Z817 1),Z5670,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),Z6793,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2958 121),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4887,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z5956,Z1121,Z1121⟩,⟨(R Z2185 u108 108),(R Z6961 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5311 u56 56) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1495,Z6272,Z1495,Z1495⟩,⟨(R Z2427 u43 43),(R Z7316 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3641⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z5565,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u107 Z1793 107),Z6634,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 Z2686 52),(R (R Z7812 u98 98) u108 108),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3879⟩,⟨⟨Z877,Z5716,Z877,Z877⟩,⟨(R Z1971 u98 98),Z6815,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u57 Z3029 57),Z4467⟩⟩,⟨⟨⟨Z162,(R (R Z5081 u84 84) u90 90),Z162,Z162⟩,⟨(R u7 Z1149 7),Z6031,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,(R (R Z7012 u98 98) u108 108),Z2259,Z2259⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R Z5356 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1583,Z6400,Z1583,Z1583⟩,⟨(R u16 Z2472 16),(R Z7394 u108 108),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3696⟩,⟨⟨Z651,Z5596,Z651,Z651⟩,⟨Z1827,Z6717,Z1827,Z1827⟩,(R u62 Z2789 62),Z4018⟩,⟨⟨(R Z943 u27 27),Z5772,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1997 7),(R Z6843 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3195 126),(R (R Z4664 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4792 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,(R (R Z5836 u56 56) u120 120),Z1054,Z1054⟩,⟨Z2058,(R Z6893 u98 98),Z2058,Z2058⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5168 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),Z6136,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,(R Z7108 u28 28),Z2345,Z2345⟩,Z3531⟩,⟨⟨Z456,(R (R (R Z5409 u56 56) u90 90) u120 120),Z456,Z456⟩,⟨(R Z1656 u80 80),Z6484,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2593,(R Z7591 u28 28),Z2593,Z2593⟩,Z3757⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1874,(R Z6751 u75 75),Z1874,Z1874⟩,(R u57 Z2936 57),Z4224⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5867 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6918,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3320⟩,⟨⟨(R u7 Z315 7),Z5233,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6216 u75 75),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R (R Z7184 u75 75) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596⟩,⟨⟨Z546,(R Z5538 u117 117),Z546,Z546⟩,⟨Z1723,Z6576,Z1723,Z1723⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7705 u98 98),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6797,Z1924,Z1924⟩,(R u121 Z2962 121),Z4392⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z5984,Z1126,Z1126⟩,⟨(R u107 Z2226 107),Z6971,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R Z5333 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),Z6292,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2434 107),(R Z7328 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3647⟩,⟨⟨Z599,Z5571,Z599,Z599⟩,⟨(R u107 Z1805 107),Z6656,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2723,Z3885⟩,⟨⟨Z897,Z5736,Z897,Z897⟩,⟨(R Z1975 u98 98),Z6822,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123),Z4516⟩⟩,⟨⟨⟨Z166,(R Z5107 u84 84),Z166,Z166⟩,⟨Z1203,Z6048,Z1203,Z1203⟩,⟨(R Z2264 u43 43),(R Z7037 u75 75),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1591 91),(R Z6412 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2501 u108 108),Z7501,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3713⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5610,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1831,Z6722,Z1831,Z1831⟩,(R u126 Z2816 126),(R Z4123 u84 84)⟩,⟨⟨Z973,(R (R (R Z5783 u56 56) u117 117) u120 120),Z973,Z973⟩,⟨(R u71 Z2013 71),(R Z6857 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u117 117),(R (R Z5844 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2071,(R Z6897 u108 108),Z2071,Z2071⟩,(R Z3259 u123 123)⟩,⟨⟨Z289,(R Z5173 u84 84),Z289,Z289⟩,⟨(R Z1312 u28 28),Z6152,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),(R (R Z7129 u28 28) u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547⟩,⟨⟨Z481,(R Z5417 u90 90),Z481,Z481⟩,⟨(R u1 Z1663 1),Z6508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z7596 u28 28),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z3801⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5653,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1888,Z6766,Z1888,Z1888⟩,(R u57 Z2943 57),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4864 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,(R Z5871 u117 117),Z1109,Z1109⟩,⟨Z2136,Z6926,Z2136,Z2136⟩,Z3324⟩,⟨⟨(R u71 Z319 71),Z5266,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1470 u30 30),Z6240,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2396 u78 78),(R (R Z7223 u75 75) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3611⟩,⟨⟨(R u16 Z551 16),Z5543,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1735,Z6592,Z1735,Z1735⟩,⟨(R u52 Z2668 52),(R (R Z7743 u28 28) u98 98),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z6806,Z1928,Z1928⟩,(R u62 (R u57 Z2970 57) 62),Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5059 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z6004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6986,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R Z5342 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,Z6360,Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R Z7349 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3663⟩,⟨⟨Z615,(R (R (R Z5581 u56 56) u117 117) u120 120),Z615,Z615⟩,⟨Z1819,Z6672,Z1819,Z1819⟩,Z2738,(R Z3980 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5744 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6829 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3125 57) 62),Z4548⟩⟩,⟨⟨⟨Z189,(R Z5113 u84 84),Z189,Z189⟩,⟨Z1222,Z6068,Z1222,Z1222⟩,⟨Z2304,Z7059,Z2304,Z2304⟩,Z3471⟩,⟨⟨(R u1 Z405 1),(R Z5375 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1603 u87 87),Z6428,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R Z2505 u80 80) u108 108),Z7516,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3729⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5615,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u52 Z1835 52),Z6726,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2837,(R Z4138 u84 84)⟩,⟨⟨(R u52 Z980 52),Z5817,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u71 Z2021 71),Z6868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4823 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5851 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z2079 u120 120),(R Z6904 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3293 126)⟩,⟨⟨Z296,(R (R (R Z5184 u56 56) u84 84) u120 120),Z296,Z296⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z6180 u75 75),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u62 Z2360 62),(R Z7146 u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564⟩,⟨⟨(R Z490 u90 90),(R Z5517 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1677 1),Z6524,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2623 52),Z7617,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3824⟩,⟨⟨(R u16 Z777 16),Z5662,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1897,(R Z6771 u98 98),Z1897,Z1897⟩,(R u57 Z2947 57),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4880 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z5918,Z1115,Z1115⟩,⟨Z2160,(R Z6949 u28 28),Z2160,Z2160⟩,Z3341⟩,⟨⟨(R u71 Z326 71),(R (R Z5304 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1481,(R Z6256 u28 28),Z1481,Z1481⟩,⟨Z2417,(R Z7273 u75 75),Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u16 Z559 16),Z5559,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1788,(R (R Z6616 u98 98) u108 108),Z1788,Z1788⟩,⟨(R u52 Z2676 52),(R Z7753 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3875⟩,⟨⟨(R u65 Z856 65),Z5709,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,(R Z6810 u98 98),Z1952,Z1952⟩,(R u126 (R u121 Z2996 121) 126),Z4420⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5069 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z6020,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,(R Z6996 u28 28),Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1574 u27 27),Z6380,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2454,(R Z7370 u98 98),Z2454,Z2454⟩,Z3690⟩,⟨⟨(R Z646 u78 78),Z5586,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1823,Z6708,Z1823,Z1823⟩,Z2772,Z3996⟩,⟨⟨Z917,Z5761,Z917,Z917⟩,⟨(R u7 Z1992 7),Z6836,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3151 121) 126),Z4582⟩⟩,⟨⟨⟨Z194,(R (R (R Z5135 u56 56) u84 84) u120 120),Z194,Z194⟩,⟨(R (R Z1232 u87 87) u120 120),Z6084,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2318,Z7083,Z2318,Z2318⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R Z5390 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,Z6448,Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z7571,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),Z5630,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1851,Z6732,Z1851,Z1851⟩,(R Z2850 u56 56),(R Z4171 u84 84)⟩,⟨⟨(R u52 Z989 52),Z5821,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2030,(R Z6884 u75 75),Z2030,Z2030⟩,Z3211,(R (R Z4724 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4785 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1046,Z1046⟩,⟨(R Z2055 u56 56),Z6890,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6116,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u14 Z447 14),(R Z5402 u90 90),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1650,Z6468,Z1650,Z1650⟩,⟨(R Z2556 u117 117),(R Z7588 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3753⟩,⟨⟨(R u71 Z745 71),Z5636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),Z6741,(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,(R (R Z2876 u87 87) u120 120),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4836,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),(R (R Z5861 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6912 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1427 91),(R Z6200 u75 75),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7159 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3589⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5529 u56 56) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u65 Z1704 65),(R Z6560 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R (R Z7689 u28 28) u98 98),Z2655,Z2655⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5671,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),Z6794,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2959 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R Z5964 u75 75),Z1123,Z1123⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6963 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3357⟩,⟨⟨Z334,Z5312,Z334,Z334⟩,⟨Z1496,Z6276,Z1496,Z1496⟩,⟨(R u107 Z2428 107),Z7320,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3642⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5568 u117 117),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u107 Z1796 107),Z6636,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R u52 Z2689 52) u56 56),Z7822,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,Z3880⟩,⟨⟨Z879,Z5725,Z879,Z879⟩,⟨(R Z1972 u98 98),Z6817,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3071,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z163,Z163⟩,⟨Z1182,Z6032,Z1182,Z1182⟩,⟨Z2260,(R Z7015 u98 98),Z2260,Z2260⟩,Z3430⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1585 91),Z6404,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2475 u64 64),Z7490,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3707⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5598,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u52 Z1828 52),Z6718,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2790 62),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),Z5773,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2007 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3197 126),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4795 u90 90) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u87 87),Z5837,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2061,Z6894,Z2061,Z2061⟩,Z3247⟩,⟨⟨Z247,(R (R (R Z5169 u56 56) u84 84) u120 120),Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z6140 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,(R Z7114 u108 108),Z2346,Z2346⟩,Z3534⟩,⟨⟨(R u14 Z458 14),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1657 u80 80),Z6492,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z7592 u28 28),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,Z3759⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R (R Z5650 u56 56) u120 120),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1876,(R (R Z6756 u75 75) u98 98),Z1876,Z1876⟩,(R u57 Z2938 57),Z4232⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4846 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z5868,Z1106,Z1106⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6920,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3321⟩,⟨⟨(R u7 Z316 7),Z5245,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1447,(R (R Z6220 u75 75) u108 108),Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R Z7187 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3606⟩,⟨⟨(R u16 Z547 16),(R (R Z5539 u56 56) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1726,Z6580,Z1726,Z1726⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7708 u98 98) u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5692,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6799,Z1925,Z1925⟩,(R u121 Z2963 121),Z4393⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4900 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5988,Z1127,Z1127⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6976,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),Z6352,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2437,Z7331,Z2437,Z2437⟩,Z3649⟩,⟨⟨(R u14 Z605 14),(R (R Z5574 u56 56) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u107 Z1808 107),(R Z6660 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2726,Z3886⟩,⟨⟨Z909,Z5737,Z909,Z909⟩,⟨(R Z1976 u98 98),(R Z6825 u108 108),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R Z3120 u108 108) u123 123),Z4524⟩⟩,⟨⟨⟨Z182,(R Z5108 u84 84),Z182,Z182⟩,⟨(R Z1205 u56 56),Z6052,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2266 u43 43),(R (R Z7049 u75 75) u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3449⟩,⟨⟨(R u1 Z392 1),(R Z5371 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1592 91),Z6416,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7512 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3715⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5612,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u52 Z1832 52),(R Z6723 u98 98),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 Z2818 126),(R Z4124 u84 84)⟩,⟨⟨(R u52 Z974 52),(R (R Z5786 u56 56) u120 120),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u71 Z2016 71),(R Z6858 u98 98),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3202 126),(R (R Z4699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2074,Z6898,Z2074,Z2074⟩,(R Z3260 u123 123)⟩,⟨⟨Z292,(R (R (R Z5175 u56 56) u84 84) u120 120),Z292,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),Z6160,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R Z7131 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3548⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5511,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z6512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7612,Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5656,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1893,Z6767,Z1893,Z1893⟩,(R u57 Z2944 57),Z4248⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4865 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z5872 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2151,(R Z6928 u108 108),Z2151,Z2151⟩,Z3326⟩,⟨⟨(R u71 Z320 71),Z5287,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1471 u30 30),Z6244,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,(R (R Z7266 u75 75) u98 98),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u16 Z553 16),Z5544,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1736,Z6600,Z1736,Z1736⟩,⟨(R u52 Z2670 52),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R (R Z5705 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z6807,Z1931,Z1931⟩,(R u62 (R u57 Z2971 57) 62),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5065 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z6008,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6988 u108 108),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,Z3386⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5344 u90 90),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1557,(R Z6364 u28 28),Z1557,Z1557⟩,⟨(R u107 Z2444 107),Z7352,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3668⟩,⟨⟨Z625,(R Z5583 u117 117),Z625,Z625⟩,⟨Z1820,Z6680,Z1820,Z1820⟩,Z2740,Z3984⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3129 57) 62),Z4560⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5119 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6076,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2310,Z7062,Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z6432,Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u108 108),Z7521,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3732⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5616,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1836,(R Z6727 u108 108),Z1836,Z1836⟩,Z2839,(R Z4140 u84 84)⟩,⟨⟨Z982,Z5818,Z982,Z982⟩,⟨(R u71 Z2022 71),Z6869,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5852,Z1082,Z1082⟩,⟨(R Z2080 u120 120),(R Z6905 u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z6184 u75 75),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u62 Z2362 62),(R Z7147 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3566⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5518 u56 56) u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1678 1),Z6532,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2630,Z7622,Z2630,Z2630⟩,Z3825⟩,⟨⟨(R u16 Z783 16),Z5665,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1899,Z6772,Z1899,Z1899⟩,(R u57 Z2948 57),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,Z5926,Z1116,Z1116⟩,⟨Z2161,(R Z6955 u108 108),Z2161,Z2161⟩,Z3351⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1484,Z6260,Z1484,Z1484⟩,⟨(R Z2423 u43 43),(R (R Z7274 u75 75) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3632⟩,⟨⟨Z561,Z5561,Z561,Z561⟩,⟨(R Z1789 u43 43),(R Z6620 u98 98),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u52 Z2680 52),(R Z7754 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3876⟩,⟨⟨Z859,Z5710,Z859,Z859⟩,⟨Z1954,Z6811,Z1954,Z1954⟩,(R u126 (R u121 Z2997 121) 126),Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z6028,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R (R Z6997 u28 28) u108 108),Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u71 Z363 71),(R Z5350 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1578 u27 27),Z6384,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2459,Z7378,Z2459,Z2459⟩,Z3691⟩,⟨⟨(R Z647 u78 78),Z5588,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u52 Z1824 52),Z6713,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2777 62),Z4006⟩,⟨⟨(R Z938 u27 27),Z5766,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1993 7),Z6838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5136 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6092,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2319,Z7084,Z2319,Z2319⟩,Z3505⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,Z6452,Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z7577,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R u7 Z720 7),Z5632,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),Z6735,(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,(R (R Z2872 u117 117) u120 120),(R Z4172 u84 84)⟩,⟨⟨Z1023,Z5822,Z1023,Z1023⟩,⟨Z2041,Z6885,Z2041,Z2041⟩,Z3228,(R (R Z4728 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25562 ok25562)
