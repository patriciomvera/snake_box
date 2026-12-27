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
private def s26276 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112157300195368) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 9150593979034708475980) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451359) (lf 1130534361642156102) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325))) (node (node (lf 253963) (lf 1008900881645305900) (lf 253963) (lf 253963)) (node (lf 1153027620231119024) (lf 126459138850916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 936857579513495620) (lf 3408225) (lf 3408225))) (node (node (lf 119859250946194) (lf 1144037459110920244) (lf 119859250946194) (lf 119859250946194)) (node (lf 99740291179273090748661770) (lf 1130488178797658132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403)) (lf 123151745187851)) (node (node (lf 26940786663433) (lf 9150539929242110165056) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632900) (lf 1130534359494672422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1148555359906676926) (lf 1071946878649925654) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 105563317338136))) (node (node (node (lf 106663500726404) (lf 15033172008) (lf 106663500726404) (lf 106663500726404)) (node (lf 12752191666) (lf 119860995244116) (lf 12752191666) (lf 12752191666)) (node (lf 141302345490641) (lf 134706147213400) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440955) (lf 101166210547750) (lf 3440955) (lf 3440955))) (node (node (lf 1812127763) (lf 918836583665713204) (lf 1812127763) (lf 1812127763)) (node (lf 55531042086981) (lf 137999716098084) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 7674755336560062316552) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457387) (lf 1071984262045827160) (lf 3457387) (lf 3457387))) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082829) (lf 138001460477974) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 101165002047508) (lf 2039929) (lf 2039929)) (lf 981896874993221643)) (node (node (lf 12550774955) (lf 139650862661696) (lf 12550774955) (lf 12550774955)) (node (lf 66526963769429) (lf 1103486374122078256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 104459510726678) (lf 3178761) (lf 3178761)) (lf 9150539907251877609496))) (node (node (node (lf 73735) (lf 11543150636) (lf 73735) (lf 73735)) (node (lf 102816351084699) (lf 14227947604) (lf 102816351084699) (lf 102816351084699)) (node (lf 1035953273856082082) (lf 8781280757807751200776) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 1044928579018358826) (lf 3162439) (lf 3162439))) (node (node (lf 116558232961156) (lf 954873077803057204) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535120453701) (lf 1130500272620437512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 7305577262904345001996) (lf 7315742765) (lf 7315742765)) (lf 3449251)) (node (node (lf 6644129827) (lf 9371900854828492554298) (lf 6644129827) (lf 6644129827)) (node (lf 7449731143) (lf 1130517866014703642) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 828755799856988180) (lf 2056411) (lf 2056411)) (lf 16643981323)) (node (node (lf 103915460059277) (lf 119860189937736) (lf 103915460059277) (lf 103915460059277)) (node (lf 104576584825608357357961290) (lf 16443179076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 747682206444732442) (lf 3162391) (lf 3162391)) (lf 139648178307096))) (node (node (node (lf 13423018121) (lf 8265060173910305767468) (lf 13423018121) (lf 13423018121)) (node (lf 140200686117051) (lf 1144034160576118874) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273252903) (lf 693629115311538184) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8781695110963702595632) (lf 3391829) (lf 3391829))) (node (node (lf 48929945329673) (lf 1008922871206674484) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874249) (lf 1103463281961631756) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007735) (lf 1071933684510277644) (lf 1007735) (lf 1007735)) (lf 3441023)) (node (node (lf 94569074278532) (lf 1144016568390074426) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 1103478676869480486) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 81369766592532) (lf 2007229) (lf 2007229)) (lf 1008889885857579032)) (node (node (lf 1958065) (lf 8265096220299510841420) (lf 1958065) (lf 1958065)) (node (lf 761947) (lf 1103509464806129726) (lf 761947) (lf 761947)) (node (lf 3195173) (lf 909811793030365210) (lf 3195173) (lf 3195173)) (lf 864793387331960872)))) (node (node (node (node (lf 286731) (lf 1008922871206674472) (lf 286731) (lf 286731)) (node (lf 1466531) (lf 9371972922318135263308) (lf 1466531) (lf 1466531)) (node (lf 15101321435) (lf 1103509465611436106) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 1071946878650187812) (lf 3244337) (lf 3244337))) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 8560081958509419560968) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391845) (lf 1071971067906097220) (lf 3391845) (lf 3391845))) (node (node (lf 172045) (lf 1144039658134208564) (lf 172045) (lf 172045)) (node (lf 119860459299010) (lf 792714906532446228) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 8781442889593360089100) (lf 1728691) (lf 1728691)) (lf 139646432870411)) (node (node (lf 57727649128485) (lf 9150566950839874437184) (lf 57727649128485) (lf 57727649128485)) (node (lf 134155184283858) (lf 138000118349866) (lf 134155184283858) (lf 134155184283858)) (node (lf 17249018081) (lf 855780690384781334) (lf 17249018081) (lf 17249018081)) (lf 109961363914776))) (node (node (node (lf 2483101701) (lf 15435874344) (lf 2483101701) (lf 2483101701)) (node (lf 12953526425) (lf 8486511196778003169364) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564942032) (lf 5460866824533992112136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 1071947978161815590) (lf 3244351) (lf 3244351))) (node (node (lf 14161240211) (lf 102261695397940) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 1103458883646619656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030211084363) (lf 1044909887320686600) (lf 61030211084363) (lf 61030211084363)) (lf 3162479)) (node (node (lf 794649) (lf 109963645616186) (lf 794649) (lf 794649)) (node (lf 990906280989769868) (lf 138003608223766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1693419988264583256) (lf 1071938082556788756) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 14227767307)) (node (node (lf 26941055131685) (lf 8412634141893413404744) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865689) (lf 1103490772168654896) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 114354578554902) (lf 3293449) (lf 3293449)) (lf 119856968712216))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (node (lf 9224227823600260169882) (lf 9372062998708729348180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 828743704423596040) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 936849889374634032) (lf 3293511) (lf 3293511))) (node (node (lf 1252013892092182534) (lf 1117002666804314164) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 48933703852103) (lf 137997836648456) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429720636300764741676) (lf 8191020978444014092300) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)) (node (node (lf 15235063971) (lf 119859250413626) (lf 15235063971) (lf 15235063971)) (node (lf 101553310987325458780586000) (lf 1130534358689366042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893021) (lf 8560081965106489327636) (lf 893021) (lf 893021)) (lf 1026904284635398168)) (node (node (lf 130304007577741) (lf 9150593976835685220424) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610379350171) (lf 16443179096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 765696603612069914) (lf 3293463) (lf 3293463)) (lf 981879282806915112))) (node (node (node (lf 614411) (lf 9371864818334892130348) (lf 614411) (lf 614411)) (node (lf 17114325179) (lf 1026943867457142880) (lf 17114325179) (lf 17114325179)) (node (lf 108203214755541699262988326) (lf 6493992579054663139336) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178841) (lf 130854232637508) (lf 3178841) (lf 3178841))) (node (node (lf 12349284500) (lf 14227767348) (lf 12349284500) (lf 12349284500)) (node (lf 128106595147913) (lf 1130493675819008012) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 8781343810401557757964) (lf 1007715) (lf 1007715)) (lf 981868287690473483)) (node (node (lf 125355869642884) (lf 7822320312737077985344) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 1130507971215212582) (lf 14295916739) (lf 14295916739)) (node (lf 9445858999802391134396) (lf 8781587009179482718228) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 10200973336)) (node (node (lf 1564839) (lf 116561923440716) (lf 1564839) (lf 1564839)) (node (lf 6241820749) (lf 138002265882692) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 747687704002871332) (lf 3260711) (lf 3260711)) (lf 12482723880)))) (node (node (node (node (lf 548899) (lf 1117009263874179112) (lf 548899) (lf 548899)) (node (lf 1387172460461703204) (lf 1117004865827848268) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 139653010940122) (lf 138002668650576) (lf 139653010940122) (lf 139653010940122)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413))) (node (node (lf 139273) (lf 9371981911925203976236) (lf 139273) (lf 139273)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 57731139051561) (lf 101164197281800) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 8560226109981379395658) (lf 3539301) (lf 3539301))) (node (node (lf 253979) (lf 139646433312820) (lf 253979) (lf 253979)) (node (lf 14631395522) (lf 1130531059751780372) (lf 14631395522) (lf 14631395522)) (node (lf 958549) (lf 101164465717260) (lf 958549) (lf 958549)) (lf 1026922976333217803)) (node (node (lf 10920940888539839889416) (lf 123158187999296) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 134155184283796) (lf 138000118513706) (lf 134155184283796) (lf 134155184283796)) (node (lf 3187075) (lf 936845484885409814) (lf 3187075) (lf 3187075)) (lf 8265060162915189489688))) (node (node (node (lf 4630683653) (lf 139646433312808) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261784) (lf 9371954912317672259668) (lf 136352328261784) (lf 136352328261784)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 828759099868315690) (lf 3408193) (lf 3408193))) (node (node (lf 5704458261) (lf 954868679756480564) (lf 5704458261) (lf 5704458261)) (node (lf 12027736542807803314182) (lf 134699301388296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (lf 3342703)) (node (node (lf 4362280977) (lf 918836585679126586) (lf 4362280977) (lf 4362280977)) (node (lf 5436465227) (lf 1130494776270176282) (lf 5436465227) (lf 5436465227)) (node (lf 140754200461496) (lf 8781343814799604269076) (lf 140754200461496) (lf 140754200461496)) (lf 119853881704459)) (node (node (lf 11068262641749675245580) (lf 8265096218100487585864) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426767385) (lf 1130517867491098672) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 936859778536783894) (lf 3244301) (lf 3244301)) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 105564659515436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611234) (lf 765686706262425608) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244363) (lf 8781505959779352690736) (lf 3244363) (lf 3244363))) (node (node (lf 1677910037) (lf 1008918473160097844) (lf 1677910037) (lf 1677910037)) (node (lf 57729259986953) (lf 1103496267042521096) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 747674506507763724) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 1351717) (lf 9371954898024021098554) (lf 1351717) (lf 1351717)) (node (lf 12396644407632368042000) (lf 792723702625468452) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056413) (lf 909828289731313684) (lf 2056413) (lf 2056413)) (lf 7527046284777389129752)) (node (node (lf 8707709976289488486564) (lf 9371972920119112007752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9224371956933029675210) (lf 138001460527166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 765696604954247194) (lf 3375389) (lf 3375389)) (lf 11543085096))) (node (node (node (lf 112711552835717) (lf 9150539918246993887276) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028272) (lf 126458870415456) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608413863) (lf 8560027915313891016712) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 1044949475108126800) (lf 3391835) (lf 3391835))) (node (node (lf 6107127827) (lf 119853881704500) (lf 6107127827) (lf 6107127827)) (node (lf 1044949476249747592) (lf 1130500272888872972) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 811059) (lf 6272640659568023879692) (lf 811059) (lf 811059)) (lf 327687)) (node (node (lf 10847144904496058220550) (lf 7822338327135587500096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728659) (lf 1130512369261789222) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 738675003700232214) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 7822257240352062128152)) (node (node (lf 35737416605737) (lf 8412697194487219961932) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853205) (lf 138003608223812) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 765702102512386084) (lf 3408169) (lf 3408169)) (lf 1008911876090232872)))) (node (node (node (node (lf 1597573) (lf 119853881704488) (lf 1597573) (lf 1597573)) (node (lf 12819308723) (lf 8265123246295321624660) (lf 12819308723) (lf 12819308723)) (node (lf 6510338129) (lf 1130534362313244752) (lf 6510338129) (lf 6510338129)) (node (lf 3506485) (lf 101166210383910) (lf 3506485) (lf 3506485))) (node (node (lf 663569) (lf 136350985551916) (lf 663569) (lf 663569)) (node (lf 55531042021443) (lf 17046683754) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835916005) (lf 936823494653018120) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309929) (lf 1044949469739286608) (lf 3309929) (lf 3309929))) (node (node (lf 2080595991) (lf 7822284280641524072506) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 137999849668630) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1071933684510654476) (lf 2007253) (lf 2007253)) (lf 981890277923356683)) (node (node (lf 10994520700901422022666) (lf 126456722931776) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1720518) (lf 1130534359763107882) (lf 1720518) (lf 1720518)) (node (lf 3318163) (lf 114361557975062) (lf 3318163) (lf 3318163)) (lf 8412670144302153367576))) (node (node (node (lf 11074084997) (lf 918828887084269612) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532957909018) (lf 9150611997831264501844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 7453115184498247565320) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 8781442906086034505770) (lf 3178821) (lf 3178821))) (node (node (lf 117108257235077) (lf 105560230330420) (lf 117108257235077) (lf 117108257235077)) (node (lf 15503794375) (lf 1103473177297993736) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176132714901618730) (lf 6493920523659648335884) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3252619)) (node (node (lf 2617548835) (lf 8043735281518988918842) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 6494001592850987663380) (lf 1007723) (lf 1007723)) (lf 15033171979)) (node (node (lf 97318390292645) (lf 9150539933640156676168) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 1103509463866605616) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 738675007189975066) (lf 3244303) (lf 3244303)) (lf 9371981900930087698456))) (node (node (node (lf 10201669764) (lf 109962706092076) (lf 10201669764) (lf 10201669764)) (node (lf 1432213955031851038) (lf 1035947768177016922) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1099008067021611172) (lf 6051225685288554807304) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244369) (lf 909823887658270768) (lf 3244369) (lf 3244369))) (node (node (lf 5972893719) (lf 13690830900) (lf 5972893719) (lf 5972893719)) (node (lf 57730333745221) (lf 1103509461182251016) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493627318350) (lf 909804095509020684) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3539325)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027423944) (lf 134701180977188) (lf 14027423944) (lf 14027423944)) (node (lf 2105565) (lf 855765298966937620) (lf 2105565) (lf 2105565)) (lf 94568200896536)) (node (node (lf 8707709976289488437388) (lf 136352864600136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810525) (lf 1130517868430622782) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 936849887898239002) (lf 3178785) (lf 3178785)) (lf 105557411659816))) (node (node (node (lf 13691617421) (lf 981879283881033772) (lf 13691617421) (lf 13691617421)) (node (lf 869299194305118384) (lf 1144037459111002208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071984270166999206) (lf 747672310840082440) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162463) (lf 909831584239665214) (lf 3162463) (lf 3162463))) (node (node (lf 12483518610) (lf 1026943867054456884) (lf 12483518610) (lf 12483518610)) (node (lf 58829979623499) (lf 1130525561656688652) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 747674509863337996) (lf 2007267) (lf 2007267)) (lf 105557411659787)) (node (node (lf 1892519) (lf 8265096213702441074752) (lf 1892519) (lf 1892519)) (node (lf 48933972369477) (lf 134701315194918) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203773386943) (lf 1071941381091704854) (lf 140203773386943) (lf 140203773386943)) (lf 9150422813661565763608)) (node (node (lf 1369129474381381648) (lf 9150566957436944203852) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14832804045) (lf 1130514570432561222) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 792723700276658212) (lf 3260715) (lf 3260715)) (lf 1035937872303685672))))) (node (node (node (node (node (lf 286725) (lf 13690830888) (lf 286725) (lf 286725)) (node (lf 3557187603) (lf 9371954907919625748556) (lf 3557187603) (lf 3557187603)) (node (lf 12913153249393756454942) (lf 1130517869235929162) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 101166076330020) (lf 3522861) (lf 3522861))) (node (node (lf 647179) (lf 123156845821996) (lf 647179) (lf 647179)) (node (lf 1153027620096901296) (lf 9371981942711529554020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755045) (lf 765686709349597192) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 108857557303364) (lf 3490145) (lf 3490145))) (node (node (lf 221205) (lf 1035953265466703924) (lf 221205) (lf 221205)) (node (lf 99740291233317385855918090) (lf 1103472078591655956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 792710504794947596) (lf 2056371) (lf 2056371)) (lf 125351036878859)) (node (node (lf 57727649128487) (lf 9371900858127027437632) (lf 57727649128487) (lf 57727649128487)) (node (lf 102762974726248130400632852) (lf 1103478677137915946) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249067257) (lf 101166210138134) (lf 17249067257) (lf 17249067257)) (lf 9150449835259330035736))) (node (node (node (lf 1089541) (lf 1117015860944044072) (lf 1089541) (lf 1089541)) (node (lf 12349489318) (lf 9150566961834990714964) (lf 12349489318) (lf 12349489318)) (node (lf 1153045214564942032) (lf 138004682096728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473723) (lf 999900283486847014) (lf 3473723) (lf 3473723))) (node (node (lf 10403094675) (lf 954865381221548084) (lf 10403094675) (lf 10403094675)) (node (lf 55531042021381) (lf 138000521404464) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108541542600) (lf 909801897425715208) (lf 128108541542600) (lf 128108541542600)) (lf 3506539)) (node (node (lf 6375858207) (lf 9150449853951027707962) (lf 6375858207) (lf 6375858207)) (node (lf 121510062301325) (lf 138002265882646) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528440295513) (lf 855765297221779476) (lf 66528440295513) (lf 66528440295513)) (lf 13690830859)) (node (node (lf 102815948431523) (lf 9372062987713613070400) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332377) (lf 1130507971886301232) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 1044939574134423574) (lf 3211529) (lf 3211529)) (lf 9371900836136794882072))) (node (node (node (lf 188423) (lf 1116987273641361452) (lf 188423) (lf 188423)) (node (lf 9224227824150620029098) (lf 1144030862041235540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 666607513118081032) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 1071950177185234986) (lf 3211591) (lf 3211591))) (node (node (lf 116558434312324) (lf 1008916274136809524) (lf 116558434312324) (lf 116558434312324)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645)) (lf 3473785)) (node (node (lf 11208532131) (lf 8265123232001670463546) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 137999044771866) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 765693306419363860) (lf 2056379) (lf 2056379)) (lf 17046683659)) (node (node (lf 103915728511141) (lf 8412724213885960978504) (lf 103915728511141) (lf 103915728511141)) (node (lf 104576584825608357357961242) (lf 134703463465030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8781397861293667696666) (lf 3211543) (lf 3211543)) (lf 837764092583575592))) (node (node (node (lf 106507) (lf 8412634126500250615852) (lf 106507) (lf 106507)) (node (lf 17114341567) (lf 136354072559706) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 8781343808202534502408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 111063023042628) (lf 3424597) (lf 3424597))) (node (node (lf 5972893705) (lf 1026937269984591924) (lf 5972893705) (lf 5972893705)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 6051225687487578062860) (lf 974947) (lf 974947)) (lf 3506559)) (node (node (lf 125355869642914) (lf 136351925076026) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933395) (lf 1130500274633703462) (lf 5704933395) (lf 5704933395)) (node (lf 1941725) (lf 7674755343157132083220) (lf 1941725) (lf 1941725)) (lf 1026904284635496472)) (node (node (lf 1400999) (lf 8412670172889455689804) (lf 1400999) (lf 1400999)) (node (lf 6510321749) (lf 1130534361105285182) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 1071941381092212762) (lf 3162407) (lf 3162407)) (lf 954865381221548072)))) (node (node (node (node (lf 548875) (lf 1035944469373550632) (lf 548875) (lf 548875)) (node (lf 1466515) (lf 126457528238156) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 1071967769841221706) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 1044925280483475492) (lf 3260721) (lf 3260721))) (node (node (lf 139277) (lf 9150611975841031946284) (lf 139277) (lf 139277)) (node (lf 5033746499) (lf 139653278580836) (lf 5033746499) (lf 5033746499)) (node (lf 57731273269289) (lf 8781442887394336833544) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424613) (lf 130849266401348) (lf 3424613) (lf 3424613))) (node (node (lf 761877) (lf 15435874356) (lf 761877) (lf 761877)) (node (lf 13691871426) (lf 134700107071508) (lf 13691871426) (lf 13691871426)) (node (lf 1126034062429536434) (lf 101164465553420) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 864793387331960843)) (node (node (lf 57727112224777) (lf 8412724209487914467392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364884) (lf 1130512369530224682) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018049) (lf 96761587040278) (lf 17249018049) (lf 17249018049)) (lf 9150485864056349065240))) (node (node (node (lf 4630585349) (lf 1117019159478976552) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 1008922871877861460) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668560) (lf 630578716099051528) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277119) (lf 1044926379995103270) (lf 3277119) (lf 3277119))) (node (node (lf 945853788618653843) (lf 12482723892) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 1071931485487562760) (lf 61030211084331) (lf 61030211084331)) (lf 3244399)) (node (node (lf 532497) (lf 7822338323837052616762) (lf 532497) (lf 532497)) (node (lf 1062963875027697804) (lf 134705744510998) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693419988130267224) (lf 828747003763834900) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1144030862041055243)) (node (node (lf 26941055131661) (lf 918844282260521032) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769417) (lf 1130512369932877872) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 5906137110) (lf 3326217) (lf 3326217)) (lf 8412724187497681911832))) (node (node (node (lf 40134926082057) (lf 9150422824656682041388) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953559227) (lf 8412724223781565628506) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304280612) (lf 666607517547266056) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 101166881636400) (lf 3342663) (lf 3342663))) (node (node (lf 1252017190694215686) (lf 1144024264971190324) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941)) (lf 3219847)) (node (node (lf 12013887651) (lf 9371927876426256826426) (lf 12013887651) (lf 12013887651)) (node (lf 12396576851988690042896) (lf 1103473179177041956) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711434936395595868) (lf 8781442893991406600212) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 10200875032)) (node (node (lf 103915460010125) (lf 9371954905720602493000) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245066955) (lf 138003608961118) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7305676349792728727578) (lf 3326231) (lf 3326231)) (lf 1008900880973791272))) (node (node (node (lf 1155085) (lf 8043735273822407524396) (lf 1155085) (lf 1155085)) (node (lf 2089151) (lf 125359358771296) (lf 2089151) (lf 2089151)) (node (lf 128108608643271) (lf 828752500516749320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 936857586492899398) (lf 3277145) (lf 3277145))) (node (node (lf 101165338624136) (lf 1117009263874179124) (lf 101165338624136) (lf 101165338624136)) (node (lf 128107132035209) (lf 1103473177566429196) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007699) (lf 828752500785184780) (lf 1007699) (lf 1007699)) (lf 10200743947)) (node (node (lf 1368103) (lf 8265042170506912530496) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 134701315031078) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1044916484390453268) (lf 2089087) (lf 2089087)) (lf 1116976278525083672)) (node (node (lf 1958055) (lf 9150539935839179931724) (lf 1958055) (lf 1958055)) (node (lf 761941) (lf 138002668585028) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 8560036937906308562980) (lf 3309863) (lf 3309863)) (lf 1116994970222805032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041055272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460461703188) (lf 1144026463994724428) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 1103503968455868496) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 792724799788285990) (lf 3391797) (lf 3391797))) (node (node (lf 3288473609) (lf 11543593004) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 1044936277747367944) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359079) (lf 8781587038866296668234) (lf 3359079) (lf 3359079))) (node (node (lf 253975) (lf 16643981364) (lf 253975) (lf 253975)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 855760900920426508) (lf 958517) (lf 958517)) (lf 102261695397899)) (node (node (lf 1400875) (lf 9150593972437638709312) (lf 1400875) (lf 1400875)) (node (lf 14967005383) (lf 1130525563669954602) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 96762929217558) (lf 3195139) (lf 3195139)) (lf 112160387203096))) (node (node (node (lf 4630814725) (lf 16643981352) (lf 4630814725) (lf 4630814725)) (node (lf 1531963) (lf 8486529211176512684116) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 6493884492663606050824) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7674638261661448142890) (lf 3440961) (lf 3440961))) (node (node (lf 46732801155093) (lf 981890277923356724) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027736546106405347334) (lf 137997836271624) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261609034) (lf 6051198665889813790732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023)) (node (node (lf 6510092313) (lf 112162668904506) (lf 6510092313) (lf 6510092313)) (node (lf 5436465223) (lf 1130496975293464602) (lf 5436465223) (lf 5436465223)) (node (lf 136905574121656) (lf 6493992585651732906004) (lf 136905574121656) (lf 136905574121656)) (lf 14630469643)) (node (node (lf 11068532859376786292772) (lf 8412670170690432434248) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12691792317210304249880) (lf 134701986283568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 127550328864790) (lf 3326221) (lf 3326221)) (lf 9150593950447406153752))) (node (node (node (lf 79791760605869319544422404) (lf 9150449846254446313516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 69823350956091) (lf 9150593986731289870426) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041039229092) (lf 101164196741128) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 96762929381424) (lf 3342667) (lf 3342667))) (node (node (lf 13745439023113) (lf 1026932871938015284) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933703852101) (lf 1130517864806744072) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 765688905285681164) (lf 69826438324327) (lf 69826438324327)) (lf 3441021)) (node (node (lf 29140078370853) (lf 1026922976736215098) (lf 29140078370853) (lf 29140078370853)) (node (lf 123709085556937) (lf 134701180813348) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 936849887495585812) (lf 2056381) (lf 2056381)) (lf 7822194189957278826520)) (node (node (lf 8707655931444491223180) (lf 126457259802696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9224371956933029675162) (lf 1103490773108179006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 828759098794573850) (lf 3391773) (lf 3391773)) (lf 1116987273641295912))) (node (node (node (lf 11543879812) (lf 9371900847131911159852) (lf 11543879812) (lf 11543879812)) (node (lf 106115691389105) (lf 9371981940512506298464) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 8781388844198808289288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 1071971072872398928) (lf 3440987) (lf 3440987))) (node (node (lf 6107389979) (lf 14630469684) (lf 6107389979) (lf 6107389979)) (node (lf 127556839325832) (lf 1130507969470382092) (lf 127556839325832) (lf 127556839325832)) (node (lf 679987) (lf 6494001588452941152268) (lf 679987) (lf 679987)) (lf 327691)) (node (node (lf 1324114368224616454) (lf 8265060184905422045248) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14698569923) (lf 1130514568285077542) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 765696601867108374) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 8043618169236979400728)) (node (node (lf 11215908654132547092496) (lf 8486484170782192386124) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14832853197) (lf 134705744511044) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 8560054952304818077732) (lf 3522857) (lf 3522857)) (lf 12885426216)))) (node (node (node (node (lf 1335443) (lf 14630469672) (lf 1335443) (lf 1335443)) (node (lf 12416606375) (lf 8412697198885266473044) (lf 12416606375) (lf 12416606375)) (node (lf 6510288977) (lf 134705073340504) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 891813892429758502) (lf 3522869) (lf 3522869))) (node (node (lf 5436219409) (lf 139649520484396) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 1144050653250650218) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608659657) (lf 74772696825864) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342697) (lf 1071971067906162768) (lf 3342697) (lf 3342697))) (node (node (lf 4228112411) (lf 8043645209526441345082) (lf 4228112411) (lf 4228112411)) (node (lf 59928551710733) (lf 138000118136854) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523817079) (lf 8781695091172493295628) (lf 8523817079) (lf 8523817079)) (lf 1008911876090232843)) (node (node (lf 10994736873683535806474) (lf 12885770304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1818822) (lf 101166881873968) (lf 1818822) (lf 1818822)) (node (lf 3350935) (lf 104458168549398) (lf 3350935) (lf 3350935)) (lf 8486457120597125791768))) (node (node (node (lf 10000375941) (lf 954857684640104492) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532957843482) (lf 9371972926716181774420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 7674476113383164837896) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 936849888971980842) (lf 3195205) (lf 3195205))) (node (node (lf 83572884127876) (lf 12885426228) (lf 83572884127876) (lf 83572884127876)) (node (lf 15503777987) (lf 1130494775062216712) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 828743704692031500) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 2885984291) (lf 8265096210403906191418) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 137999044608026) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 828753600833699860) (lf 1007707) (lf 1007707)) (lf 15301640203)) (node (node (lf 97318390292621) (lf 9371900862525073948744) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133398212635) (lf 1130531061630828592) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 6272640667264605274138) (lf 3260687) (lf 3260687)) (lf 10201415704))) (node (node (node (lf 109961364447364) (lf 9371846803936382615596) (lf 109961364447364) (lf 109961364447364)) (node (lf 1432213954964701214) (lf 126458467762266) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 8781560002974881234992) (lf 3293521) (lf 3293521))) (node (node (lf 48929945346057) (lf 1117004865827602484) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 1103512759717183496) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740300070990) (lf 936825693675896844) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3359103)) (node (node (lf 88253503491431971867082756) (lf 9371981919621785370682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15034097868) (lf 1103509463061299236) (lf 15034097868) (lf 15034097868)) (node (lf 2105533) (lf 8560145015501272629268) (lf 2105533) (lf 2105533)) (lf 9371720692151699734552)) (node (node (lf 1450155) (lf 139651399532616) (lf 1450155) (lf 1450155)) (node (lf 6510321755) (lf 134702925807678) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 101165405241370) (lf 3244321) (lf 3244321)) (lf 123151745187880))) (node (node (node (lf 112161729912964) (lf 119858310889516) (lf 112161729912964) (lf 112161729912964)) (node (lf 9445602264933595545776) (lf 136354475212896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1044962122311188646) (lf 8560036922513145774088) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3277151) (lf 1044939574134636606) (lf 3277151) (lf 3277151))) (node (node (lf 14631002258) (lf 1035951066443415604) (lf 14631002258) (lf 14631002258)) (node (lf 58829979639883) (lf 1103509461450686476) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 8560036924712169029644) (lf 2007251) (lf 2007251)) (lf 116553870114827)) (node (node (lf 26940786663461) (lf 8486457142587358347328) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972369429) (lf 137999850078246) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153061709118554334) (lf 765702099425329174) (lf 1153061709118554334) (lf 1153061709118554334)) (lf 7822284261949826400280)) (node (node (lf 12953460909) (lf 8412724216084984234060) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 1130517868967493702) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 8560081973902582349860) (lf 3326251) (lf 3326251)) (lf 13422362664))))) (node (node (node (node (node (lf 548869) (lf 1117004865827602472) (lf 548869) (lf 548869)) (node (lf 3959840803) (lf 125358016593996) (lf 3959840803) (lf 3959840803)) (node (lf 12913288357932668928030) (lf 138002265997386) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 1044936279626416164) (lf 3178801) (lf 3178801))) (node (node (lf 647199) (lf 9150593961442522431532) (lf 647199) (lf 647199)) (node (lf 1597507) (lf 15301689444) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 828759097586614280) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 1071967769371164740) (lf 3514795) (lf 3514795))) (node (node (lf 221197) (lf 15301640244) (lf 221197) (lf 221197)) (node (lf 99740291233317385788735498) (lf 1103473178103300116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 792710506137124876) (lf 1859795) (lf 1859795)) (lf 425991)) (node (node (lf 57727112241161) (lf 8265123235300205346880) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726246480931749908) (lf 1130500274902138922) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249067233) (lf 792726996127137814) (lf 17249067233) (lf 17249067233)) (lf 7822320290746845429784))) (node (node (node (lf 872488965) (lf 15301640232) (lf 872488965) (lf 872488965)) (node (lf 12752191654) (lf 9371927890719907987540) (lf 12752191654) (lf 12752191654)) (node (lf 123709958095056) (lf 1130534363252768862) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506491) (lf 1044936279760633894) (lf 3506491) (lf 3506491))) (node (node (lf 12013707411) (lf 981886979388424244) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 138003608412254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 936823495189987336) (lf 136355080093896) (lf 136355080093896)) (lf 3539307)) (node (node (lf 532511) (lf 7822320309438543102010) (lf 532511) (lf 532511)) (node (lf 130306155323533) (lf 16442392598) (lf 130306155323533) (lf 130306155323533)) (node (lf 13872496543863466164312) (lf 81369766215700) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026937269984591883)) (node (node (lf 102266125508770) (lf 7822338331533634011208) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526426865737) (lf 134701986119728) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 1071961172301299734) (lf 3227913) (lf 3227913)) (lf 8412697165899917639704))) (node (node (node (lf 319495) (lf 7084387488397454164012) (lf 319495) (lf 319495)) (node (lf 9224227824150620029082) (lf 136353669906516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 855785096081817648) (lf 3227975) (lf 3227975))) (node (node (lf 10256524826167014998022) (lf 1026930672914726964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 57729259987013) (lf 1130507969201946632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 11476967587) (lf 8486484160886587736122) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 1130525562596212762) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 828759098391920660) (lf 1007725) (lf 1007725)) (lf 774702701744554008)) (node (node (lf 97318390243469) (lf 1008916274808094792) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357895706) (lf 134704134553680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 6494019610548032061466) (lf 3227927) (lf 3227927)) (lf 900814488306286632))) (node (node (node (lf 221195) (lf 112161729380396) (lf 221195) (lf 221195)) (node (lf 17114341567) (lf 139652607492186) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798918) (lf 6125057697579801018376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 114361557975108) (lf 3490133) (lf 3490133))) (node (node (lf 101715094446217) (lf 1035944469373550644) (lf 101715094446217) (lf 101715094446217)) (node (lf 128107132035271) (lf 1130488178260787212) (lf 128107132035271) (lf 128107132035271)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931)) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 139650460008506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 134702523793446) (lf 1745107) (lf 1745107)) (node (lf 1941693) (lf 909808494495481876) (lf 1941693) (lf 1941693)) (lf 1035911484024455192)) (node (node (lf 1564843) (lf 8486457149184428113996) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 134703462531140) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 6494001601647080685604) (lf 3211559) (lf 3211559)) (lf 981886979388424232)))) (node (node (node (node (lf 286739) (lf 116555346772008) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 9371981929517390020684) (lf 12550824099) (lf 12550824099)) (node (lf 17114603743) (lf 1130534361910591562) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 8781695104366632828964) (lf 3309873) (lf 3309873))) (node (node (lf 3288473613) (lf 9371972904725949218860) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 15435907174) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 101164197117960) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 936857580050448454) (lf 3457381) (lf 3457381))) (node (node (lf 761869) (lf 1144040757645852724) (lf 761869) (lf 761869)) (node (lf 14631403723) (lf 134700107235348) (lf 14631403723) (lf 14631403723)) (node (lf 991349) (lf 909828289194442764) (lf 991349) (lf 991349)) (lf 954865381221548043)) (node (node (lf 57727649128457) (lf 8486511185782886891584) (lf 57727649128457) (lf 57727649128457)) (node (lf 134154714497172) (lf 1130514568553513002) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248821441) (lf 891809487940616214) (lf 17248821441) (lf 17248821441)) (lf 9371846792941266337816))) (node (node (node (lf 2483134469) (lf 868392) (lf 2483134469) (lf 2483134469)) (node (lf 16711622809) (lf 123159530176596) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652176) (lf 5682227753418909384712) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309887) (lf 1071947978161979430) (lf 3309887) (lf 3309887))) (node (node (lf 1220629) (lf 1144016568389681204) (lf 1220629) (lf 1220629)) (node (lf 12027628456416746422278) (lf 1103463281693196296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930565173291) (lf 8781695088973470040072) (lf 59930565173291) (lf 59930565173291)) (lf 3285391)) (node (node (lf 794641) (lf 8043699252721969889338) (lf 794641) (lf 794641)) (node (lf 1062970472097464460) (lf 138004682096662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303956185273) (lf 693635712381304852) (lf 141303956185273) (lf 141303956185273)) (lf 1008926169741606923)) (node (node (lf 24741897609229) (lf 112163608428616) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287234073) (lf 1130514568956166192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 127550328700950) (lf 3178765) (lf 3178765)) (lf 8486511163792654336024))) (node (node (node (lf 79790579942186610048679940) (lf 9371783753541599313964) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685107373) (lf 8486511200076538052698) (lf 12685107373) (lf 12685107373)) (node (lf 107598678058756990325784612) (lf 8559955857719852957704) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162443) (lf 1044936280431722544) (lf 3162443) (lf 3162443))) (node (node (lf 1252017190627065862) (lf 954875276826345524) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 57730333745223) (lf 1130512367248523272) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (lf 3375485)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632502292496) (lf 1130496975964553252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 855785094202769428) (lf 2105595) (lf 2105595)) (lf 774702702281457688)) (node (node (lf 130303739076749) (lf 125357748158536) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610245066907) (lf 134705745166440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7453250302382673575962) (lf 3162395) (lf 3162395)) (lf 1026915279751708712))) (node (node (node (lf 5167751181) (lf 954857686116761644) (lf 5167751181) (lf 5167751181)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 7674584199774221926408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342681) (lf 936859785516154954) (lf 3342681) (lf 3342681))) (node (node (lf 12349284488) (lf 1144030862041055284) (lf 12349284488) (lf 12349284488)) (node (lf 127557309112518) (lf 1130496974353940492) (lf 127557309112518) (lf 127557309112518)) (node (lf 1007667) (lf 738667310608580620) (lf 1007667) (lf 1007667)) (lf 94560953106439)) (node (node (lf 56627600613411) (lf 109964048269376) (lf 56627600613411) (lf 56627600613411)) (node (lf 1794259) (lf 137999849914406) (lf 1794259) (lf 1794259)) (node (lf 69826975227967) (lf 1071938082557329428) (lf 69826975227967) (lf 69826975227967)) (lf 1143997876691959832)) (node (node (lf 1958079) (lf 9371900864724097204300) (lf 1958079) (lf 1958079)) (node (lf 761933) (lf 16442392644) (lf 761933) (lf 761933)) (node (lf 3326247) (lf 8781397866791225835556) (lf 3326247) (lf 3326247)) (lf 1144016568389681192)))) (node (node (node (node (lf 1204357) (lf 1008926169741606952) (lf 1204357) (lf 1204357)) (node (lf 11363716796102272647188) (lf 136353133035596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 1130525566220091472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 8560081975002093977638) (lf 3424565) (lf 3424565))) (node (node (lf 5435957257) (lf 1116987273641803820) (lf 5435957257) (lf 5435957257)) (node (lf 15235375299) (lf 9372063008604333998182) (lf 15235375299) (lf 15235375299)) (node (lf 13282128667113555558440) (lf 891787497708224520) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408231) (lf 1071967769371279434) (lf 3408231) (lf 3408231))) (node (node (lf 516127) (lf 17046683700) (lf 516127) (lf 516127)) (node (lf 44535388921925) (lf 137999044263958) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 8560145011103226118156) (lf 2040053) (lf 2040053)) (lf 12482723851)) (node (node (lf 58827831877675) (lf 9371954901322555981888) (lf 58827831877675) (lf 58827831877675)) (node (lf 14899888326) (lf 1103509463463952426) (lf 14899888326) (lf 14899888326)) (node (lf 3252619) (lf 1044931877552914454) (lf 3252619) (lf 3252619)) (lf 8043735262827291246616))) (node (node (node (lf 9463472261) (lf 17046683688) (lf 9463472261) (lf 9463472261)) (node (lf 34638576050203) (lf 1026937270387376212) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 7010393326728413020168) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 792726998811541546) (lf 3522881) (lf 3522881))) (node (node (lf 5704687637) (lf 1008911876090232884) (lf 5704687637) (lf 5704687637)) (node (lf 12027736546106338197510) (lf 1130488177992351752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609002) (lf 6124985642184786214924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359091)) (node (node (lf 10625756967207314849808) (lf 9150503897146556252218) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 6376005711) (lf 1130500273828397082) (lf 6376005711) (lf 6376005711)) (node (lf 2056315) (lf 828752501322055700) (lf 2056315) (lf 2056315)) (lf 1144034160575987723)) (node (node (lf 11068532857727317475340) (lf 954873079279550536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12691900403601361141784) (lf 138000521166896) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 130849266401302) (lf 3162383) (lf 3162383)) (lf 125354526933016))) (node (node (node (lf 79791760605869320014209030) (lf 7527172396562072010796) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 69823350956063) (lf 1026940568922259546) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099005867797004452) (lf 74772696449032) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178833) (lf 1071953475719954480) (lf 3178833) (lf 3178833))) (node (node (lf 48929945346069) (lf 1035940071326974004) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729796874309) (lf 134699301928968) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 855760899175268364) (lf 69826438324303) (lf 69826438324303)) (lf 3473789)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (node (lf 123159329734856) (lf 1103490771363348516) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105589) (lf 101165002588180) (lf 2105589) (lf 2105589)) (lf 8412490000317058220056)) (node (node (lf 8707709976289488486540) (lf 9371981927318366765128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224371956933029609626) (lf 1130512370872401982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 792718202718519322) (lf 3490077) (lf 3490077)) (lf 1144008871808172072))) (node (node (node (lf 13691363460) (lf 8412697176895033917484) (lf 13691363460) (lf 13691363460)) (node (lf 106115557171377) (lf 15033253984) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 130854232637528) (lf 3490139) (lf 3490139))) (node (node (lf 50031738740763) (lf 1117012562409111604) (lf 50031738740763) (lf 50031738740763)) (node (lf 127557309112456) (lf 1130512367516958732) (lf 127557309112456) (lf 127557309112456)) (node (lf 111830139851395718072385586) (lf 828753600296828940) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067)) (node (node (lf 1324114368157466630) (lf 9150503900445091135552) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14698569875) (lf 1103496269055787046) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 909811792090447894) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 837753100688637976)) (node (node (lf 1369121227708629008) (lf 981896876067078220) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101305045) (lf 134706147213380) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179)) (lf 1116998268757737512)))) (node (node (node (node (lf 1597587) (lf 1144034160575987752) (lf 1597587) (lf 1597587)) (node (lf 12819308711) (lf 8486484175180238897236) (lf 12819308711) (lf 12819308711)) (node (lf 12986944728738600517712) (lf 134705744511064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 909828290939273254) (lf 3359035) (lf 3359035))) (node (node (lf 1204243) (lf 9372062976718496792620) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 139654620758136) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915977) (lf 7674737322161552801800) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 8781695128555888640080) (lf 3391851) (lf 3391851))) (node (node (lf 6375596059) (lf 8265006138411358617658) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 134701985955862) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 693635708220522516) (lf 8121147495) (lf 8121147495)) (lf 12885426187)) (node (node (lf 10994736881380184383498) (lf 1116998268758081600) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14899888326) (lf 134702523875376) (lf 14899888326) (lf 14899888326)) (node (lf 3514795) (lf 891817184522125334) (lf 3514795) (lf 3514795)) (lf 954846691000483864))) (node (node (node (lf 11074117765) (lf 1008900880973856812) (lf 11074117765) (lf 11074117765)) (node (lf 11585104749883086422042) (lf 126458065109076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 630578720528236552) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 855777393594843178) (lf 3227973) (lf 3227973))) (node (node (lf 116558434312338) (lf 1116998268757737524) (lf 116558434312338) (lf 116558434312338)) (node (lf 126457260597442) (lf 1130496974085505032) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821)) (lf 3408249)) (node (node (lf 2886000675) (lf 954865382698156090) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 1130512368456482842) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 747678907909849108) (lf 1007675) (lf 1007675)) (lf 15435874315)) (node (node (lf 103915460059301) (lf 8265123239698251857992) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232909840411) (lf 1103512762401538096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455)) (lf 1143997876692402200))) (node (node (node (lf 13422895236) (lf 7822338316140471222316) (lf 13422895236) (lf 13422895236)) (node (lf 12953575611) (lf 14630600794) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 6493947543058389352456) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 1044931877553242160) (lf 3342673) (lf 3342673))) (node (node (lf 1677893641) (lf 1144026463994478644) (lf 1677893641) (lf 1677893641)) (node (lf 57729259970569) (lf 1130534357481406472) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 76971719704588) (lf 17114718439) (lf 17114718439)) (lf 3383707)) (node (node (lf 125905692565667) (lf 12483117114) (lf 125905692565667) (lf 125905692565667)) (node (lf 15034097864) (lf 1130534359360454692) (lf 15034097864) (lf 15034097864)) (node (lf 2007277) (lf 909808493555908628) (lf 2007277) (lf 2007277)) (lf 837753097467363352)) (node (node (lf 1450151) (lf 9372062992111659581512) (lf 1450151) (lf 1450151)) (node (lf 6241869909) (lf 138001460691006) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 855768597501820954) (lf 3277089) (lf 3277089)) (lf 426024))) (node (node (node (lf 253969) (lf 9371927868729675431980) (lf 253969) (lf 253969)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1071984270166769830) (lf 8781397851398063046664) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3318163) (lf 1071961172301512766) (lf 3318163) (lf 3318163))) (node (node (lf 14631256219) (lf 15033172020) (lf 14631256219) (lf 14631256219)) (node (lf 58829979607107) (lf 1044912087619141644) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 6494019602851450667020) (lf 2007219) (lf 2007219)) (lf 119852807651339)) (node (node (lf 22542605918217) (lf 954868681233039424) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076869) (lf 1130525563401519142) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153061709118554302) (lf 936838887815544854) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 8412580072309605793816)) (node (node (lf 12886352044) (lf 1008918473831350348) (lf 12886352044) (lf 12886352044)) (node (lf 69825498701915) (lf 134703462678598) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 8781442902787499622436) (lf 3391789) (lf 3391789)) (lf 954875276826345512))))) (node (node (node (node (node (lf 155659) (lf 981901273039798312) (lf 155659) (lf 155659)) (node (lf 1532083) (lf 9150611993433217990732) (lf 1532083) (lf 1532083)) (node (lf 12913288357382577569822) (lf 1130525565817438282) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 855774095059959844) (lf 3211569) (lf 3211569))) (node (node (lf 9961593097067841011718) (lf 9371954890327439704108) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 4765294659) (lf 1144039658134257764) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 792708307113869320) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375461) (lf 114355115524164) (lf 3375461) (lf 3375461))) (node (node (lf 1812111373) (lf 1117018059967332404) (lf 1812111373) (lf 1812111373)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763)) (lf 425995)) (node (node (lf 26940786647049) (lf 119859653066816) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400518164) (lf 1130507971483648042) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249067201) (lf 936842186350477334) (lf 17249067201) (lf 17249067201)) (lf 8265042148516679974936))) (node (node (node (lf 1409359877) (lf 1117018059967332392) (lf 1409359877) (lf 1409359877)) (node (lf 12752142502) (lf 8412724220483030745172) (lf 12752142502) (lf 12752142502)) (node (lf 140752589668572) (lf 1103512766159634536) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522875) (lf 1071957877524906022) (lf 3522875) (lf 3522875))) (node (node (lf 12013756563) (lf 1008908577555300404) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 138004682154094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 8781587002582412951560) (lf 136355080077512) (lf 136355080077512)) (lf 3342701)) (node (node (lf 532505) (lf 8265042167208377647162) (lf 532505) (lf 532505)) (node (lf 1062970472298815690) (lf 16845045782) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1693419988264583272) (lf 1044916484389912596) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 116555346771979)) (node (node (lf 1417261) (lf 8265060189303468556360) (lf 1417261) (lf 1417261)) (node (lf 48933972287513) (lf 138000521003056) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 111055641018390) (lf 3260681) (lf 3260681)) (lf 981868288764755992))) (node (node (node (lf 581639) (lf 837764095804915756) (lf 581639) (lf 581639)) (node (lf 9224218816401005428890) (lf 139652204838996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930162274341) (lf 6493920521460625080328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 101166881472560) (lf 3260743) (lf 3260743))) (node (node (lf 10256524826167014998022) (lf 13422362676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 40136939708425) (lf 134699301765128) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 666609716570521612) (lf 7315497005) (lf 7315497005)) (lf 3539321)) (node (node (lf 12013838499) (lf 981886980462428218) (lf 12013838499) (lf 12013838499)) (node (lf 53331750395977) (lf 1130531060154433562) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007709) (lf 792714904183635988) (lf 1007709) (lf 1007709)) (lf 83566373699608)) (node (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 104576584816600607743361050) (lf 138002669437008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079)) (lf 954857684640038952))) (node (node (node (lf 352267) (lf 9150503889449974857772) (lf 352267) (lf 352267)) (node (lf 1564859) (lf 9372063002007264231514) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798886) (lf 6272631650169745866760) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 12348751940) (lf 3539285) (lf 3539285))) (node (node (lf 10268868744) (lf 116555346772020) (lf 10268868744) (lf 10268868744)) (node (lf 114912455614601) (lf 1103472078054785036) (lf 114912455614601) (lf 114912455614601)) (node (lf 974899) (lf 693631314334793740) (lf 974899) (lf 974899)) (lf 837753097467133963)) (node (node (lf 125355399856260) (lf 9372062984415078187066) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 138001058676774) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 8781559987581718446100) (lf 1810621) (lf 1810621)) (lf 83569997676568)) (node (node (lf 1958059) (lf 954875278302806092) (lf 1958059) (lf 1958059)) (node (lf 794717) (lf 138001997414468) (lf 794717) (lf 794717)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943)) (lf 102261695397928)))) (node (node (node (node (lf 548883) (lf 14227767336) (lf 548883) (lf 548883)) (node (lf 12550824083) (lf 13691076684) (lf 12550824083) (lf 12550824083)) (node (lf 17114587355) (lf 134704133767248) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 828755801064947750) (lf 3326257) (lf 3326257))) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 14161600707) (lf 1144040757645885542) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 936849886690279432) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 1071965570348023878) (lf 3506533) (lf 3506533))) (node (node (lf 1279072873453092876) (lf 868404) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 119860459299010) (lf 1103509461987557396) (lf 119860459299010) (lf 119860459299010)) (node (lf 958565) (lf 936849886958714892) (lf 958565) (lf 958565)) (lf 981886979388424203)) (node (node (lf 10920940892388331929636) (lf 1008911876761583680) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1098999269653364884) (lf 1130517867088445482) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1157564758855778496) (lf 909823886718533654) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 7822338305145354944536))) (node (node (node (lf 4630618117) (lf 136347495776296) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184537) (lf 9150593983432754987092) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 6124949611188743929864) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935))) (node (node (lf 3556974613) (lf 918839882200645684) (lf 3556974613) (lf 3556974613)) (node (lf 98531217785703672605851654) (lf 1130484879457419272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 666609712141336588) (lf 59930564976683) (lf 59930564976683)) (lf 3309935)) (node (node (lf 794689) (lf 8265060181606887161914) (lf 794689) (lf 794689)) (node (lf 1062970472298815628) (lf 1130493676758532122) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140754200461544) (lf 8559982885914686996500) (lf 140754200461544) (lf 140754200461544)) (lf 1026940568519524363)) (node (node (lf 26941055082509) (lf 8043735289215570313288) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769369) (lf 1103496269726875696) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 130849266237462) (lf 3195149) (lf 3195149)) (lf 1008889886529028120))) (node (node (node (lf 79791760533807327459983364) (lf 8412580083304722071596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953559213) (lf 1008926170412744794) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425509) (lf 738665108095549448) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 1071957878195994672) (lf 3195211) (lf 3195211))) (node (node (lf 1253401) (lf 981896874993221684) (lf 1253401) (lf 1253401)) (node (lf 48933166964745) (lf 1130514566271811592) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 693631310174011404) (lf 15906480301) (lf 15906480301)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 9150593969139103825978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396644407632502259728) (lf 1103478676735262756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056429) (lf 101165002424340) (lf 2056429) (lf 2056429)) (lf 7084324427007554584600)) (node (node (lf 6936768500368374268044) (lf 9150611991234194735176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610245001371) (lf 138004682702958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7674611231267590848538) (lf 3195163) (lf 3195163)) (lf 94565113888808))) (node (node (node (lf 81000834017446539126980612) (lf 116559775957036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362592305) (lf 9371972933313251541088) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777063) (lf 738665111585325064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 114361558040656) (lf 3359067) (lf 3359067))) (node (node (lf 1269787) (lf 1008926169741606964) (lf 1269787) (lf 1269787)) (node (lf 114362699792520) (lf 1103478675124649996) (lf 114362699792520) (lf 114362699792520)) (node (lf 811091) (lf 8560027917512914272268) (lf 811091) (lf 811091)) (lf 94560953106443)) (node (node (lf 1324080283297005574) (lf 9150485886046581620800) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1728707) (lf 1103490771497566246) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 8781695095570539806740) (lf 69826438225983) (lf 69826438225983)) (lf 7084387477402337886232)) (node (node (lf 1450033) (lf 8265123241897275113548) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 16845045828) (lf 15101305051) (lf 15101305051)) (node (lf 3375401) (lf 765702101170208804) (lf 3375401) (lf 3375401)) (lf 981890277923356712)))) (node (node (node (node (lf 1335429) (lf 1035947767908483112) (lf 1335429) (lf 1335429)) (node (lf 1387172460461588500) (lf 139651667968076) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338137) (lf 1103509466014089296) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 855785095410728998) (lf 3473717) (lf 3473717))) (node (node (lf 401425) (lf 1144008871808679980) (lf 401425) (lf 401425)) (node (lf 1017928978064261315) (lf 16643981418) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 13282196222757367775272) (lf 909801896486141960) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 8781695125257353756746) (lf 3457383) (lf 3457383))) (node (node (lf 778271) (lf 1144050653250650164) (lf 778271) (lf 778271)) (node (lf 44535388921869) (lf 134701180551190) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 1044912086343778316) (lf 2007269) (lf 2007269)) (lf 954868679756480523)) (node (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (node (lf 1818834) (lf 1130531061228175402) (lf 1818834) (lf 1818834)) (node (lf 3260675) (lf 1071953475719790614) (lf 3260675) (lf 3260675)) (lf 8265096191712208519192))) (node (node (node (lf 10000343173) (lf 1144050653250650152) (lf 10000343173) (lf 10000343173)) (node (lf 32439015923739) (lf 125358553464916) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 630578719186059272) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 1035933474257109044) (lf 117108257235091) (lf 117108257235091)) (node (lf 13490512067) (lf 1103472077786349576) (lf 13490512067) (lf 13490512067)) (node (lf 109412288167125515646877738) (lf 6272559594774731063308) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424627)) (node (node (lf 1335331) (lf 9371864826031473524794) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 138001058578458) (lf 7449747535) (lf 7449747535)) (node (lf 1040507) (lf 738671708655091732) (lf 1040507) (lf 1040507)) (lf 1026943867054456843)) (node (node (lf 11068532859376786243596) (lf 116561655005256) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691900407449987383320) (lf 1130525564072607792) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 1071984262045827094) (lf 3211535) (lf 3211535)) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 900814490588217388) (lf 110511187370117) (lf 110511187370117)) (node (lf 1432179870104240158) (lf 125358956118106) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1099008066820260004) (lf 1071931485487022088) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211601) (lf 8781541988576371720240) (lf 3211601) (lf 3211601))) (node (node (lf 1677910025) (lf 112157300195380) (lf 1677910025) (lf 1677910025)) (node (lf 44535120437257) (lf 137997836812296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648386740300103782) (lf 76970377527308) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3506557)) (node (node (lf 55528894308389) (lf 9371972912422530613306) (lf 55528894308389) (lf 55528894308389)) (node (lf 123159329734856) (lf 1103496268921569316) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105581) (lf 1044936278552674324) (lf 2105581) (lf 2105581)) (lf 774702705905336344)) (node (node (lf 8707709974640019669132) (lf 13422641224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224362949183415074970) (lf 1130514569895690302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 8781442897289941483546) (lf 3522845) (lf 3522845)) (lf 102258474123304))) (node (node (node (lf 112161729912964) (lf 8486484153190006341676) (lf 112161729912964) (lf 112161729912964)) (node (lf 141300197695665) (lf 1117015860944126048) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071984270166999238) (lf 828753600028393480) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539291) (lf 104459510775870) (lf 3539291) (lf 3539291))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663051) (lf 936825696159399948) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 747674508521160716) (lf 2056437) (lf 2056437)) (lf 102258474123275)) (node (node (lf 15503515811) (lf 8043735284817523802176) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 1130517866820010022) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 84668301131798) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 102264782405656)) (node (node (lf 1369129474381414416) (lf 119860458373196) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101305037) (lf 138004682096708) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 792723698934480932) (lf 3244331) (lf 3244331)) (lf 1026930672914726952)))) (node (node (node (node (lf 1597603) (lf 1026943867054456872) (lf 1597603) (lf 1597603)) (node (lf 104465954128038) (lf 981901274113589332) (lf 104465954128038) (lf 104465954128038)) (node (lf 123710025212113) (lf 127551604064344) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 936849888703545382) (lf 3391803) (lf 3391803))) (node (node (lf 1543675923) (lf 864793387331960884) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 137998105485324) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 891787498916200456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441003) (lf 1071978764487606360) (lf 3441003) (lf 3441003))) (node (node (lf 4228112407) (lf 864793390150582330) (lf 4228112407) (lf 4228112407)) (node (lf 130306155323595) (lf 138000520839190) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 792714901499068436) (lf 8523800679) (lf 8523800679)) (lf 1144019866924613643)) (node (node (lf 10994736881380117200906) (lf 136352327729216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332287332425) (lf 138001058758704) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 936853181466918934) (lf 3383707) (lf 3383707)) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 94565113954348) (lf 11074183301) (lf 11074183301)) (node (lf 105015911211163) (lf 9371981933915436531796) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 8559919828922833928200) (lf 15504007331) (lf 15504007331)) (node (lf 3260741) (lf 8560226092389193351210) (lf 3260741) (lf 3260741))) (node (node (lf 954846693886673028) (lf 1144019866924613684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1646665) (lf 1103478674856214536) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 666609715228344332) (lf 7315742797) (lf 7315742797)) (lf 3424633)) (node (node (lf 3422904355) (lf 116560715481146) (lf 3422904355) (lf 3422904355)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 8560036929110215540756) (lf 2089211) (lf 2089211)) (lf 868363)) (node (node (lf 95119232770189) (lf 981894677043822664) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 1130534360165761072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7453232287984164061210) (lf 3326223) (lf 3326223)) (lf 136349643374616))) (node (node (node (lf 109961364447364) (lf 8043699245025388494892) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953575611) (lf 1117012562409242714) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 7010456377123196321800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 1071953475720118320) (lf 3375445) (lf 3375445))) (node (node (lf 5972893717) (lf 981901273039798324) (lf 5972893717) (lf 5972893717)) (node (lf 48933703852041) (lf 666609718516678668) (lf 48933703852041) (lf 48933703852041)) (node (lf 17047609574) (lf 1044912086343401484) (lf 17047609574) (lf 17047609574)) (lf 3408255)) (node (node (lf 125905692565637) (lf 1116994970223198266) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 936830091722784788) (lf 2007261) (lf 2007261)) (lf 864774695634239512)) (node (node (lf 1564849) (lf 8043735291414593568844) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 1130525565012131902) (lf 6241869901) (lf 6241869901)) (node (lf 3293473) (lf 8560145018799807512602) (lf 3293473) (lf 3293473)) (lf 136347495333928))) (node (node (node (lf 647185) (lf 8412724198492798189612) (lf 647185) (lf 647185)) (node (lf 1153027620231151792) (lf 9372063005305799114848) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1071983720075411622) (lf 6494019600652427411464) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342687) (lf 8781695118660283990078) (lf 3342687) (lf 3342687))) (node (node (lf 119859250946194) (lf 1117015860944044084) (lf 119859250946194) (lf 119859250946194)) (node (lf 99739700883462732043010058) (lf 1130534357749841932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 765688908372852748) (lf 2056419) (lf 2056419)) (lf 123151745187847)) (node (node (lf 57727112241189) (lf 116561118134336) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 1103509463195516966) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061709118423230) (lf 90165859352598) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 864774698452910104)) (node (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 69825364451407) (lf 1130525565549002822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 101166076166180) (lf 3440941) (lf 3440941)) (lf 1008918473160097832))))))
set_option maxRecDepth 524288 in
private def p26276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc0978125167208745988b1501ce01140bd81831efe00d45978b470b82017403a8f430d920afc1898b410caa0d4245cc8b9016a25f23cec1c51e2916662cc865c8ecf1e743b34fa18f7a1dd4129877e8f3b02b42a884f70a020e2c3ce47678ece2c5406a8b4291cf1e743b380b111cd1e7605780b50f393e7e2938f9d8a961af436886ce9f3714041ca4b27964e03640718ab2964f2c9c06b8ad68a5314341b083a907ba14a22cec59d0cc93e6628d85269f2f10b42084f6b9ed62d8a338c6d10ce11afe36086be8cc31b443304f958a2608041094f938a8625727c8c503044d3e3e0cf85f70d72179c7a6cf4d1f1b116c26f4f8b840208427c4cbd7067a2f8a7c3c13703491b6e36e86db1df53e1659984b1167d2d1607a840116892b967c28ae302062b927c2c109020a2c027b6c51304023db27c1c11302222c527c0c11316353d7623f8ee11eb93dfe06280a1013e2c0278dc19b169b021c78d85f495d32d345748aec9efb15045c68ee117152f3e0228bce9ef71ae42f34f7981423ce25a6c1af03562d327bbc5db1eeb1ae42d24f738a822b3c7708acc9ed707a47b9809716323dac08c8f1716613dce03381e516bd3dae0f48b191ed6065c7b78f389ee3010c0634f6f8a820cf41a08b731dc22dc279cc0431e713dae04e80a11ed53db61088ef10471187636e861c9ed7216c5984af58a823b841868af506422fea7b4c51304223d9e77c85269ecb117c5464ae983522ba25fccb7308c62fe27a0cf4100dd16be36585ae9d773c440fa459f89ea152c75d86b48aeb167c2ba4f638a1a167c77d4595810e16e42ca85e702e53d8636585f49ebf01147a64f5d96e62b3c7a680931dbd3d6e2da86c90b593cd619e834117f1166e3258599810e166c2df45918bc617ac2c885990b42192479a4f598b2a3d5e2dc80869eab021c2da85b90b2216542d086451e6b3cd40284f53810e0abc2dc8f518d7219127a7c045008e2dc27a6c13d02e13d2e2a086ec9e93150419e83411e8f2eb47708baa9e8b0134000c00101893d0e01c8ec69e8316bc79fc6cb0c0d3cee79d80869e7b1ae42e24f3b8b8a1ae42dc4f39810e16e42ca85c501993cde0fb860d8b321832594c119023a2ca279ac005055d3cce032806716653cc6599811916353cbe36485c09e5b00d40394f2b82ae210278cc0431e313c3e0438f0f0b413c8e1748398832f065c0ef8bbe979f021c2dc87cf8b2a179c78941978f9e065c2a9854f03de2c4e0f281d08f9f07a458987cf15b92c4e7918f17169200f45e7805901ca040c5894f2982320312793c49b02cd1f3e5c08f23032e07145df8181037e2e6409e87cf16593c9636485e29e47065c0ef8f218aa6153c0f281d49e3f1b243204f1d8666011c08e80870b72165432282ac9e371b2c2db4f1981422d7604385b90b2a1714063419783ca2e640cb81df177e06a45ae81ab15fe3c5601e80728f9f01140b785e30b2216840498f150f9e035c000804c8f9f011406b8181018a05bc3e4c5c70d5a17a23e1c0c5009a1d6e2e086c90b41065e0cb875b03d2077c5c08bbf02f6058c5ae46ef85ce0e52376c32106191a762cc85ea832f1f3c2a187c303ca2e640cb875b111212f421986ed0dde15043e4853f0faa3c5412881e903be2e045df816f0bce16542dc869d012e021a34ec5351e120bec2bb84b30dbe16f6368869c82d317ac04385990b79058e0b1801702d13c5e2a1854101f93c560898b2c9e2704f40b74f11810e1814787c6c90b693c3601d80729e13150419f833b1e0f30047708c0c954f146c2b98eab0a491d6e2a784ff09ee1144783875b154e126442c8c230a9e13fc27b8f0918020af422b8f0b8032007c0b04f0985862fda783c75b11312a9e553849f11313c1628f8f038ae6167e36d859f0d9b1b342a54aa78a9e13fc27b845090fb154428084f70711216e2a1854102011d6e2a784ff09ee09442288aa70a7e14d428084811d5a225c3ad885b0936224421a851d0a4e1aec2cf869308ca0aac1cc475b8a7e150443e8543109a308c2a8850109ee0ec41d2875b10e60e2c05b80ff01e62d22756c51b1d593c0628083989dff14641fc83889de33bc430e4efd8a2a1274297452987061994294859d8b3a1b1277dc51b1de93be635e86138da2184a298c5150b1608ac2984ef78292008277ac5370ae93bce36d8ef18dba1842768c2130c2b152c76886149ddf143429446b78d6e13d2331c6c10cc519be33786dd0ba115f629f857c9ddb00fc0b2465f8cbe3bae36e866e9dd31b0430a4ee789960c9a772c51708a2158c1c44ee3814a02ea184c28d06113b8614683109dbf07d42f186c90c09091e2a182469dbb14fc2c38edb849e15a276cc6471daf1ab42e34ed5857a11ac2854ed38a961a2c768c6c10da505260a381490a153b3e44c824d12c53b3628283968cf31b2433c4ecb87ee0cba764c853049a248a763c2eb00b93b1628a85308843108420f85689d870b9c15e4ec185ce0d7275fc54b04e21b3c36886309d7b0f7c29d82f9097e0f042a5866f1d771b743664eb98a1a149c22586bd0d131b443444eb78a96180435986d49d6b140427d84cf1d670fdc2b44eb18a760f7c17c83c69d5f0f6c1e14ead8a4e15cc755c6bb1d531b7436d4ea7815203ea752c50d09260eac295436b86d20dac0104ea3898220b2292c50d0a49) (q (ReplayFast.packedGroup 6 0x414576459b8a820c441428ee10082166c0f181e703b6021c2da85b90d921ae42d0864515f22ca45a28b709653010415682b5058e118c5b6459b8a820c4414282f700823df42cd8b7a954b046c3f38aa516520d0419e8fd503c63f5c7b78fb303b62eb2594c11b00ca010404385b90d72171459481e31f412dee0208fd296532ca40ed811b00ca010404385b90d7217145c58b1980822c6405080c701b62dea5c5c041010e16e435c85c50b6a1b24302854316fa06045c58fbf03492e2e2dc86b90bce01045fd4b7d80822ed458f80db01952d162dc86b90bce16d436486050082150c5d58181180207d2594c06502363de2552c7e704a2140c5cc883183c6089a3f3c1eb023607840f38b5f17222e1458d80db1f6118ae0f38b8a833315040cc862b0fce3b845ff8b7d17962a945ef8b29184a20c41a08065008204f40ef8463168a05a2552cbcb00ca046c11a8aa49797022404a8fda954b309455285411dc22ffc1a08bcb12cb14fc2a1896509a625725e5c041010e16e435c8645055e0a1c5f84b7d833218ac61285410fce3b845ff834100ca2e4c0f18b7d08c6301c0f28bdf02362f2a603c62b1726024c0ed8bb69797078c5be8aa50a823b845ff81db1eaa2d160c08bb6954b15047708bff058e2fc23f3c091033218ac6128c07067a2a945ef81e5172612c43f3883197962df23f3c62b03ca2e4c03280ef0a7e150c0ef8bb7030220c45e78b450fcd2a960cc862b184a0cf403280410236021c2db86cb0b9e17d43278c1503c62a945c94c15833218ac612833d00ca046c02080870b6e1b2c2fa8b7d182a2e4c2588235027a067a60ac62b16fa0664612833d00ca046c02081db176e0604601c0870b721ae42f385431d7630060d381a517f704dc0b74be981e2004a5f1c1ab1fa22bc25c4c19717c518ae2a0862b1dc23e6a57cc041170230045df8bf7030200ac163805095e30094037462b877a0664784811d00ca2be45c6862b17ae07a40ef809115e118ae1de8af9171a06646068f09023a019402082350ade3ef40ee8bad012618aa5b9c41308092be60cc8f0900ca047402083bd03b62eb404980870b6a1b242d081e316e606045f4802b00a20b6c6024af196e62eb40c08bce83330194020854101e62bc45c48ee103ce2ffc5c98bf100560b1c5fd8c151e962be404481e103d62edc5be81ab027a06040cc80510bef3dd42fb4bfb80ca010404a833303c207ac0f68bb716fa2f7c0c0811b1fb92e2657880f300ca010429f8c0703c207ac0f681e7176e2df45ef8b93012604f40c0811b17120bec7c74b89808214fc7f14af197f60d140f381eb03c20ef408e80f300ca15047ef8ee11e960c441428b8915e2010429f84df08b63d645b88c0317553d66020833f1eb23f62578c09301122bc27ecc0410c8a179c15782c716da2e9c09e818102e12e261de811d00ca01047ec8b851efa2d7c5c48089004a0cfc0c08fe49fbf079c0f581e100822e345d68b730126300e0c0813d0a7e150c26f845b02d20ffc4b24bfb83d607841de811d00ca150429f8fdf18063b8418882851f1a2fea7f2c2c71fbb3f740434f1d8caa0d2a5fdc11d00ca3c745bb8bb117f62fac0c08093067e0b1c7aa4f1d823a01940208095066a3c745b88bab027a06040b44c03808214fc6018bad16e6025419a813d03023f8e7c681689fbf079c1de8fde9fc3003c1564fdf9efa3f7c1a281e7020a3f627efc3bd0aa215042a78fdf061a0c44142832f00d63c740f38fd89e3b019404a82cb1e393f7e0f38b8c9fbb16e47ba80509fb72be47a58c1495ff2bfc7a58c189fb32e4c5768b8f077a3d2c5c64f3598023cd419b8fc9820a2bd22dfc5bf010d2a961f082350a6a14fc2a184b1077a0efc17e8961033a067c1808aa50ada3f227ebcb2d067a2c8a7eacf7d067a2e62783c5411e0d3f4e15682c71711101e2b784069fa30c4c1864f858082035c0634b4196823e145a4430589620c127e7c0411f433e8458d4fcd98323d2c0828afe979708745e54fcb9eea19627e4c141027e131c2cf42fd846a003c00880f705fa067a7e3c0411f422c7a7aac0411ea918ae04385bb0d5a18ac12d4f799ef22c6a7d0c0d71f413cd679a8c01067230327e2c5b5010d2116137823510893cce7998b33027a05a27e1cbbb08da2eaa7e0c23512853efe0d381f482d305a40b84fbd8a0609441134fbb808205f4014804c9f7308d412b4fb79eea18227dac2db17b93ece06b80911f6306040064f45808200ac16e804e8f8709bc0fc400d80823d1433e85eb02de003400187c29e8b01042d485c91e893c261a18f089f5f010406b80ca9f5b1ab4315463d8d7218f2325c62f0c953d6e7ad80869f5700f40df8fa9828a05827d3c5b7010d3e965c2823517453e8e7ba85b09f4302840624f99846a06627bfc06703312d1e2868f989687094c1384b419e2e0e2a580c6df0c3f1b4430f47679e7a176a1c5c82d0aa615345978b350ece0e2c55a8181166e2cc410e8b3904fe2c5406b8b4087171d9c1c58b01006e01623b3c38b16022cbc0678b35162a3e0c02180cb0b821b242d08b47156a2d0c3b3802b16752d1e0728b36968314fc2a18fa0965f077c45c47678126013c16d8b3a87170e2c59a8767117307747c847678716077c59a438b812e15440568767166e08a4067882d09ee1404572838b1172) (ReplayFast.packedGroup 6 0x16063800100ca01042a08111010e16dc36585f50c9e0efc18680050b4a2e245ea8ee117ae12c4182830300220c4c0cd81a7035601e45794005861a0efc002811100ca010406380870b6e1b2c32785b50d9216b400085410b8a2f645c48af517ae3d2c5f18af28b8b173c18645a5846a2c82186c30d0222078c0328f78877f07ac186c11100ca010404385b50d921684063830d16d206045e8802b1f6a0142186c111077d04761898358818f001459780010a8214fc2a18bb1154604741868bbf03d22d8c2d28bab018e07945c284b1128e298440c8237030a05f45dd8b9f05ca26fc02587a7045a23c452f82110a363d9a2d2c1e916c62efc2a9854109fe153c2a182ab08c611fc52c89450b8a064c2588195175a21dc7a581d4861b047412884d10b8d0016281800506660cdc1988f07061a05060f68226818f15047a34005965e00042a080c7028207a4002881b077706047b54005800a2cbc063814103d2065c1dd85a50b8b07945c245a58a823b845d68001164d050606380050002019402085410a8616940f181410236021c2dc86b90b8a252411a8fce8b4b2a84063811d000a000403280410a860efc5c48b6902822bfc0c0845b1d7605a40d38f86877f019402080870b721ae42e285b50d92181408e80010a8214fc2a18a651292094c0fc8181163105062a08b8917aa2e1c7708b28823b2cbc03280411746046c04385b90d7217145be40c783da07ac5508005165e019429f811d16d2079c0638b86823b173c29f8005023a137c0f3862b0bd611b41708b96823b2cbc032853f1746046c0f381eb170a2d8c063c13d0281001600084ff0556001406381e9032e11fc57f40c7800a0b2c00080410a8214fc063811b023a2e242088aff08260efa063c005018e078c00082cb00ca01042a080870b6a16dc36486cb0caa193c2d28b89170e2bd41a58fd117ad169600280c703c6019402080870b6a1b2432a8001059616942e7c235164516962a0853f173229941a7856f082610445c940c7800a0aac0008065008213fc23f80c71636021a063c5b90d721914063400583da2cbc0f5800502361692002c2cb00ca010459680870b6a16e436486b90b4219142e78b23046a2da40c0800500a1173e0328041165e021c2dc86b90c8a16dc36585cf032600047d285f8965b2cb416581e70bd7019429f8b5f03023e342f54b2d965e079c5c24b2997ae2c9e2588a5c96470004590c5410a86252258dc11b17122bfe2a0853f14ca29742698a5a95f3150429f8543046a15bc4a54af585160c12550c11b02322c8208ec11b023a2f7a54fc1df1f21213632186418d96193a063c0410596031a2fccfe101ed17ae02080870b6a1b242d08051000605a217dc4191f81031e15582ad05660a14145856d17f23032000c091000207a4000859b018e15045ea8ee103d63e242f540018a8203bc02482fb09a217e43208f011dc23e0c5938f6b00023d247d98fd68003019402080870b6a16e436486b90b4217140f28fc703022f3c0268001163519060ef85f985f613442cd80c70a822f542f58ee11f110bee0638b8903da0bea2e3c1ed17110bee06385410b3601945b48bd51dc2079c0888bd716422e1c2f582fb014204f47c285c70d5a17e4079819e877713fc29f8b7107762eaa2f5c0c700ca01045908bdd0142046406d8b5c800b001415645a585960ccc02081ed03ce2e1c5b48ba3027a06042d282ad050a0a2c2b68bd68b4b14fc324867d0bd63e340b8459b85563c021dfc45b077d15b62a08310877f0acc32086c90caa0d3a1ddc47f03020666414882d09a620d209fc54312b1031e04885530a8214fc2a785430b36064c11a80c705ee3b841df813f033207745d5830d15ea07ac1dd806b03563c1c26a81d510990c3619b81eb1e0d06662a081991dc22f9c29f841108260c341898b710ada07845d58fc9030200ac02082d700a2169435c865906a115b62a08ee11e6904fe1df8199018e166c1a083331f9a07ac2a0853f08220c3411a854303c215b41a9813f125115b60208b7717622fac0c0802b058e01442d086c90bc63c4a1dfc541033214fc063841108260c44142830d06263b842cd811b00ca010404385b50b721b2435c85ad0caa19142e283bf17ce00ac2b68b1903ba2eac2e08af5035601ba2e0c2d7069115b6063854106223b84142859b00ca046c02080870b721ae432283bf17ce00ac2db86cb0b2604f45f443bf80820ab409fc2cf058e2fba063c11b033201042a0853f0822104c09f8b23180a028406d80c70b821b242ec8fbd026a09bc0ee8bac827f166c09f82350a860bec4ae43bb84a2154c2a68543175609fc17ec26f123d067602a8f77026904fe2cd811b00ca010404385b70b721b2c35c85cf0bea193c2e2819d027e2c8c05080c701b630120cec0650236010404385b90d7217140ce81eb1f7906760208b2d0142031c06d8c228283137c020845b02d206040c28fc2827f08d408d80650a6a14fc2a183bf07760bf42588301033e06744b08313098e04ec0a0813f034e15b4036859f153e2a84552c03d00f5166e08d80650a82150c55282f71dc20c341888313003e166c59481e303ce06940ed81a715f23c1c5b88bab17ce0cdc0c0802b15ea3d040fa4af98a823b841a0833317ee2bfc57c802b1f4601ba594c2f71efa0ccc5c78f4b15db))) (q (q (ReplayFast.packedGroup 6 0xba42dc46d78bd23b5c06646d59ef6216a369cf3d01990676020819c8b4b018c2d24169808a05a22bac5370ae9164602385908853011421446d180ce3e622e0c0950b810c160348304880f0d0c20346cb8a6e3d8a364c5371d59031608980c48d83044c7d946b780c62bc235ac53d1ed91ace01f81608d6314dc553405180820142026c0410099014e0208052809f010402740558082015225cc539097112de29c84b6896b14e425a44b38a7212ca1e2c53b07890f0629d83c0889b143c226416f808a05ba037c06300dd066e033819a81ef019407b42b1808e0ac2157c047055d0c060348300855b011c15642b5808e0ad2159c047056505d6022817482e301140b84173808a05ca066c0430199032602180c88197010c06542ff80d20bfa181c0690605085628982148427144c10942178a26085a1c3c511070d0e162888384870714441c142118a2608420cfc067033d149e28685268ae314dc2b843c78a760f1a1e1c53b07851abe29d8eae847b14f411e423b8a7a08ea11cc53d047114ae286852a870314441c045738a6e15ca2bbc5370aed112628784488897143c22546a98d821ada345c6c10d151a8636886b48bfb1b442fe45d38da2174a342c6c91f89193636486a88c6f1b2432646358c6e18d2313c6370c4d186e31b861a8c0718dc30145f38c6e17ca2ebc6370bad1a0e34286828ceb1a1433a46658d0a19922eac6850ba91a5e35986a08d271acc34b468d8d661a3227ac6dd09e918be36e8692899318bc26446ad8c5e1ac234dc62f0d3519fe317867e8cdb18bc336465d8c5e197233ec67d0d5d1a6633e86988cf71ab433d466b8d5a19aa2eec6ad0bb9164e36585928c771b2c31d45e18d9617822a5c6d90a951b3e36b854a8d6b1b3c2a546a78daa152a2cbc6d30a9513d635a84f489931a9c26440138b2e004a2c9c5930025216e0228f12908b02840218f28903b00d402c48198a263e2a40bc03f1dc5114e28b84528b0314fc2c042458a8609122bdc53f0af515fe29f857e8a5f145429743d38a820f4a1eac54107a90f5e2a083d687a315041e844518a2e114222cc51708b1115628b845488af145c22b43918a320e421c6c51907190e2628c8388871f14641c745338a2a14ca124c5430491090e2a18242800300047b947ef80022b723f3c00115ad1f960008ad28f9f000456747a780022b3235cc0011591194e0008ac08c9f000455e464580022aea316c001156518ae0008aae8c530004555460180022ad22fcc001158917d62c285688bd7132c2b4419d88360b7c0ce45e78c2e178e35986008b9f025c13781f28b9b3cfc2fa45c7899e0c9a2dbc03b0175166e33e862c8503011408d8fb905023c4a27bc5590ace09ea214c11b046a3c4c12d82818bce1ae431442798502156c13c438b87162bfc0798f92877b18bc32943bb8072016217ec6c90b99059678b8164818b027c06880c485f70b9c1cc416582ca3e440f181eb168105960b28bd71f22078c5c381eb171212c42a0854312ba03cc52e41658a9a154c45c827f1f22078c2a18165175a2e3413785b682cb3e4445c854d0aa609fc17e83bb05f60ef42cd816505fa166c0f1855309ee13fc2a7805d05d611441df81d11e590efe0a1816682cb154c0f1854f03aa08d427b84ff0a860174175845102ca0efc2a9854f03aa150c5df8ae9108905960a18164877b078c78082e70b2a2bb217dcf91117215342a9827f03c60eec17d85510a8214fc7cb42fb88520bec11a8bb704de0ef217ec1e300022b040f582fc8b770ae41cc4087810e16ec356867b080517165a6819e8b7300e402e43bd8a82150c48d891f077a12c461245b7846a248217ec0010a862b7455e84b1046a0bf2214c54d0aa210a42a08b8517262e3c13783bd0832261217dc3bd15f20bea2dac2e900b916967ad806e8b3700dc01a8ae48b2b00d402e42fb984a15442a6842905f630621dfc4b112b90bee2a0854305f5031e000809915a500060008f171f05000678b80c70122166c78b8595153e150477080c7000201045988b3d166a06041df81970682118c0f28f328b2b3c5c06385950b3708740008b368b2b024478b8a9f018e09440008b35167e2cc42ca833d0b8d16560c08001167e01a40638041010e07942dc87cf1665031e00080c71e2e2ce2063c541018e3b8478043bf8a823b8400080410a7e079c2b6801d10b62cec59a8b3d16622ccc01582c70126060402885a10d92178c7a640c7877616541dd83bf1e2e00045a480c7166a2cfc5988069067a166c08f8b148b3706040498041180516560f18f17018d0efe00085410a86166c1df8ee106222cf400e8100877f078478b81db018f00045a040059e3e1682000c09100022cbc00280c7077e065c0f4830d06823dbc0f28fd5030216521dfc1ed018f001459780010aa615042a68543018e0eec18683bf046a09fc137891a877f00141dd85411f122e2477083411e690eee0f58f90818f001459780010a06031c18683bb068220c47ea43bb8aa615042a68b891732078c5c0827f030209bc3f7430d9e922efa063c1e70fce2e1a002cb2f0002031c002830d032e07a41df83bb0b2b0104024854109fe14fc2a187e5103a2064269819509623d7440b43bf800a0c340f48197018e000403280ef0082150429f81e516be060440e881909a63cc42ca430d83da) (ReplayFast.packedGroup 6 0x14647a44407812e1f0a091c123080d1b2628686c885ff0cc417f40c580860312598c0650a8201a459f8ee1167a019c59981e31662079c5a484ff201540162c39004a027160c29750118b123b12807c46300094036032806716812cde39f8b370e0d402e231847f0e792cde2898b370a7212ec37a86a700c6019c2f181b502a61bca59bc5390976133439d8b71166d40260ac81b4a00f081c10f500584c615f2801c48502aa13145e85001803600540b34fff8a12088a2c8c2870561001600285908af315e42084ffd827a05d27fdc36d081e0e525bec40f16f93fe62c2857e9fef00fc0604ff59fea2a142618a0e9feb12fc25e8a049fe70fd41c7479587c21e527f8c43708ed0f3605483cc9fdf1f240654fed806a3b1a17fc289062a0bfa7f5c46d05793fa61e784109fcf006405d4fe5898611227f1c3cf01f53f7e0898fde8ecf044c3b34fe18212040c6734fdf812e2d727edc509044d3f6604f8f709faf027c57a4ae58a0a0e3a2ccc1af00dd09de13b8ae4869b16641a64fd5827205ba7e9c61b042d3f462938ef904253f3e09e81689c5738ac6d986c11cb9181e36d8b468bc317843034fcd81823f261b28bce9943036408981349877328418c8c3a9e0b0f747824fc789ce084a7e2c6471ea23b5c7ab80071ee13f0e21984bd08953f0621b8452991314141cc4c7b991231ea7dfc4a7094a3ef621b84569f73184c10b4fb581ae34927d9c36515753ec628d85709f4b094c77d4fa385160bfa78cc1191e313e8630982109f37055c40c4f299e5214aa002c011000600127ccc2a70c76168a7cbc4cd0ad1321e0bd817d190d3e4e78982109f1f0d941cc4c5381a2314a690c0d701ba348236bc6d702e932260bd8c889f1b092c13f4d499a92311c0c28d389f173b7c7ca4f89840e089a7c3c18102fa37d27c2c4cd08b13e0e21b847a9637045458d4f7d851e3b0a2c8c59102e13de614382c305593dde09c8170953f2a7c32c4f73806a016a1e6c3cd02013dbe1e783089edb047c0664f6b807e115a7b3cadd03da21da7b1c26915b93d762068585084d3d6e7998f551e630db47984f59852a0c2a7aac3e107d628825eec24b17b93d362a1824b0ad13d261b2850a9db7163476d4f47853e3d0621984489e0313942738f009d5f098c7574f3f8a36149266dc43719b5185628986149e77162c2974f35886e0ae423d4da98b2e3ba41084cdb8936114266bcda919b60c5466b4da9862e0c646d44f3386ca3cc620683969e5b0d4c21643818cca0e02794c6bd0c263e523b3c76702693c76109861b0d8e3bba789c68d0c2d185630a88189e131af43098818970b0f8c28683a10d9e165c3328b849e0f0be42594f0586c20e0a780c3831dc7084c76fc61b0ccd3abe2c3857e9d5b1a9c34684489d4f10dc2854c2596e212d2606c61b1819308e1008ed098330ff41e14c1586da0f5a35bc025009e3e8c35b459d8b3a0e0a5dacbb50701303636385268fef0b740c584450fed1b7636e8f44980f14dc26084d31e0905360a5814d0a15301606d80ca9807147c2b946db8db61aea600c317062a32fa5ffccc701b632ba5fdc66d0b5502fe01f80be97f312c41804bf786c23af25f8c33116b92fbe2c985a296bb010c5ae45cd83e617347bf4beb88ae132c266807a97d304ec0d4819a97cf0d0422e82ae97c7044c79d80ca97bf12d41288193048518ce774863297bb09745ecc20704852f5e4898bd58fba123c4824bd18862112a5e7c3f50711030e05180f8817b030c00a80bc9797127c2974b9197220e225dfc3671dfd2eee1b38388845f162c1178ec4976f0a3415e468b8d161a7a5dac6650d9d2e661f88b98975b12f459b4b9f8cc21a2422484ef07012e661b3838e972f094c11d4b9386ca0e3225bc6a70d2e12da5c8c50508a12e3e1fa83908c4318845c6cee91f292e2e12882449713146c7774b878c76195a2f5c3f30a2e17aa5c2c6bf070613947774b81887610e40104b7d86da0f4a5bdc24d0ad12cd61ee8b3496ef02d40874b718d2e1a9a5b6c61d0ba12da62a584e11ddd2d7e36682010c3a08f25a2cf9d0a492d06100823c966f01a40338b3696773e747774b398ce61afc7774b37886612da59ac361078d2cbe02286491ea21a747ab800902e12cb6034833d0d092ca600a8160964f15942b3832696470fcc1eb4b21807e059a002c2af000a014258dc26f04ad2c6628b8166962b00ac049818d05ba014257fc03500e92be6267832c88570f347534425885615642124af5823e3dc2579c36d07de10241e8408f811e00bc18e806e95e303e407e80a907a11106220850a851f0a44147850a8b8b019c11a85c495db027c42d87c91ee1074e1b28388839307240e94ae988260d723c7c37f0f1d2b9613a856895bb1614206857e8b3f00dc2cf4ad79e7a032a569c3db0b2d2b3e2c3857c959b0fe42b44ac986ca3bfa562c28705592b0622f84d8957b1f240b94abb87f20e3a55ac14902cd2ace76b8012955f07340e5856895573cf44224aa785be01523b3c7671ee12a8e22f8edf02e12a863428f1c8b3f039402c4237846e167a54fcf7500a1297e792816e94b30a1c157432586fe25fa0e9c32500ed073e0e98565039d26fe17385b8928b19541a4491b90b61f2442243c19dd60f022fbc5f700a122e62c18ec490ef1614206857a8dbb16847978f708db3)) (q (ReplayFast.packedGroup 6 0x98456e5137881a41ea88bd1170d99288e2c48efc93f3162479649eb93f20f741ef89ea93f3288c1f489f8a1e743cc1215135874228da877c53907be43ba7c9cf93089544ce27983c2a2630d8450ec6bd0d7619c47548a1d078544be1d088e8a06b146c81a512d81360d2a357ceeb0d5d44ae1d7879e896b064c26884b4a253064c0d95127a22e18421e0c3c10d0d44963ff83df102941468288a7ca0a70e8c05985971da2198c82950cfa19e130425e88889f4f3e9c32082fea24708b476250a58a7242923a3c1550e8d448629d853914a9297629d853914b9447e2409012a0e7143c839511d88220e5a755c49f202515ce7778eab0ae526e61d689b8a1a713441fd90d2959f079c567511b86de41ba7a3c50d1e8d44661b7850aa22f3bac1e15115845a14ca889c1e3043a090a888c6a10dbe15c2887c5370a722a6a886c6a10dbe15da885c36d0a15442621b8eb0a20f155c22c509b8752426a882c43708a9427611482209d630ae423b48d7878621b61fd857e87b742741ed485d875626da41fc83f098e12fc436483f93ce130442e48399072235c41f46af86c21aba753c3611d61293e29d8539149d0f6e75383e507b6277a753c9e107be286260cc5171d4d2da64d283e51361298629c8a6096772da430d821109da139c59d488186c23062430c881097e1304430488193fa131c4405103a1ce1a824e4c9c90f1544061d083a507521e1a87fca41098221ba50fc53b0a72287a4e4c3a3074e272259fca31075626ea4b4c96912f1232628e890c84e307c413848c394a60d8451748c19182232447f839f11d523064618b3f07562302461c8c3074a23824b4c3ab12d11e2e3d9878b073e1e82106c20d048523c629d853911e143f63ee8493118d43ee244890aa1f3143460d48d7898e235a107c36520dd0836106820f004143de21d814e9da3144c7684b698d8e2da287ac311065943ce0f3857ca1e3079c12150ef8d9a3bac75850eda1da12fc2608868a1db225c2638a12a1d72a64260889aa1d313941e350d5a1aa12fc260886497bf10d42698bdf1805439e52e84c110f5439654b84c11131225644a84bf0982219a44ac895098e2842871c4990a6543860a98210a1bf130444150dd8996336a86dc14902c1298629b853b14c1436610382690489435e10382690485401e5ee825d200d435650784c71125434e2c1857aa1a30d941ca50cf950a1314449502ba05613842768f1ca19b2d1c7d0ceb90d7a13c47d04f9389ce3e4a865c0ad07212f467898bd0a17b150c85e47cb82b2055c3e550c982b2055c3e950c787ce0f8452950c5848e079412250c387ce0f84477502b8a1a40aa860c50d167542fe1a3841c90eb130443a4b458a1a2d1285ec2070f8541e61f88bbaa05741e42cb84e72055283628d851d1419207e0a9881ea177081c1338242a1730fb41f38a00a16b0f9c85a50b7815a2e6285ac3ed13f542ce1f383ed140542c61f383ed11a142be1f688d2a15b0fc41b38b8b807e0e3a50ecefb01de2e2a4f2ca1d07be2792855c4bf097a278a854c3e107ce2862853c4c50d410e061c0868ea14b3b4c7a0467d8cfa19225c2c0b51709428e0598382a13f186c84f50a189a6147c2b8509f89ce084284ec3dd07d20f8c4f7509b816641523b6c0b10ed93b8e77183868d331a643245099874223ea84bcf13042d425629b851b20f12ed62888bb49fbf027c7ef500783c6401a849d05304292cce2468b32a0fb147483e5091874241e27e9cfd30a95423e3538697086a134c2594839898212fc41c508d8496081c12e8244a1173adc0da5089874202d482a508787d60f9c1f689e0a10b0fb44f55083874241567809054873b0db41ce5081897e12f44fd4ef99df21492835c0b51e0241aa698cd31020a333283fc15717a141f62418526a0f709a42bf4f499e920e1283cc513167541de146830aa0eb12f435050738a7210cc25e90719da6112a80ec707203a1cea5bdc54316f541be29f850aa0db04bc09387aaa0d7412c77746b1a09a1ac2834cef90a55419e286850f120d41962c1857ea0c73efc22c50618a2a16242b44295852a0c4282fc2690b01417629e8c238a26308a817cf951df22d1a370d02f0dc1416e1b88020a0b3122440749c587420e944e2505787420e944e350559dde402e35e86130cc2402a829c4f30705409e29b90269f8f1a842cb86bd1dd23f1c293505189a629c2827c4d314794136269890aa0973ee435e504986e2142a823c505015541161b880aaa0871234303504181362a8259cc51b167140fe25e898aa07b02c4294503b8032059a81cc2b91ff540de5a08ef1103140d636d8eeea06710d426984b8a063057c22b502f8d7e2d1a816c0b5148940ae7748212a053143428888eaa04f1a8435e8b4697c7010c5f1502584a61ad2811c5370d421af479f49cf873e0e844e750218d7a149280fc1290ef912de28784b6a03b144c25b501b8146030280cc12f133d405e25e8a6a9693106c5a444b78a7212f425b50159216134c48a500b87063d26279821296bf14f45af44b7886612da7a3c5370a362cea60dcf9d0a5522a629e853911512d2620c8c1a967f0e7c1d088c8922314dc29c89108b8b241425e890e8237046c2e2419d812a067259ec36d072d2bb604d81f89547047c576459983062a8a016c02d0b312cce25e8f468f87) (ReplayFast.packedGroup 6 0x155421651fb85423d028fcc2d717e521fe28b851509f647e41cc483d8b423cbc064481f8fb623e40aa883c8f971f2c40f887ea3ef13c410851e78a2e14542504b5785ca129a17dd1f7015a039c8f382fb06fe2fcc404c4fb1e462b9a17dd1fb05f6202420d91e709f60e645ab859515ce47f25abc2e905ce305a573c5170a2a129a17dd1f7019e479c17d8b5b162e03142e5866d15ce0afc17583b308362d5a17dd1f7019e479c27d85b9057e480459580c50b9619b41d9841b05f6305a900c0390b6a47aa8ffcf1f0cd12b9e2ca810915cd47ee2af8555085a104c8f385170a2a47ec2ca84a723fb042457d51fba3ee033c8f382bf05d60ecc3348f2f018a2caa8fbc0df23ed202628b8519144e20240ab88e0a3f30ae425051f78ed2146405a879ea3eb3e7483e5021898a40828f9c6390551429678f86389827105c20d8c1294db02548c04a39897a42924e7ca39139e29b28f8c3a523e1270e4e189cf136547c61d58a26945328a41d7879a8f5b0e841d487aca3df0e841d487b0a3cf479c28b8515016a2f5a8f6c5170a2a13ec2dd8482a3d713ec1cc51e98a2e145424151e78a2e14648f38a370a2a14642478a44a3cf1464407519d80624672576c09b15d943c610081950479090612090f0a3cb028c7f143cb87d63b42149c29307960c42810c1591f252e7e5cf9020a3c700ec03d504982ae3e4a72bc4cd1e153856266845298f741240104c719bd631ec6384deb9bd606040be8dfa9bd737ac0c38e148bc30ccc19b8e5682b7024c09d80290352061c0f985e102b52c860a18b209f6f47040c38fb6a19b146c26290cc923f0ff47d84131806a01da08dc235067a12c408d891f02621dd28f0c365072d0f061ee836108660a847f282f90781477e2658458a01f0d048074f9980560a2418c8f99011201428eec115013216fa8edc51107d61a826b7c46108c635ba8ecc01900b9474e66381051a59120e24191d31065475e41387df02b21f4a483c15302aa241a241d1d7104a120c41451d78912123c54051d58072436a8e9ca89090a2a42248c491151147460c08cfaa38300a48e051cf831a01528e6c029009d472e2ee860aa2ff06048bf51c982922c828e3c403013a47161dc80fa9f6f3edc0f951c38a42129a8e0c1870099180678b8600a37f169c33583b2804b009402751bd83b62f728ddc60d080d3c46778823895db3c4457645cd827606a42e651b98072059c0b091b7899a11428dac2eb06b946ce21b849908a519f6173805c8023002c008816889b319f426c51b187de102c1e94fa187520fac8604b7d87e22df27c9cfa109c63e4a7d0cfa10a4d415605a83eb20a946be198834aa35b14147ac83d6a3570dc41cc51a98a1a0fb48134c1b8a1a0fb460d51a786420d6a8d2c5890a5d468e41691a1897e200a009c2890066004a7eec0411fb9183e04d81f5069619743074fd982423f627bcc3331ef1467e19c828b0559467614382c323370dfc152519984a221b28cbc09300a146562668cdaa3270f8c8414ef39de63e528c8c3e50d41463e10082389da73b4c7f24bef97de01422cec59d0a4946362838226a3171334572845693f30fdc4fc44b3897a12ca854c3eb2151462626790309e8312f47a051878996115a016c08d005946161728358a2db13348b651678a6e459a8b4c53722d1419e28990669f8b1624891432b80863f12194c32b0ac60ca28c1c37f0551460616b802b009d45fe2f485a7009a000c0b8517d80723bda853c50f214d45ee01b805aa2f313742be4f1d816a3e52515c0a701f5271610080af1e3926d620489c5136a0eac5154f3f952e12fc50a46db8db63cfa8bbc1fb03b145d66308db91b8235dc0be800ca2e70af41cc50498f0e41228b8c509044145be21c845096d3141c11049a796d20f8c1f489a6a2db10ec0ae84529a4305840a18222836706540d94c539a42314c624516b8402457a8b4c53d0a7225828b3c53b0a7a252a8b2c369071d458e26384c112613bd62738ef4a2bb15048ae5161a2c238d468281ad1bf145868b081a9035e33fa8b0cced035637c28afc253047145763c3910aa2b705140d24b298a0e1142493c01b165124964928927074a24ea492c3a11249408e28690229f6b10e422b40dd81ba3ed462551599ee2001c34240dd81a2037462a51578962066a2b6c56d02c945562828456a053144c8145153917a1fd40a98852a2a3088c0f48220954304445504e2b84de3752654ce2b195126e64dc889c9fbf01a419e8fdea29b1e1c2854f87898e06da4e4c511139126c64d88c6b1f0e379a492c3ab12492d7e0a988189393094c60349b9953606544b3478784121e1a4d8cb5f22a11e1e10580208f0b1e1c3c283af13611e1e1d483a10f0d15ce28d85728f1727243c589b9145d2d7e0c3817b18ed2cfe6498e4d030238924eec3712299272e4ee89cb167d25be2898b5e92d325a44b78981073e264a4b4c969074a0e844b549dd93ba29241cf8a7e93970e941d089caa2a338447c38c84a293452470881851909453e7848b46a29b082c2855145868e45128a5c3a511d923262938b47119145260c1818d18ed451e46c8347118d451614d839f1d0d1b863708fb0a2870dcc185514190b20e9c3ac513f86c20f7488b50cd82b24332259c433096544f6246848f0ff544ee28d8a64948714dc29c8a42a273)))) (q (q (ReplayFast.packedGroup 6 0x3b5c2d385c90d3a0afc57a816f197201fc369419d819a172c32e82bf05ce331465f8cc70836182c0ce8cb90da63db60f0922c82df0afc0b7818519960b945ff924d198905be0b7805095eb0604201816f800605ba066ccaf022603323e4ccaf013a2ffc06440cd995e027406646d3995e010c04e801d03c207740ef81db199a32d465e8cb7023e019c3698f57013233143e482e51996117c7fe869d05ce17246148bff15e91f2615e845b1eda1f247fe4fcf880e32f27bcd22f1fb93d6615f8415066a19747e74f19866e3d5a702c045196e019c2d08be70d0932861a08463055d100e0c09196833b192c65f819d1ef233021a2c4030611067665f841b033a0ba46508c29199a00ac0718e04833b0a3415f841b01320d1417a8fcf06a20cdc1898ccd1eb20c240ce8cb300722b848ae4ca1883602641748c29197e038c8c085a70bba48940f692210269182e04c83451986358c1988348833b182c17492250339182e66581892446106c04c826f080e182c2ee8ca1195d0676614818701c607b4910819c96bb03640228069022e0cd420d80990b7e3c645ae867f238e32c2201c3b9080535be175806103c233340ee8cb5019e0b34664811722b12ba60bd818319663d0c66547f980561f1604880e3009d12560f18cb4859b331c09c8cc10f8a332c16687f91972025c24a81ed03d6079c65e8cb5196e0454137923508c23d7c2f485dd15d204d224accb91996330466685b91966062424a47f9999633040ee81e1196a35bc23e92350ff11f163e28cb903ba077c0f08cb5197a333408a9159a2b232ba3e2cf430272330465f82870586025c0f78cb3195e044c3e68341199a07ac0f38cb5196e073c0bd87c48f9b0cac15647c583521f122dac0190b6904e68ec82bd027232d42388ccb0b72078c0ee9105241e1f3209cc393057a2b8c5709251199611ac09c914ca4a348d415e845b195e044c55e523582fe48d2927c69d1ff949368c08cbea4970b045624d498c8e3b5c06c8d48a493033c03052478b4248fe5ff805497c7024c8e049bf8072059c21b91b88567172c32582b282d32f8c03381e3196d04860f281e903be32dc65a8cb900ce04f491f809302d2048417089bf198949165608cbca487047c9184495997e0a1c24a4ec385ce476476145ed8bda192c2c84abd957a032a920c2dd197d48fe22f923d83da333236bc00700121b5a91dcccd066e0d041a1833d198a33046648cc305723b84204835ca47306a40fa523788e6142a91ac5b919653fbe6578113197e45641738feea2b332fc02e81391fdf330474386471dae032a09cc039196632bc0308113019e04e400c82bd08b63fbc0ba46558cb2195479e9158a4670ba423882bca463019c7ab522f805632fa916c33719991f3665b8cb31972073c0d481890f9948ae1758060a45302540284fcf81360d3a5f3ccbd15bf047c657469986820aca24ac45d197e483c1628be70d321252560c21d197526d61448cbe8d5b019c7e7469b830605ec0c08ccb196630a434d8f4319891a6e23183410136331c8e882c9243e19622ccc097022e489a26bc3cf1dc1125e0898cae824301f422f81831ebe17b4356849709620484661449784a2117c56084d706820cdc1a1833d198233146619229051a332422f84d1030612040b58adf0b3205c42f6869b092e125428d84c50aea0f649158c2905ce3b0c1c98479198e0e3c4da8294a45717b4792869b0b42125c8e780e32069489e22f81832456019c913522b82d248a609e922783ca32da4dfc45f0306079465b813d1ebe166479281a90b4232cc65f8b15137e30a2090cee1024232c408c8cae82430f3c6648121195d489608a922383da32f2006ccaf17fe0032910c26f1979487e7a882b2a43b0b3c663510184663dfa743c463050e0d0415a4ca58c42463a163c2c719360b2c74342c785820b1c6524d5f8a72357a3c5c78b0f0b1e1488083b107561e5a44ec983132a0e844d14873913a221c1d08872a437260405a88bc90770d5c3d147538ea602bc058883a8ea71d4c05a874c9abf14ec29e8946980330046af4d63a436358c18c8cc4a4370c7418a8cc2953f025454f8d38a4333b5c0095217850e2f9a1dfc517077d4746199841b05920d3a8d7c019057945260338b5c9c0b0cdc6494d498226032a35bc0890d6d34fe01d80c08caf0c5469c84b10cae19041804d39862a46ba649c09505be0d3c7e5804e98eb0bec60e4c6b864241da007cb5d0656003c1564c3f987e3814712817d192530fe61f818502fe31aa61fcde7031631da619cc3f18ea30cc0c18c2e98eb06140c68cf2987f341c8e88c3e967f452459f476d879203f21abc0b50ed90c8e1918356989b05fc0c28c72988b35246228c4d030234fa638c0a701f1311669c8183188931966388c751bca31946388c751bca31a290ac445136531d66388189031605fc63a4c6583063192877c4bf21dd0f2e05a83caa3a73f848e95213815e40aa69cc185031a34e2908c26315b937960c2818d03163792907ccb3088a32fa825c48f02ae412c5a3520d89961142572c3f915ca461a905c539097e0fb4350493b87ce0fac49d4b23803a0dcc07c8b22a4130f9c4bc5049891e4122903c3e107d624e22fac53f0be9250e1f083e7128548161f383e1130940c62669030a40710ec0ae9186a4030f9c35051fd8abe) (q (ReplayFast.packedGroup 6 0x4691d800b80fa02a465a8097001e30a40c0800d244500160028085002100160548cb5001633140b8807d001e30a40c08097243a00120b8c46308c21f24666401180fa02a465a809702e233341a0801082e3002c662807d015232d40078c290302025c3e4846105a2079c65b8f5f1e4a491a054c0a9198a003c3058c28815307ac666807d001e30a40548171031a332c65d82e5092a33020b8c1e9197a003c6148097057e32fc0158051237616a2091cf75024502a603e80a91996003c614818d197e0b743fd4123962a32fa054cae315c2048c6608471057a0a4405491188247003c61481eb199a01f424a8cba80fb32e40ba807d198a32e47b6812302e232dc033800f185201f46628099197205cc020825b1ead048e1408cb880fb32e403e827703ba32d40ce81db196e04f43e48ccd02e607f40ef81a7197a3ff42f285e91ec219ec8ab86d1198632c46668ee109ae0ee40918cc8833b01f4665827705ca1f2466681db196e06748c2831302e6095c18f8cc3197e0cf425882890602096c3284277998201f413b87c9199a0d040b9800f1852077c65e8cc7197e32bc143811f056a3b64602428183be2f9a13bccc1198a0ccc0078c29059602640b9804103b632dc0ef8be7243e48c212dcf7b1ff9095e5718ae104ee32ea0b9c1dd196a116c03e8ccb001e30a40f08ccd03be076c2318cb7198232fc015817309460af45db82851986095c6629185033a132c1964257867a003c614809905ae195a0b9c07d1996003c61482bf05ca33146638099066e38143e2407d82ea01f422f817280fb095c0ba800f03b632dc03e8f5f1e4a16840078c292482003c91f8c2884af003c614818502eb077465a417383c23332066c2d51a71003e0668ccd03da32f40f38cb703c232e40078ccb03d632d40c184070daa1822066c00f199601fc066845b08be117465a8cc103c632dc7618cc501320cdc0b98cb30072050c0108285051a05a465f8cc3057e195a0b9c00f1996033422d845d19823b0c66283370132117c65a81e3196e05a415f8cc708360d3c32d860d03ba32e40c4923882d346bc02e40cd819a33041a0800f199632fc1628287055e192434e8169196a003c66581731ffa060c65b817183b632e20b4c1690e7a03346608341001e332c65f82c5050e0abc3258047092e16fc04b817082d3033400784d100fe11f40b480390286008421e847682d3134400780cd08fa33041a08ccb197e0b1414382af1ea2011c65981dd1972025c0c486f3092e3d5a066c00f199601fc06681691972060c0c48cb5196600e40a18021052246e20b4c0cd001e332c0ed81dd196e077c65a8067027a32f40229235022a0b9c662817501323dec78c40cd819a32d40b4817183ba32e20b4c0cd196a05a46648ac1197a04541378257198a0cdc0b8425785ce018406782cc82e3331437986f115d905a692283430ade101c26d864d0c0903360668cc9022e05a465e82571972025c0b8840684af03346648169197a15bc08b834303b632dc7af86ad0bd2026433d8cc505ce2dcc1ae41698686003c665859903be32e2066c497001e332c0b48cb9012e05c42038cbd195e489c19b8cc5198e0b9c0664171808a01fc30486051ef62cb40b88f77198604dc659828d007200820b4c1db196e077c65e8f5f0bd23eb42f2864100fe095c140842902d2096a140c26d1ebe17947b0813d04a63dfc0d381fc84af01fc140825702d332c4119810107720f3c661833d136a0c12007c32b199a003c66082e90b6a3faa007c169198a002e04c8caf198e0ccc08980d905920d14005800e865705a46628099195e044c02183370656330466380d90caa47421a2c0d905921f32195ccaf02260ba465d832b196a0d140348cc3176e116c36b434585d232bc1a28cc9019a331a1a2c169198a026419b8caf0086044c2df867f19760cac65a8419069a0c4c54f834519852a7e0b48cc5195e2d74663432b95c62b84919821b051d05a60b48d6f197105a60b484810f923334175924900ba00649198abc82d3025c24087c9199a0bac6579249059a33241a1811319820cac65f8e8702d232d23e6c1130f99296619982c114b1182e0ee8cb9195e2ffc30585a11e5e07a4065811f19791a6e16d8cc682733dd47bd8af4823332fc01582df03022a7c66185ab0cba168479782df03022edc65f8f59199232bc6028085023204e4658400d995e047c00644958682331c04b82cf092a32dc0338ae9196a1a6c8074ae9998e0b3c10e8cbd195e2ffc08f800e892b025c24a81e30d3632d255ecfef19691256167900f09291b4e3698cc68f93331c66581e119721f2455e8c29012e038c36980550b5218340f68fce957b3b1c17580610032033c7f582cd07351f260f58cb503022ba461446d385b632fa0cec35907ee0d7203ecc29195e2ffc04b8cb903ba32d40c281e1199a117c03e8abc82df040465840a9843632ea008c4630d362cbc00882b480ff01fc8d540a7814e02a491b41398056026454f834b19860c4c7b7407f802a01fc09c805d185104e609c8cb9012e007403f82bd08b6331c5ff87c91dae169c8bf8cb508e2332c17191ce8273007403f82bd0da6078491d40cd81b204e203fc0cd1dae169c0ce8c2900fe32d40ee8cb9012e05bc6628bff0c17025c926416f85ca2ffc6658f45197d01fe0ce8c29019a) (ReplayFast.packedGroup 6 0x2f4118878b1bb6040c6aa45a599124572046c08d0b4932ee4508b5d11b925ee4bd84d312f932e64809055146132de0a88456996b280c4d989ec8db722bc45088dd11b6094c36d4cb392e241544574cb18ac2154c91b8226995f09bc6cd4c9f952e12f44134c9d8ab6103c135857e993304bc518498fa07e263a64bc9411366259a64ac0b5015e1dc263ecc53127d3016602890e98a702d44554c4d8956266a614c4091679301605a893c97ff0cc479c4bf9953212f45454be792ea04bc5004b7784624542597c77f131e049c3d747b18f6204bc3c04b2da03229ea07ac36d0ace0e2407a460990661f741d6c7e9205e20d207ac4bf165e243c12684bf165a2ddc4ae83ad0ab62f2c18983550c1228b407a89c68c1312fc304914513ad182625f8a40875b156c5e58b2f0c1228b44db83ad22461e7a304cbcb13ae0e7c1d38608965f159c2ad8b2e8c130db489186090f612dde1b6824d16ee2fe45f3893f12c60e84304894c97f30db448988e90742182447e4be796ee12fc1898f3f049e29041d08b3d07f61024207899114fa02d45cfcef31f492dde5bb8b73097e41545204b7786263cfa10acedf04292dce25f890e810f045c095808696bb094c81a48a7914e22d47d2890081eb0a6c07a4b3b932e241451b8a6b136604cc54491230f692cb62ad8567165a2cbe2048426965b130c535824f025e265a1ebc0f907ad2c8e05b80b90041073690681cc95eb044c7d74aed860e2c8a0d9c4c103652ba66f28dea95c7024c8e74ae1866e44b256fc3eb16ed2b3e19c8fa295830ccc925441f88260672191c41f06450096044802481ab03547ec4abd849e45da553c51316752a7e1f5906a94bf09945674a298a82442a4dac3f71e5922061ee888093670fac84448f58a1a144c47a47cd807e3bda3e4c0e522f50b261fb842d0aae0c9a163c3cf06210b1616292168243048416382cf05920b0c64c412182421f2416d82d319391f2674082df192904860908e828f5b0fdc2658353064d073622a8451039a2a923bfc129025e1dfa3cdc3e505420e845cf4765888612820bbc1e30485053e0bb814e8eb70fdc2fa46f387c203cc88b46f1886e461a36ac2b921a11b4e058859c8da3143481346ad899e2dea355c5171f2d04860908e8c8d371274299444b88963c4c2f4467f81e6299233dca9109a62a5a32dc0b51305195603683ed1d6e06da328c15302aa2412326c50f0a2226ca320c0671e35182e1b3860988120e5a302c9271fed17a610082148bcb160c89145bf840e08822dac50d1f3d098613084068b333c2c0d587871a4115be0ab849689d3103c59e44978a261a9c2a5868d0c36125a26dc4c502b21a243098497a3ee112a24acf09171111f64c091230ef511861f1909088bf0f8c289905288930f9485f443d8a2e46248ae44078b0e09f21a6cefb0dbe187c33891330471002e19e800a868b326418b8c968687335c6d3432d865a02c405a8764865b1e6c05788e4865716347a6431f867e105c15691ff07650c162b3855b084d0c0e04b826f046a1732180c59709d21122168c451087243d2166c4c3097e2a1a15ac0c318290a4601d807483f3055c0fc821680bf00e402f42858a7a4302140cb8108a909ee13d8e2f1c1a05f4656427b989a31f40c58dec84ef2f7412e883084b70a847f2425789d23ae212ac43709361152119c559065d087e10980ad01cd07e6789844c835700fc01c80ea833b067489d419f89c243e20cecf6714a105d600e8fe682e702c405788e882e31eb4514400d801a341c67781a91a0105be2ab856504f504e61a98eca824727dc2618a5682430b1c16b8c9e8233080425e815921e206548048107042903d61f580b51f160e1a054c4c700da0fb48454085899a115a03fc3eb07ce28ba03ec53b0a2244fa02ac507043d013606780bd18a5004605180fa801f025c7ab400d801a38dc0d68dfa801b06bc0d58df280170a245fc40099ee21d6c8e04005801a33140078c2900fa02a465a8181012e002465e81e5196e001422d8f5f1e4a16846638bff154d00160068cc5000a33040078c2900fa02a465a8181012e331c5ff82df02320152004cadf001a3314005807d015232d40078c290302025c65f802b05ae00447ee85a10012297a008c02b05ae48a2006c00b00fa003c6148097008200343e481e7196e019c00881231ead0046912800d801e30a403e80a9196a06040268be703ca32dc00686d50ca100360088005198201fc22d82bd050a00346618ccd009a2f9c0f28cb70962002c08e830080ff00346618ccd002201345f381e5196e12c40548cb5027a002c03e800f1852060403f8f5f0bca3d84320819f04660d641898303077203d40b7404d80fa02a465a8097001a330c034800f1852002c0c086d31ef100460068cc300d233340028cc1001601f40548cb5001e30a40c08097057e0b9409c8f7919961824355845f024207e426d825519790036666807d015232d40078c290302025c008800d197900460028cc10016003c614807d015232d40c081e5024232dc66582e5176e116c7af8cbf1e4a00ac2d0869b0805002e0028cc100fa02a465a800f1852060404b800d17fe32f40f28cb7010a33140058011199a0cf465f8cc300562edc02682e50b42332c792845f1ebd021603e80a9196a025c0078c290302003465e83372479))) (q (q (ReplayFast.packedGroup 6 0x7ac2648d2d1ab234946b68d371aca350c021813b0235132608180d19aee37846ea8de301a23f7a181c303020635dc6ee8dd11b7237546e080d102f62a8a181cd2d1ab234dc6a18d471a7a05ec1814461815e02c4451443d83ba089a102c2530a6e187c8ed915f0476081436e419b9f163c12096c20101e63e541288f1081ef03dc05880af11d503de3d080b50ed5000e61480f7049e093464e8003025a11842d28c9d0336240409788be8337066c4a884c91461066e64b853d170a04bc4c1412d825a066a1c3c56703a5066e12780f7165904b629b824f00061594286812d08c2066c2cb8ee90cc610f48118609090225fc45d80b5070e17a40a8844508b2265a21ec24f025a118421e83a112fd1826126824f124111862b38bba887b093c4c8812d825a0f3e09788fc825b0f3c1f3856706da04b41e983fb087a3e94100841d0dbe184c0818212887b09344a643cf8ace0db409683d307f6093400186cb04a625341b68567025a0f4c00183fb0a6e1b2c28d846104a6159c12681d3127d04b6127824d193a000c0778b3d07f6030c304850d025a14dc1e786a10dbe10f43078681212a2e6449f83a112991a0609788a6887b000c304850d049e093464e812d0a6e03bc59e83fb01860f3c35086df0d02229c21e83a1173222c2340c24f049a000c07b8b3d0186182409680ef07f60f3c340850d0a6e1a8436f8fb10a360db41cc8b99218225a41d082b912f51a0629b891d04020f2c36d43cf849e09341f383eb0d020f3c36dcb9912f11a065cc88e0879f0f3c20ecfa5160245aa1e7cb99127504b612680c3193a04b41f383eb173228c2096c24d018603dc64e812d115a25445cc8c96825b1824286824d167a03e404e83cf01860fec07780f7049e3274001853d0d9a187436d88bf231e1c7c4ca850d0d421a045cc889d0cb6349420e8d65022a04b45ff46db993a1b6c3bec12f12011b6e29e8003049a327410080c317320f2c64c460981ee093c64e860914fe04bc4d14609849a2cf406183fb01de03dc1278003034e1822307c2530a6e1b342ba861d09ce457a304cb990a6e40a403f86a10b2e1b3436f8ee90c3a18244a7812f1d91182630482531dea457a304d21b1f2a22f22d2c91712ce2924264c53d05f911ae1f3892e839f07940e7406f811601ba21ec3e71e8d03de614824f0ab603da1a5c50722a10bf61f580b51845066e1f5920881ef448c07ac7b1014f04a409389908007093c2ad8b3d0812029c001912317961df2001c0a7167a10241fd824d193a41e407a836d049e000c07b819b17ce16ec506834b05fa25c41d0897285fb120429386bb1d520bf47d28cb4869724ac1d0892e85fb22847d288dc83372f9c0cd82fd025e25c20cdc973033624ba17ec48113661b6a07bc003167a10241fd824d193a41e407a8567049e15842b280f7165228a48d680ef1e7e11640a882fd13d20e846598a9f19750bf64b9892f11a24094501428d8aca336a0cdccbb16ba32d207bcff500070a342b3824d15da029c59e8409193a41e407a824f0ac2156c2b281a708d603dc25084df05fa115c21e8327065e3fa40e081c700e21024283844309020afc1fd836d0b4a2e04174809d015602b405e80cf0006066c37086090696322c6cb8091107a47321a5c187194e32ac20d8a7c8337066c26480c90b963b5c32e85a7069632045f18e3286970cdc570834b012231fa264cc511b0a361c0c383370c1d066e09d84ab033613242fd4003800631cc6348c67189e31b462c8111012e019c19b8f38800701040488003019235ec6b88d811afa019c19b8aa08007170c76b8f610b4e013c001802b1c1237bc36ec4ab033510f61b682e507310bf62b0824d15da057c227915c81ef156c2b0824f049a41e464e8b3d0812029c235856701ea0db41dc85530aca069c3bf843d182a0c843d5845908a205440e1815f037a141c26f82bf22a208c4067839917023b0404e80f704a2087417e86dd131e1adc6198aaf19c2334466f84ab1ec92abe064891b1dae33dc67d8cf30b4e2c524c7c105185e30cc48d8c2a8dbb1b740828c308dbb1adc6788cfd0d82334a17ec4df0dba0bf46e28dbb1ae61b0462d46dd9b86375c6bc86c118c50bf6255890f0d6a257207bc6dd01ee1adc0828c5f18ba316c1378c4c81ef03dc6168c35186208d4255895c81ef024417e85a11e5e03dc57a8cce85fb013c0158d1715c6340a07bc1111e5e0bf457a80f719aa08d466946dd931e2abc6208ce919c2346404881110db92abe35b810518c5263e65686b71a3510f60618c71087a08c40738f7d07311dfe2ad824f20f22cf4204877f0f551ebe0f582268eff159c2b085530ab615948ef8aaf065d11ae86e87aa887b31c48a843a394f60e8c522428d967a10241278b2c814f2cf420483fb049a41e41b68567049e156c0539123073211ac60a828d0efe141c185843d0f57171459d84bd148229d44d98a968eff2edc2ad9123193a0db42a98cb11832094459d8bf9097a275c8218a9688d710242b08553079e31c4514828f057a10dc1ae8b271fe9029e1b6824d049e15842a9855b0efe31c407c839914520a3c15e80a708d6088c29782308eff2cf4204907906da093c2b3855b182a1dfc65e852f09322edc1cc477f849e2cf4204877d8f561dfc25e8129025e1df23d5c98f024e1eac25e87ae997b) (ReplayFast.packedGroup 6 0xfec206800914ca0f84079813b1f2a245209dc6111dd60f0c1b08a46801309340e583050ab6448c1fd800301fa03040f985670aca094c21685db001214241058219073211cc09d8ff7039e0b947df413b81ce356c1748f431f7d002600181f30182156c0e59123060a0fec2b3824d0012176c216825301fa0bf4239847d0276073c073860905ce17a20e7cff71a7e073c6ef81051a2918260738d5b0b2a16e40e7c1df039d17a64da82f315fe039400281051a5d04ee0e5855b224604ec2508c8902f2050423f447d8ace156c2168565047a04ec64485e9010a3d0c07344738aca12042398bd7047b08f4228447384022e7c10986110c3a45ac0798a6285fb156c89183fb0ace176c216825301fa14f42b08553003a02741b889dd073202ac09d847d0cc6182415e84731962077c17e4609a24640a44da85bb0c11198e12983fb224640a429e8b9f21fa26d42dd890f11d241341f5910d0c1f12fc46c42fd81ca0e641299123205214f417e82bd136a18264f5867b1e7e443223ec3fb01fa15842a9860708fa156c6588ddf057a04144da82911a2911f607280cf0826077c0f681e905fa0af415f83b70cd23cbc33d80c91b6d0bf629e8437239231943ef8811193e0bf21abc357107602bc476430387f6109a0e5cfc9049a000c2ad85670012109c07e840d018202f40e587c10cfe11f448a41cb800603040f981270f3e1da43d4820101e63c74778915e818307cc060855b224609340938776827715842a9839305ca0a3c76a40f192ba12fc49940c1834e3b3c078824d060a10342b3855b085a000c2b0855301822e3c073813b0396141c64484371ef9072e2b3824d0006156c216813b0aca02147a18451027731f40e540c1860a10341fd80ad0012159c2ad8003049a15842a9856503963f2409d80c10bd20af421b89dd060517a61cc8c8906e20c0e7fb80848183007400c80c08277481c286842d22ce0d4c09d830311561fa4286854b0da2186c2408489042e25640a88fc08607257425f8933159226d449f83a51251072e0e5895506061f5c452890f07c2123c25e86d08607412c3f441cb8fda22b44b08957097a4122078c24f046203c20e3c507208d07062728ebc8277252c4a0896117ee24da065c0cb042d03c67e4855b0ace17a4004824d000603f40f980bd060634ac3048c49085a0104032824d060602f40958127020a1dc43bc8773000a0e9407886ed0382072c0e38d511a8234d46a28d4f051204ec019818717dd182605e824d000603f41818d2b00b200d408280048bd33f242edd151041603a40768037018107ce7e481f28b4b06747e844f3857a3222264c24f117512b689180ba83e707cc182423d9702057c22c41f38012000c126824f07f603f411e8987017a07cc48c88b10ef603cc23ec0af01b234720f9c92106c20f740f9446181e6118211ec40d049e26841278003130e0f84304855b224640a4001824d081a459c1fd824f08fa13cc1b08981116203cc25683c5047a1a844b786df1f6212c44be423d849e156c89189810c120fec264823d0c4e1b947d884a912f91326257897c895b093c458855b2246260420686092052000c126916707f619dc33a86270dc61b3c5a08fb1095625f223ec6090ab6448c8148003049a10348b383fb049e11f44c088b10a36080407986f3078619cc33b86a90c4e2d04256897c88fb182412783fb03e722ec07981f288c3449c7ca41f3878602d45c68672838703cc1f0834c833711f445e89892436066a004c55b0ace002421641bd873245c40f48ffe8237093463e40cb915a02d44a04009849a000c07e80091bb6032c1268003023603f40e38009038635dc67380cf0226022c8e980e503ba45d2065c24d0006046c07e80091aee37540678413049e069c6ed81bd03e631840498fb708c2047c0658f370b9111866ed8ddd043a37040c087e10d6a1f620f9c0cf01ca34b404b809f0ecd06f61268003023603f400481bd18c203947158d2d0212377467386ed03da03420dec24d000603f40048d771baa06f46ee821d0d8237020dec24d000603f40048e2a8027045400940a185ca3faa004c1050012344408d80090ab602840764013812e07cc8e581348013104c08d81050026033c08880910012337442285c91e7a3b5c34e85db0b4e04d40de8d05038633b47dd81dd19f106f65f1826f19da344c0de821d19fe33e40c0885a8013046c00980490826039c048811100823f2406780030ab615940d386ed0382072c0e382911a7e26d404e84c908c216940f491231f7e2ba48ef8ca9001237c46bf891b1bd1002600487f71b55169602080651b4239e471e8e071cee2114144813b00522aca264c0651c6a37e472c8e531b2604ec90c884488c30244088826f026a3edc2ed8aab1afd004e08d81050206004a050caff136a1652009c0cf000611844228ed7002602840728c3d0382072c641813b18dd028600281c10396350c09d8d3680271184050804300ca004c07284c8802730f437681cb194631bc0098c9a8993019407791d30dda072c6b28d3700263582230cd2501ca315208dcfc9049a000c07e80bd0ace156c08d81df03da10b48e986ed099234b46928d471ada359403281110142025c19e8f388237159c2ad811b08590c0e2308c950eb9046e126800301fa02f412791d30dda07040e581c70606)) (q (ReplayFast.packedGroup 6 0xeec01c81430d02059c24f844303d607a40f181dd07fe0bac24080cf057e05440b5804902c2069c2f086af0026367c1a7869c8027025c08a8013026a06442ef85f10be6166c30986c71636096440c8b4712250d3e04b863f0c7a177432c8135069e04546d245e19b2217a46c68d891b26347c6c28d8b0bc2026408a803100ce0a1c1bf868523e51abe04b826f1b3e369434e8b87069d1aa61bf803105511a766918d9d1b42366c018828723051a061dd867f87fe03940de46799b0a365c2588d8e86e715041b943758b0a45e21b9c50b06ea0dcc01046698742203a333c143137d0d0e66b834319b20c746d84663899e04e2264c14303d2078c01c84c902c118d624487f28c1309bc6d045e98086011c6c6434f866e0d3a2d6c11f229113c60218e5d1c8239ec04d9242899309345ec44b59fee115a257c5650aae12ec13490d7096a15f2247c03d02cd11f653e8a9d122a26cc523444d92da04bc4e3401384de004a20ec51307d602d47e94417893e14ca124c0fb049110168288a7488030fb41f389fe87ff0ba42388168819b026c06640b18862055c05843fd8a322b321e3c3eb21090f0e0b980b50ed10dee19b904086373b64422428d8cf62a7211ccacf109a467a061c3cd01861db41c74205840a281c263888a840b13142618866833713142618864824b055c7cd848517a1046e2058ff882170fec75e40b1890a1132037ceff0a0a461a004c20b0155000e004806b000601bc058810b049a04944a790c70ace046c0e98a2e8237294c079855b06ee3c743088eeb0c3a046a037c0b1025e01ba092c12f016101be00180090ace09340e990a90162042c0d38a510ace074c4a6806f0ab6448c093879680df03cc1b080b51e3a049430886191dd618742ea8665166a0f0c8b58adf070a0cec18c802f00de101433c85ac8163002412789910162000c12789868163159c12780b1049e042c126819b124207be0798f1d082e1abc308419b834e093c126800300d6042c1bb855b03de033c891819b1d9107be0f786670c3602d47ca81290edd07be05a8f04838722cc079889e8277143c51c411ba31e45ac097825114fe294c46188d68163074c4bf406b827601ac085811b0162070c1d58f290926093c3f941c3827601ac08d810b01620024001824f130a03cc0e184930fe1070e4c29205057e14842b381c303de08042ad8f95040a18442728eeb0c3a0f0c8cc8238840b3be47ca41ef83a625a20e1d02f132904ee085811b040214f405880090006156c7ca86111dd61874097813b205e3f44272819d07c203cc768823916820f0c1e3825107f612bc2bf8a78827701ac097800909262082035c06b025e01ac08580b10012000c127920521060e1c4bf406b8012093c09d806b12d6093c004811b021602c4146898d0a3a08041278fd109121fc2035c13b0012042c08d80b100063e5430d86c700d603cc4de828d149a0c1440a406b80d600240018a5080d7042c058811b1f2a184430e8201047209448b586190baa3bac09d853d0012159c2ad83e11da2043c03581d303860c6c59a83c510da28c20e1c10b0162046c7ca86110c3a080411c825122d63bac00480030ace156c0e981c313c232d41b088d68387159c2b282d115f2120417b90e91fa104ee085811b040214f405880090006093c2ad813b1316292c1f080f31f2a3b4430886191dd618742ea823922d6043c1288a6f0afe0fec1e183c506c20c6c5138ac913f504ee09d84bd001229d209dc10b0236080429e80b10012000c09d905d1fa20f840ce413b891e3b448548ac9224904ae2868fc682370934004894d025e0e1c001824d0012250c08580b1049e420c48c410b801223f409784c881bf0fec8f040d187423c12058c10b00120ff412780d1016204a406f40d1849a000c06880fd0012148408583fd118202b407385951fc1037e097875e81632384058876081a3042c004800307fa430c127811b0a1a156c0d380d10256037c89788e10fb60dec1bf80f302760c1447d828d17aa23e451c890e82771af4361861f0ce21a4c1e183fb073615fc2bd82ab0572094426888fb0472147424484f108c904ae47783a111bd037e09583a1116223b412980df038504ae47088b50e021f6c37f890101e6094c0e183fb08020ffc1cd82b911f612243648b470d7a04ac5a6820481a3042c127800907fa046c001824d0276238445a88ef01e6107465c825316ba2e242b983fb0d7a1b1c26883970ce218d41b88b35168603fc17b81ef01a104ee1fe8003049e17a423e824f0006046c1fe810b027604bc45f80f31672220209dc8df116204ec47645e982160ff412785e9083a04bc45845e980060ff4127847d825e22ca20ec00900060ff4861811b0ab61594079841d09022f54594826b08e71ebc2be441d86c214f487c852b0d7a187c33883c3166a0fec2bf8251047612bc48743fd815a159c1c8824f07fa02d44bf43fd801202b42b38391016a0d360978a2c860b1474244852685fb126c7e041f3948212fc4f441cf9c06392c0bd8e20839710dc042413b87fa2d7208dc567015a0e4408d410b8ace432a06fc8e107fa237a060c0e301be036462140099f92159c7ae80090396156c89180c103e6000c09d830507f6040c08581cf043340b448941cf84a610741a688f28277245400480b5148d002600180c1060a) (ReplayFast.packedGroup 6 0x12ec3bc8a2907b62a9a3bcd0fd0d5e132c25d850d03fe081c8b490871b511dce24091050d5d1dc63b686ae8edf0eac0fa47678d5e1d9c86e835a8edb10dc3b5c48108a11d9e2408355086e48323b0c861074220fa3afc48122de11443aec50508760d3a279c43909e51d6e25f82f9211d1c0600982f282ef081c0bb46ff87de15a20bbc177044d1bb61f689e28dcb03a415480ec856b0fc415a46e3934e165a36ec3e307d21ffa36dc20704ed1b664188bdc8da7146428586cf8aa20e3a178c0f321dd033606682f08d9b074424781d48d971f341c74579821206da23bc39b19120db48b8857908ed1ad629e90a68d5f148424185210d5d0e76204839c8d5f07dc34ec4810b760ae4282817908f51956263865488c30f8423046818416088a319c8190c662d0a31ac2630c6919fe12985728ccf14dc29c8a868beb0ae47c7445f87d60fb44d2444d87521b4a219c3eb07c226ba203c50f1d5909861f385b4846f02b45c94119889a046411789cd0f12231c22f80af0456098c79d8261080e1204494824f10b205642194119846e04641f383e1138e19fc4e04119889a17d446389cd08be143c2f7854b0c36180c366861d04c608a413086351252093c42c811913ad17d64e6845f046e27642fa88c68c6b08a4203445f889a18d4127845e8beb1e249098f330ccd117e2268587046e14fc25d83fd0be9113622f844c8cff0fd42c2840b084d19362ad857c8beb17d432689a8862f19fc3408317062a342a340ce63063a34321a2c34518760c5418e8c388cff343c73683191cc90dd613583748ccf271c1d7878888bf3ccc11b43c183ee307211bc9b70cce160c11b89cd138e231c1e085ef0c7e117a33cc3f71eb908de11b86670b0644da333c9d90cce3d8c11b4667938e26cc463464d898626b231fc4bd13ad18d6262885887ab102c8d8914307a908de274823689672bc41ea444b899e3b721c0c40f1d5d0ace1f482a10966138c27283811fc908561ee8361016608548514237936e18d41598237139a08bc494863f10b213142c18789118e02cc0ac852f090210ce225843313ad18fe28a824f099e1d6c4e38129045e1e2231ac2b30b0625b409383c1a2461e22159c9b7138207dc4ec89cd07ba17bc4eb84bd21f23d9c82b4237935a27044e6823713ae26dc88f82a105f20f0486982b2846f08dc4d6462f874243e211bc9b71fea19342f78929139a27044eb89d908660be41b082a107d22ed451c90ef096e148c11b46098a3a16d22fac4c3139917be29b89db09d214ec4e045e1881e41921a2c345186d177e14382a48b3b1384275859c8b9312fc78345c382f62ae22d6c20704ba089a278c51907ea17d226bc263044d132624f91a488073c942d084028967130c3cd4491898610c476943bf9ffe0e6219bc18718f1098612582608667127c29785570ab22e42192c43b0286114a159cf410d1612ca154c03700b90a4e3e5881e84b307dc5e6423d8b1a109a0fbc1f7227a2734249882483ef2764248883283eb29ec82b8a2c839b000c0ec40138072004c02e41c78582166a0c8c2b31ee1004e1dd80cd0cfe004a066c013077603940a181e90bbd032644d81f11341004e0a181dd03c607a40f580130afa155c01c81610ab607542ac85810a7e059c1df8191043603340e682e7019106460a181e90c110336149850b08722e0416380aa81930c9c57f409f849a090a009c09f0c6a050c19281eb03c600e402c81670886033c0f481dd04b20afc1df815102d601240b081a7099a073415586d905ce132488a91b9047a10bc0e38ecd013a03bc26b80c90b86172431d860d019a004c0fa81911ca238e472d811f0132019c5f841f59d1235a4749803106fe0a241544191813607dc0fa85e10912244c4b190251539004e74e8e7f1cc2106c1378012819b0a3406681910bc217bc28e862f08d1027e0a18039077e027c0e6c3991912140428485dc813f027c1928039028601640b38161099a18d40f180cf03d2077412c81510db20b9c2649115237208f40e3809d051a03bc0648f3d019a3a6419b84f0819b066424485e0813f00e40a1805902ce058426681eb03c6033c0f481dd04b2397c73e8e8b1ada3f5c2e5865d013e1b6417382b7237208f47508e9b0b5a071c06682c71d29027e0a181dd03c600e402c816702c2133400181d5019e096404f8c891e86073204fc1eb03d2078c74d8e5f1cfa35b47218e8f0666026c08f809f229106460c881988c6b050c01c805903d208a4304c5df07fe06f22d6ce9b1cbe39f46b68e431d3e026c04f83350b5917ce0f888988bd30dac1c7459b850e166a2eed11918f50c960a180391e4e199a12cc2590776050c0f4832501ca177a192c2590776177488a814303d207742ef8229237214141c683250be617a468f826f1a4517ce6d1826f1b2917a612c85dd028607741dd91150072059c0f485df045246e4282838d03d60c9410d8161099a08f4055843903c617a42f9860906fe32ba2f9ca3d20b229122f4cd931b160dfc1cb82c70cf22902192c5e91b5a0c9469345e9933218d44cf432593321fcc4cf8489064a36ca2f0c99915262564812890a8bbf2da48dc45dd84b2199a2cdc04706823d4a1b9cc8923710d3e591838c84b30964209814307fe00e41df8167089e0d3c0de821b06e610441cc911b20b50d3e1ff839a84b3))))) (q (q (q (ReplayFast.packedGroup 6 0x227629c90f8878725c417c897682e70f0c0b9879e90db13044284869823226ea432d06d203e262a279c43709e52176289920a85670e84159425789c2095a42dc49b2211216624d8f3490af04644e84855887248321b4c369157521360898b1e908f07640ed81d68483144c8fa423f847e0902379c53d0de520f629c8c248603143c18046578662195a168c4cb05a1095e2a282568daf020436b42e185c247e230ac53d0c2920ee1f088ce8b3b01ac87c859d143d0ad618582b490631dd487c47bd80d616d23d1c3a507621e8a3b7c5210edd13ae8ed8a36889b13ac29c8a43089a1ef2414d16921f11dd6035853d09c213ac29c893d089a1dd240fc06b21f115d629e85390aea2bf40368930902f287c1d08a4e902b155c2ad81d08fff1cfc5d6873a838b40544874077838a01da307c3ed0c1d1fee2c689b48fef0f844ef47f187d60fb446647ed87d60fb44f347d987d61f623f0c3eb07ce28b23efd12f11f91f6e51a89b314d11f661f689e88faf23e41d088e28f974204534420d849a007400a81a104191bb61f586ec8f5f41dc17947ab947e0ea43dc479b94e60ebc3dc477f8a72290c1d08a788ef728fc1d08a728ef34264472477190d20f94443476d87d60fb44f6476b87da0f9c3ff476789822a1a3afc3eb0ecd1c061f580b51dc51b2e1f689ac8d670ad45cc46af8d5e215425f88568d5f130426389aa8d3b0fb41f089f68cff3ccc41a460f87c227c22ccc53d0a7225722bac53d0a72211a2b9ca2b044d148e0f1877889af1c047c1448983f6121e127827e8437183c48740b380422e0488c406b80d602cc87d87dc816702cc87e806b80d61abc290848104360d940e98ee50ac6141c3af8b7709ae07ac802421b80d63d9c10d8669090e12243bf421b843602ce05986ae84870dc48b9421b8486086a26bc4d716ed090e035853f0d5e145c21b89dd04860d9421b8481220a114472b86ca848701ac3578481086e11442b1824303eb14847ae81f520ae2172121c6af090210dc228806b0ac63d743578481086e44140a88242892b22ac48a867f1175124e2668eda86072bcc83b839c83331eec2608758819b47bc8958a2c8157236448782f911e501ae0668fc9019a1abc0358489015628f44858a930a6e066425d84cd111e054c20e419984361224357850d090230a452d83610332282c18183fb1d7a2a32181c4811d9a11420ccc3530f5a3b8417640b389020ae47f881eb1f0502ae0358493019a1abc286869d136e30a44e083610eda155c2b184cb13ae26b41818ebc80d712543ee880f00d61d2c1d480b309be066405e8d6c80fb02fc22a406b8ee212543ee879b0a461abc416843b087213fc282821b019a145c6448ecd22a230a477083fb04521eb43f991a100d6039c8be807d015501ae35987cd00d615ca291c79b092a086c06687710d5e145c24085750976153c2ab8563099a142c2cc876b019a143407384270026148a3b5c0e505e60e4c21345758ed61aba291c22707f6148a2b9c82d2342143405680a30ef60914291c2510ae6148c41a880f07d615d23cdc495019a1abc24087ab0aae158c3cd84551912039c761842c8f3712543ee87710f5615943cd86af015a1ebc7668b8122a20fec0518229218a1dec3f947af8d5e120422a47ab8d5e120422c407d81de203c03e881a8f37033410d8c2909021abc02b915108aa11641148ecd0aca1fcc07383fb015a0044862877b906a2e7c3f447718d5e145c24085090a06141c104820b165212ec266845523723c2c3e680e70ee21d2a24ac69d092a43f482a880e8ee320d440785370a363e823b3c3ed0ff912563fd83a5101d033606686af0ee21d9c24087ab091229c424a83af0f361edc3bd80e5172512563d580cd09122a4c28d8a710d5e1dc43b385210a1a120477786bd0f5e004c3bd87cb046212545c947af951a14e48ef8459141612ec8c847ab8ee21d9c35787af0f961d2c3d583af10411eae35780cd0ece1dc43d580130ae609442408365231a3b923e5c0e50ebe158c1c8477b8026145c3bd887d1ffe4752334c7cb0cd220823e5c4890f6329c41d08a3c8ecf033410d877109021ec224ac151019a1abc240803f092a1d9c5ee825d1f5246348db4495807e05443578481019a15cc128918d08a213347d48bdd09291ec6564835b05e91ebe3d586af0ee21ebc5c9881722a11ebe3bd85988f571abc24087710f3711643cbc56303a512563ee8835092a1fa23bfd05514791dee24084cd069611423b8c0cd090e1224538890b136628f2243c771090d15ce41a81990ae51de60ee81d08ee714745494487890e203a3b8c771091228f41f18a708ee320841f1880e8ecf12244ac890b092a2a4a371cea30fa1121e41090890fb9086e10d87fb0912274a10dc493090e20a2066c6af0ece086c21b848105723e0c06684548437086c35784810dbb10dc8db421b8d5e10dc3b989271e16086c1b286cb8a2e1204228854f0ac61b2a10dc21b0ee614843c5815121fa1abc21b82438902114490684bb154e090c4d3421b8ee2158c0e987730ee21abc21b90fd02a2132c25d850d0902086c23c81ed044e07fc10391690422186c774854b0dc6090e24986dd101d086e3b987710d5e10dc87e81510996159425d852103c61de44e585990a6e086c10e8243210e185449247798d5e132c87e851702a2) (q (ReplayFast.packedGroup 6 0x78c11245ad845205bc1d84487a1aa1a821d8c22916d2115a03ccfc9001a09541d8825d04c601e40358359075345a41d487d912b90ec67e483b104aa00321d8c487056a01e424383b100d6145c2d684cd049e1bfc3ec8a6108be18264ae83a983e6086c1d4817301e240bc3e045ad80f2121c1d8806b237a1f648b490d50c11121e908858d090e01e413c90d500d61f642d64609907e18243d545ad8da225e203ccfc900f110a68b485ad168901e621481fb00f1117e10386d8885301e403590d5237a0784802916904250ec62c682290ea101e62c683b104c6121c1318279017a046c802856b0b1a44e446780fd03d601e48b087531a86351c69b8d591a5a34f40bd84288763163403583b1099a093c22f81d915fe1f9c35583d922d220a2226c7d90426408c22643b180d60c0c53090d504250d6611485da829710dc1b2883a801b1484006814b04c640141d883590f161ace114842d83d608921d8d211029714844d7814a86b30d94279883a82970d640a585cd09e642f21acc14b07ea16341ac842c8297003403585210eae052c1d8878a8b9b3e3c2e690770d651abe43083ab0d5d117e2c6824f0fa90ec6181878d0da20ec422f414b84521b92006c00d086e02140a54829a1f216b60f9898d0435052e00682650db64354035916913063f2436d916921aa01ac109400d8a4226bc00682b521aa01ac0a584010b5a401c41445ad8296003403582750b5a26fa141c82921da146c141414b906226f40a54283a0d20a0a418c00d056a052c7e4806b21aa10044009169135120061149006829714844d7814a8ea309f42b2857588ae114e0ee8054856b0784802428390021d420a5d0d5029601e40358521094a15d4109c7d921f1052e8de800d801a10dc042800d056a098c8028283001a10dc15a86db0a7e052c86a806b0a4208a429586bd0c26418c0ad85631abe0d943e1838f03fe02b41098980856b01ac36d9169056a43544c142b59f92052a0adc2b51731052e006814b02b6098c802828382de26547e0415b8db64354035916912c2052c2c6828308a5052e006814b0b0e098c7de856504fd052e11486db21aa052c84388308297003436d84530ac644140a5858d045202f4136842d00f248ac0ad414f8412053a0a5c1e503c606940a5822688a73ef4006c521135e0034229883908a63f240e983f10b9920e613184f703a517361b2911c801b01ac2908229094a173480281eb03ce01e4030800d18ca1f422e6c06b107217344dfd0d522d2260a2d6c2070b5926ee889822690930d944dd8390907308a44de84528ea320e442489c50ea1200641c88490982131c5af8800937b2e3c1b289bb82ea45ca4d7c4cd20c526ae8b490d51353408c3b98b4488a714844d484a508a6155c141c5650505114e1a58452935301ac2908229017a12940b98d6a8fab097413f45cd840e092c2d6d1130b5909e6114827882b701ac8b087531a8e312c69b8d430126061c0ad85cd205e1f524d3c153229d269611480ea934708a4066499588de089241fcb470da21af441f88391092263e3098f1c914f229c487498d816a3c04805852493170e9436888ca931302d409549858742227a4c1c40121f10ad60ba82b49303102c87c497d82521da24bdc50d0d42408c29c8a12927724ec1d285ee92f31f041d48a4687b70f6c4ab47a3a1aa20c23c6c7a313760ea43c647578d5e0e9441f47518ea21d5a37fc58d0dfd11ae1f6846a9093458c42445f38be620ca4abc97921f1217e42f882c868b24ac4ab834522690ca640e922b065125e63048170906301ac4184977942a01b444c4973900a01b43e9497195fe039a2f9c5f3133d11060a4844080ef00f403b42658b0e09948bc496f815a01ca248c2a1092101ce5cc807292d71f44263880292af255c5354969952e12f4544495f8a7a14e44af47ed9e1a43d2259c7ed07d612cc35e4961a10e43e24aec6090da21eaa48ec9e507ba0fa44f9486b89c624c23c1c3eb07c221aa1a2c957098a0e844374343926e1e0a069c91d068a034c1a1492b925622624abc4c511052546523904f14810a5e28482969297138c7814943938647c44e749418a6e444249dc5370a76289249bc129024e264a3d9c7b3025e1e0a37fc5410dfd24ce1f083e713dd24c628790708eff14dc3bf492f874228ea1d1c3a30f7d066e0cd8889098e2812495c4c5151124a61ad82ec92370a3c1cc462d822618b21d8c3a50762246a492c06d1f0d24766b18c011ab9246e36887a290bf12f4412483b8712158c22b47f781d23dca3cac3f51db50cde19b8c8718de06046fc43379c260cdc6f441ad9bce33d40d68e0e8edf1f9435c82c10f4d0a5e28382968bd30d1c50a43fd89760ff486a4433a0ae1dbc4db43b18f2a0ec4219407395ca0fe4265916521ea00f42f4920300e512ce90587f688170fb441d43d587da0f8442f411b87de046c20584b306160f5400e80f892330fac1f088de823709a408d490187d60f8450d48ef840e2bb43c348eb8a3a146c3bd48e38232232a05cd16b02063e5205bcae5230e02dc05c8b808603149c35e86bf0d120c02277c59503b10e16277838491c30a6c2f748d78b2a31da467c1e703ca15f2461c4c11081230629c850d20e922b62658fbf23bd229e29c85b48ea3130425f8750914b10dc3e148a1825e1ce244fc3e721f1) (ReplayFast.packedGroup 6 0x100408d90490ed6138a08dc11b11b1084e7e481f5823601ac0fa90870482084c29c84bd027643e4824812b06fe1ff2120c8cd121e234429c84bd1309084e4f389b313f907d60fa82131eb61db2109c11b03ea084c035814b1fea412409580b50ff9084e7b388dc83eb046c03581f50a920f2c3f841f5968e1af433086130da212f448789e7038702d410b84471e91046e0e181f5023609a410381d30ab2159c87941f587da07d403584c32042412408d81c304d2081c13a830105421f1c04f81931ec6203425b84e907860be40978a1883eb1fc4261806b03ea0c020e1c3ed00d6052c0e1821309861b442868301053a238c12085b509ca147448690790daa23dc1fd8ebd121d090629d907911ed070e03583a900d6130c368904906020a84409411b87da070c08d82138986138a0e1c3ed023601ac2619049038615ac28683010542084c1d887e30b6a0904272880d101640e417888068387046c1f685da823701ac0a5890f1152070c2d682730b3a42c408d840a8b3b130c035813b0b6a0a7408c8f330bea1672139c56b098614343f8813b0b6a0a8410984e50a3a228c139903905e2237a2d6c4c3075216b483c840a8387243c45484c300d609d40a591a907da22fc0e188b10986143409d85b5053a139428e8119116e41e436a810b1165070e487806b23f60acc34388b51dd6046c0e144e380d6138a2edc4c3209201ac09580ad1726130c035830105421b4440945cd8ab2074a2d6c6d11f921df22cec51d025e23ea1d4c4c30fe21b441d4830089c708dc09543018a1a0c0427184e11d5915d65b988d288bf117c482453d8c1e04aa21fc0b5025704ac27084ed1fa1084e221821284870074121414f887e053a292c5411dc2077c0b2438b9e2e0e2a27bc3dd2261135e29c875a8937126c26b44b38512195a13ac06b04e910a631a897c84eb09d4214848784c607ee127858703f609fa22fc4c311b1114e1d2898c841f146410744298296114c214819b08be4124235d0210fa1117e85887dd033621040aa825688a709d40a58429047e20940a5819b216a24144aa8615089b054c4444449914e1474481423fa00a092c5ee823f211910a6908827580d609d2166d0b31412199c53782cd113e16d41d5851d0892215a1eac667131228ea13ac42907aa09d42269049106911362618a16889317d4541442987aa052c545440182963fd21edc7cb07b626cc85543db936628d21eac27502963fd41ea91a92092200a1eaca0507da146c29b8ff50b690f2e824875f0da10ea615088ec84eb24540a5852117ae09d2181c8d9121e14349054275921e2d1c35e850d2416236212bc25710d616d2139c8d505422392109c2a1053a21a20fac2a111d1067e1d5844882b707b413f414b801a072c006814b001a10dc22b85630aae095403590d502b607d40cf415b82b6084c8438272833f067c1818432833f435449d819f09ce146c3b68a470796262a109c15b1eb6084a0adc27502b60c0c8434079840e09a4239400d80f20d940068521107610ec21c83a9069f0d941a741c3915e070c75388b2876314f429c893c875308c41a5407980f2000c26684570a0e148c11381e5070f077c0e842fd84d205da13ec65b117d084e181821284eb143429584b3042501e603c806b09d23d9c84390d504ea205c84385b50a3a1de44c48a3c84eb13a41094273a1f2084c29e8539081e243c83d8c052055084e2ce90f911e202d450f407980d6084c86a8078842701ac86a830314c2067c28d851d0eda24344c48a3e833f143429384b30b69056e87c84e109da2444521815b0e0101e6843807911d61dfc2da4079a1aa067c03c415b8a4a1af45a2897b11c2290a03ccb4512222634521400d801a01e40ad81ed10b501e6109815b04c6097403c85cc8427084c0ad826304ba01e403583a904ea14ac28d851d141a1af4547885d1219084e0ad821304e6176a13ad0870851084e0ad827502b6098c03c821311d6421c12e916900d61d842da421382b601e4035821304eb13341278b128427098c843825d1355056e0ad8275056a084a13ac5750aae159413e421382b60034109907904aa01e40358275089a0bf426680850a0a0e341488abc85fb0f5435e82838a4e2d1c3b9415b8426056c2c3838682b7084c006828305fa095403c806b02b61af42938b470a3a1e6a17ec22905fa15d42b1917107110a0e10982830b0e40140f08387870e09fa141c06b07b601e429586bd02b6100422983b1200e0a0a229c06b07b614ac35e815b08a602140ee918c88a70f6c03580790a561af40ad827508020a0c226c2071375056e22f821300f201ac0ad83d5099a093c0ec829104fe15648c543d5a2d2143424390b1216611ac3b589a707a90f6e006821304aa01e4035822905fa1b641d882b5080226aa1d8c45301090bf627b816f22aa0e22109c00d04aa084c03c806b05fa0ec41c090050b0e421c0f081e704fe2f7412787750ec20f6a17ec07904260bf43bf908700d6113436c8608889b01e44d142fd8b5a08a40ee822484270bf403c82130b0e401484381e103ce09fc5ee824f0f45084e17e806b042607cc82a821a84271134270821285fb0bf41d8d005045207840f5816f00aa115a17ec079210e003403583b109360bf460f84bb21f10ec603c908700d61b944d584cd07611b9611486d997ba))) (q (q (ReplayFast.packedGroup 6 0x2b2415f8e1f06ee075c1748c771c3241e40158a6d06120a442d18e1d062e18ec1c54463857e38841d18e1f06ee075c7128463159214cc1488cf505da0adc59185010cd6169c0128c7720f2106c255450183ae2d945b383b3076a105408587011c4512ae57f8309062e01ac500446387462b247108e1f03ae386483c82ed0612387418a841b0f210e8e564835a87170a24152404b80960462186c0cd07450bfe08281c683af075c71042739c3a0ee4198827305fd075e06c8d82838f00446de41bf85a638620dcc0431b05065e16d8e18827f042469d41118226360a063cb11161e15a2046c06b0c0d01163a581291041000627f84cd08a215442a08313099a069c02281e3018e06e40df81e715f20cbc17b8ee11e8600047a786b90c02194c31487ef068200bc088808c818f140c27f85010ee5011627f91890aa613340228beb03ad01162a985510a8213fc266804503aa2be419781e11dc23d0c3f787a703ba180432781df0c8a11fc2fc8463046a04fa022c503099a069c0228197018e18b40098226818f13340d38045032e031c7c881eb00261fba063c79d0a8215441938ee105ee3c5c59881c70eea004c35c86010c9e17e43b780c7000208d44b28750838f13443298bab17622e9c1868ba30026011c14382c123ba2d8c3258ca0832f15042a883271dc21e7478b8b3103da065c0f4838b17562ec44268ba716c6118c04c81c68717065c2a08551064e3b8424084ff0a6a14fc280847f0eea0e2c7c084ab0c5a16541c4849f136a42a44a8828d0c5e41423bac5410aa20c9c7708f4f1e2e2cc427f853f0a020c4c268847f07161dd42ca8389057e127c4da895106f60a3482883a118211dd63b7837b0fc901163ce8f4b1e860594300864f0ca61f3c0f68111012e1fbc0f484b1067a011432244079296101a1c2c66507091dce28b84570a9e142a3b6d01307363fac1b783968ed7201446d815310cd1d9e01a807506a616523b2cb812419138e27188428c7f18fc8eb46cb98ca20ca31fc63f120e4324421463f904e241c44545ef8ece2232130cb6d15bd02ce28b80b28457064c25c4119918e18fc11589d90232042c0a886cb0a1a17bc130875b8a96427c2da4261823226b425f89d6823308ac4ec8119139a2b244db80b51366271c1fb863f1eba276c5a386bd0c26098410b463f845601ac4ec436ba4060dac77f426182a222b208cc63f04562764221811913b601ac2f78261138e146c2da83e118522702130c5ef0456110c08c89d913b601ac28d863f04c108ae298822b138e1d943ad87888ecb08ac4e3822f025e25b23b0c5cd22451d7e24c91a48eb704cc4b6422ba0221d6c115896c8eb73f1409387888eb3198430991db03870fac0e141b383e206ca2f3c06b219906ce0a981b30bce2d7a326d0d704d2193236ac6d5132d1d5e43d81f110351d4e0af815d00411d46033859a8b6305ec7ea42a7858216c431e8f51050e2964153845b0ec91d3e0c188328467155c119417f82fe25ca3a6c4810a65135e035851b0b690f7e1ef84d68e8f145c37247458a263f4a11ec40907de08f2380c3930291170619883150b81037638087450e9d030606080dc8e8b07c43ac470183e21e02376c0fb21891b962658eb2801b2b9400646d99c360cfc711413d80d61b22022c04502791b5641281f111111a1e37185968cb720443fa88370fd620ac3e989c9105d18264a086088cab07c432a46418cb60dac5e7414f8346053a25ac4b501d104f609e86408cbf10e432f466390aa090c8b6802102be477a038c4cd02be01c455e465f8f0e454232dc4cd0876057422b436b8a0a40c41b546579f1e0adc591463787ea0dac1c4460f84164112261ca91153a298c50a84d7152d01fe261807e8c132a6c4dc8a95086a20f2166c0b5059a197c782436786ce150428c90ad21b517a624f91148bbf21b44cd45118a22144c47445db924606cc4ce45ad89be0a34730459d890612846fd457583fa07dc2538dfa86b33f241ac43cb8902120c1e581f68a7b259c3798a6689c702d443844c3a18e2efc85c440b82ae41ca0acc1f1108105560aa8f2b0fa105560aa81590fb90da6205874502ae1d320bac17506d112461f08a6288ef143c1f4849088930fb450a444794f617a44ec420d84ce0832216c3ed1265102e0ac874688034014131842c852f0aec14b43dba09a243a1ead0a50bbd0f2e15c84770b750f0e0388662876341cc48743a985e21f32180c4a718390bc600f903a84eb058c13a42cd81e62202150c3eb11d10a76262884084e718dc4a2424187c20f9c528421391e623a447e80d10206220208dc45f04ad042e08d810b029628120e0c6bd0c26187c05c410b8236052c085806b0426100412090b5025602b40e08b99224107060858213080209040a5806b023642d436882cd038216d487c851d0756215c2fa8a80838301ac2868a690a72478427485b507f60704525424180d6046c0a58b8f0c1602b429e421380d6042c08d814b215e15d410988f9121e14e4035844918360eac2fa88c484273ccc36889088217084c035811b02961bb4290850d048209cc3ed86d10a720f5487c85b51312250c272851d146613a415c8a1b02160e6a139c06b121e1f5c44e42418236052c1ed85748427046c0a586ed080201ac7b386d1147610fc48441f58522211a08dc1f50426) (ReplayFast.packedGroup 6 0x243430a895a80934354024851d0a3e14f2024d0d500920a344f5860880932984024405b8a2e009c01c801310b200243b28b81236e11442a7855700a6158c0e982ed056e155c2b1854f0072008438084230fc240a40a8814906da298402d84c321aa14743de405b8fc240a486a8a9100d61a8435e8b470fc224343bd8aa680a73d9c2bd81610e0224a2024c06b0fb216d2021ca91065a05c46aa4009802600243404035862e2852017c28d0be6393a004c371003a004c01c802f05ce1e1c1cb82270776039400481e5058e249c13581df000613340ea89710592171c1f984108063137c1468043006a00c4716874f1cbd00d66a58d291ad200d46b34043851a137c2d68e971b6e3a7401ac09700d2044c5f84031948a0dfc6d78e291caa3a2474280430226025c0c1833100d23aea017c01b06e5009e299822d0a5e162c8d280f4804b05cc622400b9c320094013805319ea002c70f8419014638740eb802f11ad009600580271c3e106404c80a31c3a0cec0128d3b057e38640188289062a0d2432c863d23363882013c0a31c3a3864005833b022e01a471080c518ee016c0518e1d00d23864005833b022e031463b80251a760dfc14481d7057e0b9c18f8e1a8017028c70e80251a7638840058339067a386c713803500ea31dc01387c50b423cbc02440758146387400583391c360cc470f82e700b7009469d80e91ee6029201ace21004a0afc0cb8c771c320b647128feb0032016a005ce210016065c63b80d500a633d2005c00b1c2e045471080a31c3a01a40128d3b006a31dc013809101f500d601a81b900e900d671080251a76075c04c808b012e387c67a8e11006a3fb40e48e250f3a03a43b38de708b238641ad84451f660dfc3cc407580ee389c0058e17022a38840518e1d00d2009469d81d71eae1a1431e85d900a633d401a807506260784708826f026a104c20d8e1f1d82386c8ce8e1880ef01dc70c40fb808203ea02dc0e900b503ee78787c480ef06e40518e1d00d238840058e17022a031463b80251a7601dc05280d5857e165203bc0a31c3a01a4710800b1c2e04540628c77004a34ec1bf8e2301aa026404580971c3e33d470880351fda072471280770c723c7c1628e1b05ce16e41918de708b20e4490a40778146387414480251a760dfc01886a9054a111418980771bcd03560518e1d00d204540628c770512009469d837f00623d5c31e82a506260c6457f8cf4818b010416d80911e1e1fe2005ce2103ca383c70c800b18ee010416d80910ff23dd408892308017002c0f68e26814b042467a400b814a07940ef80a31c3a383c2588e191c2203141758f431bce2fa42fd83bd023a002a062ce0f014638742588e211c32389416c80c51c360b9c08c40c5858a117426c40a59c42009469d81d71c3e106c0528c77004e324a052c05319ea387c04c80a503da389c0518e1d03ca383c2598e18814b009415f87f68147009469d80a3020636f2051c0a31c463f8c00e82c68147014c67a80c51c3e02947108415066a009469d8aff0626386416980d50692196479e80a281ab031404c8e1e814b31dc04a80a4818b014c67a832100ea006418540a59c4231dc0128d3b004e075c70c82db009e168479780a381aa360a029c025027d01260628d82805f29b47e585c0804b360c01280a50445009670c8e21004a0afc16d8308804b00940178dbd009231dc01b8fcc8093012407681050b6e33d2017c0531c4200bc70d8e19004a104c0eb8425014631dc07687f90b4e19ac1d983770179028e01b867c80a7010c0178e1b1c3200947f1842b002238745e783b900d202f40768113006e01741738e1f066202647d3402f804a3f246c1802f00a633d478684cf0556386401281d716ca2d9c1cd8409000600442108dbd0636387a029c2ab004a0e6c20482fe805f360c0178e1d06720a4467a8e190632388416181d7158a08e432383b91dae21140e3402f852233d41558d83005e1b6408291e51b7900be7108e190586009420981d7158a191c76b866b108a0edc6de810b01463fda012c05301f600941908290804b009463b82a901f60b9c1758e2506b614cc644920d0795009667a802f014636f415482bf03ae00942d08f2f071500be07d82a9005e3fdc15f8cf503ae00942d185af1bce0d6c18986b7005a06b40ed8e1080a7387470c80fb05520afc02982e505d6388470d8c770056467c0dfc64b0b561f12029ce1d1c320aa415f8e251c42014c01d8037007e33d463b8de7187e11147cc40539b06387402982a9057e03ec1738e1b1a92467a029cd831c320aa415f802f03ae31dc01580530b423cbc42281be80a731dc0eb8053004a2cfc61f879d19e903ee70c8e211c3e0aa415f80fb1c46360c08b8099066a10540eb83d506922b5c32c40fb9b06387c710841b01320aa415f83d506a236f40518fe304e603ea1a8ce1f05520d4463b8e2108360afc01781d7108a0c6c2e58e1b0cda0ba415c83b70cd238921a8ce1f1c42106c04c82a9057e075c53685ab0cba0f541a8431b86362b021eac313063a0a4467a42a9855238647108c7707470b6c08c4309855231da0dfd01b1b7900be0178c770746387c71081bf06ee386420d81d7237e29b2017c2a90746118c1848e1b15920afc70f8377052233d40178e18871721146c1402f958200bc18e83d48613)) (q (ReplayFast.packedGroup 6 0x43600186e282133f143a58105024e1fca082c7dd021a0414089880f1e6608f441a881b07c20422089c3eb047a206c0868105016a044c0848834822744e456e812d0fd1044614d8118821b217c088810d013a1b8a088c3f72345043641686e300024682084c5130d421af407485311065041629b853b106a3cc440d41038a1a1d6a000c54d000103ee01484030b6103a60358b46802300445c740df8fc2114c51640d5886a1722064c0c91069034606e874a818b2a74129899e8157461c0a54027893e009a04cc3f70d5902461f684c70b2d00de1b4803681170fac4c6405b85f62d6202cc06b121e0164461808b1ece23f402d800308510166045807f11d2016447983dd0a7643e47b387de811701fc474805911e60f7429d89150116243c46184d68117022c48a806b168e1aec754805911e6247c47e800301a20242045c915121e022c266851b013222ac03f88e900b223cc1ee83db19b6231c1d280c509520a12048c91500b204f41288165012202ac06240918132022c28b80910dca163424a40d185ee031648a851b013222ac02c88f300fe23a40798b350ce61afc052c06b0a4d026648780a5049601fc04c87df11fa01ac474805911e614ac35e86610ce2034410981730c6a2452052c05b013301ac2a1807f11d2016447983dd06c2022c28b8207013209347b38915168e28741fd839b1d9a0a3c4ee87530109028e8ed86bc813301ac03f88e900b223cc1ee88c30131027628b849280b30274487853900b2086c035807f11d223641f487df21f1027602c821b00d601fc47488d907d202663688f6712290246045807f11d20e943ef87ad0231016603f805918521f7a043c1a117b9016603f80590542243c29c806b21f2230c03ac20704ce068404f4059921e0fcc045851700fe0a8404888c300ea23f4043891508960162043c07511fa243c03f82a10122230c045812f117601c4477808704a204a484e8768810f01ac487854101161ac41b68c1880eb243c03f88ab0542024446183f30116132c2a083b90a2e1c1438384131db622ec03a8915092a2d7426a80868123243c29c881e811724145ea809d02320244485907d120a022c47e8bd5013a0464048890b0862147403f88e90d7a1b0c344869304b623641fb8f5d122a14dc3fd8c29117623cc1ee90a71082000c04c82ab07b6119204ec07f11d20e9429586bd0d122ccc48740918572022c47e8091073a23ca048c521011623f45ea82b9012200d400188bb013301fc474839b07320fec2068509122a2d1c30384f7012f094c4554091873a23cc1ac9211122a146c03f88e90ed205cc294408b80fe23a41f183a100d6243c2e2889c80ff2b2446c8fc911fa0f94085815100d601fc08d890480ff2b2403b87dd00fe04648ca890b060a0c0c35e407f9f9223f456488d900d60eac29586c50d06037c0cf40779592042c78589270a320d940e98b930aa21f3203ac12f0cf223f202dc8fd00b304bc45d405782b21f72029c09317d200a42fb404987ee418201bc7550ec6054c3a4403582c607f401a86d51112209448281530b3a15d45a8888902a6433c2fa841d146d00d601b803502aa01244208f930336014c35e8fb9015a3ecc05a886e80a7066c5a3852b11363d9c5648344809300d401b804902aa058c0fe84c500a622ec0ac82570b3a15d402b8b47122a0dd42fa87e080af131435e85fd021a06da029c035006e4082024c46b0fb900de0358035913207f42f981630c7e00d45eb8b511256419c01b844909220fac5df8a44806f152c301861b036e042410b403583fa058c2f9863f0b3a00d454488990be6244c4cf883306ea136c54e85f10c6218cc0c7827112c605ac1288f88806b01fc54481fd02c617cc31f8b511256125c4894031892e0ec2017d0df14e90056411899314ee22144a781b311fd002e0a382228013477c0a580271066095400591df0296009c01784d1051a005401391df029600bc14684d10016002463291070afa087413185f3190a39340c58df4805f00240188c6503d600ba018c00903c2077413d402f805e00c465681871c1900c60c6818918e500be7308c8b031637f200ad00503f9002e01391df029600240018e15099a141c291800b002a07440ef8226802b06ec365400b899a000c42340098016009c00a82310012477c0a580271f0a00542f981fd08b2158c0e9813104aa2a442ab84550a0e002c067805701ca322414082e720ee02741e39029005e094410e81ed04ce09ac024828d0cb600c40a98dfc805f17cc0fe822708e607ac14689771a1100560058229001211642b181d323be3e140988027029609542b2855708aa10e4282800b00b2167c00a9029078e03dc01791bd03be0784185857d07ae130a017c27f04ba098c07c84df051a34c2005c00908b2002c02b800923be052c01384cd02621154140843923560c2c1738034801700248ef814b004e002c22c82551f0a155c0f581dd03d205bc2be802e8017207400491df0296009c005805908b23e142b181d3006e03dc0028d3502fe355a024c90f122e301c42140098012004c01c8b81009246dc0b0814702810126004801310b200e4013851717021d948db84510a9e155c2b181d300a6016c1ad8f0b061600e40b0814720520b9c86a801302a22bcc1cc839b044e0d7c1fd825104ce0124548891d011a) (ReplayFast.packedGroup 6 0x1ca20edc06500d21cc459a80790e4d07563ff873f0e8201a403390330ebe1cf20e3c12f041106e61e786f8821f07543a1810f0e823cc40dc894d04d217820dcc7410b06043c0dd81b90e1604cc0f741b987ce2cdc3a085830a2a09345bd90d9079241ea087c1d5021e06e40e38b99015a076a0e3cf3111fa42dc0e341b9821e019403181b91e6223f410a8a2c8373075403280630e5606e431285d503af2b7c38441b983aa075a087c1d5025e0ee40dd806500c606e41f386f9201a18942ea8adf021e42dc38b421584c240320fac3ef20c1075639f81d5037607d410a821e844301940338715172e1c7210fc06500ce1bdc5cb86f8842b07d40ea900d0e2907d60ea806900ce188c34b8bad20661cf438387150e761d040328067099a46cc0a8903683ab08240fa873f049a04bc39187410426075403480670e720fb41f784b70d561cea109c5890e7108260dd871c83eb06ec38e874107e6075412684cf20c222820f7d1230dcd076e0e3870883af403438441d59e2e2cc20e4cb350cde2b7a0e3c621201906ee298874083731c6438f8f310e3506de2908034835b14840359021021106861148400833f097c7c6419783fe3b4408440c1842e042203cc079018200fc5c940c186ca146443e816b156a01e2042c079010a0d940608197033e15441c4419f9f1e0aec1b2851902920d3a0cbcf8f0a32074c15e8551051d03067c7807902d602141b28519159216ec15b844109fe14942b680c10da501e61b2838917262b24001807882d70594042887d09e61f0a0b2c365179e002483c911c81830a4479040858a0e082c04290310182074c2ac84ad172503060608507010a133422890311f1e129415d87868183141c0429031041608245c9865701750216105850300060d9428c8ac917260e241d480798ac607d202ac1551111005649b87b280130054131900503d600241148224801300541318587200a0784004856704fd002600a8263018207ec0048eab03a640a43f0838104c6161c52f8bdd1abe120480281eb03c209fc2b28457052a01540a580cd065214ac19b86bf0d0d015681487e121ca03dc08480438a963b4430d8201042e1fac0a9884a802b3aac03c8231002a16fc06080791d5608c400a804308ae12ec2b184cb03a6052c11087e112be04240ff80f71da1010e060825500f23aac1188015010a07f400484810a0a01540f5857d0b02156420781d31abe059405e81b70086255c28e819921fe40f4873408580060214266852300a9005603c80c104aa3aac1288269002a13340f28196802b00242408231002a2b243f0816b033e16644ab419f833200bc09985de802b07f40a580150be605ac6fa83e50ed5065e001838682d7257c0fe85f31736065a03cc0c104d6067c03c85570ab6115c0bb816b1d9901e6060826b033e15fc03c816a833f32241cc84570a12155c239416b81820954135819f09d2357c0048eab05560adc77082e505d20e4c0b281a1205205ac22b87730976132c0ff854b0296186c0848211008a054c44c416b89d2357c00484811d5610bc2838473044e15640b58ee70296435454886a70a961a4c30d846909ce087c489419f800602142668507033d06863ae883a832f43942f981971d7e454a060c26b0182141c0d081d30ab211ca0d0c1a10182141c75581ad0b0e11ca0d6c151035a042481487e10372439407b82170c36152c29c8b2e837301ac0d98103025614e447341b3a1fe426c0cc41ad82be08c432f41a18182113c21c84370876141c0a88eab213a0d3c11384e903c607ac009857d0c9a0bd42ac835b05a200f45c080fd0c1e02b408482170c361b1c596806b0a56149c28e8a5b147a25640f78a708183068401c803f172606b48028381134a3aac0a8851703d63f6c83781ff0182042418687bf148a085453140c183fe01ac066852b0d7a184c10880c10ed106b601f8b9302be054475581b300d606e41188221019a06b20dcc03f0072039a0d9c1fd007e00e42f980e70462392c7238d45190a0dfc07087a0835b14ac35e861303fe06ca0d0c1ad034106de07b8d4d1a8a09bc1a141b3842201620d6c2b706de0e620d0c53f0a2e27743c380210286089a0cfc523044d065e2f986a71d7e178c2ed8852811b0ae4046418f80720bba0bfc143091d00de1498129006d05d60ab815310c505c616f8118817f400405f416f82ae425a0b2c3d907121f820acc103121d051e1d58118827f05d43f6413d98162dc209ac3eb016a055c10b81f9070a1862098c1ef059904b624c86dc823b12f426b411780de052a022c0450023046c3ee801110420f9c08b80ad1066464c407806b02562b244b5411b822a045c05687dd0022208412781290e9608bc4198635100201ac1d6411797261f740228833002220844d9880e808b04541178044822b0044410812f0fe50116008804480a7061c02941138a321e52086c2db0ff1042602c8912820b0dbc48d408d89360952008cc29011a203c008867e811b1f7400888350b0a206c0468f630fd1023605a836101e611848cc8ca48023206c08287f300221fa407982530fba329405680b5171e203a008c81b07c20424419806b01d21b4435e84bb0c2619843ee801107f64784766880f038602d44128cb7042d004640d83e1040e042441980e900d61b440468251021a13dc1228011101d)))) (q (q (q (ReplayFast.packedGroup 6 0x14840088209881629020ebc1d71ece029428e806b0f6214aa100cf6703af029428e806b168e2a4c035852b168e075c52383a5023107be0af91890295076e15c91ea83af01640eb80cd00d62d1c290801117f241220ebc0cd00d62d1c54540cda32a018e035852b014a14745a3852103b6075c0ed806b168e018c6148a6507ba291a031c1db014a14740358b471526018c0ed80cd00d614ac5a38521040212ec52383a50232336c01a406383b60334035852b168e14840f78063011a00d2100c0a509c214342cb8ee903b601ac05284e7168e148444d90e1002107be03588c883b73d9c066806b0a56148421980090069075e4e5877b10e602340d6892f03ad033606681db00d614ac052851d168e14840d089cb0ef60ae42dd839b06da1042066c1db00d6033429541db86b201ac5a3921112f214aa0ebca6f035a221a0eac51902923bb41c641c9820613842768f68838f0eac5164007800e166a007c007001d06ee003837a8373001c2c941959422219c0ca8934836b374c71882351c8904961b782b707290456206876d10ed038e53280e314c6045408c4123842e152430b868d00d1045608a88f31446296c7558a5710363d8c4a481250cf2048a08ac53114a2261c2c18ec5026608b43d440e3822a038a0bcc9b3144104569088a51025206843d440e3836a06e447989490232038c20f81790376295c08a88f28377052c0a881c682f3107c4fb8123098e052c43d81510c8201ac0bc40e3929223cc0dd81230296054407181c79032186c36380a4837727dc52883e50c2a05440a58a57022b412408a41b9836a06ec4798949037208040358079144226cc05a85a4837706d447989490232437452d806b0a3a149c35e8613103205440878008836b06d412682fc836b06d40dcc06b037106d60da811921ba296c28e806b0a4e1af428690e714ba48045288585136906d60da8119036e052c0a88269040e21ec4fb8987098e002420f80a50d7a17f44938757225209220dcc8f310f6408452b41b5823206d47b1806b14ae29444fb82b300f228820dacf630011064629386bd0c2605e410b896f028d05e629386bd0c2620640578938828f01ac29386bd0c2620644a3885d1259043e055814b020310e4074c3110f59038e20f8008815f02d44d98217033a3032043c2c30231020e8c384a081030e9c08c4069890a41fa033c8db00da210a032c0d901c6315a031d14b1195001e39f8063000e02bc035810f02a2042a031c007015e0194034873f175a1a7c35186bf0cea03a40528ac900c6075c3958b351852107a031c06900ce1f8425b40078e7e001c05780630d3e1afc074874280c702bc043826d000e018c39e806500d21cec3a180e90d7a187c33882210a86081c60c836d0e662cd4452872880c701a403390330e85001e032806701021af430f800704a209a411d8714800f001c39e80810d7a16f430f8087010606e403184d10afa16144504083800e1cf404086bd0b7a17f42e980870e7e1c1c0da81d5086a1bd4257824d09e22282031c06900ce0722003c0810d7a14fc003820704d2089c0318083081e07ac82f40838ce2019403481ef0e65018e28c8f8f06ca48da003c007015e020435e861f00c6019c0e38437010605ac0558ac922b62a9467f4083886e020c0dd87e1081e3fec59b845108da09ac2c040839e62020a003c0810d7a13a400380839eba0fd47b181ba800f02bc0418007028e1cda003c0af09d2116c29f8517086e27740bc816b217a02ac8ad8101000d05e621980ae810313a40404083815e00242fa873707421c92040c083015e029428e873d00ca01a4033826b09ba05e42b980811b99020e0f1808304d615ca041c1e3015e029428e873d00ca01a426e80811b7e1b5c6ba40819dc20a5423f4007815e021c1368521000e020c040806500d2018c0338dc719ca37348d38ee1046237246e78dcb019e0b4c0c88d7283af02bc052851d06ea1cf2043c087015e148439d870703ae055c00841d7815e021c39d806b021e1cfa043c1d7010e02bc0748f670e85075e0228087015e1ce475283050232023439e4087810e1c720e3c703201a1c420ddc6710c3e019403481bb03ae40340e341d78ce2187c386900d0375021e0eb86bd0bfa1c1c39f81b5010e1bd20dac0af0a42018c03384c1036a054c00841d78e2a1af430f900d00b202ba0e4c4350971071e59a870e8377019403486fb166a1bf20dcc90f201a1c4a087cfc30d162eb2057c1bb0e3a02bc08786f4815f02bc3838153008902be38380af036307c402240af8e82018c03381b10bfe3ba410b812f015e084c89186ea821f01e40eb81bb0372075c08781bb038e0724516812f0e2d07260e4872d0e3204cc37441c78e8217940e341c980ca01a403181c883af071c7ad81c71e661d040e3806500d207542e88eeb0c3a075c59a83c50df60fec806906504d21c320ebc1c7021e1bf48068f630e1d0756394806500c6076a0e3c10f00ca01a403181c70e6a01e43958b350cee175c0eb41c7838e075439c41db95be1c1a0eac7410b12043c034806703aa1a9435186270cea076c104821507c2407210ac10f0e8214540dd806500d2019c38c872f172e12dc38783d907da1ab43904209821e1ccc26687410b12075435186750d4a189c28a81bb00ca01a459a872907ea2dec11041ef966a) (ReplayFast.packedGroup 6 0x14e28a8029002201460288053156e06045a54053830e170a028c221157e2d3c0be8b60808300a411085170a2a12842418ad917722dfc0c080108053088428b85610a2a157401484a10906078c56c8bb9008201445ad81d1030e1f42028c2210a2e15842ae814304ad010628b81a702c608845dc8b5b03522e52016c109008a05542264029a3d600b4014800f0a2e11c423a8ad9182e309c0208045030e2f345ad82e102fe08745f98afb17c22cac18e811f037500b6014845b001e08845dc8baf157e11c4237809517522ef41658b9d043a2e8458e811f000e2e92014c00f0442157c28b855d005a2ebc028817f174a0cbc0148aee80a308840168abf0a2a2d3c0c58010805b00b40c68032805b003c568855f0a2e15740228189156e05fc1978aa9158e00a618e806b044d003e016800f09020bcc15c802880671454008402d848a003a014d1e9001f036c12485170a2a003c60e8b5905ca096c250400f821a036c12480fb005a00cc00782bf0f8a168478f8f2500a208840148b6102fa3dda014c2bf030e3ddc014859116d5003e12480db001e043407d802d00660afc10e87c50b423c7c5e185911781014615f8b550b222d4a016c0fb021a036c15f800f049208841728bb916b600cc0c3809300a216842d18f250b5e3ddc5bf81e5172a014c0f5802d184e12c4604402d84420b945dc87af18d60c4c0168afa81f7036c15f824902f604341728b5b04422ee400781e901f62dfa0bdc0db05e6116c8f3410d8a2a145c56c84a103b6036e28b8515094e08d456c40299eee2dba007c10d08b6092411e8255057e003c55b8b5516b200cc5a9823f04422d3c049804f01b62c5a007c255057e08f4086845b044200a455f8ad915862b2c0238ac7050e06140bd800f15710616014825515b22b1c086823d15960afc22d8185157217b47bb418595962b1c143804715860afc22d800f88de2b6c1a082af1ea2088455f800f023e2ac2014c255057e08f411085170ac2155428a8029037e2ea45e98187012601442d4860d04fe06120dfc029021a08f412a825b057e116c11082f3037e2e940c3809300a2168478f8f251eee2dac237869917e906fe01482bf08b60884143825d04be05f45b0846f177a0d040df82ae84bf00a415f845b0442097c2d08f1f1e4a0abc7bb834116c211bc5de425f857e1f1212ec28700520afc22d8187012601442d08f1f0561096e15f845b0442307456a8bb317fa00a40c3809317da014414385a11e3e3c941578341184211bc7bb8b7884ab08f428b85150602046412a8acb05862b1a12ac11905b60b3c5f2423d821a08f428b851516ad08f656c8c1d057208f408c423b85f6031a11ac119047a3072086c22123ce2ee456c824916b6061c0498be117e600cc28b85610aaa145413f810d0b5218340c2c5cf034e00d2086c051021a08ea019c235158e00cc55b4183844206140c18abe8493095428b85150906095412482b909020bca12ac2490abe15842aa855d04aa0b9456c825b018e08845dc8b2b0a2e2c843608b7e84b7092412a82e518e90956124825505e5095e366816284ab145428b84a103b60922129cad50a2e400428c82fb1fee2ab2124cae70232091456c823d0475091628b851503ed08fe2d08f1f0b2108f617182db17e508ee5f682dd183908d6015802916a508c65ed821d179108be23d8482844f145450a422189fa077c21e421b950a134c54541ef8c7e2c0a095d14711f9022e05b87e100d601fc35e86130cc2022c0f7821b121e02d40e1812a843702dc045807f0d7a1f8446041fb8fb6243a045c06b016e07ec0f780590116002482b41ef816e00dc0f741fb80b228dc05b806b0fc226cc05a8a69202e04aa06fc0df11f90786097897e83931a842a285390392243a0e3c3a5038d056e6af9102827f1e0c48c9021120102de03f86bd0c263cc42868f631abe19e4085815101063d6c35040838436206407840638a42052c0418e14806f098c0fd80370702018c11f8d5f04c64014908800915921acc3f0806b0a421e1487c81b3021100be01783a121fd003626586f1016e0fe409f800c81c70e940454063a4220e0411f90d51abe10b42868f9d00fd00de1318587091209d486783810ad600dc15f80e30a7614349088ac90fc21a8435e8062806f401401b824f0b0e07840ad403784ca470c0359211056a08842b38227006e21243c2403782c600dc705422784c609e2110c2630b0e09fa10fc5790e89085621c84cd0ea61162109c8fd025e22f2065c8190195072603581c8840314ec56941ef869a25fa0a7c14f086e081c2a1851703de17720ebc53f21b5067686a81c8829f05740a7409d87ee000404e40cd80be115a052c07f0d7a01ac28686a10da214ec532407f819a3f240358b4700fe29f405280cd00d614ac1d585f50231029603f80cd00f20d9428c806b0a56029428e8b47112229cc0d683ab075e2a0c4ea87b9022e21f45c981490cad01fe0eb807f019a01e411f894d014a14342728381033a3abc1fd802f0de5075e03f80cd00f201ac29583ab02320024564827480ff033403f806b0a5603340eb811702a20024564807909d210b435781c883af033403c81b6819b08040eb806b0a56084c0668432842701ac29582010fc2016410983a114d601ac29583a10a4200442058a74842701643f08a3700d6)) (q (ReplayFast.packedGroup 6 0x2914035807f0116147435e86c30d76291c4a885bd0d263aa43648bdf08ca247c12884bf047208ac04f40e182d6037c516853112fe17a407b40df82d61324522814f02d628f41268207148a01ac03f808b0d7a1aec52389510b7a3aa43648bdf04a207cc04f87ad03260bdc819404981b605ac266824d0a86144406f80e1147a0124522806b0116291c4a880a18d9209440bb4049814201240fa8a4713d20f7c00640e1829e04b452240df81b605ac06f853901c228b44bf80e501ef04cc3cf40e5840e08b48a840e1945a1f841268543148a01ac03f814f011610cc87c86bb148e25442c781f31d52247c2f5800c81bf05ac12682070a62291403f814f006e1af435d8a3d094a291c2de8ea917be198c0f940c7899a093410380c681b72a140b58a40818f05740d1852321ed017e26783f700bd02fe614800c8143404c2068877022a04941cd80a1084902be09082ef023102ae0dc864281373cc40064005800a075a04cc0050e01025600286fe812700140824091800a0caa047c0052299021600291c880bf001476d405b800a0532029c00502910146002850a808343fc350401382320e940458a46801f0fcc006c00d14c6004c7e2800e8027004c3d44011853e0462006c8f300fe00340458a6500821af429b801114ad01060068a2100d623cc0079055015e0e940a8810f023100a608080aa801b00a403c800d088606da014c8f3005201041b58041001e042c0af815d0c6d0106564810b02a201fc35e86bf0c260844276850d10f602444fb4029801a148401a8013010a1e92009c00d024e261a008c7591441003e0068987025e2942006c00f14a2010447980290a62298c03f86bd11ea00440068f5502b5004600880290a62298c01b8a6500d6004c0528fc9027d0106020858d11e600a42988a63006e29942a1824b0e8e0142020c8f3005214c4531807f0d7a184c01b8a650a36042c0a88211028e07fc12589270dd9004600880290a62298c01b8a650a6e01fc35f88f510f202444fa401191e600a42988a6300fe1af4309803714ca0044020405190f6179c52b4011800a0fdc265887b00220cac5af8948808321e42f38a548067001404c402980f2003c2988a6314a223cc7aa8a2106b2426c3d4400f8a62298c02c84130a62298c01b800f04820292007c53114c600dc532807f0d7a152436d800f00f20034009894710f21ad452a40138a9214dc08e8874801b14c4531803714ca146c035819102a20034085400f8a6205e453140079d6a3fca002c029000e157c28b85610aaa145428c855d09f6001405e800f0b7600ca007c809001d0016014800f09f63c8c007804101ca0014014851709f214540098eb10905010602080288067120c11d40298a2e145457381f70066003c3e48013800e157c2b085550aba08ea003c5170a2a001c1e08ae7000f0afc0028c2104422ecc592800f0a2e13e428a801305d20bac5fe8bed181e026c250845b08fe001c08f82308027145460e8517090600141108bb3183a003c27c847900262d640c48044800b003c002801309fa0502002c00505f6014411085170ac214542ae8b590c7e079c0e84005800a003c27d8f230a3200a405e855d0442158402981d900a2145c28a81ee80a700a440e800e80530144014800f0442157c28b85610aaa14542ae80e516062c1c0638189104e11145854005801e08842b0855d00a613bc00240538b72003a002c00f0b2a003c014805301ca014402f800500b6014428b85150c7d00161108b03160e06bc002405f8232145c28a8519111621c4271829f1615014e0288029001e088428b85610a2a14642ae805f1ee6076407b808f03dd014628c808b09a201441fd805300d61b841ab805100a600a411484d107f601ac3708519011607b413e82fb04422f6c1378bb280a700a4007855f0a2e15842aa85150aba014c08c809301ca2c341d28095094e031a04ac5170a32123451b409380c2003a029c06b0052023c007855f0ac215542ae84fb1e46031a028c00f09f6014c3778029011e014c02885190126025405f8c0f169228b405a88fc817f14641bf8c1314590256047800f0abe15842aa855d09f60e5403582e9018d024e5f682fb1615023e007851901ca02f2029c0510a3204640e3835d17da14640e38c0f16920b5406f40518abe155421340298052010643f91ed179900a60208051179a0d745e28053178600a45e44053978a04641608bc080a304645e082d9179101068fe800f0a2e13e428a803305d60b9c5e681eb045d00ce28b8515094e145428b82588053003c1748bc100470b4c08c400f8a2a00440208029001e014401182530a2e145428c818d03022dd45bf84a70066033c05f8b0501c22de2019c45b16d629b42d08f1f14b20ae45b740238046088428b80290082003c28a8baf17062d840c18bb9094e2e9422d822105722ea452c924f0c91008e00782210a2e014c0b181451f56069c58c803f00462ebc55f8aef174a2c1c18e82d70d6e03845d940238066014c0a28b19007e008c28b8163034e3eac0208029001e1454049818d03022dd45758b6b160a2dfc047831d05ae16cc15386b70cba2dbc0708ae108da3082049c00f00a63eac01981451632008c28b8163034e0104014851515a22ae45548ac70306023c18e8ad90b660a9c253865d15960afc570846d15b5) (ReplayFast.packedGroup 6 0x6c00b836503a6154403c83f900f6014c02d80fb17ba03fc016401583a601e42a8836503aa074c07d83f500a2019c00a91c5003a0d3a033c55901fa01668de819e80a3074c1fc8079005a478c5c9402d80f200b40e983f900f202cc07d853b07ea0f642b3805900a208dc3a24059a0ce14ec0338059040e42341238193015201fa02cc53b129a01ac0378ceb0252038411480590caa0242033c0b301e6338c30a806681c714dc29d809b00e501b601b80c106aa38fc74882f901c501ae035806d00dd03be6878e49035e380206bc0ef14e204a43db406580ca36d406b8caa81df0454022400d81de0032027c2bf009d024e15f809282330afc156411785ae046208ac48b0231044e1cf8118821f0ee4208410d87720c3a07ec3b901f903fe1dc80fe801b0f4c006410b860e0032081c409001903ee1f8800c81e30db400640e98a26019c57b40e781ce0f8400640e781d2182c07340e987d60122073c3e700ed0396207800c81170d1c08c407f811604bc03f4005800a084a071c0050329019e002806681c300143df4043800a010a062c0050189005600280148197001410c40c9800a2a42063c005205903060028446817300142f940b7800a2cb2059c00504090296002828c8147001433d40a1800a443a04fc00521c902760028894812b00144b44093800a0ed2048c0051245022e00289748107001450a407f800a280203bc00514f501ce0028a9c80df001449a406b800a212a031c00512c5016600287ea80a300144214049800a2912020c0051e7d00de0028a96805f001444c402984362a02009c543040e0142003c88f03e22662002c005000e05ac03b800580521b6c009807f0d7a184c02c8005006e0e8478e894c800b01fc35e80130fc200148b4850d0082001c02c8613127e20647ca815102e6072c0148007005e018a01bd05500b100be114834a805300a403f86bd0c2614840028013000e0424024802f124203ec01b897e809300140038521021201fc35e861f0c2600dc02480b901f6291a024c005000e004c014802f013d00de0028007002600a4017852102120ddc23e80a318a6464c4a6402f8a420424072824d029e01241bb847d00d626cc20280a0805314840098029021200dc017905521fd00de086802980d600a400986d100de1f8401b842c80df004c0374029802601fc35e8613000a001c022850d21d6032401480910d4201be56487e0805343ac03f86bd0a1a052c0a881c9029605443b88083142d004e0458ac9000a01bc003802921d6022c022850d00e6004c35e86130d4202462768539112e4384488401380d60a0c29590dd002501ce03986bd00fd01ce2a390eb23b6291a014c08b000e05ac002852100de042452380731852001c045816b000a01bc048807f0d7a184c29080cb02a200a403184a504860852048c08b000e05ac002852100de01ac86e81190212038c523408b800a01fc35e806f142e2a6442e8914810701fc35e85fd124901be03585370a3601bc614808321aa1a742da408380de001c265808b01063c5409c408380de022c614800d0a422b24302808307ba029408481b30b72039a041c06b0105022e61480070a4200a44564083a1fe3d54368406f80d62d1c35e8613000e1334045809d0296054404185430122044c1ec806f00d607cc3684083800e022c04e814b02a21334127809500d62d1c35e86130a6e020c0a5815100b21a74081408b800e01d4266806b168e1af4309852100b2022c04980a318a603c406080e302a203a408c40a380d62d1c4c786bc8127001c02c806b168e1af430f8613012603c4564893e8117001c02c807500d62d1c35e861f0c26022c049809f82d624fa049c0fb017225fa045c53700d6028c5a34073800e031c103854300d6038c08c83c3041a02ca037c521018202d40844037800e05ac1b38116800f01cc01b8007000a01ba039c00700d600dc86786d0806f0f9c1f0800d006e03943058a6a80df01fc35f80e50cce14342f78596806f01ac072803700de0fac36880e080df039451b4037a19e001e003807901ca0382003c00501ca199c0358b470d7a001c03c81fb01ca28d41f5806b006e042c7fa815102b100de0728a35121e0fdc309806b01ca038c78e811912a60d4c2a182071852024c18885c6800f0014072866700d6148401b800700de046408480e3009101be072806b168e1af403c804909d63fd41a98207049a02fc27b83fb0849001e0728955006e000c072806b168e1af430985210a1a0424037920b1e3a3e542c68a05146e02b4003406f81ca148408481c1132d00de01b852100de26cc084406f81ca027a01bc0e514d5001604580050a4200dc03c8034800b022c03c80050116045c0a8806f06ce003405b806b11fa0f840ce40058116045c039803f00f20d94002406f811601e403f86bf01161434037800d0402043656490d480df022c01b852106ce042c0378034820b2df400640fb9032054408b40e998523ed407440e581ca01e407d4101840613d2072c05900fe1af433086130d1201ac07d811b02ae3f0c0728a4081f706b403f86bd0d1201ac0aa8fc3112503de1e8800c81cb070c1f5843e814b0ddc04583b907ba0292070c08b1515037e105915081b702d465240498092027e03c8a368093036c126820702d6012415f80df145a465451e843501c2))) (q (q (ReplayFast.packedGroup 6 0x1401bc8e9003a0024240807b0022243c150813a80630014474402b801e2452014c04f0039008e00e80430096020403084df1955007e002802e803b001c015802c8037245404b80208033134c0038059024e1eea00bc00700b5002603380088027243c0148904801f00240358f670059001e0358008800302f40d38173000e003c0098049036201140008163001634ca000c00100960184623401380e6003e3b481a702e6011400381f1017a0124584802f02a6069c0cc841c800f016c0398045017a05cc01081a702a6085c30b868d001e01b4000804902c634cc003900300f1003e10b86190cca018c0408f05017d002e3288054801306f4005800903c60ffc020855b0aae077400780190086005a007c0090082002c2ad80df03d2078c85d83ff000a013407c80ed00250026004800f00160ba41df4015926215bc218890a801f0024038805d008a26c41788015005a088c0d58786801300540078008802f0054004c01b06ba0022007c05d0082155c2ca800f0b720732007c00b002a46d4002800f02c600e400b8160801f001400a800b236a002400f808b001e007401d804503e2391a00fc0150082002c8da80090b2a08cc095801f00ea01140e78175004637fa00fc0150082002c8da80090b2a08cc01b84df0062007a02ec1df044900c65078a1709a6282a012c065084d007e73a80231cd10076088808b1459006e00d8c91022e399a00dc02302e2323200bc01700ba10ec00d801f22da00c403f807d0092155c192801c803f007c01280510579009600b805d015d007601280448027004c00e40078026001a000c4c9000101fe88a800080f73bf4000407980261b5203bc01301b901d6871800080e7004c0534071882e0002037c9f9000101b6511800080d708b400040678a5a0002032c5890001018e009897e80bf004c4cb405b80261e0202cc0131335014e009899880a31264000404f893a0002024c01303f9010e24f800080833b14000403f8026213a01ec01310a100ee0098990806b004c4d040318a5e0002013c027000100ae8d280008053004409d4021802622ea004c001006a002c24f80091c0222e402280210052055c5454029800222e448a8021800200d445c800b093a008426f8e728043000401a800b093a002470080450042055c1ed4021800200d445c800b093e127401080291ce5008600080351172002c24e84de801714cc0004009800222e40058e7100420e6c0028035001639c400482e91cca323c015901b1cde00c46a980eb06fe1e7a015c02b006a39bc018803d007e343c6a9808906fe013c5fd80928043000401a8ec50ab2155c7379011000a127c0048bc700623fa4736802101320e4c732832702ce021401e81ab1aa60c5c3c7402182c6069c0048035178e39ac0c783390516059c08c8137028a014c3218e3b079a3d84880400b8e9a0002004c0010a66011400080091c0200d424f88b90d36137c739802902ae0712004c001006a127c80082f1001200840a1800a801300f401f8008806f22e4000403580023b142ab855b006e16542dc88470002004c01a90e3006e16e47008595202239bc0fe829301de044c002886e806f00dc73740359cde00d401bcc8f0746399201ac1691cd639bc0438e64806339bc06c8d98805f00bc3f083e1017d00be0178a37002625fc01881270f3d00c60008027045a448c2ab90e304860d2c25a402f805e28b44748045000246942408208805f004c0f0402d802603d200ad0110001004e2988000801f022c4414001800a042400780e70002031c82e802c801f042406380e700024174009400d8fc20f7404d40018082025408480150092031c0008361001a018c079846101b602dc1fd82511ff20312006c075013d000604f80030002005400786ab001a00b603a8062801b03c4024802d018a163c06d81030019005604f848700e6000402f80770212012401b86db00c601c478e81310c22003c0788ea9002a032405190a118060fec12880f702161e1c094909d01c100560788437002a023c0858296805b039407883968027004c031401d83fa03440da877680331b340a18814802b03c460c4013840e09dc08480e7002600bc02280b902a6085c30b85e3016e038c04f821e8027001406540099a1e37640838d52800b00143b08015000a0ccc00484990486074c5c98563017613cc7b54009800a173429740058012478400283590342074c08780fa80131e5c1b28079002a004c00c845708b210dc5c98fc90026038400a80bb2356090c00482e9014a137c0324019924e058405d86cf00a5004e7e48015003201e407380131592074c04680090ab215442b380fb019202841fe810d006e029426f808301aa0be409e401380260054002836500b2155c2ac8b8b20c5004e00a8013007e22b47e480e700f2027c056803b006e14e41aa80c101d2010c084401380f2005c0d28fc9002a006407083651f660e3c1aa856301f60434009843708ae020c55280cd01a5004e25280d700d900165c991e106ca007400a84f30026030c03c8ac901ce02b40028105041e027429d8196800b3f2400e801509e60d9405080ad01ce2b2403c883b02a202743a28004803b059400ac07903a615641ec80fb07f200542978481003a066c0aa853b006100760e983f5002a14c42ac912310c9005603c8035002a) (ReplayFast.packedGroup 4 0x1c006803f024e1d52006c00d003d0026004801c801b002c05a800b008a006c24281571f7210c4289800f001a004c010806901623f0c2a2829905460de410b86111532147c08080148043002c0b780448037055c0914013801a12140ab8fb90862004c0588fc305320a8c78082170c3219941c183631532005636f8695003215c42328467067e011c0b680ab0231004e34786910cca186c849400d890a10c400881f880170114005801d001a0144485400b807623f47b3800b00322452005c005007623f47b3845b00162414474800700461da2006c9050017001400d803100260a74024844302c6008402b801d0012120400589151bf22d447b3800d11fa005403d8112803700c400980490886058c0108057003a0024005801b00f600446fb401b803a008400980570092110c0b1800b1bf214dc018829d090200541be8df6802700140158013003200dc4854013800a23a4015856b0a6e007400484810a1e110c019801b007201ec008801308be23641f48406802700144748011003a1204221801311fa0fdc01283fb0aee1b7c3448f41121d004e00288e9003a12041f180128073001401588e9004214dc00e84810886128c485847711b201bc1e74033800a23a429b801d0012120401c890b08ee236401988fd007704a400387688073)) (q (ReplayFast.packedGroup 3 0x1edc002801d00a200040938052800b00140018127000e1ed2002c00500160114017801d09020022001c00b00be0114001801d000a018c240804f0013004409a400380a60006001800d0002017a001c00f0002000c067801680070014005800100c602d4013845b017a000c00480190069000e00280630102016a000c005001a001c0058001017a003c00181270f69000e002802f016a000c09387c08007009c01680610c56116c00c80030013137c6b640038012144c0408003017e1d1c3c983df0f75000602280050026001c0004013807a00140098027005e012400580b5000e02f400a91411a8d005609380768027) (ReplayFast.packedGroup 0 0xc00280290002049c00387b68007000c0138005800e001400e80510002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26276 : (runProg 6 (evenMask 217) (s26276,get4 s26276 0) p26276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h87 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26276 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5144 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),Z5736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2417,Z6652,Z2417,Z2417⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z308 7),(R Z5294 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1657 u80 80),(R (R Z5854 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2666,Z6824,Z2666,Z2666⟩,⟨Z3759,(R Z7798 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5402 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1894,Z6108,Z1894,Z1894⟩,⟨(R u121 Z2959 121),Z6980,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4287 u90 90)⟩,⟨⟨Z976,Z5615,Z976,Z976⟩,⟨Z2157,Z6448,Z2157,Z2157⟩,⟨(R Z3263 u123 123),(R Z7214 u75 75),(R Z3263 u123 123),(R Z3263 u123 123)⟩,(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5765 u56 56) u120 120),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2488,(R Z6698 u108 108),Z2488,Z2488⟩,⟨Z3593,(R (R Z7593 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z398 1),(R Z5329 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1729,Z5898,Z1729,Z1729⟩,⟨(R (R Z2714 u84 84) u120 120),Z6869,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3806,(R Z7851 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5518 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1954,(R Z6200 u75 75),Z1954,Z1954⟩,⟨Z3071,(R (R Z7043 u28 28) u75 75),Z3071,Z3071⟩,Z4523⟩,⟨⟨(R u87 Z1051 87),(R (R Z5651 u56 56) u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2254,Z6498,Z2254,Z2254⟩,⟨Z3351,(R (R Z7261 u75 75) u108 108),Z3351,Z3351⟩,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1490,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1490,Z1490⟩,⟨(R Z2556 u117 117),Z6730,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7683 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5353 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z6894,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩,⟨⟨(R u1 Z830 1),Z5550,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1996 7),Z6276,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z1110,(R (R Z5684 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2316,(R (R Z6538 u28 28) u98 98),Z2316,Z2316⟩,⟨Z3422,(R Z7328 u108 108),Z3422,Z3422⟩,(R (R Z4902 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z5261,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1583,(R Z5834 u117 117),Z1583,Z1583⟩,⟨Z2623,(R Z6775 u108 108),Z2623,Z2623⟩,⟨Z3708,Z7732,Z3708,Z3708⟩⟩,⟨⟨Z561,(R Z5375 u90 90),Z561,Z561⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨(R u57 Z2938 57),(R Z6916 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5583 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z6406,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R (R Z7148 u98 98) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4792 u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5710,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6594,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3489,(R Z7384 u108 108),Z3489,Z3489⟩,(R Z5102 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5150 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5742,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2428 107),Z6666,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,(R Z7545 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5300 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1666 1),(R (R Z5860 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,Z6837,Z2675,Z2675⟩,⟨Z3776,(R Z7811 u98 98),Z3776,Z3776⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5407 u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6127,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2963 121),Z6991,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4311 u90 90)⟩,⟨⟨Z983,Z5630,Z983,Z983⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6464 u98 98),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7239 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1426 91),Z5769,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2504 u80 80),Z6713,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3609,(R Z7611 u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5336 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨Z2722,(R Z6879 u108 108),Z2722,Z2722⟩,Z3818⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5529 u56 56) u120 120),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1972 u98 98),(R Z6224 u75 75),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7052 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z1077,Z5657,Z1077,Z1077⟩,⟨Z2258,Z6506,Z2258,Z2258⟩,⟨Z3357,(R (R Z7267 u75 75) u98 98),Z3357,Z3357⟩,(R (R Z4880 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5232 u56 56) u120 120),Z141,Z141⟩,⟨Z1499,Z5788,Z1499,Z1499⟩,⟨Z2581,(R Z6738 u28 28),Z2581,Z2581⟩,⟨Z3649,(R Z7692 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5361 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1823,(R Z6000 u98 98),Z1823,Z1823⟩,⟨(R Z2795 u56 56),Z6898,(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R (R Z5563 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2052,Z6292,Z2052,Z2052⟩,⟨(R u62 Z3191 62),Z7126,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4762 u84 84)⟩,⟨⟨Z1118,Z5691,Z1118,Z1118⟩,⟨Z2325,(R (R Z6554 u28 28) u108 108),Z2325,Z2325⟩,⟨Z3428,(R Z7335 u98 98),Z3428,Z3428⟩,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5267,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1592 91),(R Z5839 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2637,Z6795,Z2637,Z2637⟩,⟨Z3725,(R (R Z7747 u28 28) u98 98),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1854,Z6048,Z1854,Z1854⟩,⟨(R u57 Z2942 57),Z6931,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4019⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5588,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3210 126),Z7166,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R (R Z4796 u56 56) u90 90) u120 120)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5714 u56 56) u120 120),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u62 Z2365 62),(R Z6608 u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z7497 u108 108),Z3503,Z3503⟩,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5155 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5748 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6676 u108 108),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z5306,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u65 Z1701 65),(R (R Z5866 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2682,(R (R Z6844 u28 28) u108 108),Z2682,Z2682⟩,⟨Z3783,Z7835,Z3783,Z3783⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5414 u90 90) u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6164,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4399⟩,⟨⟨(R Z994 u28 28),(R (R Z5635 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6480 u108 108),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3318,(R Z7243 u75 75),Z3318,Z3318⟩,Z4852⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5189 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5773,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7633 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u14 Z453 14),(R Z5342 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1789 u43 43),(R Z5962 u75 75),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,Z3825⟩,⟨⟨(R u16 Z775 16),(R Z5538 u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u7 Z1981 7),Z6244,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7067,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R Z4635 u117 117)⟩,⟨⟨(R Z1097 u30 30),Z5665,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2262,Z6516,Z2262,Z2262⟩,⟨Z3375,(R Z7278 u75 75),Z3375,Z3375⟩,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5244 u56 56) u120 120),Z164,Z164⟩,⟨Z1553,(R (R Z5820 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2607 u98 98),(R Z6752 u75 75),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3665,Z7704,Z3665,Z3665⟩⟩,⟨⟨(R u16 Z547 16),(R Z5366 u90 90),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1828,Z6010,Z1828,Z1828⟩,⟨Z2825,(R Z6904 u75 75),Z2825,Z2825⟩,Z3875⟩,⟨⟨Z864,Z5571,Z864,Z864⟩,⟨(R Z2056 u56 56),Z6359,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3198 126),(R Z7131 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4773⟩,⟨⟨Z1124,Z5697,Z1124,Z1124⟩,⟨Z2342,(R Z6572 u98 98),Z2342,Z2342⟩,⟨Z3451,(R Z7339 u108 108),Z3451,Z3451⟩,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z292,Z5275,Z292,Z292⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5844 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6804,Z2649,Z2649⟩,⟨Z3735,(R Z7761 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5393 u90 90) u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1867 u98 98),Z6060,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2946 57),Z6959,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z940 u23 23),Z5598,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6424,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3232 u64 64),(R Z7174 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4816⟩,⟨⟨Z1193,Z5726,Z1193,Z1193⟩,⟨(R u126 Z2380 126),(R Z6620 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R Z7508 u108 108),Z3509,Z3509⟩,(R Z5120 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5168 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1368 91),Z5761,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u16 Z2463 16),Z6688,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3569,(R (R Z7589 u28 28) u98 98),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z5310 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1720,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1720,Z1720⟩,⟨Z2694,(R Z6858 u98 98),Z2694,Z2694⟩,⟨Z3799,(R Z7844 u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z716 7),Z5511,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,(R Z6184 u75 75),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7015 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4439⟩,⟨⟨(R Z1044 u23 23),(R (R Z5644 u56 56) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6492,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3326,(R (R Z7252 u28 28) u75 75),Z3326,Z3326⟩,Z4862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5197 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1470 u30 30),Z5777,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),Z6725,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7642,Z3632,Z3632⟩⟩,⟨⟨Z481,(R (R Z5348 u90 90) u117 117),Z481,Z481⟩,⟨(R u107 Z1799 107),Z5978,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2745,Z6890,Z2745,Z2745⟩,Z3854⟩,⟨⟨(R u1 Z814 1),Z5543,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7096,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z1103,Z5670,Z1103,Z1103⟩,⟨Z2295,Z6526,Z2295,Z2295⟩,⟨Z3385,(R Z7316 u108 108),Z3385,Z3385⟩,Z4897⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5255 u56 56) u120 120),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1578 u23 23) u27 27),(R Z5828 u117 117),(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨(R Z2612 u98 98),Z6765,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3691,(R Z7719 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6911 u75 75),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3879⟩,⟨⟨Z882,(R (R Z5578 u56 56) u120 120),Z882,Z882⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6386 u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3202 126),(R Z7141 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨Z1128,(R (R Z5705 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2348,Z6584,Z2348,Z2348⟩,⟨Z3469,(R Z7357 u28 28),Z3469,Z3469⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5288 u117 117),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R Z1653 u80 80),(R Z5849 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2661 u123 123),(R Z6814 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3750,(R Z7783 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5397 u90 90),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1879,Z6092,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6967 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5610,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z2138,(R Z6434 u108 108),Z2138,Z2138⟩,⟨Z3257,(R Z7187 u75 75),Z3257,Z3257⟩,Z4824⟩,⟨⟨(R (R Z1207 u23 23) u56 56),Z5730,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u126 Z2391 126),Z6632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7518 u108 108),Z3522,Z3522⟩,(R Z5133 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1245 57),Z5737,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2423 u43 43),Z6656,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3534,(R (R Z7527 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z5295 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1658 u80 80),Z5856,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2668,(R Z6825 u108 108),Z2668,Z2668⟩,⟨Z3762,(R (R Z7799 u98 98) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5403 u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1895,Z6114,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z6984 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z977,Z5616,Z977,Z977⟩,⟨Z2159,Z6450,Z2159,Z2159⟩,⟨(R u126 Z3291 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4836⟩⟩,⟨⟨⟨Z35,(R Z5176 u84 84),Z35,Z35⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5766,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R Z2501 u108 108),(R Z6700 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3594,(R Z7594 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z418 65),(R Z5330 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1732,Z5910,Z1732,Z1732⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6870 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3808⟩,⟨⟨(R u7 Z725 7),Z5519,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1965,(R Z6212 u75 75),Z1965,Z1965⟩,⟨Z3079,(R Z7044 u75 75),Z3079,Z3079⟩,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z1054,Z5652,Z1054,Z1054⟩,⟨Z2255,Z6500,Z2255,Z2255⟩,⟨Z3352,(R Z7263 u75 75),Z3352,Z3352⟩,Z4867⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1495,(R Z5785 u117 117),Z1495,Z1495⟩,⟨Z2560,(R Z6731 u75 75),Z2560,Z2560⟩,⟨Z3644,(R Z7684 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5356 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩,⟨⟨(R u65 Z840 65),Z5559,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z6280 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7114 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4727 u56 56) u120 120)⟩,⟨⟨Z1113,Z5687,Z1113,Z1113⟩,⟨Z2318,(R Z6542 u28 28),Z2318,Z2318⟩,⟨Z3424,Z7331,Z3424,Z3424⟩,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5262,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1586 91),(R (R Z5835 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6778,Z2632,Z2632⟩,⟨Z3710,(R (R Z7742 u28 28) u98 98),Z3710,Z3710⟩⟩,⟨⟨(R u16 Z564 16),(R Z5376 u90 90),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨(R u57 Z2939 57),Z6918,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3885⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5584 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z6408,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3207 126),Z7158,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4793 u90 90)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5711,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u62 Z2360 62),Z6600,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,(R Z7394 u108 108),Z3498,Z3498⟩,(R Z5105 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5152 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5744 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2430,Z6669,Z2430,Z2430⟩,⟨Z3548,(R Z7562 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5301,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u1 Z1672 1),(R (R Z5861 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2676,Z6838,Z2676,Z2676⟩,⟨Z3778,(R (R Z7814 u98 98) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6138 u98 98),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z6993 u28 28) u98 98),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4371⟩,⟨⟨Z986,Z5632,Z986,Z986⟩,⟨(R Z2185 u108 108),Z6468,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3303 126),(R (R Z7240 u75 75) u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4847⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5185 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1427 91),(R Z5770 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6714 u75 75),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3610,(R Z7628 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨Z2723,(R Z6880 u108 108),Z2723,Z2723⟩,Z3821⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5532,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1973 u98 98),(R Z6226 u75 75),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7058 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4587⟩,⟨⟨Z1079,(R Z5659 u117 117),Z1079,Z1079⟩,⟨Z2259,Z6508,Z2259,Z2259⟩,⟨Z3359,(R (R (R Z7268 u75 75) u98 98) u108 108),Z3359,Z3359⟩,Z4883⟩⟩,⟨⟨⟨Z161,Z5233,Z161,Z161⟩,⟨(R u126 Z1530 126),Z5817,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2582,(R Z6744 u108 108),Z2582,Z2582⟩,⟨Z3651,(R (R Z7693 u28 28) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5362 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u126 Z2815 126),Z6899,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩,⟨⟨(R u65 Z854 65),Z5565,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2053 u56 56),Z6350,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7127,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨Z1119,Z5692,Z1119,Z1119⟩,⟨Z2332,(R Z6560 u28 28),Z2332,Z2332⟩,⟨Z3430,Z7336,Z3430,Z3430⟩,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z247,Z5269,Z247,Z247⟩,⟨(R u91 (R u87 Z1597 87) 91),(R (R Z5840 u56 56) u120 120),(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨Z2642,(R Z6796 u28 28),Z2642,Z2642⟩,⟨Z3729,(R Z7749 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5380 u90 90),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1863,Z6050,Z1863,Z1863⟩,⟨(R u57 Z2943 57),(R Z6949 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4039 u56 56) u120 120)⟩,⟨⟨Z917,Z5591,Z917,Z917⟩,⟨(R u121 Z2119 121),(R Z6418 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7168 u108 108),Z3211,Z3211⟩,(R Z4797 u90 90)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5715,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6612 u98 98),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3505,Z7499,Z3505,Z3505⟩,(R Z5113 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5156 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5749 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3564,(R Z7584 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),(R (R Z5867 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,(R Z6846 u28 28),Z2686,Z2686⟩,⟨Z3784,Z7836,Z3784,Z3784⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7005 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4407 u117 117)⟩,⟨⟨Z1023,Z5636,Z1023,Z1023⟩,⟨(R u107 Z2226 107),Z6484,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,(R (R Z7244 u75 75) u108 108),Z3319,Z3319⟩,(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6720,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7638,Z3616,Z3616⟩⟩,⟨⟨Z456,(R Z5344 u90 90),Z456,Z456⟩,⟨(R Z1790 u43 43),(R Z5964 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2740,Z6887,Z2740,Z2740⟩,Z3830⟩,⟨⟨(R u16 Z777 16),(R (R Z5539 u56 56) u120 120),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u7 Z1984 7),Z6248,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7084,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),Z5666,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2264 u43 43),(R Z6518 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,(R (R Z7288 u75 75) u108 108),Z3380,Z3380⟩,Z4887⟩⟩,⟨⟨⟨Z165,Z5245,Z165,Z165⟩,⟨Z1557,Z5821,Z1557,Z1557⟩,⟨Z2608,(R (R Z6754 u28 28) u75 75),Z2608,Z2608⟩,⟨Z3670,(R (R Z7708 u98 98) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z548,(R Z5367 u90 90),Z548,Z548⟩,⟨Z1829,Z6012,Z1829,Z1829⟩,⟨Z2836,(R Z6905 u75 75),Z2836,Z2836⟩,Z3876⟩,⟨⟨Z875,(R Z5573 u117 117),Z875,Z875⟩,⟨Z2067,(R Z6370 u98 98),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R Z7132 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4774⟩,⟨⟨Z1125,(R (R Z5699 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2344,Z6574,Z2344,Z2344⟩,⟨Z3452,(R Z7343 u28 28),Z3452,Z3452⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z5276,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1637,Z5846,Z1637,Z1637⟩,⟨Z2655,Z6805,Z2655,Z2655⟩,⟨Z3737,(R Z7762 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6068,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z6960,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5601,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u121 Z2126 121),Z6428,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7176 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4818⟩,⟨⟨(R Z1203 u23 23),Z5727,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u126 Z2382 126),(R Z6622 u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,Z7510,Z3515,Z3515⟩,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1369 91),Z5762,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u16 Z2472 16),(R Z6690 u108 108),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3570,(R Z7590 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5311 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,(R Z5871 u117 117),Z1723,Z1723⟩,⟨Z2695,(R (R Z6859 u98 98) u108 108),Z2695,Z2695⟩,⟨Z3800,(R Z7845 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z719 7),Z5513,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1934,(R Z6188 u75 75),Z1934,Z1934⟩,⟨(R u57 Z3019 57),Z7036,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4443⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6493 u28 28),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3328,(R (R Z7257 u75 75) u98 98),Z3328,Z3328⟩,Z4863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5198 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1471 u30 30),Z5778,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),Z6726,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7647 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u107 Z1805 107),Z5980,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2772,(R Z6891 u28 28),Z2772,Z2772⟩,Z3858⟩,⟨⟨(R u1 Z817 1),Z5544,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z6264 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z1105,Z5671,Z1105,Z1105⟩,⟨Z2304,Z6528,Z2304,Z2304⟩,⟨Z3386,Z7320,Z3386,Z3386⟩,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5257,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1579 u23 23) u27 27),(R (R Z5829 u56 56) u120 120),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2613,Z6767,Z2613,Z2613⟩,⟨Z3694,Z7722,Z3694,Z3694⟩⟩,⟨⟨Z555,(R Z5371 u90 90),Z555,Z555⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6912 u75 75),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3880⟩,⟨⟨Z885,Z5580,Z885,Z885⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6394,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3203 126),Z7143,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4783⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5706 u56 56) u120 120),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u62 Z2351 62),(R Z6586 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,(R (R Z7358 u28 28) u108 108),Z3471,Z3471⟩,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5289 u56 56) u120 120),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1654,(R (R Z5850 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2663 u123 123),Z6816,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3754,(R Z7792 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5398 u90 90),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1885,Z6094,Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6969,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4275 u90 90)⟩,⟨⟨Z971,Z5612,Z971,Z971⟩,⟨Z2140,(R Z6436 u108 108),Z2140,Z2140⟩,⟨(R Z3258 u123 123),(R Z7203 u75 75),(R Z3258 u123 123),(R Z3258 u123 123)⟩,Z4828⟩,⟨⟨(R u87 Z1210 87),Z5732,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2401,Z6636,Z2401,Z2401⟩,⟨Z3525,Z7520,Z3525,Z3525⟩,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5146 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1253 57),(R (R Z5740 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2426 u43 43),(R Z6660 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,(R Z7529 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z315 7),Z5296,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1659,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1659,Z1659⟩,⟨Z2670,(R Z6829 u28 28),Z2670,Z2670⟩,⟨Z3763,(R Z7807 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1897,Z6118,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z6988 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩,⟨⟨Z980,Z5625,Z980,Z980⟩,⟨Z2161,Z6452,Z2161,Z2161⟩,⟨(R u126 Z3293 126),(R Z7227 u75 75),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4839⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5767,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6708,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3595,(R Z7595 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z421 65),(R Z5332 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,Z5942,Z1734,Z1734⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6874 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3809⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5522,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1966,(R (R Z6218 u75 75) u108 108),Z1966,Z1966⟩,⟨(R Z3092 u64 64),(R (R Z7049 u75 75) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4567⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5653,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2256,(R Z6502 u98 98),Z2256,Z2256⟩,⟨Z3353,(R Z7264 u75 75),Z3353,Z3353⟩,Z4877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5222,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1496,(R (R Z5786 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2576,Z6735,Z2576,Z2576⟩,⟨Z3645,(R Z7688 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z514 u27 27),(R Z5357 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1821,Z5996,Z1821,Z1821⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨(R u65 Z843 65),Z5561,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R u62 Z3181 62),(R Z7118 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4751 u84 84)⟩,⟨⟨Z1114,(R Z5689 u117 117),Z1114,Z1114⟩,⟨Z2319,(R Z6550 u28 28),Z2319,Z2319⟩,⟨Z3425,Z7332,Z3425,Z3425⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5265 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 Z1588 87),(R (R Z5836 u56 56) u120 120),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2634,Z6793,Z2634,Z2634⟩,⟨Z3713,(R (R Z7743 u28 28) u98 98),Z3713,Z3713⟩⟩,⟨⟨Z586,(R Z5377 u90 90),Z586,Z586⟩,⟨Z1850,Z6040,Z1850,Z1850⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3886⟩,⟨⟨(R Z913 u84 84),(R (R Z5585 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3208 126),(R Z7159 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4794 u90 90)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5712,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u62 Z2362 62),(R Z6602 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,Z7490,Z3500,Z3500⟩,(R Z5107 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5153 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),Z5746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2433 107),Z6672,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,Z7566,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z337 7),Z5302,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R (R Z6840 u28 28) u98 98),Z2680,Z2680⟩,⟨Z3780,(R Z7823 u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z5411 u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6154 u108 108),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4383⟩,⟨⟨Z989,Z5633,Z989,Z989⟩,⟨(R (R Z2186 u98 98) u108 108),Z6472,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3306 126),(R Z7241 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4848⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1430 91),(R (R Z5771 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6715,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3611,(R Z7629 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z440,(R Z5339 u90 90),Z440,Z440⟩,⟨(R Z1787 u43 43),Z5958,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2726,Z6883,Z2726,Z2726⟩,Z3823⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5534,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R Z1975 u98 98),(R Z6232 u75 75),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3115,(R Z7064 u108 108),Z3115,Z3115⟩,Z4623⟩,⟨⟨Z1082,(R (R Z5660 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2260,Z6512,Z2260,Z2260⟩,⟨Z3372,(R (R Z7270 u75 75) u98 98),Z3372,Z3372⟩,Z4884⟩⟩,⟨⟨⟨Z162,Z5234,Z162,Z162⟩,⟨(R u126 Z1535 126),Z5818,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2584,Z6746,Z2584,Z2584⟩,⟨Z3661,(R Z7695 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5363 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1826,Z6004,Z1826,Z1826⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R (R Z5569 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2054 u56 56),Z6356,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3195 126),(R Z7128 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4768 u90 90)⟩,⟨⟨Z1121,(R (R Z5695 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2334,(R Z6562 u28 28),Z2334,Z2334⟩,⟨Z3441,Z7337,Z3441,Z3441⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5273 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨Z2645,Z6801,Z2645,Z2645⟩,⟨Z3732,(R Z7754 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5381 u90 90),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6056,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u57 Z2944 57),(R Z6955 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4121 u84 84)⟩,⟨⟨Z921,(R (R Z5595 u56 56) u120 120),Z921,Z921⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6420 u98 98),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3229,(R Z7169 u108 108),Z3229,Z3229⟩,(R Z4798 u90 90)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5716,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6614 u98 98) u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3506,Z7500,Z3506,Z3506⟩,(R Z5114 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5165 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1312 u28 28),(R (R Z5750 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2459,Z6680,Z2459,Z2459⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z341 7),(R Z5308 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1704 65),Z5868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u56 56),(R Z6856 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3786,(R Z7839 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1925,(R Z6172 u75 75),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7007,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨Z1032,Z5637,Z1032,Z1032⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6486,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7246 u75 75),Z3322,Z3322⟩,Z4860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1461,(R Z5775 u117 117),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6722,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7639 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z459 14),(R Z5345 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1791 u43 43),Z5968,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2741,Z6888,Z2741,Z2741⟩,Z3833⟩,⟨⟨(R u16 Z783 16),Z5540,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u7 Z1986 7),Z6252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3124,(R Z7085 u28 28),Z3124,Z3124⟩,Z4647⟩,⟨⟨(R Z1101 u30 30),(R Z5668 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2266 u43 43),(R Z6520 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,(R (R Z7289 u75 75) u108 108),Z3382,Z3382⟩,(R (R Z4891 u56 56) u120 120)⟩⟩,⟨⟨⟨Z166,Z5247,Z166,Z166⟩,⟨Z1563,(R Z5824 u117 117),Z1563,Z1563⟩,⟨(R Z2610 u98 98),(R (R Z6760 u75 75) u108 108),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3689,(R Z7711 u98 98),Z3689,Z3689⟩⟩,⟨⟨Z550,(R Z5368 u90 90),Z550,Z550⟩,⟨Z1830,(R Z6014 u108 108),Z1830,Z1830⟩,⟨Z2839,(R Z6908 u75 75),Z2839,Z2839⟩,Z3877⟩,⟨⟨Z877,(R (R Z5574 u56 56) u120 120),Z877,Z877⟩,⟨(R (R Z2077 u103 103) u120 120),Z6374,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3200 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4778⟩,⟨⟨Z1126,Z5701,Z1126,Z1126⟩,⟨Z2345,Z6576,Z2345,Z2345⟩,⟨Z3456,(R Z7349 u108 108),Z3456,Z3456⟩,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5286,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1643,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1643,Z1643⟩,⟨Z2658,Z6807,Z2658,Z2658⟩,⟨Z3739,(R (R Z7765 u28 28) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z615,(R Z5395 u90 90),Z615,Z615⟩,⟨(R (R Z1870 u98 98) u108 108),Z6076,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R Z6961 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z5606,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R Z7182 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4822 u117 117)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),(R Z5728 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u126 Z2386 126),(R Z6626 u98 98),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5171 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1372 91),Z5763,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2475 u64 64),(R Z6694 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,(R Z7591 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z387,Z5312,Z387,Z387⟩,⟨Z1724,(R (R Z5872 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2700,Z6864,Z2700,Z2700⟩,⟨Z3803,Z7848,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z720 7),Z5514,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z6190 u75 75),Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R Z7037 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R Z1047 u23 23),(R Z5648 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6494 u28 28),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3337,(R Z7258 u75 75),Z3337,Z3337⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5201 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1472 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6727 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7656 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5350 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5984,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5547 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z6268,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7103 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z1107,Z5680,Z1107,Z1107⟩,⟨Z2310,Z6530,Z2310,Z2310⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩,(R Z4900 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5258,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u91 Z1580 91),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2619,Z6768,Z2619,Z2619⟩,⟨Z3696,(R Z7728 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u16 Z557 16),(R Z5372 u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨(R u87 Z2869 87),(R (R Z6913 u75 75) u108 108),(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z3881⟩,⟨⟨Z897,(R (R (R Z5581 u56 56) u117 117) u120 120),Z897,Z897⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6400,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3204 126),(R Z7146 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4785 u90 90)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5707,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 Z2354 62),(R Z6588 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,(R Z7366 u108 108),Z3472,Z3472⟩,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5291,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1655 u80 80),(R (R Z5851 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2664 u123 123),Z6817,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3756,(R Z7793 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1888,Z6095,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6971,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4283 u90 90)⟩,⟨⟨Z973,(R Z5613 u117 117),Z973,Z973⟩,⟨Z2147,Z6440,Z2147,Z2147⟩,⟨(R Z3259 u123 123),(R Z7210 u75 75),(R Z3259 u123 123),(R Z3259 u123 123)⟩,Z4832⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5734 u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2404,(R Z6638 u108 108),Z2404,Z2404⟩,⟨Z3528,Z7521,Z3528,Z3528⟩,(R Z5138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5149 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5741,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2427 u43 43),Z6664,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,(R Z7535 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5297,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u1 Z1663 1),(R Z5859 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z6835 u108 108),Z2674,Z2674⟩,⟨Z3775,(R (R Z7808 u98 98) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u14 Z657 14),(R Z5406 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z6990,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z982,(R (R Z5629 u56 56) u120 120),Z982,Z982⟩,⟨Z2162,Z6460,Z2162,Z2162⟩,⟨(R u126 Z3294 126),(R Z7233 u75 75),(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4842⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5181 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5768,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6710,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3596,(R Z7596 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z430 65),(R Z5333 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1735,Z5950,Z1735,Z1735⟩,⟨(R (R Z2718 u84 84) u120 120),Z6877,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3817⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5525,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1971 u98 98),(R (R Z6220 u75 75) u108 108),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7051 u75 75),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1076,Z5656,Z1076,Z1076⟩,⟨Z2257,(R Z6504 u98 98),Z2257,Z2257⟩,⟨Z3355,(R (R Z7266 u75 75) u98 98),Z3355,Z3355⟩,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1498,(R (R Z5787 u56 56) u120 120),Z1498,Z1498⟩,⟨Z2579,Z6737,Z2579,Z2579⟩,⟨Z3647,(R (R Z7689 u28 28) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1822,(R Z5998 u98 98),Z1822,Z1822⟩,⟨(R u62 Z2792 62),(R Z6897 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5562 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2041,Z6288,Z2041,Z2041⟩,⟨(R u62 Z3182 62),(R Z7124 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z1116,(R (R Z5690 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2320,(R Z6552 u28 28),Z2320,Z2320⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5266,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z5837,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2635,Z6794,Z2635,Z2635⟩,⟨Z3715,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z5378 u90 90) u117 117),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R u57 Z2941 57),(R Z6928 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3995⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5586,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z6412 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z7162,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5713 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6604 u98 98),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩,(R (R Z5111 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2439 107),(R Z6674 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3551,(R Z7568 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5304 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1700 65),(R Z5865 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z6843 u28 28),Z2681,Z2681⟩,⟨Z3782,(R Z7829 u108 108),Z3782,Z3782⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6162,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4391⟩,⟨⟨(R Z992 u28 28),(R Z5634 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2187 u98 98),Z6476,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3315 u120 120),(R Z7242 u75 75),(R Z3315 u120 120),(R Z3315 u120 120)⟩,Z4849⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5188 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1439,Z5772,Z1439,Z1439⟩,⟨Z2507,Z6718,Z2507,Z2507⟩,⟨Z3613,Z7632,Z3613,Z3613⟩⟩,⟨⟨(R u14 Z452 14),(R Z5341 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨Z2729,(R Z6884 u75 75),Z2729,Z2729⟩,Z3824⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5535,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R Z1976 u98 98),Z6240,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z3118 u108 108) u123 123),Z7066,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,Z4627⟩,⟨⟨Z1088,Z5664,Z1088,Z1088⟩,⟨Z2261,Z6514,Z2261,Z2261⟩,⟨Z3373,(R (R Z7271 u75 75) u98 98),Z3373,Z3373⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨Z163,Z5241,Z163,Z163⟩,⟨(R u126 Z1541 126),(R Z5819 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2590,(R Z6750 u75 75),Z2590,Z2590⟩,⟨Z3663,(R Z7696 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z546,(R Z5365 u90 90),Z546,Z546⟩,⟨Z1827,Z6008,Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R Z6901 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩,⟨⟨Z859,Z5570,Z859,Z859⟩,⟨(R Z2055 u56 56),Z6358,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3197 126),(R (R Z7129 u28 28) u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4771⟩,⟨⟨Z1123,Z5696,Z1123,Z1123⟩,⟨Z2336,(R Z6568 u28 28),Z2336,Z2336⟩,⟨Z3443,Z7338,Z3443,Z3443⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5274 u56 56) u120 120),Z270,Z270⟩,⟨(R u16 Z1614 16),Z5842,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2646,(R Z6802 u108 108),Z2646,Z2646⟩,⟨Z3733,(R (R Z7759 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z599,(R Z5390 u90 90),Z599,Z599⟩,⟨(R (R Z1866 u98 98) u108 108),Z6058,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u57 Z2945 57),Z6957,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5596,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6422,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,Z7172,Z3231,Z3231⟩,Z4813⟩,⟨⟨Z1182,Z5725,Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R (R Z6616 u98 98) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3508,(R Z7504 u98 98),Z3508,Z3508⟩,(R Z5119 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5167 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5751 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u16 Z2461 16),Z6682,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3568,(R Z7588 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5309 u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1706 u98 98),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2691 u56 56),(R Z6857 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,Z7842,Z3789,Z3789⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5417 u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1928,(R Z6178 u75 75),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7014 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4431⟩,⟨⟨Z1041,(R (R Z5640 u56 56) u120 120),Z1041,Z1041⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6488,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3323,(R Z7247 u75 75),Z3323,Z3323⟩,Z4861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5192 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1464,(R (R Z5776 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R Z6723 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩,⟨⟨Z470,(R Z5347 u90 90),Z470,Z470⟩,⟨(R u107 Z1793 107),Z5974,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2744,Z6889,Z2744,Z2744⟩,Z3837⟩,⟨⟨Z811,Z5541,Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z6256 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7091 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4651⟩,⟨⟨(R Z1102 u30 30),(R (R Z5669 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2267 u43 43),Z6524,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,(R Z7292 u75 75),Z3384,Z3384⟩,(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z5254 u117 117),Z182,Z182⟩,⟨(R (R Z1574 u23 23) u27 27),(R (R Z5825 u56 56) u120 120),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R Z2611 u98 98),(R Z6763 u75 75),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3690,Z7717,Z3690,Z3690⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z5369 u90 90) u117 117),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1831,(R Z6016 u108 108),Z1831,Z1831⟩,⟨(R (R Z2847 u23 23) u56 56),(R (R Z6909 u75 75) u98 98),(R (R Z2847 u23 23) u56 56),(R (R Z2847 u23 23) u56 56)⟩,Z3878⟩,⟨⟨Z879,Z5576,Z879,Z879⟩,⟨(R (R Z2078 u72 72) u103 103),Z6382,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3201 126),(R Z7135 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4780 u117 117)⟩,⟨⟨Z1127,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1127,Z1127⟩,⟨Z2346,Z6580,Z2346,Z2346⟩,⟨Z3458,Z7352,Z3458,Z3458⟩,(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5287,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1650,(R Z5848 u117 117),Z1650,Z1650⟩,⟨(R Z2660 u123 123),(R Z6808 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3741,(R (R Z7772 u98 98) u108 108),Z3741,Z3741⟩⟩,⟨⟨Z625,(R Z5396 u90 90),Z625,Z625⟩,⟨Z1871,Z6081,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6963 u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u91 Z958 91),Z5609,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R (R Z7184 u75 75) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4823 u56 56) u120 120)⟩,⟨⟨(R (R Z1206 u23 23) u56 56),(R (R Z5729 u56 56) u120 120),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u126 Z2388 126),(R Z6628 u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R Z7514 u98 98),Z3521,Z3521⟩,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5764 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2482,(R Z6695 u108 108),Z2482,Z2482⟩,⟨Z3591,(R Z7592 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z389 1),(R Z5327 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,Z5878,Z1726,Z1726⟩,⟨Z2706,(R Z6865 u108 108),Z2706,Z2706⟩,⟨Z3805,(R Z7850 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z722 7),(R Z5517 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1953,(R Z6192 u75 75),Z1953,Z1953⟩,⟨(R u57 Z3029 57),(R Z7042 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4467⟩,⟨⟨(R Z1049 u23 23),(R (R Z5650 u56 56) u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2253,(R Z6496 u28 28),Z2253,Z2253⟩,⟨Z3341,(R Z7260 u75 75),Z3341,Z3341⟩,(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5204 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1487,Z5782,Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6729,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3637,Z7680,Z3637,Z3637⟩⟩,⟨⟨(R Z490 u90 90),(R Z5351 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨(R u62 Z2780 62),(R Z6893 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩,⟨⟨(R u1 Z828 1),(R (R Z5548 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7105,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨Z1108,(R Z5683 u117 117),Z1108,Z1108⟩,⟨Z2313,Z6532,Z2313,Z2313⟩,⟨Z3390,Z7326,Z3390,Z3390⟩,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5260,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u87 Z1581 87),(R Z5833 u117 117),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2620,Z6770,Z2620,Z2620⟩,⟨Z3707,(R Z7729 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u16 Z559 16),(R Z5374 u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1836,Z6029,Z1836,Z1836⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z6915 u75 75),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3882⟩,⟨⟨Z909,(R Z5582 u117 117),Z909,Z909⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7147 u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4786 u90 90)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5709,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 Z2356 62),Z6592,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3473,Z7368,Z3473,Z3473⟩,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5292,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1656 u80 80),Z5852,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2665 u123 123),Z6818,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3757,Z7796,Z3757,Z3757⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5401 u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1893,Z6100,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z6978 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4285 u90 90)⟩,⟨⟨Z974,(R (R Z5614 u56 56) u120 120),Z974,Z974⟩,⟨Z2151,Z6442,Z2151,Z2151⟩,⟨(R Z3260 u123 123),(R (R Z7211 u75 75) u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩,(R Z4834 u117 117)⟩,⟨⟨Z1235,(R (R Z5735 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2415,Z6644,Z2415,Z2415⟩,⟨Z3530,(R (R Z7523 u28 28) u98 98),Z3530,Z3530⟩,(R Z5141 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26276 ok26276)
