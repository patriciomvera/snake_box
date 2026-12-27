import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s17849 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422641224) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 1071938082557329428) (lf 16040468655) (lf 16040468655)) (lf 15906676941) (lf 1106004)) (node (node (lf 918813498284261508) (lf 15033253984) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106115691389105) (lf 909823892490108976) (lf 106115691389105) (lf 106115691389105)) (lf 3187075) (lf 123155503644696)) (node (node (lf 1253401) (lf 7674584199774221926408) (lf 1253401) (lf 1253401)) (node (lf 5302214727) (lf 8560199070791429079082) (lf 5302214727) (lf 5302214727)) (lf 3522869) (lf 94565114265644)) (node (node (lf 10846892702916925472774) (lf 7453232280287582666764) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 193520556769360) (lf 3506557) (lf 105558753935418))) (node (node (node (lf 872488965) (lf 1144026463994593356) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 909820588183601174) (lf 106114751783085) (lf 106114751783085)) (lf 1007715) (lf 1138794)) (node (node (lf 1433739) (lf 666609718516678668) (lf 1433739) (lf 1433739)) (node (lf 15369576581) (lf 1071984265401319528) (lf 15369576581) (lf 15369576581)) (lf 3195149) (lf 123151745187880)) (node (node (lf 828750302635262088) (lf 792708307113869320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 123709085556937) (lf 111063023042630) (lf 123709085556937) (lf 123709085556937)) (lf 3227975) (lf 139646432919604)) (node (node (lf 57727649128485) (lf 76971720097804) (lf 57727649128485) (lf 57727649128485)) (lf 13134604255219359170596) (lf 1116976279532273688) (lf 737338))) (node (node (node (lf 188423) (lf 139646433181780) (lf 188423) (lf 188423)) (node (lf 1507494) (lf 87971265560602) (lf 1507494) (lf 1507494)) (lf 1693419988130267224) (lf 83568923934744)) (node (node (lf 10805715085) (lf 828743704423596040) (lf 10805715085) (lf 10805715085)) (node (lf 57729259986953) (lf 909828290805055524) (lf 57729259986953) (lf 57729259986953)) (lf 3490073) (lf 123151745499176)) (node (node (lf 106113677861009) (lf 936823495189987336) (lf 106113677861009) (lf 106113677861009)) (node (lf 66526963769417) (lf 127550328864838) (lf 66526963769417) (lf 66526963769417)) (lf 3318163) (lf 1144024264971190324)) (node (node (lf 26941055131661) (lf 792721505279934484) (lf 26941055131661) (lf 26941055131661)) (lf 15973802150) (lf 123154362794036) (lf 12885590080))) (node (node (node (lf 900799099506311300) (lf 1035951066443415642) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 69823350956091) (lf 909811793030365210) (lf 69823350956091) (lf 69823350956091)) (lf 1810621) (lf 8265042148516679974936)) (node (node (lf 5704458261) (lf 693629114103578632) (lf 5704458261) (lf 5704458261)) (node (lf 59928820162635) (lf 936839987327451174) (lf 59928820162635) (lf 59928820162635)) (lf 3408169) (lf 9150449846254446313516)) (node (node (lf 11476983971) (lf 666609716570521612) (lf 11476983971) (lf 11476983971)) (lf 761941) (lf 3359091) (lf 139646433181748)) (node (node (lf 8707709976289488486540) (lf 765693306419363860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 136904835899593) (lf 918839886428602432) (lf 918844282260521032)))) (node (node (node (node (lf 286731) (lf 112156226519116) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 91270202834966) (lf 12819226791) (lf 12819226791)) (lf 69826438324327) (lf 139647305891924)) (node (node (lf 139275) (lf 9372063005305799114848) (lf 139275) (lf 139275)) (node (lf 106115557171361) (lf 12349341784) (lf 106115557171361) (lf 106115557171361)) (lf 3318163) (lf 9371981900930087698456)) (node (node (lf 48929945329673) (lf 6494001586253917896712) (lf 48929945329673) (lf 48929945329673)) (node (lf 16040730831) (lf 855780690921766960) (lf 16040730831) (lf 16040730831)) (lf 3211583) (lf 9150611975841031946284)) (node (node (lf 11745419427) (lf 765688908372852748) (lf 11745419427) (lf 11745419427)) (lf 15101206689) (lf 3408255) (lf 1008916274136809530))) (node (node (node (lf 9463472261) (lf 126457528238156) (lf 9463472261) (lf 9463472261)) (node (lf 97318457409680) (lf 12348751894) (lf 97318457409680) (lf 97318457409680)) (lf 991349) (lf 83566373699608)) (node (node (lf 1695879) (lf 792714906532446228) (lf 1695879) (lf 1695879)) (node (lf 15302459524) (lf 747687704002871332) (lf 15302459524) (lf 15302459524)) (lf 3260687) (lf 475176)) (node (node (lf 10604470410) (lf 909828288926007304) (lf 10604470410) (lf 10604470410)) (node (lf 1008921229322190992) (lf 936859785516154954) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178833) (lf 105559156588596)) (node (node (lf 1400875) (lf 1044912086343942156) (lf 1400875) (lf 1400875)) (lf 15638241445) (lf 123154362794024) (lf 15435874362))) (node (node (node (lf 1368199) (lf 1117015860944044116) (lf 1368199) (lf 1368199)) (node (lf 16711688377) (lf 7453232287984164061210) (lf 16711688377) (lf 16711688377)) (lf 16712007864) (lf 10200973336)) (node (node (lf 11879456905) (lf 666607517547266056) (lf 11879456905) (lf 11879456905)) (node (lf 57730333745161) (lf 90165859631140) (lf 57730333745161) (lf 57730333745161)) (lf 3440925) (lf 1117018059967332392)) (node (node (lf 1008894837821472912) (lf 8781695088973470040072) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1558312547454246986) (lf 3514795) (lf 13690830900)) (node (node (lf 97318390292645) (lf 1044923084413141012) (lf 97318390292645) (lf 97318390292645)) (lf 66527500755017) (lf 1105972) (lf 1116998268757950528))) (node (node (node (lf 221195) (lf 125351439925338) (lf 221195) (lf 221195)) (node (lf 11732696719070832476190) (lf 747687708834709540) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 14093884496544902529086) (lf 112160387203096)) (node (node (lf 5704687637) (lf 738678308946083848) (lf 5704687637) (lf 5704687637)) (node (lf 14027432139) (lf 909818390100131878) (lf 14027432139) (lf 14027432139)) (lf 3244331) (lf 900814490588217388)) (node (node (lf 55528357437477) (lf 909804095509020684) (lf 55528357437477) (lf 55528357437477)) (lf 1843407) (lf 3408249) (lf 1117015860944044084)) (node (node (lf 3288719403) (lf 101165002588180) (lf 3288719403) (lf 3288719403)) (lf 59930565173291) (lf 1144019867797536832) (lf 109958277005384)))) (node (node (node (node (lf 548899) (lf 112157300260940) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 10738139158) (lf 1450033) (lf 1450033)) (lf 139654017630414) (lf 136348502523994)) (node (node (lf 647199) (lf 139653278580836) (lf 647199) (lf 647199)) (node (lf 7121298999747529801888) (lf 10738139206) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 3383707) (lf 1008900880973791272)) (node (node (lf 101715631349909) (lf 747672310840082440) (lf 101715631349909) (lf 101715631349909)) (node (lf 1712209) (lf 1044931877553094704) (lf 1712209) (lf 1712209)) (lf 3408193) (lf 1116987273641803820)) (node (node (lf 1035923583015338118) (lf 7453277316283856453644) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153045214430625952) (lf 83571943735320) (lf 1144026463994478650))) (node (node (node (lf 10000375941) (lf 136353133035596) (lf 10000375941) (lf 10000375941)) (node (lf 3557187619) (lf 114354578571286) (lf 3557187619) (lf 3557187619)) (lf 8523817079) (lf 7084324427007554584600)) (node (node (lf 1187857) (lf 630578719320277000) (lf 1187857) (lf 1187857)) (node (lf 12027736546106405347334) (lf 765702102512386084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3162391) (lf 112155823800360)) (node (node (lf 156136825323532) (lf 855758701897170952) (lf 156136825323532) (lf 156136825323532)) (node (lf 1531287650886656020) (lf 104459510792254) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3424597) (lf 12885426228)) (node (node (lf 90068884532267569981440010) (lf 909808493555531796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 61029942616135) (lf 1138728) (lf 16643981370))) (node (node (node (lf 79791760533807327459983364) (lf 15435874388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 909828290133966874) (lf 34638576050203) (lf 34638576050203)) (lf 1007675) (lf 83568521330712)) (node (node (lf 14027202705) (lf 747672307484508168) (lf 14027202705) (lf 14027202705)) (node (lf 128107132035209) (lf 8781695104366632828964) (lf 128107132035209) (lf 128107132035209)) (lf 3227941) (lf 16643981352)) (node (node (lf 1008911880453030032) (lf 6124985642184786214924) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 6510321755) (lf 3457381) (lf 126450682986548)) (node (node (lf 97318390243469) (lf 7453223277486374420500) (lf 97318390243469) (lf 97318390243469)) (lf 66527500738601) (lf 139647305891892) (lf 9150620994035402981440))) (node (node (node (lf 1269899) (lf 139646433312858) (lf 1269899) (lf 1269899)) (node (lf 140200686117023) (lf 792724804620124198) (lf 140200686117023) (lf 140200686117023)) (lf 17114718399) (lf 1035911484024717336)) (node (node (lf 1245333) (lf 87970057601032) (lf 1245333) (lf 1245333)) (node (lf 14027432077) (lf 7453277332776530870314) (lf 14027432077) (lf 14027432077)) (lf 3211569) (lf 918828888023990316)) (node (node (lf 88255274414894044026257412) (lf 747685508469276684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114603679) (lf 3539321) (lf 1144039658134208564)) (node (node (lf 3154468903) (lf 936830091722801172) (lf 3154468903) (lf 3154468903)) (lf 109412288167125515646877738) (lf 13422911560) (lf 1008916274136957000)))) (node (node (node (node (lf 1335429) (lf 1035940071327088716) (lf 1335429) (lf 1335429)) (node (lf 91880723694654925561987088) (lf 909817289648668694) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1144045712428351662) (lf 15301959780)) (node (node (lf 1302673) (lf 139653412798566) (lf 1302673) (lf 1302673)) (node (lf 9445602264933327044768) (lf 1044946174962630730) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 3260681) (lf 1144008871808172072)) (node (node (lf 87971199090824) (lf 828759097586614280) (lf 87971199090824) (lf 87971199090824)) (node (lf 12396576851988690042896) (lf 8781560002974881234992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522881) (lf 5637619764)) (node (node (lf 26940786663433) (lf 7453340366678639755276) (lf 26940786663433) (lf 26940786663433)) (lf 1876069) (lf 83571944144920) (lf 688186))) (node (node (node (lf 1220741) (lf 126450683035732) (lf 1220741) (lf 1220741)) (node (lf 1387172460461588500) (lf 111056580591638) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 66528440295513) (lf 9150359763266782461976)) (node (node (lf 3288473609) (lf 720657313366704136) (lf 3288473609) (lf 3288473609)) (node (lf 57729796874311) (lf 7453277329477995986980) (lf 57729796874311) (lf 57729796874311)) (lf 3293463) (lf 6040485928)) (node (node (lf 12819112095) (lf 1044909887320539144) (lf 12819112095) (lf 12819112095)) (node (lf 53332287332377) (lf 1044939574134636606) (lf 53332287332377) (lf 53332287332377)) (lf 3391835) (lf 109957203165236)) (node (node (lf 94569476931722) (lf 693635712381304852) (lf 94569476931722) (lf 94569476931722)) (lf 131407277777063) (lf 1116987274916986924) (lf 9150503900445091135552))) (node (node (node (lf 110511187370117) (lf 16643981396) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953559213) (lf 855768597501820954) (lf 12953559213) (lf 12953559213)) (lf 2105581) (lf 1143997876692008984)) (node (node (lf 1812127763) (lf 909801896485765128) (lf 1812127763) (lf 1812127763)) (node (lf 113263389532298) (lf 792724799788285990) (lf 113263389532298) (lf 113263389532298)) (lf 3227943) (lf 94565113954348)) (node (node (lf 3422871587) (lf 7010429357724455305228) (lf 3422871587) (lf 3422871587)) (lf 6510321749) (lf 3457387) (lf 123151745499188)) (node (node (lf 130303739076749) (lf 7453232284685629177876) (lf 130303739076749) (lf 130303739076749)) (lf 13282196222757367775272) (lf 126453166161978) (lf 136352327729216))) (node (node (node (lf 5167751181) (lf 1026943867457142880) (lf 5167751181) (lf 5167751181)) (node (lf 1581121) (lf 1044926383753330726) (lf 1581121) (lf 1581121)) (lf 17249067201) (lf 83569997987864)) (node (node (lf 10256524826167014998022) (lf 6125057697579801018376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1695823) (lf 7453340383171314171946) (lf 1695823) (lf 1695823)) (lf 3391797) (lf 1008900880974118956)) (node (node (lf 125355869642914) (lf 7453223273088327909388) (lf 125355869642914) (lf 125355869642914)) (lf 1843297) (lf 3391869) (lf 868404)) (node (node (lf 7449468967) (lf 909808494495481876) (lf 7449468967) (lf 7449468967)) (lf 7315742765) (lf 13691347020) (lf 9150593976835685220424))))) (node (node (node (node (node (lf 286725) (lf 136352864600136) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 909811792090447894) (lf 11745452199) (lf 11745452199)) (lf 15906676909) (lf 1138772)) (node (node (lf 7527046280383705464964) (lf 1144037459111002208) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691389089) (lf 96767761383472) (lf 106115691389089) (lf 106115691389089)) (lf 3195139) (lf 9150593950447406153752)) (node (node (lf 13745439023113) (lf 738665111585325064) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449731143) (lf 1044928579018358826) (lf 7449731143) (lf 7449731143)) (lf 3359035) (lf 1008900881645305900)) (node (node (lf 88859811084653856798556166) (lf 7674593209172499939340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1585320401323098192) (lf 3539325) (lf 12885426234))) (node (node (node (lf 1409359877) (lf 8412724216084984234060) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766673) (lf 909823886718533654) (lf 106114751766673) (lf 106114751766673)) (lf 1007667) (lf 16644104312)) (node (node (lf 1695883) (lf 666609718919331852) (lf 1695883) (lf 1695883)) (node (lf 15369609349) (lf 6494001601647080685604) (lf 15369609349) (lf 15369609349)) (lf 3244301) (lf 426024)) (node (node (lf 6107160603) (lf 8560081958509419560968) (lf 6107160603) (lf 6107160603)) (node (lf 114912724066449) (lf 114361557975110) (lf 114912724066449) (lf 114912724066449)) (lf 3260743) (lf 900825483422728244)) (node (node (lf 57727112224777) (lf 1044912086343794700) (lf 57727112224777) (lf 57727112224777)) (lf 13134604257418382426148) (lf 1143997877296545816) (lf 139646433181754))) (node (node (node (lf 319495) (lf 1035951066443415636) (lf 319495) (lf 319495)) (node (lf 12752191654) (lf 909815095994433562) (lf 12752191654) (lf 12752191654)) (lf 141303956185273) (lf 1008889885857579032)) (node (node (lf 11879456909) (lf 666607516339306504) (lf 11879456909) (lf 11879456909)) (node (lf 57730333810761) (lf 855774093852000292) (lf 57730333810761) (lf 57730333810761)) (lf 3522841) (lf 737320)) (node (node (lf 123705863905425) (lf 8560226073697495678984) (lf 123705863905425) (lf 123705863905425)) (node (lf 53332287234073) (lf 8560226109981379395658) (lf 53332287234073) (lf 53332287234073)) (lf 3408225) (lf 112155823800372)) (node (node (lf 24741897609229) (lf 87970862907412) (lf 24741897609229) (lf 24741897609229)) (lf 1908841) (lf 123154631229492) (lf 1116998268757901376))) (node (node (node (lf 900803497552822404) (lf 123152416637018) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 69823350956079) (lf 8560199061995336056858) (lf 69823350956079) (lf 69823350956079)) (lf 140753327849660) (lf 109961363914776)) (node (node (lf 46732801155093) (lf 7453178234893030866952) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535388921869) (lf 91265371258918) (lf 44535388921869) (lf 44535388921869)) (lf 3457321) (lf 7527172396562072010796)) (node (node (lf 93469629776035) (lf 8559955859918876213260) (lf 93469629776035) (lf 93469629776035)) (lf 761933) (lf 3424627) (lf 1026943867054456884)) (node (node (lf 8707709974640019669132) (lf 7453277320681902964756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136355080093924) (lf 105562176651328) (lf 112163608428616)))) (node (node (node (node (lf 548875) (lf 1008918473160163404) (lf 548875) (lf 548875)) (node (lf 16040452263) (lf 10737991702) (lf 16040452263) (lf 16040452263)) (lf 13503516619794991923246) (lf 123154631229530)) (node (node (lf 253969) (lf 126459138850916) (lf 253969) (lf 253969)) (node (lf 106115288670369) (lf 127555698163816) (lf 106115288670369) (lf 106115288670369)) (lf 3350935) (lf 10201415704)) (node (node (lf 1261056275853262868) (lf 747672309632122888) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1695947) (lf 909823886718713904) (lf 1695947) (lf 1695947)) (lf 3244351) (lf 126455380754476)) (node (node (lf 127005338427555) (lf 8560054939110678544396) (lf 127005338427555) (lf 127005338427555)) (lf 17248821409) (lf 3539327) (lf 13422362682))) (node (node (node (lf 10000343173) (lf 9371981929517390020684) (lf 10000343173) (lf 10000343173)) (node (lf 105564995960976) (lf 127555697704982) (lf 105564995960976) (lf 105564995960976)) (lf 958565) (lf 83566776352792)) (node (node (lf 1433759) (lf 792723702625468452) (lf 1433759) (lf 1433759)) (node (lf 56629748359235) (lf 8560036937906308562980) (lf 56629748359235) (lf 56629748359235)) (lf 3293455) (lf 1008911876090232872)) (node (node (lf 1812111373) (lf 936849886690279432) (lf 1812111373) (lf 1812111373)) (node (lf 1008921229322158224) (lf 111063023157322) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244369) (lf 1008911876090232884)) (node (node (lf 58827831877675) (lf 87970862514196) (lf 58827831877675) (lf 58827831877675)) (lf 15906676901) (lf 126452897726504) (lf 1117019159478976570))) (node (node (node (lf 1122313) (lf 1144037459110920276) (lf 1122313) (lf 1122313)) (node (lf 16711622809) (lf 7453250302382673575962) (lf 16711622809) (lf 16711622809)) (lf 1040507) (lf 1116976278525083672)) (node (node (lf 14026940553) (lf 8559955857719852957704) (lf 14026940553) (lf 14026940553)) (node (lf 15638077641) (lf 7674755351953225105444) (lf 15638077641) (lf 15638077641)) (lf 3490077) (lf 15435874344)) (node (node (lf 1008911880453079192) (lf 666609712141336588) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1558312547454246938) (lf 3539297) (lf 6040485940)) (node (node (lf 103915728511147) (lf 1071944682177413140) (lf 103915728511147) (lf 103915728511147)) (lf 66527500754985) (lf 1138740) (lf 1144019866924826688))) (node (node (node (lf 352267) (lf 15301640282) (lf 352267) (lf 352267)) (node (lf 12953575599) (lf 792723705108496420) (lf 12953575599) (lf 12953575599)) (lf 1720444884832141374) (lf 83568924196888)) (node (node (lf 83418980840614172431630340) (lf 747685508200841224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 114912724082829) (lf 8560199068592405823526) (lf 114912724082829) (lf 114912724082829)) (lf 3309867) (lf 109962706092076)) (node (node (lf 55528894308389) (lf 1044912086343401484) (lf 55528894308389) (lf 55528894308389)) (lf 2089185) (lf 3424633) (lf 1144037459110920244)) (node (node (lf 3288719399) (lf 7453340371076686266388) (lf 3288719399) (lf 3288719399)) (lf 59930564976683) (lf 109960223162440) (lf 13422461000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690896460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 127554087092246) (lf 35737416605737) (lf 35737416605737)) (lf 139654017630382) (lf 15033491552)) (node (node (lf 81605370723245044590002182) (lf 15435907174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9445602264933595545776) (lf 127554087092294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3178761) (lf 94565113888808)) (node (node (lf 101715094446217) (lf 8560036922513145774088) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535523156041) (lf 7674755358550294872112) (lf 44535523156041) (lf 44535523156041)) (lf 3440961) (lf 136350985551916)) (node (node (lf 26940786663461) (lf 792710506137124876) (lf 26940786663461) (lf 26940786663461)) (lf 6913040483) (lf 83571943833624) (lf 6040485946))) (node (node (node (lf 11074117765) (lf 139651667968076) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 5906153494) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 8121147495) (lf 774702704428941336)) (node (node (lf 1140957193) (lf 7453115184498247565320) (lf 1140957193) (lf 1140957193)) (node (lf 12027736546106338197510) (lf 8560054952304818077732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3211543) (lf 1008918473160097832)) (node (node (lf 2080595991) (lf 909801896486158344) (lf 2080595991) (lf 2080595991)) (node (lf 1531287651155091476) (lf 1044939574134489150) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3490133) (lf 1116998268757737524)) (node (node (lf 783720904639398026) (lf 81369766215700) (lf 783720904639398026) (lf 783720904639398026)) (lf 61029942616103) (lf 136348502523944) (lf 17046683706))) (node (node (node (lf 79791760605864921497911300) (lf 1144040757645852756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909034) (lf 101165405241370) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1007725) (lf 1026904284635545624)) (node (node (lf 7674638256168252833928) (lf 792708304429301768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127557309112456) (lf 7453250308979743342630) (lf 127557309112456) (lf 127557309112456)) (lf 3309861) (lf 17046683688)) (node (node (lf 2617548835) (lf 6272559594774731063308) (lf 2617548835) (lf 2617548835)) (lf 6241869909) (lf 3506533) (lf 688180)) (node (node (lf 103915728511117) (lf 7674584206371291693076) (lf 103915728511117) (lf 103915728511117)) (lf 57731139051561) (lf 105562444922938) (lf 9371981922920320254016))) (node (node (node (lf 1400971) (lf 16643981402) (lf 1400971) (lf 1400971)) (node (lf 17114325167) (lf 91270203097126) (lf 17114325167) (lf 17114325167)) (lf 140754603065534) (lf 10201235480)) (node (node (lf 10201768068) (lf 909815094786473992) (lf 10201768068) (lf 10201768068)) (node (lf 130306155323533) (lf 792726998811541546) (lf 130306155323533) (lf 130306155323533)) (lf 3244337) (lf 8265060173910305767468)) (node (node (lf 125905692565667) (lf 87970326036492) (lf 125905692565667) (lf 125905692565667)) (lf 2089167) (lf 3187075) (lf 15435874356)) (node (node (lf 4228243499) (lf 81369766608916) (lf 4228243499) (lf 4228243499)) (lf 1941613) (lf 112159514902604) (lf 13422510152)))) (node (node (node (node (lf 1335431) (lf 112157300310092) (lf 1335431) (lf 1335431)) (node (lf 11215841098488869093392) (lf 792724797103849494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1007735) (lf 15436144742)) (node (node (lf 1433745) (lf 16643981418) (lf 1433745) (lf 1433745)) (node (lf 9445602263833815416992) (lf 114359947427920) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3293449) (lf 105557411659816)) (node (node (lf 101165808427156) (lf 792708305905909768) (lf 101165808427156) (lf 101165808427156)) (node (lf 12396644407632502259728) (lf 936845485422542896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3547567) (lf 123151745237044)) (node (node (lf 57727649128487) (lf 7674701295563557027852) (lf 57727649128487) (lf 57727649128487)) (lf 59930430971941) (lf 1008889888475185176) (lf 139646433132602))) (node (node (node (lf 1351813) (lf 7114276948) (lf 1351813) (lf 1351813)) (node (lf 12819308711) (lf 114355115524118) (lf 12819308711) (lf 12819308711)) (lf 13872496543863466164312) (lf 83566776451096)) (node (node (lf 5435957257) (lf 6051198663690790535176) (lf 5435957257) (lf 5435957257)) (node (lf 44535120453641) (lf 792723700276658212) (lf 44535120453641) (lf 44535120453641)) (lf 3326231) (lf 123151745450024)) (node (node (lf 1319071) (lf 7674755336560062316552) (lf 1319071) (lf 1319071)) (node (lf 66526426865737) (lf 1044946171204288582) (lf 66526426865737) (lf 66526426865737)) (lf 3440987) (lf 1008916274136809524)) (node (node (lf 95668988559498) (lf 8559982885914686996500) (lf 95668988559498) (lf 95668988559498)) (lf 15973810407) (lf 9060384820) (lf 105559156752448))) (node (node (node (lf 110511187435657) (lf 17046683732) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564735) (lf 909811792090808346) (lf 1564735) (lf 1564735)) (lf 2105533) (lf 864774696976515096)) (node (node (lf 1220629) (lf 936823494652641288) (lf 1220629) (lf 1220629)) (node (lf 13691871370) (lf 8560081975002093977638) (lf 13691871370) (lf 13691871370)) (lf 3260711) (lf 11543150636)) (node (node (lf 6644097059) (lf 666609715362562060) (lf 6644097059) (lf 6644097059)) (lf 6510321741) (lf 3285391) (lf 126450683035700)) (node (node (lf 6936768500368374268044) (lf 7674593213570546450452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 136904835916005) (lf 1138746) (lf 139650862661696))) (node (node (node (lf 81000834017446539126980612) (lf 125359358771296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028272) (lf 909820593955225642) (lf 175926223028272) (lf 175926223028272)) (lf 17249018081) (lf 10201284632)) (node (node (lf 1252013892092182534) (lf 6493992579054663139336) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5436465227) (lf 1044928579018211370) (lf 5436465227) (lf 5436465227)) (lf 3424565) (lf 94565114216492)) (node (node (lf 1026915284114751620) (lf 7674584201973245181964) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1585320401323098192) (lf 3416479) (lf 16643981364)) (node (node (lf 11879702699) (lf 936830092259754004) (lf 11879702699) (lf 11879702699)) (lf 7315693645) (lf 9060434004) (lf 9371954905720602493000))))) (node (node (node (node (node (lf 548869) (lf 139651399532616) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 84668301131798) (lf 12819226795) (lf 12819226795)) (lf 15906480301) (lf 136348502523988)) (node (node (lf 918828891648401546) (lf 136354475212896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106115691323553) (lf 12349341766) (lf 106115691323553) (lf 106115691323553)) (lf 3227907) (lf 125354526933016)) (node (node (lf 48929945346069) (lf 8560027915313891016712) (lf 48929945346069) (lf 48929945346069)) (node (lf 14027448523) (lf 909828291610361904) (lf 14027448523) (lf 14027448523)) (lf 3391803) (lf 9150593961442522431532)) (node (node (lf 10847144907794660253702) (lf 7453250294686092181516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 15101304993) (lf 3359103) (lf 1116998268757737530))) (node (node (node (lf 2483101701) (lf 1008918473831350348) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 96762929217558) (lf 864788446912544912) (lf 864788446912544912)) (lf 811059) (lf 16644137080)) (node (node (lf 1302663) (lf 1044912087619141644) (lf 1302663) (lf 1302663)) (node (lf 13691846788) (lf 747687702794911780) (lf 13691846788) (lf 13691846788)) (lf 3162383) (lf 136347495333928)) (node (node (lf 6107389979) (lf 8781442887394336833544) (lf 6107389979) (lf 6107389979)) (node (lf 123709085524113) (lf 12348751942) (lf 123709085524113) (lf 123709085524113)) (lf 3293511) (lf 918839882200645684)) (node (node (lf 57727649128457) (lf 7674755338759085572108) (lf 57727649128457) (lf 57727649128457)) (lf 13134604257418583777316) (lf 105562176487464) (lf 15033172026))) (node (node (node (lf 581639) (lf 123152416637012) (lf 581639) (lf 581639)) (node (lf 1556646) (lf 87971265708058) (lf 1556646) (lf 1556646)) (lf 17181909224) (lf 1026904284635496472)) (node (node (lf 14026940557) (lf 7453151213295266594824) (lf 14026940557) (lf 14026940557)) (node (lf 48933703852041) (lf 7453340379872779288612) (lf 48933703852041) (lf 48933703852041)) (lf 3375389) (lf 15033172008)) (node (node (lf 123708011454617) (lf 8781587002582412951560) (lf 123708011454617) (lf 123708011454617)) (node (lf 66526963769369) (lf 1044949469739286608) (lf 66526963769369) (lf 66526963769369)) (lf 3440993) (lf 1026932871938015284)) (node (node (lf 26941055082509) (lf 909815095591780372) (lf 26941055082509) (lf 26941055082509)) (lf 66527500755045) (lf 126453166161972) (lf 1144019866924777536))) (node (node (node (lf 900803498022609030) (lf 15033172058) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 69823350956063) (lf 936833390794637338) (lf 69823350956063) (lf 69823350956063)) (lf 2089087) (lf 9150485864056349065240)) (node (node (lf 3556941829) (lf 7674539163777948139528) (lf 3556941829) (lf 3556941829)) (node (lf 59928551710733) (lf 1044926379994955814) (lf 59928551710733) (lf 59928551710733)) (lf 3162411) (lf 900814489111822380)) (node (node (lf 1351717) (lf 8781316788803793485836) (lf 1351717) (lf 1351717)) (lf 15101305037) (lf 3252619) (lf 1035951066443415604)) (node (node (lf 8707709976289488437388) (lf 792714904183635988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 136355080093896) (lf 105562445135936) (lf 109957203263560)))) (node (node (node (node (lf 286739) (lf 1026932871938080844) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 111061412429846) (lf 16040583343) (lf 16040583343)) (lf 13503584176538181550126) (lf 126453166162010)) (node (node (lf 385041) (lf 15301689444) (lf 385041) (lf 385041)) (node (lf 141300197695665) (lf 909831589071503422) (lf 141300197695665) (lf 141300197695665)) (lf 3449251) (lf 1143997876692402200)) (node (node (lf 1261056275853246472) (lf 7453232278088559411208) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16040714443) (lf 936845484885590064) (lf 16040714443) (lf 16040714443)) (lf 3350935) (lf 9371981911925203976236)) (node (node (lf 15503515811) (lf 828759097855049740) (lf 15503515811) (lf 15503515811)) (lf 123709890896033) (lf 83571943604235) (lf 112157300195386))) (node (node (node (lf 11074084997) (lf 13691076684) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944592) (lf 104459510726678) (lf 105564995944592) (lf 105564995944592)) (lf 958549) (lf 10200875032)) (node (node (lf 1695919) (lf 5460866824533992112136) (lf 1695919) (lf 1695919)) (node (lf 12027628456416746422278) (lf 765702101304426532) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3326223) (lf 12885426216)) (node (node (lf 156136825372692) (lf 101164197281800) (lf 156136825372692) (lf 156136825372692)) (node (lf 1531287651155116117) (lf 1044946176573243466) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3375445) (lf 1035933474257109044)) (node (node (lf 90067113590792198824411146) (lf 747678904554274836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 129757943210148) (lf 9329000488) (lf 868410))) (node (node (node (lf 40134926082057) (lf 125351439925332) (lf 40134926082057) (lf 40134926082057)) (node (lf 136902151184537) (lf 792718201510559770) (lf 136902151184537) (lf 136902151184537)) (lf 1007723) (lf 1143997876691959832)) (node (node (lf 11879587985) (lf 87970057207816) (lf 11879587985) (lf 11879587985)) (node (lf 14027399305) (lf 936838888352776228) (lf 14027399305) (lf 14027399305)) (lf 3522845) (lf 1144040757645852712)) (node (node (lf 1008911880453079184) (lf 720657313635139596) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12765696388745191309338) (lf 3391845) (lf 123151745450036)) (node (node (lf 103915460059277) (lf 6125057704176870785044) (lf 103915460059277) (lf 103915460059277)) (lf 57731273269289) (lf 136348502523956) (lf 125357211287616))) (node (node (node (lf 614411) (lf 15435874394) (lf 614411) (lf 614411)) (node (lf 17114341567) (lf 909817295420342308) (lf 17114341567) (lf 17114341567)) (lf 1720444884832075838) (lf 1008889885857841176)) (node (node (lf 10201768068) (lf 792721504474628104) (lf 10201768068) (lf 10201768068)) (node (lf 13758980237) (lf 936839987864404006) (lf 13758980237) (lf 13758980237)) (lf 3457325) (lf 9150485875051465343020)) (node (node (lf 55528894341157) (lf 7453178237092054122508) (lf 55528894341157) (lf 55528894341157)) (lf 1843359) (lf 3449251) (lf 15301640244)) (node (node (lf 4228259887) (lf 855765298966937620) (lf 4228259887) (lf 4228259887)) (lf 61030076604459) (lf 1008916276754251848) (lf 1117002666804412488)))) (node (node (node (node (lf 1106053) (lf 1117004865827668044) (lf 1106053) (lf 1106053)) (node (lf 26941055115281) (lf 792723697592205334) (lf 26941055115281) (lf 26941055115281)) (lf 131407076245678) (lf 1117015861950873696)) (node (node (lf 1187979) (lf 1144040757645885542) (lf 1187979) (lf 1187979)) (node (lf 9445602264933595545760) (lf 936859783905542218) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 3211529) (lf 11543085096)) (node (node (lf 101715631349897) (lf 6494019600652427411464) (lf 101715631349897) (lf 101715631349897)) (node (lf 53331750395977) (lf 909823887658270768) (lf 53331750395977) (lf 53331750395977)) (lf 3473729) (lf 139649520484396)) (node (node (lf 22542605918217) (lf 8560081960708442816524) (lf 22542605918217) (lf 22542605918217)) (lf 7181475939) (lf 900803497418096664) (lf 123151745450042))) (node (node (node (lf 1155205) (lf 123151745499220) (lf 1155205) (lf 1155205)) (node (lf 1387172460461703188) (lf 127550328717334) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 8523800679) (lf 8264916047727113371672)) (node (node (lf 3288473613) (lf 7674476113383164837896) (lf 3288473613) (lf 3288473613)) (node (lf 1646665) (lf 828759099465662500) (lf 1646665) (lf 1646665)) (lf 3227927) (lf 13690830888)) (node (node (lf 4228112411) (lf 936823494653034504) (lf 4228112411) (lf 4228112411)) (node (lf 53332287332425) (lf 7674755366246876266558) (lf 53332287332425) (lf 53332287332425)) (lf 3539285) (lf 1144019866924613684)) (node (node (lf 783720904639398026) (lf 1044916484389912596) (lf 783720904639398026) (lf 783720904639398026)) (lf 57731273252903) (lf 11543830572) (lf 918839882737614912))) (node (node (node (lf 79791760605869319544422404) (lf 868436) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11585104751532957909018) (lf 1044936278955327514) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 893021) (lf 83569997725720)) (node (node (lf 1543675923) (lf 101164196741128) (lf 1543675923) (lf 1543675923)) (node (lf 58829979623499) (lf 792724798580326438) (lf 58829979623499) (lf 58829979623499)) (lf 3162407) (lf 918828887084269612)) (node (node (lf 2885984291) (lf 6493920523659648335884) (lf 2885984291) (lf 2885984291)) (lf 6241869901) (lf 3309929) (lf 136347495596084)) (node (node (lf 130304007577741) (lf 738671708655091732) (lf 130304007577741) (lf 130304007577741)) (lf 66527500509225) (lf 9060384826) (lf 12885770304))) (node (node (node (lf 1663115) (lf 17046683738) (lf 1663115) (lf 1663115)) (node (lf 17114325151) (lf 909818394931970086) (lf 17114325151) (lf 17114325151)) (lf 17249067257) (lf 1116976278525345816)) (node (node (lf 1220740) (lf 936836692550746120) (lf 1220740) (lf 1220740)) (node (lf 14832738445) (lf 8560081977201117233194) (lf 14832738445) (lf 14832738445)) (lf 3309873) (lf 112161729380396)) (node (node (lf 125905692565637) (lf 909815095054909452) (lf 125905692565637) (lf 125905692565637)) (lf 2089119) (lf 3219847) (lf 1117019159478976564)) (node (node (lf 7449468971) (lf 1044916484390305812) (lf 7449468971) (lf 7449468971)) (lf 7315742821) (lf 1035940073810214988) (lf 1008916274808094792)))) (node (node (node (node (lf 1335435) (lf 13690945612) (lf 1335435) (lf 1335435)) (node (lf 11215908654132681342992) (lf 91264163037206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 974947) (lf 15436177510)) (node (node (lf 1695889) (lf 17046683754) (lf 1695889) (lf 1695889)) (node (lf 5033746499) (lf 127554087092312) (lf 5033746499) (lf 5033746499)) (lf 3326217) (lf 5637570600)) (node (node (lf 101165338624136) (lf 7453277314084833198088) (lf 101165338624136) (lf 101165338624136)) (node (lf 114912858317001) (lf 8781695110963702595632) (lf 114912858317001) (lf 114912858317001)) (lf 3162439) (lf 7114014772)) (node (node (lf 57727112241161) (lf 855760900920426508) (lf 57727112241161) (lf 57727112241161)) (lf 13134604257418583777378) (lf 10201653272) (lf 123151745499194))) (node (node (node (lf 1105927) (lf 737364) (lf 1105927) (lf 1105927)) (node (lf 12752191654) (lf 738678310154043418) (lf 12752191654) (lf 12752191654)) (lf 1693419988264583272) (lf 864774695634239512)) (node (node (lf 5436219409) (lf 6124985639985762959368) (lf 5436219409) (lf 5436219409)) (node (lf 57730333745223) (lf 8560081973902582349860) (lf 57730333745223) (lf 57730333745223)) (lf 3408153) (lf 688168)) (node (node (lf 12819095707) (lf 909801897425715208) (lf 12819095707) (lf 12819095707)) (node (lf 48933972287513) (lf 114355115524166) (lf 48933972287513) (lf 48933972287513)) (lf 3473755) (lf 13422362676)) (node (node (lf 1417261) (lf 738678309751390228) (lf 1417261) (lf 1417261)) (lf 130857454854310) (lf 9328820276) (lf 1035933474257272896))) (node (node (node (lf 684626317392527492) (lf 1144050653250650196) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35738356244527) (lf 1044919782925189146) (lf 35738356244527) (lf 35738356244527)) (lf 1941725) (lf 105563317338136)) (node (node (lf 5704425491) (lf 74772696449032) (lf 5704425491) (lf 5704425491)) (node (lf 13826089098) (lf 909828290939273254) (lf 13826089098) (lf 13826089098)) (lf 3309863) (lf 1116987273641361452)) (node (node (lf 11208532131) (lf 7453151215494289850380) (lf 11208532131) (lf 11208532131)) (lf 794717) (lf 3309935) (lf 737332)) (node (node (lf 8707709976289488486564) (lf 747678907909849108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128108608659657) (lf 136348502523962) (lf 918844280784126024))) (node (node (node (lf 112711552835717) (lf 126458870415456) (lf 112711552835717) (lf 112711552835717)) (node (lf 21475369022) (lf 93469226500138) (lf 21475369022) (lf 21475369022)) (lf 17249018049) (lf 1143997876692271128)) (node (node (lf 1252017190694215686) (lf 828752500516749320) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 5436465223) (lf 7674755355251759988778) (lf 5436465223) (lf 5436465223)) (lf 3473717) (lf 11543412780)) (node (node (lf 125355399856260) (lf 738667310608580620) (lf 125355399856260) (lf 125355399856260)) (lf 193520556802136) (lf 3441021) (lf 17046683700)) (node (node (lf 11879702695) (lf 8560226080294565445652) (lf 11879702695) (lf 11879702695)) (lf 7315693613) (lf 123154362794068) (lf 125357748158536))))) (node (node (node (node (node (lf 155659) (lf 9372062992111659581512) (lf 155659) (lf 155659)) (node (lf 16040452267) (lf 1044919782924828694) (lf 16040452267) (lf 16040452267)) (lf 1957999) (lf 139647037456468)) (node (node (lf 918828891447050372) (lf 139653010145376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115557171377) (lf 111063023747146) (lf 106115557171377) (lf 106115557171377)) (lf 3252619) (lf 126454038577176)) (node (node (lf 48929945346057) (lf 8781388844198808289288) (lf 48929945346057) (lf 48929945346057)) (node (lf 1712335) (lf 1044936280431722544) (lf 1712335) (lf 1712335)) (lf 3522875) (lf 125355869110316)) (node (node (lf 10847144907794593103878) (lf 7674611223571009454092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17248821457) (lf 3383707) (lf 109956800512058))) (node (node (node (lf 2483134469) (lf 125358016593996) (lf 2483134469) (lf 2483134469)) (node (lf 105564995961004) (lf 111063023042582) (lf 105564995961004) (lf 105564995961004)) (lf 13651140118578578866226) (lf 1144050654123114616)) (node (node (lf 1433735) (lf 87970863341588) (lf 1433735) (lf 1433735)) (node (lf 125358017413252) (lf 7453232293481722200100) (lf 125358017413252) (lf 125358017413252)) (lf 3244303) (lf 139646432870440)) (node (node (lf 1269898) (lf 101164197134344) (lf 1269898) (lf 1269898)) (node (lf 941365585509941392) (lf 127555697705030) (lf 941365585509941392) (lf 941365585509941392)) (lf 3342663) (lf 105558753935412)) (node (node (lf 10920940892388331913224) (lf 909804096448970764) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15906709733) (lf 9060384808) (lf 15301640250))) (node (node (node (lf 1122439) (lf 15033172052) (lf 1122439) (lf 1122439)) (node (lf 12953526425) (lf 7453223280784909303834) (lf 12953526425) (lf 12953526425)) (lf 17181909176) (lf 1035911484024455192)) (node (node (lf 10805715081) (lf 7674512142180183867400) (lf 10805715081) (lf 10805715081)) (node (lf 57729796874249) (lf 936838887815823396) (lf 57729796874249) (lf 57729796874249)) (lf 3391773) (lf 15301640232)) (node (node (lf 864779649745617040) (lf 1044909887320686600) (lf 864779649745617040) (lf 864779649745617040)) (lf 66526426767385) (lf 3490145) (lf 112157300195380)) (node (node (lf 11068532859376786292772) (lf 87970863054868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 57731273498665) (lf 425991) (lf 12885639232))) (node (node (node (lf 106507) (lf 1117015860944044122) (lf 106507) (lf 106507)) (node (lf 11732417495893935505438) (lf 1044919782925336602) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1720444884832141422) (lf 9371846792941266337816)) (node (node (lf 5704425477) (lf 693629115311538184) (lf 5704425477) (lf 5704425477)) (node (lf 59928820162573) (lf 7674755353052736733222) (lf 59928820162573) (lf 59928820162573)) (lf 3195179) (lf 8265042159511796252716)) (node (node (lf 29140078370853) (lf 76970511745036) (lf 29140078370853) (lf 29140078370853)) (lf 15034196172) (lf 3375481) (lf 15033172020)) (node (node (lf 1433647) (lf 909828289731313684) (lf 1433647) (lf 1433647)) (lf 136355080077512) (lf 1116998270033264704) (lf 1008916274136907848)))) (node (node (node (node (lf 548883) (lf 1035940071327039564) (lf 548883) (lf 548883)) (node (lf 8781505959783715651750) (lf 114359947362326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140203773452463) (lf 1138778)) (node (node (lf 647185) (lf 136354743648356) (lf 647185) (lf 647185)) (node (lf 141300197695649) (lf 111061412429894) (lf 141300197695649) (lf 141300197695649)) (lf 3514795) (lf 139648178307096)) (node (node (lf 88520954912905) (lf 7674593206973476683784) (lf 88520954912905) (lf 88520954912905)) (node (lf 1958095) (lf 96762929397808) (lf 1958095) (lf 1958095)) (lf 3375425) (lf 11543593004)) (node (node (lf 15503581351) (lf 792710504929165324) (lf 15503581351) (lf 15503581351)) (lf 141302345375905) (lf 9060024331) (lf 13690830906))) (node (node (node (lf 1122437) (lf 1117004865827848268) (lf 1122437) (lf 1122437)) (node (lf 3959857203) (lf 111055641034774) (lf 3959857203) (lf 3959857203)) (lf 958517) (lf 774702702281457688)) (node (node (lf 7600842271574581133446) (lf 720652915320127496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 98531217785703672605851654) (lf 7453250307880231714852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195157) (lf 13422362664)) (node (node (lf 156136825372684) (lf 7453340364479616499720) (lf 156136825372684) (lf 156136825372684)) (node (lf 12544308438262711230484) (lf 114361558040656) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3391829) (lf 105560230330420)) (node (node (lf 90068884478223274941366282) (lf 101165002047508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1892455) (lf 1105960) (lf 139646433312826))) (node (node (node (lf 79790579942186610048679940) (lf 15301640276) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136352328261784) (lf 7453277323980437848090) (lf 136352328261784) (lf 136352328261784)) (lf 1007707) (lf 900803493190123544)) (node (node (lf 14027071633) (lf 738665108095549448) (lf 14027071633) (lf 14027071633)) (node (lf 15638012041) (lf 1044925280483475492) (lf 15638012041) (lf 15638012041)) (lf 3195173) (lf 868392)) (node (node (lf 8265006124671624741008) (lf 6051198665889813790732) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1810525) (lf 3424613) (lf 125351037141044)) (node (node (lf 103915728511141) (lf 6493992585651732906004) (lf 103915728511141) (lf 103915728511141)) (lf 66527500738633) (lf 139646432870407) (lf 126456722931776))) (node (node (node (lf 1155211) (lf 136347495776346) (lf 1155211) (lf 1155211)) (node (lf 140200686117039) (lf 90170691616804) (lf 140200686117039) (lf 140200686117039)) (lf 17249067199) (lf 1026904284635758616)) (node (node (lf 10201768068) (lf 101165808287752) (lf 10201768068) (lf 10201768068)) (node (lf 15906513101) (lf 828759099868315690) (lf 15906513101) (lf 15906513101)) (lf 3178801) (lf 918828887621337132)) (node (node (lf 88255274378863047984037892) (lf 738678309214519308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114603727) (lf 3506553) (lf 1117018059967332404)) (node (node (lf 7449485359) (lf 909808493555925012) (lf 7449485359) (lf 7449485359)) (lf 109412288176133265261609034) (lf 13422878792) (lf 1144024264971288648)))) (node (node (node (node (lf 1138821) (lf 1144026463994544204) (lf 1138821) (lf 1138821)) (node (lf 35737416572945) (lf 90164651393046) (lf 35737416572945) (lf 35737416572945)) (lf 139654017433774) (lf 15301927012)) (node (node (lf 1187975) (lf 136354877866086) (lf 1187975) (lf 1187975)) (node (lf 9445602264933595480224) (lf 111061412544586) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3227913) (lf 1116987273641295912)) (node (node (lf 828750302635262088) (lf 7453250292487068925960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 53331750363153) (lf 8560199074089963962416) (lf 53331750363153) (lf 53331750363153)) (lf 3506497) (lf 105557411708980)) (node (node (lf 57727112241189) (lf 909828289194442764) (lf 57727112241189) (lf 57727112241189)) (lf 7181492323) (lf 83571944095768) (lf 7114227770))) (node (node (node (lf 11074183301) (lf 125351037190228) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 936859778536783894) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 2039929) (lf 94568200896536)) (node (node (lf 5435957261) (lf 630578720528236552) (lf 5435957261) (lf 5435957261)) (node (lf 48933703852103) (lf 792723699068698660) (lf 48933703852103) (lf 48933703852103)) (lf 3277079) (lf 1144026463994478632)) (node (node (lf 4228112407) (lf 74772696842248) (lf 4228112407) (lf 4228112407)) (node (lf 66526963769429) (lf 936853182003937342) (lf 66526963769429) (lf 66526963769429)) (lf 3359067) (lf 109956800512052)) (node (node (lf 95669055742090) (lf 7453178241490100633620) (lf 95669055742090) (lf 95669055742090)) (lf 61029808136231) (lf 11543863340) (lf 918839883140268096))) (node (node (node (lf 79791760605869320014209030) (lf 139646433312852) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11585104749883086422042) (lf 7453340374375221149722) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1711434936395595868) (lf 10201022488)) (node (node (lf 1812111379) (lf 74771488489480) (lf 1812111379) (lf 1812111379)) (node (lf 113263389532298) (lf 7453277330577507614758) (lf 113263389532298) (lf 113263389532298)) (lf 3211559) (lf 94563637559340)) (node (node (lf 2886000675) (lf 828743704692031500) (lf 2886000675) (lf 2886000675)) (lf 761947) (lf 3359083) (lf 139646433132596)) (node (node (lf 103915460010125) (lf 6494001592850987663380) (lf 103915460010125) (lf 103915460010125)) (lf 13282128667113555558440) (lf 9328869434) (lf 1116998268758081600))) (node (node (node (lf 1155085) (lf 1144050653250650202) (lf 1155085) (lf 1155085)) (node (lf 1144019871287591070) (lf 91270203244582) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17249067233) (lf 1143997876692221976)) (node (node (lf 10256524826167014998022) (lf 87970057748488) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8707854109071898132620) (lf 909828291207708714) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3375413) (lf 9150503889449974857772)) (node (node (lf 94569074278532) (lf 87970326183948) (lf 94569074278532) (lf 94569074278532)) (lf 139653010800798) (lf 3375485) (lf 1144040757645852724)) (node (node (lf 4228243495) (lf 7674755343157132083220) (lf 4228243495) (lf 4228243495)) (lf 7315742797) (lf 13691314252) (lf 123158724870216)))) (node (node (node (node (lf 89069703970948) (lf 1117004865827717196) (lf 89069703970948) (lf 89069703970948)) (node (lf 11215908654132681310224) (lf 909818389160312854) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 974899) (lf 1106026)) (node (node (lf 1302667) (lf 139654620758136) (lf 1302667) (lf 1302667)) (node (lf 15369609417) (lf 130852622024792) (lf 15369609417) (lf 15369609417)) (lf 3178765) (lf 6040223784)) (node (node (lf 101165808427144) (lf 7674638242969750470664) (lf 101165808427144) (lf 101165808427144)) (node (lf 123709085573321) (lf 909831590682116158) (lf 123709085573321) (lf 123709085573321)) (lf 3211591) (lf 475188)) (node (node (lf 26940786647049) (lf 936825693676290060) (lf 26940786647049) (lf 26940786647049)) (lf 107598678076773038304280612) (lf 10201686040) (lf 7114276922))) (node (node (node (lf 73735) (lf 136347495645268) (lf 73735) (lf 73735)) (node (lf 1556664) (lf 747685509408800794) (lf 1556664) (lf 1556664)) (lf 1693419988264583256) (lf 83568521281560)) (node (node (lf 9731940489) (lf 6493920521460625080328) (lf 9731940489) (lf 9731940489)) (node (lf 48933166964745) (lf 8781442902787499622436) (lf 48933166964745) (lf 48933166964745)) (lf 3424537) (lf 139646433132584)) (node (node (lf 1564831) (lf 8781559980984648679432) (lf 1564831) (lf 1564831)) (node (lf 66526426865689) (lf 1044949469739221062) (lf 66526426865689) (lf 66526426865689)) (lf 3539291) (lf 1117002666804314164)) (node (node (lf 26941055131685) (lf 747685509006147604) (lf 26941055131685) (lf 26941055131685)) (lf 15571148966) (lf 9328869428) (lf 105560230494272))) (node (node (node (lf 7379382255801213173892) (lf 1026943867054456922) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35738356244511) (lf 7674755346455666966554) (lf 35738356244511) (lf 35738356244511)) (lf 1941693) (lf 900803493995544600)) (node (node (lf 3556974613) (lf 720660611901636616) (lf 3556974613) (lf 3556974613)) (node (lf 1679437) (lf 7453340380972290916390) (lf 1679437) (lf 1679437)) (lf 3326247) (lf 8412580083304722071596)) (node (node (lf 11476967587) (lf 7674512144379207122956) (lf 11476967587) (lf 11476967587)) (lf 6241820749) (lf 3482023) (lf 136347495645236)) (node (node (lf 8707655931444491223180) (lf 7453250299084138692628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136904835915977) (lf 139646432919559) (lf 8265060189303468556360))) (node (node (node (lf 774698310208405636) (lf 9371981940512506298464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 21475369008) (lf 96767761236016) (lf 21475369008) (lf 21475369008)) (lf 17248821441) (lf 8486511163792654336024)) (node (node (lf 1252017190627065862) (lf 7453223270889304653832) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 7449747535) (lf 909820589123387434) (lf 7449747535) (lf 7449747535)) (lf 3506485) (lf 1116987273641623596)) (node (node (lf 125355869642884) (lf 8560027917512914272268) (lf 125355869642884) (lf 125355869642884)) (lf 193520556802128) (lf 3473789) (lf 1144050653250650164)) (node (node (lf 12819243183) (lf 1044916484390453268) (lf 12819243183) (lf 12819243183)) (lf 7315497005) (lf 123154631229524) (lf 126457259802696))))))
set_option maxRecDepth 524288 in
private def p17849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e422b45618afe115a242c57d08ad109e2b084268027121400944838906004a133c251026a07cc1334c1f8086307a5d7c0d900822eba621c0bf00522e9a5efc42f17bd2f3e09c8bce836b01cc0da41b380e606ca620c03b16b52d860678b60810f01bc043408380de020a16dc07505b506460248190837701cc0dd41b780e606da0dcc073037101960238064810301bc040407f80de01fa042c06f010901860238060824f01c40934bf980e62fe25b1c0cb16c530fe23b846289cb13940d74c3d918a04ac4594c3b85e20c9a24bc4970aca13cc10f44ed8abe13b25e3c9e716af02e45e342f385e62d5a61cc0c100de020403f81471872101412c81dc98730304037808100fe05240a3840503ae11fc1a84c378382265a61ac97502562712273c1af09ce15d4278821904f2051a4bcc1c1037e25e2619cb65163d2e365c6802d148d017601480bf008e0172618ca43173f00a45c6c047171a294207bc135008603da5c9c041173d2bfe06c813309bb02e402184dd178d142e0838ae889b3041c57f426983ee04d41288b9304d213642b2850a85332c140cc892885230a6422d8290985f04dc0064c2d83c630ae061822a985307f41144c2782ba05f25a6c073169930960608146895300a45b240938952024a611c02d16c9135626a807a984314742494c0b807e01b42448c0a983f07c45c94c1d80e607ec05742d980ea0b6260dc6cb0d9e10243694c19809207f40574c17813a02b41144c15861e30525f4c07317d2091260ac20b082d304e20487ac982309443d64c0f804201ea606cbcd09d1121e05c8301090d302e17d803f053a0aec15745298a520c62604c20d082d12b62568092890f0694160803f090d12962528092977b06f410d4b95972a060a5d5c25b04892e7601f8195004a013a26ecbab0925003601f8bbd0a8213740c0800d00062e725dec03f093612e45de4c07815608aa293c1bd044913ae2a084ea8a1b14342934c05850208aa26ac4d50125300e0398be898032fac13f4bff84760a5a07bc0d901ed06b603581ac97c310a45f04bfd842609fa5fdc26104f52fe60fd81ba8a0b15ec2824bf7875205f25fac0cd04552fce058822a97e3030c0e8822497df07f4115455b80de030c0e8855a97db05141c84beb8ad6144a5f4c161040606ea5f3c1d104512f9621e8be388ae15a42bd857889c7157c271443f88520cfc1a9843e891f123c2994be1886210f25cfcb9f09d114e62bd85388ad715b42b544ab8956024a297c57b0a5d13be217822f0469139627284ef04312f7e117823297bb03045c84bdb8612105a2c2c5870b0a2e0a5ecc309015d122e05f848a979710bc5e54bd7813a105a5e7c115179d2e3608a8b8c979708bc5e54bd5875205ea5e9c57309c90b7603a82dc97a3159426c4bcf8506031c0a34bcd8aca125a5e3c04303322f1a07cc04101f12f2e1198b8104a9140e2c38502977710bc11984fb087912865dd84a09793139c5ddcbbb0435017e015805e978f008c0274bc18aea1282248c42909222e0a5dbc06b0086055c5e081af09ae2ed62ba84e68a43010c5e044d5894a15cc24f448b80de2ed2244c5270126122c256448189aa13742408489092614945db44a7894e024a243c093094a129c2408487092614845dbcbb700a52f162b28520978713742a085249783055c0c14bbf88121a2a5dec04f000203da5b1c02d16c52eee2ba84f0977301d418280ae896b159425a44f5891213d25dbc005055d2e460378b90896315cc2584bb5805201fa5d9c16b0db52ec60208ba280bb040402e4b99973213525d7c13301ed2eb610482409757120425880f8975315cc26a4ba7808e017228ec5730a392e961428276974703645d0c093094e2e7e24384b501f1156e019807e896f12dc2ad84da973b03dc0278b9b89622e662b98492895f15d4257417f80e605fa5b5c07516d52e5e24484dc972b13740498489095505fe10281b682f305e400c817e9727055c0c04b91806201fa031c04700c52e3e0ff8b5896ab00bc5aa44918b0a12442bbc57708ad2e36063805c825301c40944b8b848e08fa5c0cb810a052e261ef8444887f0cbc299843f091f123c2b74b8786ba0df25c2c12502592e0e218846a89f715a427cc57b09f111f623e8249088d11ae225846a891b13ec13e848d0a252e062c384f696ff08d45b6c45716da13ea5bec429087d158e2b1842696f71324298c56d0a612de6067829a8983123c26045378b0e14da5bbc4c916eb15b427d41b3840a06ca0dac203036915162b5856d0a890b0e1618941057224da161c2c312860af449a44ef8ae613ba5b9c4791273096423142c385860adc49c405f808e031c087805e96e3156c25b4b6f814602a400f454f88ae153c5b6c56d0af92dae18582dc96d30c3c0574b6786ca0bda5b2c0c7008e045402e4151812e02940a6414b82a202640a54b63808e0b440304b6187120c1c1954b5f845602ac0a64b5d808e03240304b5b808e0b3c0304b59819a0a2c1154b57871e0e3423142d780ea0b5a5aac04701960b340304b5382760e24183837685af0ba418282d696a3115c13d85790af614425a7c355089e0b541fb834908ae14dc2c38576969b081c0db4b4b885210f41cf85690a9b15ec2a6435186ca118a192c35106950c7e18f8325015d2d262b38b478b0e161221dc4290875) (ReplayFast.packedGroup 6 0x64c14c8ac118822cb2041c0c1027206640ab8283021e020c10ac111028d043e141813903d2022c10a81af09d212d46128115021d020e14181990326316408a88ff118a236406b80831276030409c8c5500660bca041c13303320a0c09c8083127e083410cc47104ed020e02181e900d60bfc5d0405f8126055c02f80b90106086427389748433020c02f80930432033c26b80b902ae2744273c1c11791135e05c81e903be124c02780570042269416289a683bf055c0ef42198106017c05c809302ae07a412284d70432040408889970382008457542198272055c10c84e713a325a408389a689cf055c09c8219189a25a226bc08300be024c26b810109ca07044ae8aff12d113960ab81e9035e13a45e689ee89af091409c808300be024c0ab821912ba307c5cb849b16ae040c4b44219817207a403581c109cd020e10c805f01060c4e5068107152d020e10c805f0126316c5368033017207a4506813301b22a5c18981bd0106031426b8a948107283404184d705e22a5226bc0d902660b1460580568627055c189421980be02e4049815700d6091409c80c10432040426b89d117ba06f40a3827909c927464f38109165516065cc8c1e89af040462c4219827202e40ab81e90b0227440198c5509ae27dc5ee81bd043206bc13c84e9179a015c594c0c116560bcc1628b2893ef160426b8c51172e126c5e344d793a200cc06080b902ae07a40888c5109ae2e5c5da849b035e2d5c02b81bd13f20b1404182f113ed31460ab81e9030127be05c8b5700ae27e415f89ee93a3316c5608c5b0222274457f8a188b0304e462c815703d2160462889e698b702e40f481bf172531660608c5782720a0c0a34c5196ae30de24981df9752060202fc09302ae07a402f8c3718b2077c05a88b3132e055c0f48c2312f2314a0efc15703d2316c08080c703be313e0168ba6986f017c61b805d11e530de122813900be040402e85810643231446c81051279017e61b80b500be25d445983211846265a190c0b503b625e44cb81150c6d017e61b80bd0116024c0f4805f11e62a541908a6d189e148426d8b7118ae2832627cb6315320ed4547432182ae07a40df81af09d22a1c25a8c43022627146278a0c80bf02c4049805f064200cc6288c5d837a01fa628c2450126017c045815703d206bc27484b5021e24a2179c08105e60532087c1391872231406b810e8643055c0f488ff037e314a087c0f911b1017e1228139017a02c40148c5100be043c0408bcf02920c845944c5198a2024c0ab81e9035e13a425a808b188604544f38a27189f035c07c4c378126055c0f48c4f186e316662c8974986f055c0f48c3718b722cc62cc1c118a5315e06c80f8986f077c6118c3702ae07a4629c1af18a613a20efc15712f22f220edc1df08be076a627c09302ae313c4798bc918a306f42454c4f8126313c6284c55806603040eb807e98a3030462881bd037e23fc019807e98a72f440c04c5182ae2f260f48bc8989f024c2548a27189b307c25b8bae8127024c53a4c4b87520aa2606c2f1010108660f4806b043213942798003179a013a574c2c515d12e4e0aa802515d706bc606804e86272e4c0d7409383d209145758981038202d4626890d15ba024c0888c4a81270a0c4c08021007e04e40358a1f02662ba40838baf09662dc45e08499012601ec0288313028e033c5734c4d972a312e09589d8989307a40aa8bc9979206ba623c4570a3209f2575c2450272311c62489d915ba312c55380330952287c48681030172008c0d28baf15d62dc424c8051056a2ba41628ae707520bc41534c4b833e2b74254890c989330e456e4c47848a2b7409c8c39143e2764254890d0172040c0118b9b809e2e6c5d74c4588ea111a61cc1110b01303e0278c0b892612c407c4bcb89522b725dbc4d109d12e56063810f16bf00ac5d34587822615b22c1c32b05e60c9a2c0c031187115fe0cc88f28a1306c45da85088af712d407f457981b203fa272c1e909c9135603384d48aeb010c5ca448780da121a2b9c30118151206022848084d3010c134449188961242161c3c3058515b601b80ec8acb03345af456380ce303a2afc1f1176d15762288bca80a700fc029404f807e013a02ac03f00a9014601f805080af00fc02b43f1889a0fc21f7c44d07dd0d262278348874310ac1d043a388560e8a0c0c043030101ee033807a835f01ac0d742af808a0aba156c04505590ace02282b28563011415841878086061a0c1c04303050616021818481ff010407f40fb808203ea07ec04101f908de2178236846b10bc11a4239885e08e2198c42d06610cce2168332865f10b41974233885e08ca0d8c06b036110f6214843c88cf112c233425388a2094a1a6c44f06990d2e227834a864b113c192425788a2095a12ac45104a911062148440865b10b41964469889611a2236c44b08d90e9621583a4873b10ac1ce439f88560e7a2a4c56d0ac512fe2b684be8a3715ec2bc44c78af6131a009c565002513462b284d0894b15cc25245198a361462283c51b0a0d140628d8500899b146c26644c38a36130a2a3c5490a8d14ce2a485328997152426545598abe15622a8c55f0aa1109e2c384268aaf161c2ab45418a8215722aac5410aa9134e2a084d2890715d424144cf8aea133a22bc58308ad15f62c084568af3)) (q (ReplayFast.packedGroup 6 0xe3c0ab808d1302055c044cbdd037a314a009c0d9030e00cc0448012844b156c5364089817602240d8ca95150e07fc14084ea811302c42bf401381b2061c1c78157011202340218033044a2a344e2825101ae008c0d884e9179a2f44009855b14da065402a852105562a3a112c187071e03640468033044a06544948990844b03640c38089011a0e3c019822513ce035c0118b1f02ae010c12881b109d22f345e8801300aa14841558b20844b023405d8225071b0a2c1c6422582ae2cd412881b109d212d44bc418781b20e3c0c388e3016230c44b680b714be290c5288c23022a019452382d10386296c53183b5032e157a0c3c0d9071e00cc2458187150e061c05889a5144d061e14081ff17e5043e1458c07028d03661c78033044a043c1228af701b213944ef40d981b20654557828103fe2fc44c2812b149503665258a2101b2061c4c244e5850229ec06682158272085206cca2101b204cc14081ff17e2139455744ab82a630dc5ce410f844a00cc48b8af71496043c4ef88b302562612112c38f0066055c0f888d9048a07fc11284ab12da0084528828109d62744028849317a62762275c0d1045512ae11281ff095606545238a5105022fc2255c22514a2030c0ff828117e2291c0ff81f10a4e2e4a112c1ff044a2a1c0668564844b12ac0998a0d050212ac0998581032a13ac0ff80cd044a06f40ab81f1035e13a45e6899689d713ac56088c5150d13ae14081ff17e22862255c1f102ae010c25584eb019a2a1a275c1ff04560a1454344ab8b0e0a040ff806b095613ac4ecc9e3035d161e4ec858693c706f411349d981a2033454a82fd151d16062c081f103be124c0278c4d004225a22c0c1ff0b02065461582810ab62b022c0c1f113b2124c0ab8bd3035e06f44f189eb0b02279a4f5c0c31721278e4ec849303e2055c5e981af037a030c0ff82810449276606181ff173a30ac1408be71581274652f82c514c126c60ca855b148d269e1438462932f25a4010805114720afc51749918ab62b12494c15704a206c427484b501ee156c50c45818046160246cc38f0066236449488e3019207fc4c8822a821f0324087499185022942494c9290192033447949299322161c4944991932215fc5438077021e30d24c8c9a703e2055c4d88969132e07fc1408990821f00ac08749b19362161c513806f008e07fc09f81f100d6010c05782f9174526c60998a0c934f26944b4802916ca289a4d2c28503fe07c40ab8991975e12cc1128bb5037a06ba46cc38f0916295c4718a43173e25b4501813711b22e544db48d983e2055c06a80f909662ed40d781c31719122e1c7848b11b207c40ab8981951a09440d884e9096a03dc50648d983e2055c09588d9130227ac0158c32930307c40ab8251036213a425a80f7172a26c2245c48b18222a32245c38f03e2055c46c838f03e2055c4c081f102ae122c01481bd035e13a425a8b65163e03dc51348d9925e09440d884e9096a03dc46c4981927e26624bcc0f7146d24fe12881b112d213a425a80f6871f29241c78981006604ac53a89d9019a2b741458111028e02ac5ac493b87120532133c27904cd247623c84728aff07fc2b2c28504550e3e53a84d7121a00cc56e8ad314920a2c1c68ae701760e3c5c78ade871f156c553815503e609440d884e9179a15fa1c6c0c30aca08b41c7838d03a623fe0ea84628aff156c553802500a215fc5748ae6918b0a140ff8bf08aff0ad4061828b045608b405681d30afd135e52484d7118a29d22c3c2810b0d23165ca89d9025626022c3c1ff0455135e5e58a7483b304fc0ec408382aa06bc5db816e806700cc582803301062bda049c30f012507661068b68810700cc0418a50812711c426b4033848a00cc0498ad71502293c4c88bcf123a02cc010812b13c6288c099858703b2041c58a4587822206542b68ab88b0708bc1294093812600cc1228583149625b45218157038202d45e788e303322f222c1c09300660914041898514f62f3c48b858309b228822c1cbcf122e066405a8a21030f00845cd40939492024c5694033848a161c0198ad7123a061c54045818b02013a26ecba9183d076606c8c0e830f293c0348af103e2055c26e8a2313c604cc06c8103004607646268195033a2ae458b8c55059615fc1848b0b16320edc07c84b7030d15fe060858283b307c40218b13017607640288493094a0bf458541d996260b1458a40338b0e09140198ad3122e07644ef84dd14f513966058b9c89bb04e461c41d99496035c51081330206137202fc1d903ae118a019c8c50b0e00cc060857f0066030402f44ad894a12b4249850d1275017e02f8a42806723142c3893f11fe0404462858700be238c5218c5b0222291c272803318b923fe462858711fe24fe0cc808311c524ee0298005055923fe122805f18ae290a462c0931491161e2c38c43022a2a022c3c5871167310c08a8a7a8a53129429445878052020c5b28a4289af083420c4299972e0602087c113174d020e049824500be064c0cc8083021e23cc5368a870b0e30d2087c19902ae07a426b8b950532043c0d788d909d215ee09980d90af5135e26b84e7932e04ac4f344d7979e30f2087c1c112f2308c4594083833606640c9808311e629b454c80bf1881020e09c80c1021e0a0c04182f38202051a087c0c10336) (ReplayFast.packedGroup 6 0x2a424e8c14f13a228261a083350c0927464d68047126d26b60a782b70572188c220856f0a8e1654300448989120aca47ec261170523d6052812891bf15a4469c4f9046522be4e884408b7722bc09588de891b1234277459586b20df20e8c011000607421d2c3fd074916460be83818806118a0a7c47d0b2a234c1c08591014a025c0a780a7148e06641158a828b23029404b814f002a164450881030b75234e2ca8381014a025c023847d029e23da468c0e31191170615d8a908b7703cc4e345958496290a1c0c5af08fa0e0418880a5012e01240238015003617040a785950b760b4c469816b07c205f44688a688b83011c1258151023d16ee2c985c1067216ea469c311008e0b4c1f0861691a305ac04b80a70456011c46888fb142a2ad4083824b0b3923460528097008e066447e824b029e23a2467c049008e242c552819f15a917b60248047056e0b1448543819486092c1c045eb8326065449045ab936e08ca2cac5eb0b290e061c0859c8b2b166c2ca83350b2d169605480a506ed0e0605285ed012e053c1c085a5149616ac023801511ea23344d6810501e628ba2d5c049020e2824507819d135a284a2d2ca470b4a2a6c54889ad153a288c1da819d0b55169602388f6870317b40528097029e011c00a801b02fa23444678a6f11ee01240ca85a90b4a0e042a58519175609f2467c0a5012e053c4688015003605f405380471496234c079822b149e22ec08288ce949f066408489ce91a7029c04b8047002a06540c980f30456234c08288be91a3005452380f311a1291e0248a76935b02a404b8a4691a301240238a4f11a204244d64a4f8092011c0838105117917b61248a428bd717ac19e83390bd917ae2fe83430bd5292e2d483390b4d29261db81930b55291e1f0832a948702a4052844708ea0dda2c5c5190b15248e0c98922947313e411a4a37814e025c11549f793de27da517c049008e27244df819d1171289e4cc84ee944b06642c84a2380920efa510c015003605f250fc0a9012e0caa50cc04904da090a240c4990a460aec156800500a1060e2408182941b07e40c14579826615e207fc13701fd122e24584408cdf0d5c1b0883c8a7b156429e46458c8a037c074866e8c8b1914070874e9407011c0a2811893ef165c074859293df038406f85ba803b01240c8801d015d24e623f893893d70e541ce49e7883e26724f1c4310875277e150801e810f00d404349b1885e26c21d2c169074927660a2829a93a315a427c84ee938b08d4280857116f917ce1b183570be526de2a884fc8c3316c41e8861893632db45ef49a586720cba4cec32f046a26662808534932f00740bb49918ac215441ce41e183c2028404a822a930b114428d493f88a224fa4c0c61907ea18824bcc9ed02562672247c48f065d25de0508095045112e625c84848a1314241964975825625da4b6c20302c206424b4c1fd125d24fe1fc81ab0aee140c129493b8a860df2497c15d032124a60688328827b04f40944917819a243609d80ae91e7031c62745858b0a159a471c961020e252a46cc10302122892462c0cf0182257a0d8c1b1056122ce0208ba08b0f00ec5fb45818076007a2bfc30307620aba250c4a100f508b61ac84a906f5089e116809b044d15f65ba85128acb1dec2afc6a307a21db22adc393073d149e1f084448a1700d417682a48a1314cc2be404387ea010a274c52f0659139e1d6803b054913965ba84ee89b3132c2be44d78a7612e6298832e896b10c45be4205840a09da254c5430a5e0cba24fc3530699122e5f5827c87e31324266856b071f115c20d8b7c871b15dc117850304ad0c865f1843a862708bc12b404380da01ac02142f397c62df2155c53b0ad62df2021c39507e100260218525178a2e5c25380090305099e03780c1015d089601a8080842b00dc0be41df819e24ea0e8c2af0363308402941878962127a014c0290101043e1d8840a81b300bc5ad4055826e03e2019c1bf1891004e009803300a9022611480ad064d0156510805509b2245a02aca7b15ee00bc5b240338066004c18980548067015400980331406041c53040338066004c04480d9019a301c06682f281b307c40ab82850516061c58f405d8156051a02ac0d911e600cc009805d0202015202eca4300ba30d206cc08903e2055c00981010066033406c8b9511c606c409d814681b30c84087810101b229420d8c285125e061e128850904cd043e087805d09cd043e08080d9819a043a046c50d0559022600984d7121a142c50f405581922d7a009c033071e036404680130112245c05d80b314f62bf44c28a4b00aa156c557405580aa06540a98af9144203de07b84b7030102260098a7b071e036405880130112261405b8afd036200cc2bf818683632bdc6118115155e01940cb82d11601061e0098a4b01b202341c78a2115f203dc25c8b970302054c5578c230485022600984a915ed004e06c808b011a0e3c0198157030e02cc0098a4312da26c40d88089136d06c64d88a0301aa307c25b80f8802703640c380b3011a02c41c78033002625d40d88999134a25a20d8c157127d015614281ff09d5004e06c818701760234058838f0066004c11282ab036200c4142813917ba08540ef81d303a22b04249802516520152112c195044a2f740e88ac1071a2b2a155c01301b2))) (q (q (ReplayFast.packedGroup 6 0xaec08180f7007a0b0c576807f140628dc58d80b9033207ac4b984ab159901fe15a80f700aa019c15d82bf007a24540ad807f01f20e4409e82f5163504f60248aed0206289207cc05505760afc1c3403d81ee056c033810300aa008c15f80d501b60124023803d027a04642c6836b0b2e168c2cc842d08960d4c196852d0a6e0d241a58301053a04cc07c84b30976120c28682b3086a056453b413d871203de02a80f700ce0afc0ad8103057601fc06d8047029e168408c89ad02a20124576828b163606642d940f7856a02a404b832b00ce015416082bb057e0ad4161837b00922bb42d385a880cf019c0d9805500ce0adc09e82c302b601fc15a891501ee07c423d83910092011c48780a9014e00541b585a7055224041ed8b590832247c524894483e3181407485cc81ef0ad402a8067056e011c09e8049121e0b0c0ad8105057a036c052833b06d6165c2d38607140624044ed8be10bc604a40a982630ae2239407b8519032609fa09ec15b00ce04f41c481b3829e17f419a833b0c2904f615a813d11ea011c2dd4067808e23dc0d9807f00aa056c023850b12820bf411681f1049a0354023803d1742019c03688b705da24f20f8c047014e02f40f8424d808e04cc47a88e6845b01240238911014e07ac0f8cb591241075613f83830a8e145a0d9c04711ee0404052809702920ad403f804711ee24540d9828f0512230c23141b3808e040447b814d814a025c0a3407f92560ad405480970656011c03f838911dd04f60548097187501fe495850b00aa0afc5444055829a015403f82b512860e2450f405580fe05340ad82f500aa236458782c505922c3458881f1131e02cc0248ad512e604ac1268ab7149a04f4255405580fe056c0a680b90bf6040c02a81b303e2166c0cc81eb12e612ac16341b3812e00540ea808080ab17ec06a8103014a01240d9822d054e0b245728b57092612c402a828316650a9e08180a507160a0e14181de836717ec08180b900460ad45b0859b03322d5c249849509622f042678973058e06cc4cf82c5134106ce0a980150366071416f816f07320a9a0d9c01b00f6293c0de81c10baa06cc55645fb8172008c15a8049002a006c50e8a3303320b1408482c91462013c51a8495178207c44b38a2f05be01ec0de81c517aa285a2eaca171586035402a450b871226b21c5c0b9009228cc5718b31033207ac61742f5851628da0eac2f1045901fe0ad8a8500fe29fc1c581d5012e005404041d593a2075417a89a6871702941c5407f82b6029403f838b8252170203fc15b029a036c505804914e62d5c24d84f503d6066405c8097002a2ef403f42ed812e00541768080827b07ac0fb813d161109364f888cf032a2ada0f8c097002a30320a6c04702b6249c49b804711ae0ad40528097002a04142ea833506760a9447881f106ca05340a4824d0c2907c646181f108c60a3c1c5815083e3011c05289d311c2011c46b8015054a0124485809700d204ac458850b05e201fc4998935039a074c17d891b03e202f45d845d5808e029447085fb024a1752478c04711e117f62fe83410c09274e02388d7014a04cc470c12911c1245600a89d283e307ac0f88914949f071403d4a4b8a5e0cc24d3ca37051b0a344d34a438a0208e24a3c43d09f608d2495c92b1287250c15f82bb165d250e59282c516450b0e0238a430586251c15b894294870afc5214947808e0b0c4a34a4385760b045a2452183e21482517c0a9012e0c9a504c195095527c61088199119d0e1e1c583871535276e2c28be093a70d94152492b808e249c49682b71255056e0ad801501e9274605380970451231e1a9832e918700541548401054916a62d48acc8bdb107c11a459b80922b8c2f68ae0858f2b241628ac6845b08b416282c7168108b659e82c9167d056e0ad8047118608b44f882c513e508b60ad89ad0712270a0adc15b05820afc4ff815b045a0ad42cd8a1f0576231c4b989d2918f01244ed85a9832a16a22cdc15b057e0aec4fd8389138d056e0ad8a09029d056e116804702b6166c15a8a1f118d166e02389d10231056e0ad8a090b360d1c30a4a09808e274445c415b808e23220acc15b02b2109a4e8c389118f232415b88c69247148c5e28b71094e001c07c422d86f208b218bc39507ea0e7a116c22d056a02a404b832b062d244e4918912862f0c5c0a7804714122502116c9d107860c5c51782bf045a0dee220856f0a8e0d741bd4a4183ee0032116ca2f057e27441168317056a053c05480970092006c1958aed14822b340ca85b294830ea410a4a2f829e282418b82b50152025c52049d1862e0ad4054809713a228bc1648a4186562cf2517c2b50152025c1958b3e93a30afc1608317056a02a404b832b168908b618b82b50152025c11689d105820cac4fe4a0f89f208e24e8c317056a02a404b89d0845b0c5c15a80a9012e08b44e8c32b13e108b618b82bf056a287c02489db0b4e274c0ca822c935b0ad450f45a7802a312a116c22d0b4d0c5e02389ad062e249c1628b2492e70ea451045c1948204ac4b9431793a20b1418b81010b82029404b81489417282c08189c2862f27444d68317056a0054507859d05520b1c1628b41075201240238a3315c627cc08c8ac901aa2e7424984b100aa2cc41418150942710c42334a0f93a20b144d6859d0222) (ReplayFast.packedGroup 6 0x28365e18184921f10ac4874a0b881e11ca501c0e909dd27c60678bd8932706d44c4cb7709dd25f61ab80e1065e2dec0da492d8402245a138c27104de02ba191c3230fa11fa61ea86ce8bf717ec3f48341108923de44d83f71061040e4f4892d020628a2444c1e503c608840dd4849805e018a3efc09b17ad1ede42487b706be1eea381c70306b20d7c3ef485d82e60eb22fec5fd0375071e0bb815d048106ae0d581c690930d4c1aa87b49043107c235427b84b609ea403c075003d1e563ca8af31326070c55d47958f2a06fc0e289888f2b25f40e08ab08f13098412a41b783f606da3c3c7870f120cec3ca4787866e1e1a2b9c4290ae51fee4e38a11020623da0d7c3ed035d166621785988fdb090411f820903211f46130827c8f0f0d043c347ab8136026413b473f804a065404146e58dce0cdc372472f8092029c41046ed8dda1c1419a86fe8cc3082c0c8465f8cc2197c1a287e68cc30cfc19b866084a32c0c59c825114cd119e233846d086a1eac13087d080cf10c4033431586b60c541c146658e7e19943f688488e5b1cb43974737900e1fec39b438d885e0e32403c80710ba0cd444447fb86760cdc3fd49eb807203ca4e9c13904ed2086052827704851a0e21e8be10d05205e410881693a31bac19e8636938b0f3c1e886ae935b10c443a48578896113442b49a787a21ab24d2c8710aed26862c58468903f11ec5c44815903e0d4c1aa8814903f20fc1af881e8b5716ac1cf499f866e1d4a2c2c4310b090c6605e831893330d14339498f93320cca4bcc87109ed16ee2dd888692eb0ce407184b8926724cc1fc83f50e0d25ce12584468a9f11342a74869889e1134380453d889e113443443238afa08d218ec31d06450fbe29e83ee92cf0f0c161439588560e524a2c3e105851fb61a187ec91eb00f42f744cf8852133a470c8e108ad21c629b834a8e8f092c224437b81c60dea37dc33f11e91bbe1a087ea8db31b641ff83f70df51b6640883f90ddd1b5636a87470db1218e00c82a4904b113c22688628e071f741ad87e6871f113443842f3871e14041198423083e0bca379c70307ee0fe43794703904a0ffc381473f8e7e19924a1c33706760cfc330483b90aa0fe437e47f9889e113441d47f78d8a0f543fb476981ee1d7239fc339067a1fe239bc84b06821fba341c4330eed09ee109827a8907120c39f8769066a1d52241c68309060d0439b46838e760cec3a646658d06199419a867492831a8c1ea873c927b0f2c3b944b7885212da3a3c3ff0e8d21be3eb87c9169e1ee2417c42f16fd20b6227844d10dd0e3e2b8838e8e2322741fc87148deb20b41fb83f90de91bde38883f707f21bda388c71107fe20ba49bc167046521c6225844f10e124d628d851104fd20b641683ff0e1d24ce44683fd0e1d166e2cd841b08462712495cb4b0ad2109446945ab883e16aa3fac1670fe9249e0b6816b0d2d219e1ae835710cd247e1ae83570eb1166e214859a919f06341e0432188520c823fac4310fe9166e4678485083e166a2d3cb7d02ca169a415c431086620aa407c83906aa203a40bc84106aa205a48dc3f707ea203248ac35706ba20d2487c3fd0a35153e2a789ea9217038c19749018a022402410c35306be2082480c41f046523d607185e291e3038432648ef866e1d92472c44b0862233a470c51917f912fe28984bf0219142621685088e5b1cb439a48df9486115a2acc5610ab20e5c20483ee8dab0fe41fb86d491bb0cdc46dc0e90bc5202e1b0835d06c6202a46cc3370bc7279c2f1472d88121cb2411c3f707ea208a46bc0e90665233e21782f2918700bc16948b787ea146a1cac44d072a0fd4458c54f073d1fd62d38b7c8e3b10a4215876e8c3f032c0304323864602ba231c47b08c518566008b7c8c0f03a427d45538a66154a27dc4ef09f62f82302c12514a517f60af83ac8bf70cdc19d87f48bdb0cdc19d87f68bc7123c5be45d591be11022c6c44b0b19173628d84850ad22dd42f6843c8b77102443e45b3881221422d4c4090ee5169e5078568855710c415545a381c210fa2a2c545088116162c28b7c8b372dd411a4599885210b43aa458d8a3615a45f0455d84c215722b9c44b0a3615a44f14563866a03a44e3452d87ea21ea285c3f5109d0e36228838c899f112c21882f2896f2f8c22044ab8c3e0fd430b449588a2113438e4483866a0cdc39f4481866e0ce432544138eda0fd43bc43f188520fc2208c0bb0901087e05e821e821f0c0c087438b817615ca1c3c027149d0dee1a989a485eb0fd44f5417b807605ea176c20116b10b1e0648c2883bf04ec0ef40b38166158a147c479051d0b0e23a8444857b11ec22342a9876e060a153c56b08790a3e136847285130f1c0b483fd0ab5074618682070829060e0e8818285070c3c09f847106ed098e01b80f4849b093444683fb105909361fb83f5104d08b64bc8a5883e325d452241c986ae19aa05fc4b701f900a605f802882f707241d4815f02f506d61ab8b84836705840da415b804602e40274159882202b4209413d829224e40a34055876e283201ec2b500aa00f409e82bf057628ec50f803d00aa04f415f82bb14760e24508413d808e237415b88db0366011c1c488cc81f3128c268816e81ef0d4c196407f86a613a2033c46716922df201ec15b00aa036c0248067057e)) (q (ReplayFast.packedGroup 6 0x27c18c805504cb253c0fcc15d0b0106c6205808b1159015620588ad0582009417c81b0802307e420588ad015a0be4008895b0582060a008c40b115a28340084043881622b40ce81a312a225a44a7400392b62544001894f0532259402280551159000e0f5831900862594186895d04ca253415b88ad143a14942868b97093a000a15fc30f12c90aa620688a1183100364a581370019043e181896103de02e415f82d712a601ac0078951021e0aa2007c961057e08ec4ac894b11c604dc00742d783de02e416b896d021e254216bc2bf0552150207ec96301fa25544a68309081a0adc06788ad05ae06644a8820b0772007216bc96101720c2416b831b12a6124c26e895104160f6218dc2b7115a124415f895a85af0adc456840d13e200f44ad88e300ae308450e82b185ae257207ec9630612034410082cb064e023c4ab80d109d60a342028228811f0c9c1b2832a8117238c4a5804b017e256c160808f011603f400882b100920ed44a843058636253205fc8ad1296238c05c895503fa25440ff8959033a08044b283b3011602fa008c40d01620c644af809f0172255436b8965015e256c1828011053a2572159c51d14390046160857e80130edc087800900220aca001c05300060602450c0cd12990b2616489608f3f066450b405592a2054c4ad805509be143418183b705622d54132895e8daf08045ec41af83ea06ba156c3af0dae25440fe822b04520964156840307c609244ab46d7875e0edc4b28557861e1556100841485db255c176894c8a8325b44a840bf817e0612162c2c512c10c6605d83188a57255c5ac894c85d30ba419344a7892612464718056817302e418cc3191299103609d894c88170adc4a643d9877210521ebc19b12a103f62918b7101f907ce03581f3094d0a660c9815303d60c344ae82650532287210dc955033e02f40f7896d043606fc4a9435b818e23144568265033e009415c429985321492168c2d100c90c6e145895686330adc45642b98176014a15bc02f16ca255a132c2b712c1087e4ac81371295066e11d8956821f066c0c9819912c6253c456804316c6257a021c045115a010c4ab4045817a07e40cc82bb055100364a588e30019002e36b800b008a087a005c00b008b06940d088ad12ae253c021cc231299002e36b83b1057207bc05e82fd008a2284451821b00160abc2928bc50aaa150429583d707b2043c206840b06320c6c1ad890f0aee16242ab8043094e09945c1400b83de02f436b821b07620ae417e804500160ac42928bc50aaa150429584a707b210342058319063609941ad84908daf0ec415c82fd09e619965e282b08cbf22b431cc2bf12c116c622685b08c6b199432f8943068e0d043364633834a067c567462f820e04244d5461d8f8603a439946198c6a18e2307c4d70ced17c62f880df01c21b5a2f8c63301d218ba2d8c44f08a21e7a2cfc06b147900c601880f4807300e407a42ad92da25a40f141d586ba0752007c8b31246003c15644d781d223c21a4c4d70691065e482819712e2167c482819712e223ea0cbc9050342068c0cb89088b3f066c47c4417805e0182051c0c900c9027e04f86190c1e028c20b862105aa16dc301807500de005c2e580f500f2270a20bc5f9053e17c2051c09f014617c4307844f0852028404a806f00e608ac0ed829f02ca17cc2fc862107ee12145ba85cb17be176a051c5f10b3e0f0c2d8829f0806096412380a301420eec20b847904da2dcc14a838506cd16c604f85b1079618722f8c5f114c6027a51ac07901d204c22f1c0e91469167e2cf85ca83e307c44e3459f813e167c301833f01c6178a531c3d50b61175e22784510bad0fbe16a83f707de0d2251ec1f31165270e074895c864708bc191496f92de28f409589bc92e306740d281a3154524d61ae84511269259e09589708b8317044e1409f92ce0f0c31280a3013e11141bb496792ce189252fc4010759296e22683f706c6146a518c3d114611e4e1ab83610f251e761ab835d0f39295e0f180c30101268613089a10fa1234e46984250741294e0288493096203ea528c0d501f5293e17e82b0846710941194a4d805e2e9a519c3fd14651f9e07487e685e30bc4112454f87ea153a524c843068a19c233fc337067e19fa521c337067e1a0251dc1430721244e489828e946b0d844174a3382da16aa518c16b0b5524b620183ac92270c3c49649059462244c4824a31946206640ca8abc94632aac0cf8ada846308c411a4a2f861e30224f8c073040e27c20c2c1f703090aa618182a894530c3c20a43d3885a0d8428d43c5878a0f4c36846a58d921a940b686969257059c0b4876e878b24ac36383c50d9524ae1e583d111150f4e44783c7112d0e1e1e9888e81f3009c0e280f9070d1c1614e8301055d15d65aa83908023002c008857488170fe420545ab8e0a10742d54705925610f237fc0e90bc70d842f14635945218d419b86328c731bfc38283390c7128a61a2833f0df111ee01d8806888b11ec2224a2587ee1ad209cc1391749287e0398203015d2876180829d05590bae18282eb05b1095612a8510942f02e40294a1196ee04b22c5c58b0fa10956282822f04a9109e228822f084d123e247843a88230bf4208421f83de087a48ac36112290e1e05a838690bb100c42e471d885e1c72491c0411245) (ReplayFast.packedGroup 6 0xb5e16b80e101be1d5216bc67501d2192a165c1a108790b2606f860e858b09643c142c18b1623f215fc21103b5061e0c38261057320843c441878c3a13bc399407b830e01ea15bc66104890ace32289c685631ef420487be855f1dac37f884a855b1ed437f8724855305ac2ae429d931205ea14cc0e90cb50a4e07480df0ca10a361328798846708cc3bc426581d21c7a119c0e90f2d087e44e83f51121086e34283f50d15086611281da840f25cc33941ff87ee1de20fdc2610b0907e63b6884f11b6223a0fbc3230f4d004e1ff83fb07ee004c17282e1130e266c45a898312f607dc39f41f386a60d220d5c3f9035507be1ae812e827307fc09c41eb8092287a062c0c505e1079e509846683a3096444441c7885e0bca0e2c353069507061b088dc837f030411241b183fa245a0d7c545170d06761ac850883370efc60a83ba83170d5c09289a4807f10b401f418581c2123a0c1c4290b190606074833082f703a41b0812c82df0e445aa811882c3049443a4157912e102444d415381d21f1209bc16702d21db2087c42d097104262148be4806f00dc0e3410382d603f6217856108ae154428080fc81ff0ff40b6854d09f203f6119839e81a71f0c4b9865a817f0d642178974817311c451740ad81be08e2048c5390695017604d805c811f023c07080e90c8d023e33880df0ea10236060808481171214210839c80d713640da404582d6011411c405780ae01ac476819514e101ae0cf819311d5015e53588e9033229a202ac02d00c5014e2108b4a808b26dc1d04037806e00b408e4033806626b201fc36101c212e2019c36b10c9007607080df0ea5004607080df0e95003e33f8a48801b01d4185890c8007000c4ca897f037e262a005c45908be0a4a004c103001226bc08488d48013041c08288c0800f01240fc400586c203a4513832e8007000c57a81c31579000e0e281c1156500064a68003019a255400081ed12b207ac1eb40018002256c00182fd00190006002895103360002002c40b115a238c0038003016200144aa800b04f2125c0038008801700144aa80010006026c20588ad081a2534462895b008a08644b240098006253446280b1081622b41628056800f000c20588ad033222844aa400192b2000c000895100160034035895302c201b44ae8003012e11ec4a780071296102c188800512aa034c0048493096203fa004c0090005002e0058003001b23144a6400b929604dc20588ad007e000c05884a50926025c04a8311000a255406981f9129e00261ad895a800b228400140019296256409b80030162102c456803f000a2904504819d0332253c4b1895501a2257c00484a51166124c00082c500a10026035817b12a5001620588e31159000e4ad800301220012001c00b12a2000c4af8009001a07ac20588ad033202e431c818280130edc1da80fd12c90016001895f001a002c4a8840b115a252c00283af0012259407e83c3013e0b04007895914460762007c199030a136c5d48b71092603fc000879e80130034005895103d602e40044005801a002c4a881eb017200144b2800986060022002c00312be0034005895103d6102c4568199017203f41da82c1090e25740e889530a422ea42534003801a002c4a881eb081622b40cc80b9081a011400182bb05fa25940c183af000a254c0398207015e252c008858f001d004609b809312b1003e01f84ac800b002c4a8815705fa102c45682bb001a002c4a881eb0332060426f8ba909261e7c002808c8017102c456800d0172002c0f3820b12ca080c4a9801112be256c17f806b001e255a008c00b0406254c1058965001a02e420588ad0022258c0d2801d129e00cc1f682b0803b057400580a100921602008c95b081622b4008800b04162594006810f12ad0046005820b040602b4006818b02de25944a9821107da00442c3894f03b606fc3494011881622b40cf8587129d002e024800d0172102c456803f081a002c4af8bb912ba01b44ad801106020a740d2819f01fa253c4ab8965125e08ec0f783af12b2252c09b84888023002c4af8049081a0c1c50f80af12a6027c07e801080170124006840d003a258c04f80af12b6002c15f401d801a102c456895b003a0ebc1dc896503de255c11d8959129604dc1c58b6b12b900764ad800d0422102c456840d125e253c012819f00a6126c27a821b057e0072006c00d12a900464b283ed0b5900360068963011602fc00882cb064e023c17780548023054c0068963017e022c008816f92ba0b2c174401192b6003405f80fd12ca0c0c008829d02de0abc28f8bb50456089c0fd81bd12a6055c0d7416f8816197a0a9cbef12a102fe4ad895f05fa102c45682bb0632022c008803f060a02fc4a9822b03fe256410f866503e502fe2068a371839022e056852a80ab0a344ab405385760ae2021c19502a6009415c816f09a6126a008c00d12c60ab44ad400d881622b404f800d075e010c0088951055225a40d8894f004a256c1d882c112ca014c186849305662572008c00d076a256a006c957002200340538c04801b102c456804912a20674045895903ee0032008c09f081622b4008819d034609944a8401185da259404f840b115a103402a8951002230740578953017e14845d484930922102c16488ac80ab027c2068c1912b60154183895e80ab)))) (q (q (q (ReplayFast.packedGroup 6 0x20e074828d000a245403f87e7045e114441a86bb07aa110425b85690a0a14e412b834d07d6211203fc07f000a1f9c19d8005108d01fe19b86ee80d30fac041404184aa09f201fc451126a26c422b838d0422059426681a903b601dc0f7401780fe15a2002c36b00090036095896a800b005c002845b12e6003401f825900821f44288850f09f214145a388fd030e049441f80e90ebd01063be801701d2216a00bc00d06d6005c43a8357024a25e4277877c806306a415f402187ee1d2200bc00d007e001422d8973006100160068005002e0104034836b004219f44c9864c8043008419f887701ae1dfa010c021108101a61b584d70c1e037c3ab4041807e003400b804105820b5a008c12500210106006803f002e00c6191826100621d7c2c58b828063098409281b5098a2d1c28182b8802f0dac00680170d1e05843be80c510e9005e002800d007e005c018801d06461d4c19e873c806319cc324867b045e04945018b810f11005e22d8527002e192433d862d0d0a04941544017802e1d4c069883c802f005c3e88511098e03840da875c802f038c191400d86d61ecc38f845b001a25cc0208017001a119412c836d040a001422d8973088a09144b683df0cae1e6419e878a802f2dac006844508b625cc0028259002e077c06580f10cae18bc45c401788be10bc225845b001a25cc12c846107220db40a380c1019a076c5b38165047214043c9845700271eb41fb878e801b176c009846108b60034059401384b2093c034400d86d60db412c803104b201a40068143049d003612c81df007e0dac1c787930b32004c62384570a3209fc5b5825b04221e4c2cc836b071e146c2c4836d06d202bc12c800d030209140c7818b03ce0f140c18156801b003409e401380260db41b4800d015d004e1b68259028e2dac00b825b06d201a408a81df015e04a409e81b10396074c0e78c1900261e3a0d8c24d048a062e0c48203003e05d410c413d88c2117c17b813d039a074c00f8189041d005e1b6825906d202bc2cc81df007e0dac034846108be09f42878b4705ba005c11d818b05ee04f40eb801f040a058a00bc59906d6005c09e818b83022e0c47b400d83b200320c0c7a30f5e2d3c3c8415387c6065a09ec46108be01f417b4135802a011c09a41398236047c01580f4822300cc4a340d7824a03a414e406790ba277a01fc25900ce1f1c01f87810e4e196c069c125018b037c176403f8f060d4c01f406786d609643ed82590f8e0d5c162845b12e616641b5838f04b2019c3e18727086208bc092818b069614ec29f85490a0e0c4c1f487be80cf0b1412c803f8e62049401f405f92f213ba01fc34b01d2139429d4021824a0bb200bc2450312007a006c20b0489001612c845b00420db41b589730062005c00287850e2e1bfc3c0400588be0964010836d018a116c230839106d60da40a189730062005c0068129020204f401f800505ba12d42b4852f00ce101c2c2825b04b2117c5b381cd03a6083c0c7872d03020ac2002c2590f6e133c16c8004807f034c39987c90c3a0ba2002c2ad007e04943dd80050e5100360948267015e003404f85d30bca179c2f48b670be604942b985e1007f29941708a608063012405382770489005e010836d08b61184062839106d60da40a18259025200c400b89730202117c034811500be09dc13380af001a2d9c2f980d704c200fc4f640d78c4e182446d85d080bf0284010803108b625cc23080c50722050c1b4836d0252017c12281eb031207f40c7801f022205d406b4111878a0f8c128405f80420284018846108b603141c8897306d20dac1b6825908be096c09c82050412083416e83c104fa1444289854d09f215ac088801f02c6059402f817317be2d9c1e2824d0d061dbc2ad8774822300ec06bc03503b501a61b6836b04b2017413b823e8063008422d8461018a0e440a1836906d60db4034801784b204443978017175a09da00bc111048607ac07a803104c6005c0d881da80d3008422d8461018a0e441b68129051a04044dc89b313f62ebc5b8810100d2232408a89e880d310444f9403f84c21f4452c8b37145a24c4288850f00d2035c01f80bb0a0a2d1c236846b05fe107c45981f504a504f63e587350f8a054c174413581ea0472062c02108c2116c1c480b3807205ba02ecbad047d00fe09a813314590046008866b01d21902010c36d025203c401f846504b2118422d80210f5609dc1028147041a0e440f882eb138e01045228125002219e453e8a9f07da2a5a010c36d02520da4078803f08ca0964230845b08be06f40628391027a02c406380c1019a08b4010804104c2017406f829880bb1ca431e897d0e4d010602e82930c7500864dc89b313ca27ec4648001026a01040f68021024627e40f980b30af6128a0f9c2df05b1048e17182ee818b04a40788b53018a07c202ec0df01c21c6201fc123007e0db4094836b05a22914092805d0cf9048e01f836b05a2196402ec0df01e2271a01fc36b071e0db409482d104b2118422f81bd00ba0e2409e82770162031c06080cd0592177c32c87a301be0bb409180f113f62324116800113ca1e6c01081ed007e07cc17382ef85f61352176c357025a21c426242c986d60b244c9800510810b461b587610c9a1c844be87568197032c16842e9944e231a172ca1109dd) (ReplayFast.packedGroup 6 0xa7c30085f706be235a05bc8f5016e0f7451140b7815a092c2d785c90956185c5188622808b0e4c02240b1853e0ca2056c049048100260808047002a03cc0044091833e2442041c15d075901ee03d89c50ffa0f54363407b90060e1c3684061910a17b4423400d82ba00b40068061012a011c00f407784261c4a035c477141501a619b86bc801b057402382cf001a027c4ef8068807f1f344d387d8801b00b40ae817d00d600fc03b807100de26d40068a0680ef057402389de80db091c08d403f80d62d5415a802d02ba011c01f89fd168a2cfc0828a510976143450e8807168500fe0ae802d008e00fc0c880a113be05f201fc2b5075e00fc03684bb0a1a293a036c06b005a0574023857900da23cc080817d14a201ec4dd406d93922a7406a810501f500fe1dd818f075e01ac15a802d02ba011c5498b4113ea04140be829f00ee01ec52e803f02662ebc25d850d01aa2d040828047061e02e409d826700da02dc4d1407b80e2277a03bc07313bd01b65278afb16662cec17d859e80d72e540358113151501ae016815d008e2e9c04a801e80d300b4613405f95422a4c1db8a7880a3221c44f877d0382216a027c42f06c203a446f40418b76220201fc30d05b1009619d83370dcd008e00e80e90c91005e0ab889e80230a7c1f240058022005c4398005024a004400b87b0800b008c01280e9000a004400b886702f613242988332804b004442c801788b609640028023002e00fc0de8915004a081c06b80e9004a263c074823912e6052c078862b02d6194c29385630c9d009622780df01a61e6405f837b067214d429784c3099a14042a18025015900fe41e8017000a116c011825912e603a40a580f1138e0ce433d4017800a245401188650f4a116c092803f05ca037c00b403f81d2263c501402388b6008c002871f0ece1d743a989730c920ce44be40338856153a011c0110ef5005e4b9866c802300fc00b8023045e004427784f70a6e0104027894700660d5c092834a809f004400b8023007e010400283d50d89010627784ff0a8e0d045c3403f8022005c01f8005122a236401184ef09fe132c0da883c807f00fc0028613002e008c00884ef0a0215c402081250fe2182c03b886101821b02020c041000a2192020c357002e004402f8022807f005c0118011000a00fc4c9885e807f00fc1fa8005110100fe00b8023045e11440088005122a20ba018c4290b99008e00287a50022005c002879d0062008c19b8798806300143ce80170022096446c8780804b0434085812d02620e0c05d80250af20b9c03d4023804609fc30a8511083e28e2011c1af004600c411c40238b360e6c0d0802316fa107c11a8031806213fa011c5690ade131c27c8547026208c41c182e701f1005e0088005123e005c38d80230e3100c62a38b8680470cdc2548b86802f00143b3875d04b20044002891f08a210a40da806b0992131426684cb0a6214dc2a58517002e1c9c092827d04fe097c12e8b8706820d341bf806d05c20bec05e85c70a51005e19b88c6802300140188011013e170c2df80690b7900460028031051a10dc12c803f0906049c00b814b0022291200bc03f024e001421b803109060964146891f008218140928101148a281408a80d501f6239c2598b71004612bc24c80eb009e005c0288722802f049400b873b00a30f540414017812201441ea8016812302ec10b81d4809f008c34d86a102b6013c05d81d48083247c3ac87390d3e0f54020403f81b6001412c803f008e054408c89f6807f02c40028031007e024448f863f068a0104018855f018a1a72058c005006200fc048891f086e120407080410c52157c1e580770c8d02463a680e10c8500fe0028031123e0a3421480910162267c3508125007e03043b280770abe1d8c2a7877881631d6419b874a812309640028031051a02c43a6872b0eb202440fd82ae816300c414682590162032c39481fb0ec1032e12c828d0062032c06e8735024a0aac0e240dd84b20a3401880cb000a247c0de81fb0b9e1a9c073812501ba110424585690ade15c412e825f098e14e42a38519025e127c1c1827f016a048a06ec03107a20f2c3b880770eed032e39381fb0ead02c60028031123e02c4048869d0082157c062c3cb00ee1d42058c0050062247c34f80410abe0f2c03b875a81230dcc0028031123e0a3422d80e701ba049404183c30abe217403b8091056e11ca048c101056a09cc13a80af025202c402d8a0514a6239a041c441007f02442b4403184b200c407487c0806303a435e8005051a03a40188847107a00fc0b5884e807f2f7c27b8537024a0c92018c0e9000a00c448a828d0852020c4c28569018a117c018828d08a2001448a8083136205940598429130a15a40748935007e049441c843305961ae2062c0050c2617fc35d80771086030621983cb087902ce1ee83ac810703a4018829f00ff21541fb881280ef0f740334069866e005a018c0e900610106220856f0a8e0df2018c83d00fe0a3404180e5000a245421481bd024a00fc01887eb024a010412e83cf07aa01a45ef84ff09f2132c2a3851103de0c5413f80b5094101a6092804104ba08bc49d85050a72095c034834c806308bc22085d50ad215c40b284c70a0a14640f7825704fe01dc0184083851a001404180e9024a20d200bc0170881)) (q (ReplayFast.packedGroup 6 0xd5c404415386c20d8c3a1415186c20d8c4084121828a04820a7c3bb077e082c5ed4147933e1d9a09ec84d038221e209dc763066e1d3a099c82310f104be2e083b5137e259c51f40ed86c203b2095c853067e1a22094c44d10ae0cdc441412590a60cdc43f412391de1d4208cc361027903ee07d86e307ee1ba207dc3f907fe1f8205fc36306ae2072034c96d025d01761c28296804300843bc401b8036017449e86a280bb02fc4a0801b80ba0dac00d806902520f2c095401b803602fe09180be81cb224c1fb88288037049407287f70232006a072c36b00b9006e05f801b0786039420184e681cb03ec07286f50a12071c35e81670df903ee22687e90079006e04f80bf07860a8c07d801f000e006c1418244823317b43774107880624e207cc68b07f218da052c44b089a2252041ca431332211a02ec05d010604941e580bf085221b414f8829169e224a041c05d07aa02fc0528083080603e41ea80bf02461fac33188050dd60cfc07187f48107017405f83d5010603e6091873c810702fc1e1805d014a0f5409187eb0cc6201419f80e30862020a052c05d07aa046405f8429014a1fcc07c840110022d3c3f140f9813e0f0c1d6803b028e217400f405d820e1a8c35e805d0c5a0cfc0718159183603c450040838b4e0eb202ec05d017e0eac05f805d020e04943518429013e0f0c07c803b053e091c35686cf071e289400f885d010604ec122843904b609f4623850f102e2d1c0994135800e0912099cc1b08d10176083812502320f0c09981350072117422c816f028a01745b2838905a5017611f805d13a504d605f83c3075904ce09282a1017d041e05f8133075604d409980bf013e0f0c0048106829b063400f4135826a250437f86bc828f0f0c0834133817e048c099414381ba007a09dc13b0dfe04f61b186b08277133c1f886b70d7e28d434c4133826604d6357833b0d7904ce05f83c3075a10041f989410d6a1b4c35e835f11c901a609980690d8904ce1e5887d066e2142095c6ff10a1046608c8129079621f43b981c110a104a609581288263026c112412f832207f40ee412982521af2095c12b079621441ac887c825b10cc386412b8d8a0d6435e41298d8a23743514125824a1abc1e587fe824b0f541e486ca8247027c1e183bf031a02a2072c70307aa039435e41198786066a083c03b020d01861a08060819f0ca4067892917fe24a45bc8328821704fc1bb410782ee020c1df41058de60cdc36c40fb8786297a07cc7ed01060902079c3f705aa1562077c0e9021d03b61b1880c81cf046c08f802b0c3d03961ac835f0d65026604c809d06ed036e00281e2817f10dc1e280db07a21af406d83d1017e10dc1b586d308620394316833f01da159205fc43701b60f4436280e70d7901ae1b7806b017d03b60718b7d149615a2075c30f051d039e0e0856481b710dc1e2843700f6036c052836b0d0a224443584310b46213a072c07b014b027c1e183bf06da0da40c780a7014a016c16940bf88ee0dc405280be81c308041de40df97be15f45fd40dd831a0efa06dc84f06c221ec21b833703f103561b083630fb9034e19f8184819711fc4ec40c586c20d5c3f240c3945211ca05fca3b014d02ee1b980a680d709cc03540b7985a0772033c0c30109002600480668163002448940af801209c2056c009063902a600489de814f002405740a580120c7a00fc009003d025e06f848c80af1fac3c587f301ae1cf2024c4330211011e1f283ac807b113c3f9401b831a0ef2004c009003600f412482bc8037053c00440158836123a004c5af002a0024123803c802b16742e48057002a0d3c30986010672038c46c85dd05d21842004c00900ae00541a78613026a164c2cb88dd0b41005602b803d014e029404b80150092052407789f70152169423c801b0252011c143822911fe02dc4b740a9807a28642d24049807a0124040c2470481006e00a801b010205da023c049008e02a405688bd032622fa056c195033e275a040c03d04b2005400d859080af02b401e82470b3a015c056803d048e02c400a80ed13de0204054828b1379020600a803d048e03b404b80bb016e02042028938816f005401e824701da029c0248047003606ec05b81da817700f412c80970092011c00a845d06ca02040f280b7851626fc0ca88b881630054056803d048e015c00d817d080624e41a7859d0c46180437d85c880af029c04b8229007a005400d817700ae051407680b113ee02a2058c5c902ce16d2054c049008e273445d8199139d015e0248047014e025c114801b002a05dc02b403d807a02c42d780470152240c05d8a37124102a605b85af033228dc05440b7816216bc0538049148e2aa45fa80bb15b102c605b814d017d00f600d88f5002a05f401e80b7016202b205fc8f5007a031405b80ad0036034c06580be81a728dc2d78049008e015a065c21501630f8412740a9818a16bc02480a9020e2aec0ca8ad88153012450a8195143500f62d780a7012e0124023822b032e2884056803d0bde011c04b80b70152093c16984450161031605b859c81830f8422240bf808e02f631788cd020a22e205bc0b70b5d02ee0248047033e064c48840b78036005405680bb02fa02dc12580a7012e0124023822b02a502ee056824b0c4602dc30d88f50b5e172406085690a5e) (ReplayFast.packedGroup 6 0xa40c880eb03ea033c16982c70005002e059845f08b20f744968247052a0234005400f8056010c00d806700ba03ac14784791016030c2aa80ab052e09640bb8105001d019e021802b171604a4405801b00cd00ae021880b00022e2c01580b307e60602015cb8b008600ac23c828f01d6202c2aa841501560a5c12c815680572e2c00d8027804e01fc37f8020804f00ac20d802680bb0a3c1238a29041608f2021c001008609b4116804304da017400d80250121010e000804306d608b2046c0cd01c208a2021c043011a000402e80b10036024605f838f00cf04ac03f8021067e008c00984fb0d1d010e1b5847f0086017412486f5003602fc0c181c480bb019c20180010166006c02e826d071e024421980e5004d024605f8089871e01e4190405d8002019c20180b300ba088423f80c300ce096423f8381069e006c04440678002006c033826d071e1bd405f8573064210cc116885301de1dda033c05d00ce000400d80b10dea06dc04883dd182e155414780b5871e009a058c47f048e051414a846102b60b3408f405d88fe000400d80b104da02d4201825900ba2dca05ac26d04920a3c05a83dd010e2d3404840b584da0924078828f08ca11fc06181f5024e026c10580850f2a17c44f089e513aa27b44dc89dd032609a2058c47f003602d412c8381069e0222015c0bf004e15cc0694029832a053c15087df174d0096123814502710006012826d000210dc014802a8087100c12c804303c900ae5c5863480530dac012c025000210dc0148223082e090c00080250052088c20b817b048e00e409040298002006c07d80b1000201840158025804a000421b802902f5010e0df82968053100c12c81e50052032c1214025886e00042148043101617ec31a8483004a1e1c123822f127e096c148800b02820eb406c82428087000407d801b008602c60be8183018a0352021c47f048e032c0a2846101ce0e42015c24700550006021840304b20004111822503c6088443181ba81130e3c25b807980fe08640104043800201e405a808900ce0a3c0fe81b700360e644bb82290162032407b80f101220ee4011820513aa278446489fb13ba27cc0e182bb008503de1238039022d02d61c786f50036009a015c145023600ac08f4079886e01e4023c403008d02460788b03159e26a44ff81c30be102362ab828e80f31bd40008067003610dc1f28079004f02fc25b40018002100c12c81dd10c604c2000c02700020234136828f001608c41d6408d8dea006c1c781f100360e3c37a80b50072046c000c0270dea09e400d8437048e03dc23c826d051e07d41b5880b02ee024422f8297011a0002048c3ad0772021c424809081ef0e3c12386f5003602d607b88170301009e21b8027080609640ee83e510ba04c2013c4370372202c01383e5075a1bd400d845908be002c14d826d02fe02341c780030ae604b41904027803610dc12380f107ca008c4ff400181e2006c1cc87950be200044ea89e113ca009c0aa81e9016a087427984f109a22ed40b888af035906e643181b90806096409881dc8197091c06541b9810e218c00d8251074e06e400181df06d607ce1c781f284a310dc0234249828a091c148411b828a046a07bc43113c615a429780f6848718d401c8247023908c61dc8242845b0f740cd422b8ad214bc3b48752843303a44f3848e842f0cec0c18740842b03a4018420d859e047a103c40303c9081607880230001080e20b80c7023507ee1a78c3f101500f642b833b0079074620d82a6816f25b40c480b68263074409881ba838b1a3c19f885a82f707140bd833f0fd5053e1ee814f05a5003e405800e82af1bd40c040f782ae07ec36c80f70de20fdc380417d82fa1fbc19f866681f703ec19d86d8815b0cec07b407780ee1b42007c00f096d012602d80ac801f012400740ad815a0b4a0c0c01b03010346139820e81231e5404880d0805f00bc5b2857480ef01dc3ec42018f721f5c16a87c883fb11e41378a0a83f71b641ff83f901ee206a0facb4d02fe11ca0abc429064210ec0a8c15106c2055c2b441f38dea12da0f8c80b096d04ae0248183025507be407835306be20620dac41d036906660cc871283db216c2d9885483d7026c04e841883cf295c0ee41e186c20d5c41f41b5885622c2094c44b025106661fe888e805700ac5ae414983861c4a062c33b018a060c0be40d18d2206d434b4091812217ac48181991575024656c8091155102ae04d80ab029102260688088839313840d340618bda01843f540c583920d1c062415794b6055a0efc36306ae1bc20ecc36106ae1d2a0ebc54d05e9075621984310249074e104820b08e5022e21e85690ad6153404541cf80e6073603781e08397113421488b6838b05ec33141b586ba12da0d8c44d096d008e011801d0ce502ee1ba80ba835f10bc52d40e183fa03820cec42f084d014e20d8052832b0f741dd419187ba0efa0c7c1e517f2078a0c5c3370339022e215808a80a7114c029418786aa0fba0c2c4511361009637686e5004a0d0437c4015803612dc00a87f8830305dc25b417d86760d1c33b4061886e01820bdc33b068e19ca069c44d10ae034c34641778036114420d844d0f2e034c32a407988a2113443488a500f21e32057c91d06e602ba0b7c7f9066e20920b0c50b10a9056e23f8bec82af))) (q (q (ReplayFast.packedGroup 6 0x5c016802f011205e411383fd006e1cc42e5808b00562ad4048807b069e093c00a8be10efa01ac48a4037802e00b4519402f80861a8a016c01b002f1c4c113807702f203dc00b88ab03321c7401f81e111c21b4200bc22702f201dc07b88ab00f602440cc802d111e005c1a78077044e2ad412786250ef61f64035889f01be1ec2016c867111e089c0bc807701ee22ac0cc801781fa1dea006c241056a005c1d7800d00e201d404f8b2d164e2954382852316e215e4515400d801a000a00bc003125e0284006c15d0151000e14f800102361b4400681910542046c14f800100060532006c29f0002046c40a892d053e000408d802d080e005c006811b053e00040168017080e24b40048197005e11cc11d826d00ee246458381a3156900be08d829f0002005c416892d11ee11e403b859908ae146413f87d8805b00240178197005a082c514402f853e000408d892d044e305c2aa828f016202da016c02d005e25240cf8ad0805f06940d08906805b2c7449281a3157d003614782268013046c004829f00020034001c07300de000c20180da8007027c037807312ee000c2dc400d80120a7c000811b001a00b402d83ad125a116422e802f006e02ec05481f503a6058a01bc599122a066c05b402d801a0b34004811b149a026c04e824f017210541d6828f08b211740178098801b090416680b90012003414f805b0002046c44b80a9031202ec00b80b4801b09046218009053e000408d8a4d0192031c00681b3075a021c03b8ab515de05244c6400d800a081a004c00d005a00241d5803700e6265c0028081039900de14f800900b600340c8811b015203840af8093006e02bc11380d1017500de02d805f005a003401b80690866006c37a8245071e096c0828817021101a600d86f502be0594052808f06da0da405381ef00da089c0c1820f00d21b343e9827b0e1901b607a806c80bf021444b800d022600dc093805e806f045401b4113822600da02fc12f00bd02d644d8831016a21ca049c00d0322024c122408f922a166437a88970036146c2b48be1122a1ddc09281c6801300b45d380950012027404d88f3001a064408d829f13d6047c0908123112e006c04789c882471bd45d381eb071e048c219801b001d048e00b82d71395048620a828e823f046c127800d0481046e22284490586046c04c824b1499046e1618445053e0b4c1838099065104663a38022809b013402b4117897a0432082c01b13b503ee4c7823681ef1a9407b892b124e1b7207bc6c912561c22079c45712020422077c35901db0ce449d80e78a5e242a072c36111ad032e06587cc81c305d40b9801e81b30b3c424405d86aa017206ac42f11bd034e06980d50c6102f605e87fa81ab084c31b40d384261972067c40106a103362fc83f70c41032e36382130e0d011e01c8046818b0a8c00f40b9832206341ee88c3003d02de44b889f10e620c402e889a816b0e5c0c340b3875a00ec00f40b1885a10bc3a940ab8f0a06ac3eb4091878a0f8c55e407b844e01ec1f38abc811b05ac1ca408b84261b6a044c08917661a52044c16902da1a8a043c45908be0a6a03cc26d047d019e2d48778808f080c08e403d9102070442a4035807a00d40008826806b00d400d803d000203b4214804700ce04f42268215169e20da033c01b0ef204ec0d84047807a0004023806680d310a4288851303a2146a01ec03d101601a201ec03d00d20dac40b406980d201e400d8001049a28c401880e90d6101e600d80330ef100f6034801b00f2115401e815280f32f842b4852f03060fd43bc88d7102101a600d836307f610a4045841d08362642033c1ff0e8900c6018841b0846251a02ec44d01e5014e19d8218808728cc34a403586d6006c0298043006a017451886d280bb0fec41940538086000444840478266011c0e0891a808f07044264043806a0004126803d104e0d8c218844b049a042201eca310232060a01ac77d000210dc2b2877917c215a42148a5b0e9100ae02981b5021100562b4854d0749000600a8001080602cc0028863031e00d41524001810e0054000801b00560a841ee8191031a06cc113801f000616da015c6f5005600f41b58060807b1bd401e800f083e10c440b885b0bc6085a015c4410ad214bc015880b065a1fe425b402b86d602d2013c0b700d100560158437004e005400283670702011c00284030542079c601846f0489005600a80270252202c0ea801b00860422013c36b0036009c021c07f01ca006c219843d0ad214bc010845511ad005601580050806006c02e81fb0086005202ec0b50087115403c402b8056006c1b5880b0dea00540b7880b021210cc091821510a1005600a84b7092a03a43fc402b80361bd4013402984c21ea2013c38f001e10c421988170eee0854429400f885210f40a881088017063412240018002003c00580b90329003e007800b04da010c00d8091004e11042188433105615a444a81af0eed003e005800f050a0a0409c402790160222007c00f004e010c0414027848e002c1358001004e100c12c81e503ba06fc10685fc804f002c1368043001e0754405838f00360414084400f801609b400d8027048e002c13680431016000400d81f3080609640f281bf041a24b2005c0430002006c21b802b001e0f74059892d010e116422f800b0c32) (ReplayFast.packedGroup 6 0x3c401188a702c2035200dc39902c21d4c225806b002b00040b5810301aa0f0c08c400b88fa0006036800b0002004e06b802080230f3402b400f866a015a006c0f102960aca000c0010f61002e00088588013002c44540038e16084c3e74001800200242b484f90056000c00983370019000e00780090ad2000448a8003071e10a401680350a3601fc01584f90f32180c5ef84ef02ca008c1238011018a06341204011802200d2009c6ff0055003e009800f0f81004e00180090ae2146400787990fa2216a007c003000210dc0368051007a007a000c00f006a000c21b800100360a7c02b806d00c2216a007c003001215a40008833113a06bc3be40018036112c218800100261bd40074013806a0a7c00080570042006c5f085690a5e02b400d883b0cde060a000c035005e0054000816500362f842b484f90896004c0008165005602fc034402f80362f842b4852f005600bc22a803b007a0994199403d8036181a01dc01b17c215c428c803a805f006c5f085710a3200bc01dc7990fa21f02017c44b003600bc5f04035807a00ec01a403d80761e9c01d801b17c215a427c843700da280c427403b805600242b4801b00ea01aa01ac003112100c618b855b112500b641d851a804b038c02c40218eba1e8401087c700ee0c8c074883c8043008423e887310ca1d74337883d004a1bec33d402188fa21cc015847d00f221ca005c88d08122242001c0090ad214bc005800301ca1de2001c36b000600242b489150395000e00d836b0042002c015802d000617b2005c43700da00242b3800b10aa21441cb8433033a1e62010c02b109e0dac00d8915038203a443c852d0061007e0e087a4801b280c3d2400b886e01b41b5800b0006015c1b58085001215bc2a3801b170e014a005c00b00ae003400485690036007c0eb8854803f00242b4836b0016015c042891509d100361b58437010a24540fc400b801600d40b2836b049a00242b489150852146c229844d007e1de2005c0090ad213e4006836b001215a448a8429003e146c0058932803f245421b84290a360fd401e806c801b1144211844d092a08cc11a400b801215a41b589150852020c4c0842906d6245400485690106002c20280050782233c00f8c0300fa00ec0f1400b86d624542078021130211c41ba80bb001609140068048810b0cec04240838a7a146a010c43700da086c37d8160802700845ef8012802310dc00080111259018619d802c80b3245406a403f8036021a00ac365020d002600a801b088200fc0048060807f006c2208015122a00ac01f833710f6006c220833700d60234440403f80562454427801b00d600de0468854802b0dac00d844117c2005442d833b00ad005601580150012006c5f0806b043e28c200ac00900362f844484009802a00140048403006e073c0704015802a006c5f0803f10ea0d4c42d403f802a006c5f08711005600fc20d8429090a2dd400a801b007e107c5f08715126e01aa00ac36b0012006c220843700c2000c00a40098106091c044801b088200fc2198be1086e002439b8125047e0904085818d16de016401c811c8107022400d808308810226012801b17c20dac0e28440810f01a420d8423177502161a0884680e305ac1fd8085084a0e8c2a980708103038c073811680ef21d403b887306d6219441e84750eba111c077824b0cf501e60e0883c80ef1d743d0822f003620f40e080e90221004600883e280e70cf402b4043842601aa013c07300ad00361dc86608013091c03c400781121c1a001c29f128a000c31280cd001224542eb809f0002059408484330085000e00381350152001c5f4800302c6062405d4003804e000c00389150019009e15083dd028500364a28245053e026c2cc892f0186000422c845b105a23dc013851b00ee144413f886e800725140038b8b001a000c1ee8086800f022c150801f04b625142cc8915053e16c40038005080605cc0ee8001035223dc2bb85030ef6160c3d84007854216c414f82db0116007c136825b128a166448a817f000e00040b186f700ee08ec5a882011609001e13685b104b625142cc8915053e0594003819101021bdc03b808e8103245414f801b0102006c48a87670daa062c08484330ea1022e136825b128a022c0708226811f15845a884ed01561b82045c2110b32245414f8001105a23dc5a887d8810f0a3c075824504161052006c3ab075202cc0ae800d049e09b4122400987ba0a7c15080dd00122dbc05482d3012a0ca2042c35f02d603ea040c6f500d101ee1b080e902d6263c11c40758a9a05ac469407386860cf4423407186be0cca037c353066501b6015877a80930254024406b8d7a1a8c36180d70d5101a621480f280a72454029884680bf05ac10980ff0391016e1f0811a808718342e285f50bb20d540c2402d86c20862015c02d06d600aa016c77d0ea600b402d840700ce010c19d819500ad016e3be801b17c2159c5a38a12808708ac25a403f803610f201bc29f000100be1e98568805b00b43b3855f005e1cc41b5877d13b6098438f402f8eba00941b5877d08621d4c3248023087d00b600d8753066e0d643bc8413036100ae0a3801b0456110200bc36508c500560bc8227002a032c38386c70eda059c455870702ce24cc027884e802b00b400b8089002a1b6c49985aa802b)) (q (ReplayFast.packedGroup 5 0x640268073097e1f4200cc0770efa00bc130844b016200d448a8c47006e104a008c3610101002601a8915001203b400d4009806a0044225801900d6211c48a8009004a009c0b5803710f5006601a806b108e245400c8027009a020200cc035006e14b44404011802200d448a810100ee01ac42d88870672039c040851104fe18cc0d28042802301dc01d4009821e108c4ce40038022006420483c30ef201ac02b8465002a1a2c1d7803f001205ac00f823909fa1544018845510aa03b40018040803f10243bc8465002a1a2c1d780e303d9006600f84090ef2006400883c300ae01ac387804d0426059c0d384e30a2a09fa00fc015177d0066027801900aa0054204801f00d50156204805704c21eb200cc01500c6019462180550146006404d81bb03b5013e609840904b61de400a8057012e1a2a008c04f08120ebc00a806710aa1a2c035804d01c6004442480f11195013e01b806b08120ebc232800910aa005403380350d1605ac0718041141e0ce42a18594808f005402c40438ada27fa01cc03700e5007e3458855009a007a006c06d001900ce3bc80330ed9004e006807506d600ac01c8013017a036403b4013801a01d432486570026006a00ac0750019000e021802d06d6006c0358015082605ac11c84ff0a66000a00ac06b00360d841e980150a221df43e8871e80870dac1c7402d86d61db40fb8890800f006c13f85110a5e000e0378020800303c40de8023000600b40238049008601ac0008179000e273a000c001009a212445f40478006008c0788043037a012401589c0805b19240de802300d6000c10980f1009222a400d8167037a03e4027400380b2008c0de80f1005e000c0168167047213fc2608047009a009c0864047805600dc0bc89bc805b000c01580f1004601a40238339138d000e03580f1004600bc0de8167047213f42a8802d00f200040248179139e000c144807e805b08e427f853300d201cc1984007826e001a006c00d048200b411f820900c1003609f823e8017002c00640038016000a000c0c10001005e00b800080ff002c065407d8016034a03cc81f000101de161800080eb092c000406d88860002034c00b0f810186005827680b7002c3e640598016197202bc00b0fa9014e1ed800080a30f7c00040498016089a023c00b0d5500fe1f08000807b002c36f403b80161f6a01bc05b000100d62228000805f002c398402d988a0002015c00b0295007e0398930803719bc00d884f003e008c3a9802113261e6200fc00100b6092c023401b8036211c3a9806b000211141e180368037006c000800b06f20e6442d875300d611d40b589730296) (q (ReplayFast.packedGroup 4 0x1c2c00280031051005600a8686803f00340008019002a1a1c00680190672214200dc00d00d6006400e8001003605ac4288903002a1a1c2b688d08037003400780191115005e0148898801f00dc006c015001a002402980010d0e00340048053003a01ac000800f10a10036006801b003a01ac00780150d09003600e806b00f6006a005c01d00b601ac03d80688007101400b40018006007c000805a8007004c00080030202011a001c01d000201a40748037075e03c40058021000600ea005c06900e60162000c015002603c400d806b0002007c00e800d0d0a008c43d83390015008e00f8015003a000403580f10026003400d80e90059003600d80e9006e0034347800f80e6008a006c037001e0ebc001800d00430564500400d801a10bc03980050042033c334805d0d15003e01589c7001e01cc340400180d6009400a8000804b009401b801b00920074074801501e2009c4e889e4804f00dc03e80390045009600d801d003e03a401e807f000d008e0268010803f007c00d400d801a002200fc01d01d2007403583c70089007600e8009003e014c3b9401d803a00bc21a800313421c7a00fc00907860764019401d80261df200cc0510013005400480770d1e006432480230646195a00cc05900130074004807700d61df43a9802f0e3e) (ReplayFast.packedGroup 2 0x68019000200140018005003a00540088850800b012c00680190002214400a800100121194002801d01c6003c005801d00d6004c28884f90472067c0034013802e09f2004c00100262262002c01b00070034007801f001600740008019002a003c006800900d60f0c00c887d10a2222c071805f00e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17849 : (runProg 6 (evenMask 217) (s17849,get4 s17849 0) p17849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h93 h98 h99 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R (R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108) u123 123)
  have u111 := (R (R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108) u123 123)
  have u47 := (R u111 Z2401 111)
  have u122 := (R u121 (R u105 Z2952 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u107 (R u105 Z2112 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2121 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2125 105) 107) 121)
  have good : Claims4 f s17849 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R Z7169 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2815 126),(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1637,(R Z7438 u16 16),Z1637,Z1637⟩,Z3318,(R (R Z4886 u56 56) u120 120)⟩,⟨⟨Z546,Z6801,Z546,Z546⟩,⟨(R u7 Z1990 7),Z7676,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3570,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R Z938 u27 27),Z6965,(R Z938 u27 27),(R Z938 u27 27)⟩,(R (R (R Z2479 u16 16) u47 47) u64 64),Z3878,(R (R Z5511 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5731 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,(R Z7232 u75 75),Z1210,Z1210⟩,(R u57 Z2942 57),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z325 71),Z6029,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u98 Z1754 98),(R Z7488 u16 16),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z3373,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z598 u108 108),(R Z6835 u108 108),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z2067,(R (R Z7748 u28 28) u99 99),Z2067,Z2067⟩,Z3645,(R (R Z5339 u90 90) u93 93)⟩,⟨⟨Z983,(R (R Z7018 u99 99) u108 108),Z983,Z983⟩,(R Z2584 u34 34),Z4042,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5767 u106 106) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R (R Z7300 u16 16) u99 99),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4791 u90 90) u109 109)⟩,⟨⟨(R u71 Z362 71),(R Z6738 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1828,(R Z7525 u28 28),Z1828,Z1828⟩,Z3437,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨Z801,(R Z6874 u108 108),Z801,Z801⟩,⟨Z2259,(R (R Z7828 u99 99) u108 108),Z2259,Z2259⟩,Z3756,(R Z5362 u90 90)⟩,⟨⟨Z1079,(R Z7071 u16 16),Z1079,Z1079⟩,(R (R (R Z2665 u99 99) u113 113) u123 123),(R Z4286 u90 90),(R (R (R Z5614 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5818 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1557,(R Z7384 u108 108),Z1557,Z1557⟩,(R u126 Z3209 126),Z4842⟩,⟨⟨(R u14 Z453 14),(R Z6772 u99 99),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1927,(R Z7613 u99 99),Z1927,Z1927⟩,Z3509,Z5245⟩,⟨⟨(R u65 Z849 65),(R Z6897 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 (R u14 Z2367 14) 62),Z3833,(R (R Z5396 u90 90) u109 109)⟩,⟨⟨Z1126,(R Z7114 u108 108),Z1126,Z1126⟩,Z2706,Z4428,(R Z5659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5709 u106 106) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1172 71),(R (R Z7189 u16 16) u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2836,(R Z4588 u106 106)⟩,⟨⟨(R u7 Z302 7),Z5852,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1644,(R (R (R Z7449 u16 16) u28 28) u108 108),Z1644,Z1644⟩,Z3326,Z4897⟩,⟨⟨Z561,Z6807,Z561,Z561⟩,⟨(R u71 Z2013 71),(R Z7698 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3608,Z5301⟩,⟨⟨(R u91 Z954 91),(R Z6978 u108 108),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u111 Z2489 111),Z3882,(R Z5525 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5744 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z7253 u28 28) u75 75) u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u71 Z329 71),Z6127,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z7497 u108 108),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,Z3386,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩,⟨⟨(R (R (R Z651 u73 73) u93 93) u109 109),(R Z6842 u28 28),(R (R (R Z651 u73 73) u93 93) u109 109),(R (R (R Z651 u73 73) u93 93) u109 109)⟩,⟨(R Z2080 u120 120),(R Z7754 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3689,(R (R Z5344 u90 90) u109 109)⟩,⟨⟨Z1023,(R Z7032 u108 108),Z1023,Z1023⟩,(R u98 Z2602 98),(R Z4162 u84 84),(R (R (R Z5578 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5772 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1427 91),Z7326,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z6744 u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1838,(R (R Z7548 u99 99) u108 108),Z1838,Z1838⟩,Z3454,(R Z5181 u84 84)⟩,⟨⟨(R Z806 u78 78),Z6883,(R Z806 u78 78),(R Z806 u78 78)⟩,(R (R Z2316 u41 41) u47 47),Z3763,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨⟨Z1103,(R Z7080 u16 16),Z1103,Z1103⟩,Z2674,(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z5630 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5824 u109 109) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1579 u27 27),(R Z7398 u16 16),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R Z3233 u64 64),(R (R Z4856 u56 56) u120 120)⟩,⟨⟨(R u14 Z459 14),(R Z6779 u16 16),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u98 Z1951 98),(R Z7619 u108 108),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3521,(R Z5254 u117 117)⟩,⟨⟨Z877,(R Z6911 u75 75),Z877,Z877⟩,(R u111 (R u107 Z2432 107) 111),Z3859,(R Z5401 u90 90)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2726,Z4468,(R (R Z5668 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5713 u106 106) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R (R (R Z7198 u16 16) u75 75) u108 108),Z1182,Z1182⟩,(R (R Z2872 u117 117) u120 120),(R Z4642 u109 109)⟩,⟨⟨(R u7 Z315 7),(R (R Z5861 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1653,(R (R (R Z7470 u16 16) u99 99) u108 108),Z1653,Z1653⟩,Z3341,(R Z5066 u84 84)⟩,⟨⟨Z584,(R Z6814 u108 108),Z584,Z584⟩,⟨Z2030,(R Z7716 u99 99),Z2030,Z2030⟩,Z3615,(R Z5308 u117 117)⟩,⟨⟨(R Z966 u84 84),Z6986,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2506 u108 108),(R Z3978 u84 84),(R Z5541 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5750 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),(R (R Z7273 u75 75) u99 99),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z3019 57),Z4771⟩,⟨⟨Z334,(R Z6724 u99 99),Z334,Z334⟩,⟨(R Z1790 u43 43),(R Z7508 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3422,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z6852 u108 108),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R (R Z2160 u34 34) u41 41),(R (R Z7778 u99 99) u108 108),(R (R Z2160 u34 34) u41 41),(R (R Z2160 u34 34) u41 41)⟩,Z3710,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨⟨Z1049,(R Z7047 u75 75),Z1049,Z1049⟩,Z2619,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z5584 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5780 u56 56) u106 106) u120 120),Z163,Z163⟩,⟨Z1461,(R Z7356 u28 28),Z1461,Z1461⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z6751 u75 75),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1863,Z7566,Z1863,Z1863⟩,Z3491,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z810 u78 78),Z6888,(R Z810 u78 78),(R Z810 u78 78)⟩,(R u62 Z2351 62),Z3780,(R (R Z5377 u90 90) u106 106)⟩,⟨⟨Z1114,Z7089,Z1114,Z1114⟩,Z2681,(R Z4312 u90 90),Z5645⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5834 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1589,(R Z7412 u16 16),Z1589,Z1589⟩,(R u111 Z3257 111),(R Z4863 u106 106)⟩,⟨⟨(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106),(R (R Z6786 u16 16) u99 99),(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106)⟩,⟨(R u98 Z1963 98),Z7637,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3546,(R Z5260 u109 109)⟩,⟨⟨Z889,(R Z6933 u16 16),Z889,Z889⟩,(R u111 Z2437 111),Z3864,(R Z5407 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z7153 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2744,(R (R Z4504 u56 56) u120 120),(R Z5680 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5727 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1203,(R Z7209 u75 75),Z1203,Z1203⟩,(R Z2876 u120 120),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u71 Z320 71),(R (R Z5867 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1657,(R Z7477 u16 16),Z1657,Z1657⟩,Z3355,(R Z5072 u84 84)⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z6829 u28 28),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R Z2053 u56 56),Z7722,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3619,(R (R (R Z5330 u90 90) u93 93) u106 106)⟩,⟨⟨Z976,Z7003,Z976,Z976⟩,Z2560,(R Z4018 u109 109),(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5763 u106 106) u109 109),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7279 u75 75) u108 108),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z3079,Z4782⟩,⟨⟨(R u7 Z340 7),(R Z6733 u16 16),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1824,Z7516,Z1824,Z1824⟩,Z3428,(R (R (R Z5149 u84 84) u106 106) u109 109)⟩,⟨⟨(R u71 Z739 71),(R Z6867 u99 99),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2255,(R Z7792 u108 108),Z2255,Z2255⟩,Z3735,(R (R Z5355 u90 90) u109 109)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z7064 u108 108),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2646,Z4248,Z5606⟩⟩,⟨⟨⟨Z182,(R (R (R Z5786 u56 56) u106 106) u120 120),Z182,Z182⟩,⟨(R u126 Z1541 126),(R Z7366 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z3201 126),(R Z4825 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z6758 u75 75),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7584 u108 108),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3501,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u1 Z825 1),Z6892,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u62 Z2360 62),Z3806,(R (R Z5390 u90 90) u109 109)⟩,⟨⟨Z1121,Z7101,Z1121,Z1121⟩,(R Z2691 u56 56),(R Z4404 u93 93),(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5839 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1606,(R Z7421 u16 16),Z1606,Z1606⟩,(R u126 Z3294 126),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R Z515 u43 43),Z6793,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1977,Z7654,Z1977,Z1977⟩,Z3564,(R Z5270 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6953,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2454,Z3874,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120)⟩,⟨⟨(R u7 Z1148 7),(R Z7159 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2781 62),(R (R Z4544 u56 56) u120 120),Z5691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5705 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z7182 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2816 126),(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨Z296,(R Z5849 u117 117),Z296,Z296⟩,⟨Z1638,(R (R Z7440 u16 16) u108 108),Z1638,Z1638⟩,Z3319,Z4887⟩,⟨⟨Z548,(R Z6802 u108 108),Z548,Z548⟩,⟨(R u7 Z1996 7),(R Z7683 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3589,(R Z5294 u117 117)⟩,⟨⟨Z940,Z6966,Z940,Z940⟩,(R (R Z2480 u16 16) u64 64),Z3879,(R (R (R Z5518 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1222,(R Z7242 u75 75),Z1222,Z1222⟩,(R u57 Z2944 57),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R u71 Z326 71),Z6031,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u98 Z1757 98),Z7490,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z3375,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R u14 Z603 14),Z6837,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z2069,(R (R Z7749 u28 28) u99 99),Z2069,Z2069⟩,Z3647,(R Z5340 u90 90)⟩,⟨⟨Z986,(R Z7020 u99 99),Z986,Z986⟩,(R Z2585 u34 34),Z4046,(R (R Z5565 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5769 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z7301 u16 16),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,Z3115,(R Z4792 u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z6741 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1835,(R Z7532 u99 99),Z1835,Z1835⟩,Z3439,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩,⟨⟨Z802,Z6876,Z802,Z802⟩,⟨Z2260,Z7835,Z2260,Z2260⟩,Z3759,(R (R Z5363 u90 90) u106 106)⟩,⟨⟨Z1082,(R (R Z7075 u16 16) u99 99),Z1082,Z1082⟩,Z2666,(R Z4288 u90 90),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5819 u109 109) u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1562,Z7386,Z1562,Z1562⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z456,Z6773,Z456,Z456⟩,⟨Z1928,(R (R Z7614 u99 99) u108 108),Z1928,Z1928⟩,Z3512,Z5247⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6899,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u62 (R u14 Z2368 14) 62),Z3837,(R Z5397 u90 90)⟩,⟨⟨Z1127,Z7122,Z1127,Z1127⟩,(R (R Z2714 u84 84) u120 120),(R Z4430 u106 106),(R (R Z5660 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5710 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z7195 u16 16) u75 75) u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2848 u56 56),(R Z4624 u109 109)⟩,⟨⟨(R u7 Z304 7),(R (R Z5854 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1649,(R (R Z7451 u16 16) u28 28),Z1649,Z1649⟩,Z3328,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z6811 u99 99),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z7712 u99 99),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3609,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z956,Z6980,Z956,Z956⟩,(R u111 Z2490 111),Z3886,(R (R (R Z5529 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z7255 u28 28) u75 75),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4754 u84 84) u93 93)⟩,⟨⟨(R u71 Z330 71),Z6359,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1768,Z7499,Z1768,Z1768⟩,Z3388,(R Z5120 u84 84)⟩,⟨⟨(R u14 Z657 14),(R Z6843 u28 28),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z2081 u120 120),(R (R Z7755 u28 28) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3691,(R Z5345 u90 90)⟩,⟨⟨Z1032,(R (R Z7038 u16 16) u75 75),Z1032,Z1032⟩,(R u98 Z2605 98),(R Z4170 u84 84),(R Z5579 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5773 u106 106),Z141,Z141⟩,⟨(R u91 Z1430 91),Z7337,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4797 u90 90)⟩,⟨⟨(R u71 Z367 71),Z6746,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u98 Z1856 98),Z7552,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3456,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z807 u78 78),(R Z6884 u75 75),(R Z807 u78 78),(R Z807 u78 78)⟩,(R (R Z2318 u41 41) u47 47),Z3764,(R (R (R Z5374 u90 90) u106 106) u109 109)⟩,⟨⟨Z1104,(R Z7081 u16 16),Z1104,Z1104⟩,Z2675,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z5631 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1584 91),(R Z7400 u16 16),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4860 u106 106) u109 109)⟩,⟨⟨Z464,(R Z6780 u16 16),Z464,Z464⟩,⟨Z1954,Z7621,Z1954,Z1954⟩,Z3524,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z879,(R Z6915 u75 75),Z879,Z879⟩,(R u111 (R u107 Z2433 107) 111),Z3860,(R Z5402 u90 90)⟩,⟨⟨(R u7 Z1135 7),Z7139,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2729,(R Z4474 u106 106),(R (R (R Z5669 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R (R Z7200 u16 16) u75 75),Z1193,Z1193⟩,(R (R Z2873 u117 117) u120 120),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1654,(R (R Z7472 u16 16) u99 99),Z1654,Z1654⟩,Z3351,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z586,Z6816,Z586,Z586⟩,⟨Z2031,Z7718,Z2031,Z2031⟩,Z3616,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z971,(R Z6988 u108 108),Z971,Z971⟩,(R u57 Z2509 57),(R Z3986 u90 90),(R (R (R Z5543 u93 93) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5751 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z7274 u75 75) u99 99) u108 108),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z3020 57),(R Z4774 u106 106)⟩,⟨⟨(R u7 Z335 7),Z6725,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1791 u43 43),Z7510,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3424,(R Z5141 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z6863 u99 99),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2161 u34 34) u41 41),(R Z7780 u99 99),(R (R Z2161 u34 34) u41 41),(R (R Z2161 u34 34) u41 41)⟩,Z3713,(R Z5350 u90 90)⟩,⟨⟨(R Z1070 u93 93),(R (R Z7049 u75 75) u108 108),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2620,(R Z4182 u84 84),(R (R (R Z5585 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5782 u106 106),Z164,Z164⟩,⟨(R Z1469 u30 30),(R (R Z7358 u28 28) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z3181 62),(R Z4820 u93 93)⟩,⟨⟨Z386,(R Z6753 u75 75),Z386,Z386⟩,⟨(R (R Z1869 u99 99) u108 108),Z7572,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z3495,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z814 1),Z6889,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 Z2354 62),Z3782,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120)⟩,⟨⟨Z1116,Z7090,Z1116,Z1116⟩,Z2682,(R Z4372 u93 93),Z5646⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1597 91),(R (R Z7416 u16 16) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z3259 u123 123) u125 125),(R (R (R Z4865 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R (R Z490 u73 73) u90 90) u106 106),(R Z6787 u16 16),(R (R (R Z490 u73 73) u90 90) u106 106),(R (R (R Z490 u73 73) u90 90) u106 106)⟩,⟨Z1966,(R Z7639 u108 108),Z1966,Z1966⟩,Z3547,Z5261⟩,⟨⟨Z897,(R (R Z6939 u16 16) u99 99),Z897,Z897⟩,(R u111 (R u107 Z2444 107) 111),Z3866,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7154 u99 99) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2772,(R Z4524 u109 109),(R (R (R Z5684 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5728 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1205 u56 56),(R Z7216 u75 75),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 Z2938 57),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1658,(R (R Z7479 u16 16) u108 108),Z1658,Z1658⟩,Z3357,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z6832 u99 99),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z2055 u56 56),(R Z7723 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3620,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨Z977,Z7004,Z977,Z977⟩,Z2573,Z4022,(R (R Z5550 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5764 u106 106) u109 109) u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1372 91),(R (R Z7283 u75 75) u108 108),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z3092 u64 64),(R (R Z4785 u90 90) u93 93)⟩,⟨⟨(R u7 Z341 7),Z6734,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1825,(R Z7518 u108 108),Z1825,Z1825⟩,Z3430,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z6869,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z2256,(R Z7821 u99 99),Z2256,Z2256⟩,Z3737,(R Z5356 u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z7066,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R (R Z2660 u99 99) u113 113) u123 123),(R (R Z4274 u90 90) u106 106),(R (R Z5609 u106 106) u109 109)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5787 u56 56) u106 106) u120 120),Z185,Z185⟩,⟨Z1553,(R Z7377 u99 99),Z1553,Z1553⟩,(R u126 Z3203 126),(R Z4828 u106 106)⟩,⟨⟨Z440,(R Z6759 u75 75),Z440,Z440⟩,⟨(R (R (R Z1922 u97 97) u109 109) u117 117),Z7586,(R (R (R Z1922 u97 97) u109 109) u117 117),(R (R (R Z1922 u97 97) u109 109) u117 117)⟩,Z3503,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z6894 u99 99),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u62 Z2362 62),Z3823,(R (R Z5392 u90 90) u109 109)⟩,⟨⟨Z1123,Z7102,Z1123,Z1123⟩,Z2694,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z5840 u56 56) u120 120),Z270,Z270⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7428 u16 16),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z3302 126),(R (R (R Z4880 u56 56) u109 109) u120 120)⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z6795,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u7 Z1981 7),(R Z7671 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3566,(R (R Z5273 u106 106) u117 117)⟩,⟨⟨(R Z913 u84 84),Z6954,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2475 u47 47) u64 64),Z3875,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R Z7163 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2789 62),(R (R Z4558 u106 106) u109 109),Z5692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5706 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R (R Z7184 u75 75) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2818 126),(R Z4582 u106 106)⟩,⟨⟨(R Z297 u78 78),(R (R Z5850 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1640,(R (R (R Z7446 u16 16) u28 28) u99 99),Z1640,Z1640⟩,Z3321,(R (R Z4891 u56 56) u120 120)⟩,⟨⟨Z550,Z6804,Z550,Z550⟩,⟨(R u71 Z2007 71),(R Z7691 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3591,Z5296⟩,⟨⟨(R Z942 u27 27),Z6976,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u111 Z2484 111),Z3880,(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5734 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),(R (R Z7244 u75 75) u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u57 Z2946 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u71 Z327 71),Z6095,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z7494 u99 99),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,Z3382,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u14 Z609 14),Z6838,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z2074,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2074,Z2074⟩,Z3649,(R Z5341 u90 90)⟩,⟨⟨Z989,Z7022,Z989,Z989⟩,(R Z2586 u34 34),(R Z4138 u84 84),(R (R (R Z5569 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5770 u106 106) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R (R Z7303 u16 16) u108 108),(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123)⟩,(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z4793 u90 90)⟩,⟨⟨(R u71 Z364 71),Z6742,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1836,Z7533,Z1836,Z1836⟩,Z3451,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨Z803,Z6877,Z803,Z803⟩,⟨Z2261,(R Z7844 u108 108),Z2261,Z2261⟩,Z3760,(R Z5367 u90 90)⟩,⟨⟨Z1088,(R Z7076 u16 16),Z1088,Z1088⟩,Z2668,(R Z4296 u90 90),(R Z5616 u106 106)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1563,(R Z7388 u108 108),Z1563,Z1563⟩,Z3211,Z4847⟩,⟨⟨(R u14 Z457 14),Z6774,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1934,(R Z7616 u99 99),Z1934,Z1934⟩,Z3517,(R Z5248 u106 106)⟩,⟨⟨Z864,Z6900,Z864,Z864⟩,(R u126 Z2388 126),Z3854,(R Z5398 u90 90)⟩,⟨⟨Z1128,(R Z7124 u108 108),Z1128,Z1128⟩,(R (R Z2717 u84 84) u120 120),(R Z4440 u109 109),(R (R Z5664 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5711 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),(R (R Z7196 u16 16) u75 75),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2850 u56 56),(R Z4632 u109 109)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1650,(R Z7455 u16 16),Z1650,Z1650⟩,Z3333,(R Z4900 u117 117)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z6812,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u71 Z2019 71),(R Z7713 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3613,Z5306⟩,⟨⟨(R u91 Z958 91),(R Z6982 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2495,Z3895,(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7261 u75 75) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z332 71),Z6713,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1787 u43 43),(R Z7505 u99 99),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3390,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z6844 u28 28) u108 108),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R (R Z2157 u34 34) u41 41),(R Z7757 u28 28),(R (R Z2157 u34 34) u41 41),(R (R Z2157 u34 34) u41 41)⟩,Z3707,(R Z5347 u90 90)⟩,⟨⟨Z1044,(R Z7040 u75 75),Z1044,Z1044⟩,(R (R Z2608 u113 113) u122 122),(R (R Z4176 u84 84) u117 117),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z5775 u106 106) u117 117),Z161,Z161⟩,⟨Z1439,(R Z7346 u99 99),Z1439,Z1439⟩,(R u62 (R u57 Z3129 57) 62),(R Z4798 u90 90)⟩,⟨⟨(R u71 Z368 71),(R (R Z6749 u16 16) u75 75),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u98 Z1857 98),(R Z7557 u108 108),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3458,(R Z5186 u84 84)⟩,⟨⟨(R Z808 u78 78),(R Z6886 u16 16),(R Z808 u78 78),(R Z808 u78 78)⟩,(R Z2320 u41 41),Z3776,(R (R Z5375 u90 90) u106 106)⟩,⟨⟨Z1110,Z7082,Z1110,Z1110⟩,Z2676,(R Z4306 u90 90),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1586 91),(R Z7405 u16 16),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z3235 u47 47) u64 64),(R Z4861 u106 106)⟩,⟨⟨(R (R (R Z487 u73 73) u78 78) u90 90),(R Z6782 u16 16),(R (R (R Z487 u73 73) u78 78) u90 90),(R (R (R Z487 u73 73) u78 78) u90 90)⟩,⟨(R u98 Z1957 98),(R Z7623 u108 108),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3531,Z5256⟩,⟨⟨Z882,Z6926,Z882,Z882⟩,(R u111 (R u107 Z2434 107) 111),Z3861,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z7141 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2735,Z4486,(R Z5670 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5715 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1194,(R Z7204 u75 75),Z1194,Z1194⟩,(R (R Z2874 u117 117) u120 120),Z4666⟩,⟨⟨(R u71 Z318 71),(R Z5865 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1655,(R Z7474 u16 16),Z1655,Z1655⟩,Z3352,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z589,Z6818,Z589,Z589⟩,⟨Z2041,(R Z7719 u108 108),Z2041,Z2041⟩,Z3617,(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z973,Z6990,Z973,Z973⟩,(R u57 Z2512 57),Z4002,(R (R Z5544 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5761 u106 106) u109 109),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z7276 u75 75) u99 99),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z3029 57),Z4777⟩,⟨⟨(R u7 Z337 7),Z6726,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1818,(R Z7512 u28 28),Z1818,Z1818⟩,Z3425,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z6864 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2253,Z7782,Z2253,Z2253⟩,Z3715,(R Z5351 u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z7051 u75 75),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2623,(R (R Z4242 u56 56) u120 120),(R Z5598 u106 106)⟩⟩,⟨⟨⟨Z165,(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),Z165,Z165⟩,⟨(R Z1470 u30 30),(R Z7360 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z3191 62),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z6754 u28 28) u75 75),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1879,(R Z7581 u99 99),Z1879,Z1879⟩,Z3498,(R Z5197 u90 90)⟩,⟨⟨(R u1 Z817 1),Z6890,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u62 Z2356 62),Z3799,(R (R Z5380 u90 90) u106 106)⟩,⟨⟨Z1118,(R Z7091 u108 108),Z1118,Z1118⟩,Z2686,(R (R Z4382 u93 93) u106 106),(R (R (R Z5647 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1598 91),(R Z7417 u16 16),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u126 Z3291 126),(R Z4866 u106 106)⟩,⟨⟨(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R Z6788 u16 16),(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106)⟩,⟨(R u98 Z1968 98),Z7641,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3550,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z909,(R Z6940 u16 16),Z909,Z909⟩,(R u111 (R u107 Z2446 107) 111),Z3868,(R Z5410 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z7156 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2777 62),Z4536,(R Z5689 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1206 u56 56),(R (R Z7220 u75 75) u99 99),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u57 Z2939 57),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1672 1),(R (R Z7484 u16 16) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3359,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z6833,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z2057,Z7732,Z2057,Z2057⟩,Z3642,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨Z980,(R Z7005 u108 108),Z980,Z980⟩,(R Z2581 u34 34),(R (R Z4038 u56 56) u120 120),(R (R Z5559 u93 93) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120),Z88,Z88⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z7293 u16 16),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,(R (R Z3093 u28 28) u64 64),(R Z4786 u90 90)⟩,⟨⟨(R u7 Z344 7),Z6735,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1826,Z7520,Z1826,Z1826⟩,Z3433,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z6870 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2257,(R (R Z7823 u99 99) u108 108),Z2257,Z2257⟩,Z3738,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨⟨Z1076,(R Z7068 u16 16),Z1076,Z1076⟩,(R (R Z2661 u113 113) u123 123),(R (R Z4276 u90 90) u106 106),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5788 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1555,(R Z7381 u99 99),Z1555,Z1555⟩,(R u126 Z3207 126),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨(R u14 Z447 14),(R (R Z6760 u75 75) u108 108),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R (R Z1923 u97 97) u109 109) u117 117),(R Z7591 u28 28),(R (R (R Z1923 u97 97) u109 109) u117 117),(R (R (R Z1923 u97 97) u109 109) u117 117)⟩,Z3505,(R Z5206 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6895,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 (R u14 Z2364 14) 62),Z3824,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120)⟩,⟨⟨Z1124,(R Z7103 u108 108),Z1124,Z1124⟩,Z2695,(R Z4414 u93 93),(R Z5653 u106 106)⟩⟩,⟨⟨⟨Z292,(R (R Z5844 u56 56) u120 120),Z292,Z292⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7430 u16 16) u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z3303 126),(R Z4882 u109 109)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z6796 u28 28),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u7 Z1984 7),Z7673,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3568,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6955 u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z2477 u16 16) u47 47) u64 64),Z3876,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z1161 71),Z7165,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2790 62),(R Z4562 u106 106),(R (R Z5695 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1171 71),(R Z7186 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2825,(R Z4586 u106 106)⟩,⟨⟨(R Z298 u78 78),(R (R Z5851 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1643,(R (R Z7447 u16 16) u28 28),Z1643,Z1643⟩,Z3322,(R (R Z4895 u56 56) u120 120)⟩,⟨⟨Z555,Z6805,Z555,Z555⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z7695 u28 28),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3596,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R Z943 u27 27),Z6977,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u111 Z2488 111),Z3881,(R (R Z5522 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5740 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7251 u28 28) u75 75),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u57 (R Z2948 u41 41) 57),Z4732⟩,⟨⟨(R u71 Z328 71),(R Z6111 u16 16),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7495,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z3385,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z650 u73 73) u78 78) u93 93) u109 109),(R (R Z6841 u28 28) u99 99),(R (R (R (R Z650 u73 73) u78 78) u93 93) u109 109),(R (R (R (R Z650 u73 73) u78 78) u93 93) u109 109)⟩,⟨(R Z2079 u120 120),(R (R Z7752 u28 28) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3651,(R (R Z5342 u90 90) u106 106)⟩,⟨⟨(R Z996 u28 28),(R Z7023 u108 108),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u98 Z2598 98),(R (R Z4150 u84 84) u106 106),(R (R (R Z5574 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5771 u56 56) u106 106) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1426 91),Z7314,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z4794 u90 90)⟩,⟨⟨(R u71 Z365 71),Z6743,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1837,(R Z7547 u99 99),Z1837,Z1837⟩,Z3452,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z805 u78 78),(R Z6879 u108 108),(R Z805 u78 78),(R Z805 u78 78)⟩,Z2262,Z3762,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7078 u16 16) u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2670,(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R (R Z5629 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5821 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1574 u27 27),(R Z7393 u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z3232 u47 47) u64 64),Z4848⟩,⟨⟨(R u14 Z458 14),(R Z6775 u108 108),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1940,Z7618,Z1940,Z1940⟩,Z3519,Z5251⟩,⟨⟨Z875,(R (R Z6910 u75 75) u99 99),Z875,Z875⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3858,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨⟨Z1129,(R Z7131 u28 28),Z1129,Z1129⟩,(R (R Z2718 u84 84) u120 120),Z4464,(R Z5665 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5712 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,(R (R Z7197 u16 16) u75 75),Z1177,Z1177⟩,Z2869,(R (R (R Z4640 u56 56) u109 109) u120 120)⟩,⟨⟨(R u7 Z306 7),(R (R Z5860 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1651,(R (R Z7468 u16 16) u99 99),Z1651,Z1651⟩,Z3337,(R (R Z4902 u56 56) u120 120)⟩,⟨⟨Z583,Z6813,Z583,Z583⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z7714 u99 99) u108 108),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3614,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z6985 u99 99),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2500,(R Z3903 u84 84),(R (R (R Z5539 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5748 u117 117),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u57 Z1242 57),(R (R Z7272 u75 75) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4768 u90 90)⟩,⟨⟨(R u71 Z333 71),(R Z6716 u16 16),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1788,Z7506,Z1788,Z1788⟩,Z3413,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z6850,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z2159 u41 41),(R (R Z7759 u28 28) u108 108),(R Z2159 u41 41),(R Z2159 u41 41)⟩,Z3708,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨Z1046,(R (R Z7043 u28 28) u75 75),Z1046,Z1046⟩,Z2613,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z5583 u93 93) u117 117)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5776 u56 56) u106 106) u120 120),Z162,Z162⟩,⟨(R (R Z1446 u84 84) u90 90),Z7347,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4814 u93 93)⟩,⟨⟨(R u71 Z369 71),(R Z6750 u75 75),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u98 Z1860 98),(R Z7562 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3489,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩,⟨⟨Z809,Z6887,Z809,Z809⟩,Z2348,Z3778,(R (R Z5376 u90 90) u106 106)⟩,⟨⟨Z1113,Z7084,Z1113,Z1113⟩,Z2680,(R Z4309 u90 90),(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5833 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1588,(R (R Z7407 u16 16) u108 108),Z1588,Z1588⟩,(R u111 Z3247 111),(R Z4862 u106 106)⟩,⟨⟨(R (R (R Z488 u73 73) u78 78) u106 106),(R (R Z6783 u16 16) u28 28),(R (R (R Z488 u73 73) u78 78) u106 106),(R (R (R Z488 u73 73) u78 78) u106 106)⟩,⟨(R u98 Z1962 98),(R Z7633 u28 28),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3545,(R Z5258 u106 106)⟩,⟨⟨Z887,(R Z6932 u16 16),Z887,Z887⟩,(R u111 Z2435 111),Z3863,(R Z5406 u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z7152 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2740,(R (R Z4502 u56 56) u120 120),(R Z5671 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5716 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1199,(R (R Z7208 u75 75) u99 99),Z1199,Z1199⟩,(R (R Z2875 u117 117) u120 120),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨(R u71 Z319 71),(R (R Z5866 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1656,(R (R Z7475 u16 16) u108 108),Z1656,Z1656⟩,Z3353,(R Z5071 u84 84)⟩,⟨⟨(R Z593 u75 75),Z6823,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z2048,Z7721,Z2048,Z2048⟩,Z3618,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨Z974,(R Z6995 u28 28),Z974,Z974⟩,(R u57 Z2518 57),(R Z4010 u106 106),(R (R (R Z5547 u93 93) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5762 u106 106) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u28 28),(R Z7278 u75 75),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z3071,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z6727 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1823,(R Z7515 u99 99),Z1823,Z1823⟩,Z3427,(R Z5147 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z6865 u99 99) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2254,(R Z7787 u108 108),Z2254,Z2254⟩,Z3733,(R (R Z5353 u90 90) u106 106)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z7062,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2632,(R (R Z4244 u56 56) u120 120),(R Z5600 u109 109)⟩⟩,⟨⟨⟨Z166,(R (R Z5785 u106 106) u117 117),Z166,Z166⟩,⟨(R Z1472 u30 30),Z7364,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4823 u56 56) u93 93) u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z6757 u75 75) u99 99),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1919 u97 97) u109 109),Z7582,(R (R Z1919 u97 97) u109 109),(R (R Z1919 u97 97) u109 109)⟩,Z3500,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z6891 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 (R u14 Z2358 14) 62),Z3801,(R (R Z5381 u90 90) u106 106)⟩,⟨⟨Z1119,Z7096,Z1119,Z1119⟩,(R Z2689 u56 56),(R (R Z4392 u93 93) u109 109),(R Z5648 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5837 u109 109),Z247,Z247⟩,⟨(R Z1603 u93 93),(R (R Z7419 u16 16) u108 108),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u126 Z3293 126),(R Z4867 u106 106)⟩,⟨⟨(R Z514 u27 27),(R (R Z6789 u16 16) u108 108),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1974,(R Z7646 u28 28),Z1974,Z1974⟩,Z3563,Z5266⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6942 u16 16) u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u111 (R Z2451 u109 109) 111),Z3873,(R Z5411 u90 90)⟩,⟨⟨(R u7 Z1146 7),Z7158,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2780 62),(R (R Z4542 u56 56) u120 120),(R (R Z5690 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R Z5730 u109 109),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R Z1207 u56 56),(R Z7221 u75 75),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u57 Z2941 57),(R (R (R Z4710 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z324 71),(R (R Z5872 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u98 Z1750 98),(R (R Z7485 u16 16) u108 108),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z3372,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z6834,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z2061,(R Z7735 u28 28),Z2061,Z2061⟩,Z3644,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120)⟩,⟨⟨Z982,(R Z7017 u99 99),Z982,Z982⟩,Z2582,(R (R Z4040 u56 56) u120 120),(R (R (R Z5562 u93 93) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5766 u106 106) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R Z7294 u16 16),(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R u71 Z361 71),Z6737,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1827,Z7521,Z1827,Z1827⟩,Z3434,(R (R Z5156 u84 84) u106 106)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z6873,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z2258,(R Z7825 u99 99),Z2258,Z2258⟩,Z3741,(R Z5361 u90 90)⟩,⟨⟨Z1077,(R Z7069 u16 16),Z1077,Z1077⟩,(R (R (R Z2663 u99 99) u113 113) u123 123),(R (R Z4284 u90 90) u109 109),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨Z189,(R Z5817 u109 109),Z189,Z189⟩,⟨Z1556,Z7383,Z1556,Z1556⟩,(R u126 Z3208 126),(R Z4839 u106 106)⟩,⟨⟨(R u14 Z452 14),(R Z6764 u16 16),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1924,Z7599,Z1924,Z1924⟩,Z3506,Z5241⟩,⟨⟨(R u65 Z843 65),Z6896,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 Z2365 62),Z3830,(R (R Z5395 u90 90) u109 109)⟩,⟨⟨Z1125,Z7112,Z1125,Z1125⟩,Z2700,(R Z4417 u93 93),Z5656⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5846,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7437 u16 16) u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z3306 126),Z4884⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z6800,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u7 Z1987 7),(R Z7674 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3569,(R Z5275 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6957,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2478 u16 16) u47 47) u64 64),Z3877,(R Z5417 u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z7168 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2792 62),(R Z4564 u106 106),(R (R Z5699 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17849 ok17849)
