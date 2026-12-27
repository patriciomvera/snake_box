import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326241) (lf 1044936279760633894) (lf 90117)) (node (lf 11208532131) (lf 125353654517836) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 954857684640301100) (lf 13490512067) (lf 13490512067)) (node (lf 9003056068993060733092) (lf 1103490771094913056) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 3211601) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 327704) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 1144030862041055286) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261412394) (lf 7674521151578461880332) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 17046683672) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728711) (lf 8634058121173113978952) (lf 1728711) (lf 1728711)) (node (lf 2007251) (lf 8191102047635353419796) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 9328754728) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389089) (lf 954873077803057192) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 8634085152666482901082) (lf 14967070879) (lf 14967070879)) (node (lf 1148553160883421374) (lf 7674611231267590848538) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1138823) (lf 3391789) (lf 882806693846089776) (lf 1138823)) (node (lf 6778331173) (lf 1144030862041055243) (lf 6778331173) (lf 6778331173)) (node (lf 7047094345) (lf 119858310889516) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 1103489671985922086) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 3539291) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 442392) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1144040757645852726) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 7674611223571009454092) (lf 7315742821) (lf 7315742821))) (node (node (lf 83418980732527781374738436) (lf 9328459800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 8633941003393546321948) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843401) (lf 9372062992111659581512) (lf 1843401) (lf 1843401)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595991) (lf 954857684640038923) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1026937269984591912) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 128657893703776) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1044942878038360132) (lf 1409392645)) (node (lf 56628540153895) (lf 1117015860944044043) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 139649520484396) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 134704134553680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3506533) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1144024264971190296) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 1008911876090331200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438291503) (lf 7674755338759085572108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 128652189450264) (lf 10671546515) (lf 10671546515)) (node (lf 12819194011) (lf 123155772080156) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066955) (lf 1117015860944044108) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018089) (lf 7305649325995941199894) (lf 17249018089) (lf 17249018089))) (node (node (lf 8191210140627843104918) (lf 123154362794038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692867) (lf 1117018059967332392) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778806339) (lf 136355146301546) (lf 6778806339) (lf 6778806339)) (node (lf 3293453) (lf 8560226086891635212320) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751668241) (lf 3162439) (lf 8560181070686570725444) (lf 2751668241)) (node (lf 57727112241189) (lf 17046683659) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 116553870311478) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608659657) (lf 5903624713299868942348) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 14630469656) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 8634103152771341254720) (lf 1728659) (lf 1728659)) (node (lf 1144045712696787118) (lf 828750302298767380) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14698111123) (lf 981870486713761803) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719070564040734) (lf 1053936877918584872) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 9150566961834990714964) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826438225983) (lf 7305793441184017317910) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106113677893777) (lf 109960491532360) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 1116987273641377836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1103509461450686476) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 7305766427282834440228) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7674728331454972461094) (lf 155659)) (node (lf 11476983971) (lf 1138764) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 11543347244) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3342673) (lf 42334217805837) (lf 42334217805837)) (node (lf 15771984035) (lf 981879282806915096) (lf 15771984035) (lf 15771984035)) (node (lf 7449731147) (lf 14630469686) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245291) (lf 7453178237092054122508) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 900805692213231644) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826967) (lf 123158724870216) (lf 1826967) (lf 1826967)) (node (lf 2023603) (lf 855785094202769428) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682637) (lf 119856096297000) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 13422362664) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114587295) (lf 125358956118106) (lf 17114587295) (lf 17114587295)) (node (lf 17249018081) (lf 7674701303260138422298) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1044936280431722544) (lf 1204363)) (node (lf 125905692565667) (lf 14630838362) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 8634085127377715462188) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 1103503965637296166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 1026926274868150296) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 16643981366) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613))) (node (node (lf 954848892909928580) (lf 9060319256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 8633977032190565351452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950549) (lf 1035944469373550668) (lf 16711950549) (lf 16711950549)) (node (lf 16712130791) (lf 7674737328758622568468) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 1026915282369413164) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1144030862041055272) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 139653010145376) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 909828290536620064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 1044943977549987910) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 15301959780) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99740291179273090748661770) (lf 1026926274868150326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 936853184352747582) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 3359083) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 126450682920984) (lf 4228243499) (lf 4228243499)) (node (lf 123159329702032) (lf 1116998268757835840) (lf 123159329702032) (lf 123159329702032)) (node (lf 13503584176538181550126) (lf 6124994653782087483412) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214797335) (lf 136348502523928) (lf 2214797335) (lf 2214797335)) (node (lf 12752076954) (lf 9371972895929856196636) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867210) (lf 1144039658134208588) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1007723) (lf 7674593214670058078230) (lf 1007723) (lf 1007723))) (node (node (lf 35736342732825) (lf 1105974) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 15704342568) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 134701181263908) (lf 6913024035) (lf 6913024035)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188972293469110276) (lf 3293511) (lf 8560226106682844512324) (lf 1188972293469110276)) (node (lf 3288670245) (lf 85765531074584) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162629) (lf 126450682921014) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 6493920523659648335884) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940557) (lf 3424633) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 15033171992) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 136352327729216) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 8560009907512451268628) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1026906483658555403) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 105557411676200) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451359) (lf 9150593983432754987092) (lf 69825364451359) (lf 69825364451359)) (node (lf 14093884496544365527102) (lf 8191246163922941165590) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 864779649745649808) (lf 1026930675263766600) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276696404162) (lf 7822284272944942678060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13134568226422340206660) (lf 101165002874900) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277083) (lf 8560226089090658467876) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 8781587019075087368230) (lf 548883)) (node (lf 15235113123) (lf 981901273039798283) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 8412670155297269645356) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 909817292937314340) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3473749) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 11543085080) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 15033172022) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 7453205258689818394636) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 9060024331) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 10469310492) (lf 417811) (lf 417811)) (node (lf 14967005383) (lf 125357748158536) (lf 14967005383) (lf 14967005383)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 990879889489084556) (lf 1105960) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 119852807847976) (lf 141300197630113) (lf 141300197630113)) (node (lf 193520556818512) (lf 9150639022727563657306) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162371) (lf 7674755346455666966554) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3309873) (lf 7674737344151785357360) (lf 1597587)) (node (lf 1026915284114751620) (lf 1117012562409111563) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 8634103141776224976940) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941383) (lf 1103489672657010736) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3440993) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 109956263641112) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 7822320312737077985344) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909))) (node (node (lf 116558702747780) (lf 116557561364504) (lf 116558702747780) (lf 116558702747780)) (node (lf 1573049) (lf 10469605404) (lf 1573049) (lf 1573049)) (node (lf 52232909905947) (lf 1144030862041055308) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023655) (lf 8560226080294565445652) (lf 2023655) (lf 2023655))) (node (node (lf 12819112095) (lf 109960223064118) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1144034160575987752) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 128658162139236) (lf 17248821457) (lf 17248821457)) (node (lf 3227913) (lf 1071957877122252832) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 1044949475108126800) (lf 11074183301)) (node (lf 127005338427555) (lf 15435874315) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314800843) (lf 109956263641142) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273269289) (lf 1103512763743715396) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 139277) (lf 3162479) (lf 139277) (lf 139277)) (node (lf 7449600047) (lf 139646433067032) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 8634058116775067467840) (lf 5704933395) (lf 5704933395)) (node (lf 131407411994799) (lf 8559964871516177481748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590831888008332066826) (lf 85765531074571) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 94561624227880) (lf 35738356211759) (lf 35738356211759)) (node (lf 999919527894007962) (lf 15704342604) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105589) (lf 855785094336987158) (lf 2105589) (lf 2105589))) (node (node (lf 53330676293657) (lf 900825487650652224) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 900814488306368556) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 666609718919331852) (lf 15772459235) (lf 15772459235)) (node (lf 3195157) (lf 8191120070829955956772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728962064) (lf 3195211) (lf 8191291226307494019142) (lf 1188989886728962064)) (node (lf 10920940892388331929636) (lf 1053928081825431576) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124497688531386436) (lf 139646433067062) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136355080077512) (lf 7305577262904345001996) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 936845490254913676) (lf 3539321) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 91880723694654925561987088) (lf 15301640216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 186922681532436) (lf 1053952271081635912) (lf 186922681532436) (lf 186922681532436)) (node (lf 1007699) (lf 828752501322055700) (lf 1007699) (lf 1007699))) (node (node (lf 1279039888305635348) (lf 1144000075715018763) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019871287591070) (lf 442408) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321435) (lf 9371972926716181774420) (lf 15101321435) (lf 15101321435)) (node (lf 141304358756543) (lf 6272613645666841002010) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079184) (lf 13422911560) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276495052932) (lf 900814488574951468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134568226422339960868) (lf 1103489670912180246) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391773) (lf 7674638259462424887334) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1044936280029069354) (lf 1138821)) (node (lf 3020202019) (lf 14228185172) (lf 3020202019) (lf 3020202019)) (node (lf 7047028807) (lf 9150539918246993887276) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777123) (lf 1103478676869480486) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 774698310208405636) (lf 3391835) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068262641749675245580) (lf 119852807667736) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 15301640246) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458493610) (lf 7453232280287582666764) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190542357) (lf 85770966892568) (lf 46731190542357) (lf 46731190542357)) (node (lf 20669939748) (lf 10469425180) (lf 20669939748) (lf 20669939748)) (node (lf 1108007568218308758) (lf 9150639012831959007304) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023543) (lf 7305766418486741418004) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 94561624227851) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 136347495530536) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321437) (lf 9372063002007264231514) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 7305658338692754096160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106501) (lf 3473717) (lf 891820490707484740) (lf 106501)) (node (lf 1368103) (lf 1053965465221333003) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 128654404042796) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266394310) (lf 134702926594110) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 1026930672914726936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 109964048269376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 61030076833839) (lf 7674728317161321299980) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10256632915856673923090) (lf 123151744958475) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16644571321) (lf 116558702215196) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 14630469708) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 25233924214) (lf 7305631311597431685142) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966579355) (lf 116553870131211) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1117015860944044072) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 139653278580836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178765) (lf 8191237162221244547104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3178821) (lf 7674728344649111994430) (lf 1368199)) (node (lf 126455515504774) (lf 1144042956669141003) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053962173398212746) (lf 1053952271081603126) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66527500509225) (lf 1103509466953613406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 270353) (lf 3342703) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 14227767320) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 8634085138372831739968) (lf 14295916739) (lf 14295916739)) (node (lf 140203773452463) (lf 8781343814799604269076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537361555) (lf 85767007469579) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672815) (lf 954857684640038952) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 1144050653250650188) (lf 15101305045) (lf 15101305045)) (node (lf 2007261) (lf 999900282413105174) (lf 2007261) (lf 2007261))) (node (node (lf 87046201075363972919787536) (lf 12886007872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 1008900880973873196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 134702523580428) (lf 15504007363) (lf 15504007363)) (node (lf 3211543) (lf 882806693040783396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 352267) (lf 3391821) (lf 8191291228506517274698) (lf 352267)) (node (lf 10994736874783114616842) (lf 109955994943512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12249124497688531337228) (lf 1035944469373550646) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030076801099) (lf 8559955859918876213260) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132547092496) (lf 15704342552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14832804037) (lf 8634031099575349706824) (lf 14832804037) (lf 14832804037)) (node (lf 679987) (lf 6494001592850987663380) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 109960223064104) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 1026926274868150312) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 9371999948313946046548) (lf 17114603743) (lf 17114603743)) (node (lf 1153061708850118878) (lf 7453223280784909303834) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2885984291) (lf 116553870311435) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347394) (lf 8633977040986658373676) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307766132901) (lf 909811795379175450) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1071957877524906022) (lf 155653)) (node (lf 11476967587) (lf 128652189450316) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 981879282807177260) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 1103509462792863776) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 3244369) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 864785690750451736) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 1008926169741606966) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 6272586616372495335436) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1144050653250650136) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728663) (lf 119860189937736) (lf 1728663) (lf 1728663)) (node (lf 2007219) (lf 8560036929110215540756) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230797) (lf 116557292929064) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744825) (lf 981894675969933352) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202699612367) (lf 123159932829786) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249067257) (lf 7453277323980437848090) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1204359) (lf 3440941) (lf 891813893100847152) (lf 1204359)) (node (lf 6778363941) (lf 1008926169741606923) (lf 6778363941) (lf 6778363941)) (node (lf 12101532530700077023300) (lf 9150566939844758159404) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407277777063) (lf 1103490771497566246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 3162463) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 136347495350296) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 15704342582) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 8191120057635816423436) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525670547) (lf 94567328481304) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 105563585773596) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 981901273039798348) (lf 2040033) (lf 2040033)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112411) (lf 981879282806915083) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1035944469373550632) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 9150639026026098540640) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 855785095008075808) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1071964475802632260) (lf 2483134469)) (node (lf 56628003266595) (lf 1144037459110920203) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979623499) (lf 900825483422728246) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 114361558327376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 116553870311448) (lf 4228259887) (lf 4228259887)) (node (lf 114912791167120) (lf 1026926274868248640) (lf 114912791167120) (lf 114912791167120)) (node (lf 13503584176538450182190) (lf 8191264172823892541452) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 86871553228934) (lf 1105944) (lf 86871553228934) (lf 86871553228934)) (node (lf 12013887643) (lf 9371954881531346681884) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066907) (lf 1053967664244621388) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712016057) (lf 7674584207470803320854) (lf 16712016057) (lf 16712016057))) (node (node (lf 1318945) (lf 123151745204235) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 1144039658134208552) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778806307) (lf 139653681234026) (lf 6778806307) (lf 6778806307)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899151889) (lf 3211591) (lf 7674755369545411149892) (lf 4899151889)) (node (lf 3288670247) (lf 17046790270) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 119852807847990) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 6051198665889813790732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1117012562409111576) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 125357211287616) (lf 14698569923) (lf 14698569923)) (node (lf 1144045712428351662) (lf 7010483405318030360596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 8043492070650799079562) (lf 1008892087498440732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 11543085096) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034719) (lf 9371927890719907987540) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093884496544902529118) (lf 7674728322658879438870) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863938193) (lf 954873081225707592) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853765) (lf 1144008871808253996) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 720657312494387220) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162395) (lf 7305793448880598712356) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 7674737338654227218470) (lf 286731)) (node (lf 12013854883) (lf 136348502523980) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1116987273641558060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 101166076616740) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1008900880973791256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1117012562409111606) (lf 6375989319) (lf 6375989319)) (node (lf 130307900137643) (lf 6272613637970259607564) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 954848888546983964) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 9150593976835685220424) (lf 2023623) (lf 2023623)) (node (lf 1859795) (lf 882806691967041556) (lf 1859795) (lf 1859795))) (node (node (lf 121506572181645) (lf 123154362794024) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 1117002666804314152) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161129118) (lf 9150612001129799385178) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249018049) (lf 7305793443383040573466) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3178801) (lf 7305766433879904206896) (lf 1335435)) (node (lf 125905692565637) (lf 14630469643) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 123156845821996) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 1103509463195516966) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1053947873035026456) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 17046683702) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 882806691430170636) (lf 7315497005) (lf 7315497005))) (node (node (lf 116558702747794) (lf 5100470283) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512784544503578646) (lf 109961632350236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711852233) (lf 1053958868151468108) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 8191246162823429537812) (lf 2040055) (lf 2040055))) (node (node (lf 6375858207) (lf 1053936877918584843) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1008926169741606952) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 9372063005305799114848) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 936849888300892192) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 1071965575314260038) (lf 10000375941)) (node (lf 10847144912192706764834) (lf 1117018060974129252) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99740291233317385788735498) (lf 1053947873035026486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273498665) (lf 1103509464806129726) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 3391851) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 128649974611992) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1144019866924712000) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 828744804740546580) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214797333) (lf 139647037456408) (lf 2214797333) (lf 2214797333)) (node (lf 11946770586) (lf 126454307012636) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867162) (lf 15435874380) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1007707) (lf 8191102048734865047574) (lf 1007707) (lf 1007707))) (node (node (lf 53328528777241) (lf 442379) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 1117021358502264872) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459523) (lf 16443179131) (lf 7181459523) (lf 7181459523)) (node (lf 3260687) (lf 8560036937906308562980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188989885655154692) (lf 3342663) (lf 8560289157077627813956) (lf 1188989885655154692)) (node (lf 57727649128485) (lf 900805692213133336) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 128649974612022) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 828743704692031500) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 1117015860944044056) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647172) (lf 954873077803089992) (lf 186922681647172) (lf 186922681647172)) (node (lf 974931) (lf 8781370836397368541204) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 10469212171) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 116553870131240) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913153249393756454942) (lf 8634103163766457532500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 141304358953183) (lf 8560181045397803286550) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1008894837821505680) (lf 1035937874518523976) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 954873085387358340) (lf 8043645201829859950636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134568226422340206628) (lf 1103490770289606676) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 828759099868315690) (lf 548899)) (node (lf 8338730055520019054755) (lf 1008922871206674443) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 8486457131592242069548) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1103509463061299236) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 3490133) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1116987273641295896) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1117015860944044086) (lf 14027448519) (lf 14027448519)) (node (lf 129207851638955) (lf 828752500785184780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1946329107) (lf 9060139019) (lf 1946329107) (lf 1946329107)) (node (lf 3691405331) (lf 1116978477548240924) (lf 3691405331) (lf 3691405331)) (node (lf 16577716423) (lf 9150611991234194735176) (lf 16577716423) (lf 16577716423)) (node (lf 2040053) (lf 999900282278887444) (lf 2040053) (lf 2040053))) (node (node (lf 990878240020267148) (lf 327691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 125351037075496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556818464) (lf 9371999951612480929882) (lf 193520556818464) (lf 193520556818464)) (node (lf 3187075) (lf 828752502127362080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3375413) (lf 8560181059691454447664) (lf 1597603)) (node (lf 125355399856260) (lf 1144034161180262490) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035269) (lf 125355869110316) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941351) (lf 1103490772168654896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 954873077803057176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 8043681241621995257920) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307833233580) (lf 1044936278015803404) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 119855827861528) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 1116978477548535836) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1026940568519524428) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 8560289130689348747284) (lf 2039929) (lf 2039929))) (node (node (lf 14966595743) (lf 109955995058187) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1026943867054456872) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 9150639028225121796196) (lf 15101206689) (lf 15101206689)) (node (lf 3260681) (lf 7305766425083811184672) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 1071971072872398928) (lf 13221666949)) (node (lf 95668720124038) (lf 1117019160485757030) (lf 95668720124038) (lf 95668720124038)) (node (lf 129207314768067) (lf 981894675969933366) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738633) (lf 1103509465343000646) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 3244399) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1026937269984591896) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 119859653066816) (lf 6107586627) (lf 6107586627)) (node (lf 140203773485263) (lf 6272586620770541846548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10404368998033136959498) (lf 864776894657298443) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 864785690750451752) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305051) (lf 1117021358502264908) (lf 15101305051) (lf 15101305051)) (node (lf 2105581) (lf 882806692101259286) (lf 2105581) (lf 2105581))) (node (node (lf 53330676293649) (lf 954868679756480523) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128261) (lf 94563100704812) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789635) (lf 1103473177566429196) (lf 15369789635) (lf 15369789635)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3244363) (lf 8560226107782356140102) (lf 1138699)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 981901273039798326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1117018059967332376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916741) (lf 13422395464) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 7305649324896429572116) (lf 1007667) (lf 1007667))) (node (node (lf 1279039888305635340) (lf 94567328481320) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 136347495350312) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 126458065109076) (lf 123710025195727) (lf 123710025195727)) (node (lf 140204310388959) (lf 828750302701420570) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1008911880453062800) (lf 1117002667811340360) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276696404100) (lf 8043681230626878980140) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108474425541) (lf 1103490770423824406) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 7305793452179133595690) (lf 1204357)) (node (lf 6778298403) (lf 14227767307) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 134702523793446) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907479523466) (lf 3440987) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068532859376786292772) (lf 123151745204248) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 1144039658134208566) (lf 14966972619) (lf 14966972619)) (node (lf 1062978719843958954) (lf 7674593209172499939340) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5704458261) (lf 85763786211339) (lf 5704458261) (lf 5704458261)) (node (lf 20669939732) (lf 1116978477548355612) (lf 20669939732) (lf 20669939732)) (node (lf 1843413) (lf 9371999941716876279880) (lf 1843413) (lf 1843413)) (node (lf 8523817079) (lf 8191210134026410508308) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846487) (lf 900814488306286603) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 139646433067048) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212113) (lf 125359358771296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260675) (lf 7674593220167616217120) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3506485) (lf 909834889216999492) (lf 172037)) (node (lf 30239321546787) (lf 15033491552) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 9150638997438796218412) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 134703329247300) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3391845) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 1053952271081603096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502259728) (lf 9150485886046581620800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438324303) (lf 7453376395475658784780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1252017190694215698) (lf 125353386082328) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16644571321) (lf 9371900838335818137628) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844702937114) (lf 1117012562409111628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 25233924200) (lf 7674566193072293806102) (lf 25233924200) (lf 25233924200))) (node (node (lf 12819095703) (lf 116557561364534) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1035953265466703912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 9372063007504822370404) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 8560172043696106668064) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3195205) (lf 7674737351848366751806) (lf 1630343)) (node (lf 1035923583015338118) (lf 16644104312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 13422362678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282128667113555558440) (lf 1103512766159634536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 1144030862041055256) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 123158187999296) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983758) (lf 6125039689778361270292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 120407060603027) (lf 954848891969896476) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672799) (lf 981879282806915112) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101304989) (lf 8412697198885266473044) (lf 15101304989) (lf 15101304989)) (node (lf 1941725) (lf 1044936278686892054) (lf 1941725) (lf 1941725))) (node (node (lf 106113677910173) (lf 12885426187) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943860034904068) (lf 1026915279751790636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 101164466003980) (lf 15504007331) (lf 15504007331)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927)))) (node (node (node (lf 614411) (lf 3457357) (lf 8781695128555888640080) (lf 614411)) (node (lf 10994736874783047434250) (lf 116553870016536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 1053958868151468086) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1117021358502264856) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 116561655005256) (lf 14832803989) (lf 14832803989)) (node (lf 13651140118577370775602) (lf 828753600833699860) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 88521223397517) (lf 109960491499560) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 12885426216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 136353669906516) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153061708850118846) (lf 828753601236353050) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2886000675) (lf 119852807847947) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558448218178) (lf 109962706092076) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 128108474179749) (lf 1103473178908606496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 909828290939273254) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 7305766428382346068006) (lf 286725)) (node (lf 12013838499) (lf 1105996) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1026915279751970860) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 1103473179177041956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3260753) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 900814488306286616) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 1026940568519524406) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245347) (lf 828747003226963980) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 85765531172892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827015) (lf 9150566955237920948296) (lf 1827015) (lf 1827015)) (node (lf 2023651) (lf 828759098391920660) (lf 2023651) (lf 2023651))) (node (node (lf 88521223348365) (lf 116553870016523) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 1026930672914726952) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612319) (lf 9150593986731289870426) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067233) (lf 882806692369694746) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335431) (lf 3457325) (lf 909828291610361904) (lf 1335431)) (node (lf 6778298373) (lf 1026940568519524363) (lf 6778298373) (lf 6778298373)) (node (lf 114912455614661) (lf 9371927868729675431980) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 1103496269055787046) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 3244383) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 981890277923356696) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1117021358502264886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742765) (lf 828759097855049740) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 9060139032) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 9371810766343270563868) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040009) (lf 1008922871206674508) (lf 2040009) (lf 2040009)) (node (lf 7986798647) (lf 8560172037099036901396) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 1008900880973791243) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1053958868151468072) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490641) (lf 9371999954911015813216) (lf 141302345490641) (lf 141302345490641)) (node (lf 3449251) (lf 882806692772347936) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 936857586492899398) (lf 4630618117)) (node (lf 56628540203047) (lf 1053967664244621323) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 105558217064502) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 134705745166440) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3457383) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 119852807847960) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751184) (lf 1035933474257207360) (lf 123159329751184) (lf 123159329751184)) (node (lf 13503516619794991923246) (lf 8781559983183671934988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768341) (lf 196619) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752142506) (lf 8634103132980131954716) (lf 12752142506) (lf 12752142506)) (node (lf 122610245001371) (lf 15301640268) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302812360888) (lf 828753600967917590) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342749213) (lf 125351036895243) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505150531) (lf 15435874344) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181492323) (lf 9372063010803357253738) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4899282961) (lf 3227975) (lf 8560199085085080240196) (lf 4899282961)) (node (lf 57727649128487) (lf 1144050653854679160) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 123151745384502) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 6124985642184786214924) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3375481) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1026943867054456856) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 128655746220096) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 7305631310497920057364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 1008892084880637963) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1116987273641295912) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701903) (lf 8634085149367948017748) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529086) (lf 8560172038198548529174) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123708011454621) (lf 981894675969933323) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 7379562415175108132908) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162520101) (lf 1103473178103300116) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195163) (lf 7674737337554715590692) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8560181054193896308774) (lf 548875)) (node (lf 15235080355) (lf 139646433067019) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1144008871808434220) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1103489671851704356) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1026915279751708696) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1144034160575987766) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 828750301761896460) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 450611) (lf 981870486713860124) (lf 450611) (lf 450611)) (node (lf 1630359) (lf 8486529204579442917448) (lf 1630359) (lf 1630359)) (node (lf 1859763) (lf 891813891221798932) (lf 1859763) (lf 1859763))) (node (node (lf 720662262378037388) (lf 126453166161960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695665) (lf 1144024264971190312) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 126458467762266) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 8560172040397571784730) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3211569) (lf 7305793455477668479024) (lf 1597579)) (node (lf 94569074278532) (lf 14630871130) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 9150593961442522431532) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526567) (lf 1103509463463952426) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 12885426200) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1144050653250650166) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726117) (lf 891813890684928012) (lf 15906726117) (lf 15906726117))) (node (node (lf 116558232961156) (lf 116557292929048) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512780695877238806) (lf 9150485866255372320796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354475966664) (lf 14227767372) (lf 136354475966664) (lf 136354475966664)) (node (lf 17114783975) (lf 8560181044298291658772) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829787) (lf 1053936880133685292) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1053962166686400552) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 126459138850916) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 999900283084193824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 936859785516154954) (lf 11074117765)) (node (lf 10847144912193109426215) (lf 1144039658134208523) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410416439491) (lf 1116998268757737526) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500755017) (lf 1103490773510832196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574581133446) (lf 3441003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 622616) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8412670166292385923136) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485287) (lf 7305586274501646270484) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1269787) (lf 139646432641035) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 128653330300956) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253801626) (lf 1117019159478976588) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1007725) (lf 7305703369191469744150) (lf 1007725) (lf 1007725))) (node (node (lf 35736342732817) (lf 1138742) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336097181701) (lf 16643981352) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181459491) (lf 134705744666728) (lf 7181459491) (lf 7181459491)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989886728896516) (lf 3457353) (lf 7674755370644922777670) (lf 1188989886728896516)) (node (lf 7046766629) (lf 1026906483658555416) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 622646) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 7010429357724455305228) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622121) (lf 1144037459110920216) (lf 35737416622121) (lf 35737416622121)) (node (lf 186922681647124) (lf 981894675969966152) (lf 186922681647124) (lf 186922681647124)) (node (lf 974899) (lf 6125057704176870785044) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 10470121500) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 125351036895272) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357932668928030) (lf 125358553464916) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304358887647) (lf 8560226081394077073430) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008911880453079196) (lf 13422878792) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 8412580083304722071596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134550210374361710628) (lf 1103473178237517846) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 9518817198302440800260) (lf 3457321) (lf 7305703380186586021930) (lf 9518817198302440800260)) (node (lf 1351717) (lf 1026937269984591883) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8634031084182186917932) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 1103512761596231716) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 5100716056) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1035953265466703926) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690250) (lf 828753600296828940) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5704425491) (lf 109960223064075) (lf 5704425491) (lf 5704425491)) (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 14966907031) (lf 126457259802696) (lf 14966907031) (lf 14966907031)) (node (lf 2007269) (lf 1044936278552674324) (lf 2007269) (lf 2007269))) (node (node (lf 990879889489035404) (lf 1138728) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119024) (lf 128649974612008) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457250336) (lf 136354072559706) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195139) (lf 7305649331493499338784) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 891817192172601406) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1144034160575987723) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012101) (lf 9150611975841031946284) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 1103496269726875696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 981894675969933336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 8412616123096857378880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 119852807421963) (lf 30238247673875) (lf 30238247673875)) (node (lf 16644571321) (lf 8412670146501176623132) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 1035947767908483148) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307161192) (lf 7305604289999667413014) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671579287) (lf 5100716043) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1053965465221333032) (lf 15235342531) (lf 15235342531)) (node (lf 17248821409) (lf 9371999957110039068772) (lf 17248821409) (lf 17248821409)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 1071984267011932264) (lf 13221798021)) (node (lf 1035923583015338118) (lf 15704342539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 1008916274136809526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738601) (lf 1103512763877933126) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1035944469373550616) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 9150566950839874437184) (lf 1745107) (lf 1745107)) (node (lf 140203773485231) (lf 828747003763834900) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671595675) (lf 864776899690758172) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 900814488306286632) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 16643981388) (lf 14832853205) (lf 14832853205)) (node (lf 2105565) (lf 891813891356016662) (lf 2105565) (lf 2105565))) (node (node (lf 87045020344130017658339344) (lf 981890277923356683) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 954857684640120876) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 765688910721662988) (lf 15369789603) (lf 15369789603)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106507) (lf 3342667) (lf 8781587036667273412678) (lf 106507)) (node (lf 10994466657705893576714) (lf 1144000075715018776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124497688531386380) (lf 1008922871206674486) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030211084363) (lf 7674512144379207122956) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1144039658134208536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 1117002666804346952) (lf 14295916693) (lf 14295916693)) (node (lf 811091) (lf 7674584206371291693076) (lf 811091) (lf 811091))) (node (node (lf 1279038238836817932) (lf 9060139048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 139646432886824) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 128657088397396) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204310388927) (lf 7305631313796454940698) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1335331) (lf 1117002666804314123) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 936831194120192022) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 7674737340853250474026) (lf 1335429)) (node (lf 3020234789) (lf 1117009264881107028) (lf 3020234789) (lf 3020234789)) (node (lf 5436416069) (lf 8412697176895033917484) (lf 5436416069) (lf 5436416069)) (node (lf 128108608643239) (lf 101166210834470) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 774704907278172292) (lf 3473755) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11068532857727317475340) (lf 125351036895256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 1053968763756265526) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 828755799320117260) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5704491029) (lf 85771235328024) (lf 5704491029) (lf 5704491029)) (node (lf 169328146415636) (lf 7379562406379015110684) (lf 169328146415636) (lf 169328146415636)) (node (lf 1745097) (lf 136352864600136) (lf 1745097) (lf 1745097)) (node (lf 8121147495) (lf 8560145015501272629268) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 900814492802809900) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 981901273039798312) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 126458870415456) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 7305676353091263610912) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3522869) (lf 936856486981271620) (lf 303109)) (node (lf 30239724216359) (lf 15033171979) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 9371999926323713490988) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 134703463465030) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3424613) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 13422362648) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 954868679756578880) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324271) (lf 7674737324360576057356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1252030385236410391) (lf 126452897726488) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819259563) (lf 8412724189696705167388) (lf 12819259563) (lf 12819259563)) (node (lf 12765696388194831515674) (lf 1053965465221333068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130793) (lf 8560009908611962896406) (lf 16712130793) (lf 16712130793))) (node (node (lf 14966579351) (lf 119855827861558) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1053967664244621352) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 136354877866086) (lf 6913040483) (lf 6913040483)) (node (lf 3244301) (lf 7674737335355692335136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751668229) (lf 3227973) (lf 8560181067388035842110) (lf 2751668229)) (node (lf 26940786663461) (lf 16643981323) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1117002666804314166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757367775272) (lf 5534689831825006821388) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 663569) (lf 3359091) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 1026940568519524376) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 9371954901322555981888) (lf 1794259) (lf 1794259)) (node (lf 1144045712696983726) (lf 6272613642368306118676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14698127515) (lf 954848888546885643) (lf 14698127515) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 1008900880973791272) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832803997) (lf 8634058127770183745620) (lf 14832803997) (lf 14832803997)) (node (lf 140753864851676) (lf 1071957876451164182) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 123705863954589) (lf 1144019866924613643) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 1053936877918666796) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 1103490769752735756) (lf 15772442819) (lf 15772442819)) (node (lf 3277079) (lf 936849888569327652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155211) (lf 3490125) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 125351036780568) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 14227767350) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609034) (lf 7305586270103599759372) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1144042956669141016) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 9150539933640156676168) (lf 14295802005) (lf 14295802005)) (node (lf 2023669) (lf 7305658332095684329492) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682651) (lf 9060319272) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 1116998268757737512) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 139652204838996) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 7453232287984164061210) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3422871587) (lf 123151745384459) (lf 3422871587) (lf 3422871587)) (node (lf 1468229558850879559) (lf 9150485875051465343020) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 9003074085041039229124) (lf 134702523744288) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 936849888703545382) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7305793449980110340134) (lf 548869)) (node (lf 15235063971) (lf 622603) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1053936877918847020) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 1103478676735262756) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3293521) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 94563100622872) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 1053962166686400566) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245323) (lf 7305604284502109274124) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 864776894657396764) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023647) (lf 8634085142770878251080) (lf 2023647) (lf 2023647)) (node (lf 2023635) (lf 7305703368091958116372) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 116557561364520) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197744817) (lf 1053952271081603112) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587343) (lf 8634103167064992415834) (lf 17114587343) (lf 17114587343)) (node (lf 17249067201) (lf 936849887898239002) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597575) (lf 3506477) (lf 936849889374634032) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1053962166686400523) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 8412724198492798189612) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 936839990213214246) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385035) (lf 3277151) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 1008911876090232856) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1144042956669141046) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 7305703363693911605260) (lf 7315693645) (lf 7315693645))) (node (node (lf 85771907383428) (lf 109960223064088) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437260579116744491030) (lf 8265042150715703230492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101239497) (lf 1026937269984591948) (lf 15101239497) (lf 15101239497)) (node (lf 17114800375) (lf 7453376399873705295892) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112407) (lf 1026915279751708683) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 14227767336) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 136354475212896) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 891813892027105312) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 999907981276201030) (lf 2483200005)) (node (lf 10846928735012546469922) (lf 15301640203) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99739700883462732043010058) (lf 981890277923356726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 127555697860712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3309929) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 125351037075480) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 12885524544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13503584176538449985582) (lf 5903633724897170210836) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677910037) (lf 1138712) (lf 1677910037) (lf 1677910037)) (node (lf 12752142490) (lf 125354795368476) (lf 12752142490) (lf 12752142490)) (node (lf 120410684874907) (lf 1117018059967332428) (lf 120410684874907) (lf 120410684874907)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 53328528793625) (lf 126452897726518) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042021443) (lf 1144040757645852712) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024067) (lf 139654620758136) (lf 6913024067) (lf 6913024067)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4899282969) (lf 3260743) (lf 8191291225207982391364) (lf 4899282969)) (node (lf 7046766631) (lf 85764591550488) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710733) (lf 125351037075510) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 6272559594774731063308) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1053965465221333016) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150639008433912496192) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 8191075026037589147668) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236565) (lf 1008892087766876188) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 1144008871808172072) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 123159530176596) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902398014) (lf 7674737329858134196246) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454609) (lf 1008916276754251848) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 864785691555921964) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 134702523645972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 8560181053094384680996) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 8560226090190170095654) (lf 286739)) (node (lf 12013887651) (lf 981901276059746388) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 8043735273822407524396) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 1103490771363348516) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1053936877918584856) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1026943867054456886) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 7305631306099873546252) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 9059893259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417827) (lf 1026906483658653724) (lf 417827) (lf 417827)) (node (lf 2023575) (lf 8634103157169387765832) (lf 2023575) (lf 2023575)) (node (lf 1728691) (lf 909828289731313684) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489084564) (lf 128652189450280) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 116553870311464) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 128657491050586) (lf 53332689952801) (lf 53332689952801)) (node (lf 1157564758855778496) (lf 7674737332057157451802) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1335443) (lf 3244337) (lf 7674728336952530599984) (lf 1335443)) (node (lf 125355869642914) (lf 1117012563415990362) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 9371954890327439704108) (lf 15638012103) (lf 15638012103)) (node (lf 127008828350631) (lf 134702523875376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9961593105864873607178) (lf 3408225) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 130304007577741) (lf 1144019866924613656) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388905489) (lf 900825483691229248) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726061) (lf 909828289194442764) (lf 15906726061) (lf 15906726061))) (node (node (lf 954848892909928580) (lf 116553869885451) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503480342) (lf 1026906483658948636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 1117009263874179148) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 7674755343157132083220) (lf 2089207) (lf 2089207))) (node (node (lf 10805829783) (lf 11543085067) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 14630469672) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 9371981942711529554020) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 1044936279357980704) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 999913478834339920) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 15436144742) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129206509461699) (lf 1144019866924613686) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500754985) (lf 1103496271069052996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 136347495530520) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 116561118134336) (lf 5704933443) (lf 5704933443)) (node (lf 131407411994831) (lf 7674521155976508391444) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404098780955983101962) (lf 85771235426332) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 136349911810076) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 1144040757645852748) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 25502367852) (lf 7674638250666331865110) (lf 25502367852) (lf 25502367852))) (node (node (lf 53330676293661) (lf 136348502523958) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 17046683688) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1103463281961631756) (lf 15504023779) (lf 15504023779)) (node (lf 3326223) (lf 7453250307880231714852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188989886728962052) (lf 3162443) (lf 8191264204709729747014) (lf 1188989886728962052)) (node (lf 7046832169) (lf 1035913683047514136) (lf 7046832169) (lf 7046832169)) (node (lf 59928551661581) (lf 136347495530550) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080093896) (lf 7231790286609372577804) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605737) (lf 1053967664244621336) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531270608053633044) (lf 1026930672914759752) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007715) (lf 6493992585651732906004) (lf 1007715) (lf 1007715))) (node (node (lf 10477894764999764770828) (lf 1116978478555529244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325151) (lf 128649974431784) (lf 17114325151) (lf 17114325151)) (node (lf 12913288357382577569822) (lf 9150611997831264501844) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304358887615) (lf 8560289131788860375062) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8265006124671624773776) (lf 13422362635) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 8633941012189639344172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568224772871192612) (lf 134702523662358) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375389) (lf 7305703377987562766374) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 936849888971980842) (lf 1106053)) (node (lf 2751766563) (lf 1053958868151468043) (lf 2751766563) (lf 2751766563)) (node (lf 5436416071) (lf 116559775957036) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1103475378334548006) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 702640716170477700) (lf 3359067) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926672416805) (lf 116553870131224) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 1053967664244621366) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690218) (lf 7305658327697637818380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1946361877) (lf 9060319243) (lf 1946361877) (lf 1946361877)) (node (lf 1466515) (lf 94568469331996) (lf 1466515) (lf 1466515)) (node (lf 16577716375) (lf 128656283091016) (lf 16577716375) (lf 16577716375)) (node (lf 2007253) (lf 1071957876316946452) (lf 2007253) (lf 2007253))) (node (node (lf 1302559) (lf 139647305891880) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 622632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 193520556703776) (lf 139652607492186) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227907) (lf 828753601639006240) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3424565) (lf 936853188446388286) (lf 1089541)) (node (lf 125355869642884) (lf 1026943867054456843) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 9371972904725949218860) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 1103509463866605616) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 1008916274136809496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396576851988690042896) (lf 8633977051981774651456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438324327) (lf 7305793435686459179020) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 30238650343447) (lf 123154362794008) (lf 30238650343447) (lf 30238650343447)) (node (lf 2031801) (lf 8634031075386093895708) (lf 2031801) (lf 2031801)) (node (lf 12765696389844703002698) (lf 1053962166686400588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 206716307161192) (lf 828750302432985110) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819095707) (lf 116557292929078) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 15033172008) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 136354743648356) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3547567) (lf 7305793463174249873470) (lf 1237127)) (node (lf 126455045701766) (lf 15704612970) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053955576127045770) (lf 1026930672914726966) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 57731139051561) (lf 1103509466014089296) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1053958868151468056) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452495) (lf 7305604288900155785236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120407194837147) (lf 900805692213133323) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956063) (lf 94563100622888) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 17046683724) (lf 14832853149) (lf 14832853149)) (node (lf 2007277) (lf 936849887629803542) (lf 2007277) (lf 2007277))) (node (node (lf 87046200935750735069642768) (lf 1008911878707740736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 981879282806997036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 1103478675124649996) (lf 15772475619) (lf 15772475619)) (node (lf 3162391) (lf 8560081973902582349860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 221195) (lf 3375437) (lf 8560289158177139441734) (lf 221195)) (node (lf 90068884478223274941366282) (lf 94560953106456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124496039062568972) (lf 1026937269984591926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 59930564976683) (lf 8191020978444014092300) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 15435874328) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 8043735289215570313288) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 8560027921910960783380) (lf 811059) (lf 811059))) (node (node (lf 1279039888305586188) (lf 3624206347) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 954868679756480552) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 9150639019429028773972) (lf 123710025195679) (lf 123710025195679)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2617548835) (lf 1144024265575612488) (lf 2617548835) (lf 2617548835)) (node (lf 1468216364308684866) (lf 8412616112101741101100) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 130307766132933) (lf 134702523695130) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522845) (lf 882806693175001126) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 8191264189316566958122) (lf 1597573)) (node (lf 55528357437477) (lf 1144030862645379156) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 8634058105779951190060) (lf 7047028805) (lf 7047028805)) (node (lf 135805726957799) (lf 1103486373450989606) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 139275) (lf 3490139) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 128649974431768) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 15435874358) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613))) (node (node (lf 5704425477) (lf 9060024344) (lf 5704425477) (lf 5704425477)) (node (lf 20669825044) (lf 8412580074508629049372) (lf 20669825044) (lf 20669825044)) (node (lf 2040021) (lf 139651399532616) (lf 2040021) (lf 2040021)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612447) (lf 94563100622859) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1008922871206674472) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 9150621011627589025888) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 828759099197227040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3359031) (lf 999906881764573252) (lf 565253)) (node (lf 56628003282983) (lf 1117015861950873696) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174317131) (lf 136350985551916) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076843046387410583718) (lf 134703731900490) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3457381) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1117002666804314136) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751240) (lf 981890277923455040) (lf 123159329751240) (lf 123159329751240)) (node (lf 69826438291535) (lf 8560181039900245147660) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1252030385236402194) (lf 128649974185995) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12819259547) (lf 8634085118581622439964) (lf 12819259547) (lf 12819259547)) (node (lf 122610379350171) (lf 15033172044) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130745) (lf 828752501456273430) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966841503) (lf 119852807667723) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 15301640232) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181475939) (lf 139653412798566) (lf 7181475939) (lf 7181475939)) (node (lf 3260685) (lf 8560181050895361425440) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4899282949) (lf 3342661) (lf 7674737355146901635140) (lf 4899282949)) (node (lf 2751782949) (lf 16644137080) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 1144024264971190326) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 5682263784414951669772) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1053962166686400536) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 8486529200181396406336) (lf 1728707) (lf 1728707)) (node (lf 1076488969238724782) (lf 6493974571253223391252) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14698143899) (lf 954848892238331932) (lf 14698143899) (lf 14698143899)) (node (lf 96114251527134608588390430) (lf 1026915279751708712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 119860995244116) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 7305766419586253045782) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 109960223096904) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 11543167020) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 909804098797781004) (lf 15772442787) (lf 15772442787)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1269899) (lf 3178833) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 128649974317080) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1117009263874179126) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609002) (lf 7453160222693544607756) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 16643981336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 8412697192288196706376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 7674593213570546450452) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 5100601355) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 109956263641128) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 9372062998708729348180) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708313116862) (lf 7453250302382673575962) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6644097059) (lf 125353386082380) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558850871362) (lf 9371846803936382615596) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9003074085041039229092) (lf 101165808181280) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p39477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32405a91eca41316cc26347cf8f9e02ba903c7610add48163b08360a4070a341815201829204ea8ffc0b523fb031c18151fb8cf6112a852c58f214947e68cc8882a3ef09bc20c8798a3eb1e7c1fe51c78292471a8f9c7c5015d47c614682f2846f08dc12451ef8e860cd246fc8fb11be1bea8f6c5b30856131a8f5c25f007a01a28f4d199105d479e0a480d904c60b0440851e5807e107c03551e386ea0bda8bcc58f097545160cb80b5018e1d841af8373060d20468bc88a91022091c0078005228945e63da87df22f145be8b7824c90932354424514f815e453c0ec51e1816a031c18351df851a0bfa8eec7db0fcd454e00a80af22a61e528edc8a91039476606584c690bb238c42e51d784060ada435c84d10d547561bf83069013202405751d3809a0a948e8c20304591f1e3e380aea2ab02bc8aa814ea14b02bc25d90a50f89473e8cd81d4a39b46643de512b80b244aa13ac07904e9472e16b82b4a3930bbc1be51c781b2066c0ea81390fb61ff28dbc0e7236d47160758306a387222442687c2a383207445487c0a37f039c15582fea37b03ac8ddc2d5060d463e03e80e70556463a8dcc8e910a12cde8dc811702362cda8dccad7023a29c28dbc2ab0605094e16a82528e6f1cdc8dac74f11ce23ec47c51b39072205646d8814a363101428c511f899a447a3d3c7a7112544ae16a912aa35f13242c951ad8e361cda44cc8fb113146ae21684c2a3531f6c40d48e991d623a2866c7cd015d223647d888c902f205c86682f08f471e8c3a7512f81ca44ba482c907120a44628d3c49701994696251858aa347015c0dd8142a34302bc8a98818a33f23cc40b519d86e60bda406c8e31019466e3fe919991c61ec28c9c2632325465e0a481d4a32b03b42d981f0a2eb20648ba82f2a32700ec03447bb91ea1eea899d13305e5426637d874f213223723b3c7ab0ecd46463d59118a31f013404a518d80f207ec8bf82771016462e47a8818a2df45bc406516783ca0e6a404c7c511e61ee23d0c0d5052a0bca3cfc86b015e1e843e74793901220443c9879f0f5a21a48b351898f9202ba3ccc0af0f8a1f243c987990f5a21948b3d16700d9461e1cf9185815e0fe43e4918391c621928c0c811115221a28bfc1fb049145f6308917b87460ffa8bcc069000604e28bbc08b05e21eec8bac8f5105945ce0418491019945c68b880aea2db45b405747db91c61f6a8b8c7db22df238c3e4516d8f96430c09c516b815e1f248b4c7990fb604fa418c79f1061459e00383f8a2cb0134116512f80fa061489747d791e61f5a8b1c03d01b20524898c069015e44c43d6516185c2457e02c82528fd323543f45141a28220228aec1a10271456e47988088fcb23d43f2486191e621828acc0af0f92455e3cc886507ed45563f2915391ea1f1a8a8c7f903ad453e89887f8a29b03ec8a5c0af0f9245263cc87db0275451e07e81428fbb1f7446a880ea28b04e403491438fae450647987aca27f1fec3e8c8f50fa144f63cf8810a2772424465c8fb119544e616b80e7060508de40880af0f3e1f32117c22f003a08da89bc1fb048d44d61789133815e20ac898c8f30f8944be0258094a25b0164170912b8402094a894c71b0eca449e8458734a24b007c019822ca2471c8447bc7650f5724143d5884591ee1d3a3d4c7a910894486105820d0e21447e276911d91261ce43d3c7a711dd446e0e58592a2331c6c87f511791ce20d647d88348f4b23a43d2885106ed44561738376a2071d3c2ca910311f1444e45987a710a60de2888d0b90069443e101910d809a08c2885c7230ecd44260e88378907f241c41f51078b224416446910391f622ba880c1cf06f143fe3a38766906f20dc1bc87a510a143f618d90bb8e9e42ec41b50fb861a090419448e191c21bea447c8eb111d225e44b89070fdd43e6393877aa1ef03b41cd50f580a208c2879c88b21e3241c44b50ef8df6226c47588e0a1db0d1c1a48315051543ae3f990e991d620da873c21105be0a2a872c2db0515438e2c884c991d223ac45844bf897e02e426450e18f061d1286fc72306aa0ca286ec01b00620faa86dc20504060d2a86cc3470696020410182dd0515435e1b38346a1ab040409345af876216ba869c08309320ec422e50d181fa049a867cd451aaa191c6a550cd91e620aa865c7870eb9432605c80c903d5431e02d87310815431643390c391aa1f72860c40b0c4b186c3128710a17f02fc0628034a17b1d3c45e90bb91d623f285cc205040e1c4285bc4a3019942d623e84b8a16715842ca48a391e6228a858c0fd025107ce05980c103dd07b60f980b503d942be2d390ad892a131a855c307018e07ba854c0eb214f0e2c18350a591e621fa2dbc2d90dc516be041849908a916962db85af0eb9166e2d2859b0eb916760d981e903d61e342ce875ca143020c1d590a0a147124c02d84250752102a850c49108a9427e3a7837711f223ec42747a391fa1e9441b88f90f46239c840509d8e96110c351853721371d3c44b9099920e23da340c74b0d46110c34050978e6e17ac84ac8e7117723ec45d50938e9e209446d88fea1231d2c221853ca11f18d412d508d820604340c7508b91ca42264838904a10f04340b150858cb21cea841c71f0e71136e26c84db0069420639c907f8dda0c6212dc20905b6096a83ec24104e1) (ReplayFast.packedGroup 6 0x4bde0d1814ea5eb0dfc16b8306a5e70d9406652f185ae06fc92750b7837e42da977c6e30dc24bb62eb869aa5d70e7c1fb52e98d5e0ae2973c7bb0ff54b8625192e0a5cb0b0430586c4a16f0b9485b52e38ba21a6a8c0d18107f9466e8cd81d6a5c31ddc95f52df88d6023296ec37306614b6e18c8835109e0dda96cc13b21861e6a96bc49309814b563a18670a5a70ac43ae418b81d2062c04b52d18c0e19ba967c3830eb94a4e94987aca59b0ea41f552cb846a4b2601983eca58f22d43e787ad10d601b4962c00707ed4b0e45a9150a58322d490a52bf85ca1b8a95ec59f098d4aee86d822ca573059409752b791521b1a3eac7d50f354ad6012822ca5670a3404c481981b60afc03c829100722062958d0b904694abe25083a908154ab63898334a55716d43ae52a9873e0fe2953c38106614a9635782b4a54706ec8a352a1834203ec09d529f8942033294ec3a908520fba94dc87f09694a663bb82e506e14a5e0178234a52b17ec1f752938fae23d2948c0e901314a3e8ed8276a51b1abc15b51c18116470413b481780f20a3c0fc8816a51703b40f55175857e07e48ba8276a5131d3c42a8378a50f0ebc1d68710a50b01341588098a4a3069445a524b85ca1dbc1b852478f0a1cbc2bc8778a4831eb491fc7d7027548f647e88b30b2145de06a8043052a45da917c0ed0981489e238887d11f9488640790c3027d45760a4915ca4331d0c33752178096061491f5207a26e202c8c5827aa40309348fdd18107f147de07d813e902f0afc40b517780ea45da8f9c07524951d9e3a38766a183016c86051e781c6491a8f1c07b23ed46461609216a31b121492051638336458a8bdc0dd245d45e62409178a2530b0c8f1510b80f647ea855c07b2479241e247920692070b349134901890e45ea47fc747232123ee07590aa91f3016c92848f583364802479c19b23cd23ae23f921891c701d491048e1858e463246dc051045923663a3912891af1d1c88546838e921a0a33fc7490cfd19f63a4867c8a771d2c29d45378e9614da0a7c077029d023e03a808e84ef01e413b415180ee05420a9c07702a5022e03a808a889301ec224444780f6111a046c075011909ee03c827a889701ec22547638e8e1d8a29ec74b0a7914e63a585388ecb1d1c3b247698e8e1da213cc07904f1235647588e0908723ac42148bd91d622f2468c8fb11f121e647d8878904323ec41047f191f61fc23cbc8e30f2d201647188048fa7238c3e948b591e647ca3c8c8f30f2121be47988d090af23cc437485590ae215241ec857107920a642b88288fef215c3fb48b3916a22ca44fc8b5113d224e45a889290fb22d443e47f5916a1fd2467c8db119d231646d88c490f7236c43d486d91b621b245fc8db117d1bee48386fa9193241c464484d909a2362455c84d11552226426888890bf213442f48a99152235a463c8a9118d201e4548806914f235445347ff91aa1ffa3cac8f50f29216e47a885a900723d4401474f92061d3a47ec9010e9d23e647c874e91bb23fc3a7479d91fa1d3a37dc8dd0df500563ce80148f371e6c00a47978f2e00523cac79500291e463c88014a39f03648e7528383460b241ae515d81f6457293ec19924f9094e02c8252a1cf020487350e581024392870c71321c14a0602890d4a15f03b485744558106115204ec07d0139026603e80988bff1c542ff508f80b2423a22bc08308ad116e041845a84af016412b425580b2095212cc05904b10a2e040828a8817016c205414380ae050a04ac07d0129026e03e809a8bfb1c542fe46058e2a1812300c7150c01180e38a860289ff1c5c27f47458e261d12843c07f210d058e03f816284b7016412d527f8f0a1d7240bc81704ed473e8e78068a28f015c8a3527d80ee03dc0b3814ea4f7177401a47b18f62238c41782f6a4f320e4412c8db1049464e06d9192a4b7041c1a6523f81ca025e03e8096905b015c92d481d8586037c1ba82f0903309dc40c881d11ea22a441687c105e2022c1b9923ea4ef17ec1f65275881a4822939c1b30b4607aa938c58b24df13742a7526d81da130a425c8a9109549ae3aa839490eb213443a52698f721f8e47987e2a4cf01d406a82950086022a932c2b924c7039c183526180fe06e4927525f8442425a92ec05924b706bc0a15259835e03323e5c201046502be05787cb11aa229c2b551a1a34209ea92bc2df0dc914d629a9098a4ab127c32152538f9602ba928c0ef09260332927c0ef249b1254066524b9012023a924c2d9060d1f5646a87d4a48f105c25b524586ea07525e3c761178d219603c916a8f9302bc3e488e310ca484a921c8610f59490603d879f243548fe0b281e8a47b0e8c8fd523b894614628b7d16f015d44de1639136a47303bc91a523790c621c647a8870a46b020416980cc88b3020c22c47c5815e1f1447987ad00da001411b523381d607aa8fac61123e91176041845ca463016416a80cca45f107425a5227834601dc913522d817248ae0658302a4530c8c408522781f64896191916aa44702bc3e488e310ca45f2910c039011d1f3605787cd1152235c364521f81720c1a90ed199103547de06d848523ed486e23e83a32433105c1fc521781b6122c30691f6a41b4834057521590fe12da909c41707f9484617286e0a41f0b7c370520d8f92482e8cc806ca3db)) (q (ReplayFast.packedGroup 6 0x525639285c521313a7614a8e9ca927020c03f85570a995246015915ea91f502c2c9548d912613aa501c6ab1405522e371869ca9133b8476a81691cd551f62a9947ca90f11ac22f8eae9353020c04089a8935b521c18d49a98d4e1a8c4d492e31359521e41e88f10e71521603e8081056e0acc3589468a90722fc41c5481861a045c18d547f861a0c6aa3dc07d00fe51ea8a9c1110325110645490cc887b10f42209152a8fb020c03f85750a993b4e0408ed328fa05a40b58edca8fb3b4c03e80811cce059c745547b8ab607940c84a038106020435286a914053b8e221867c92bf020c03f855528dd24c64af8117023a24c24afc91d0236257a76fcedb1d8e0c8c1318ee306fe3b7aa3cc4cd09d951de2218682a8eb13b4a39c31b28e320f444a532b80fa00a400c807f26560632a37c4d70a9d51b600c802b045951ae01c80688c3318643884f7191ba22fc2f44ed380fa020403f8e831ee205b47695371890a4dc2a34c019005608caa33d39d0cfd280e50192e314010cae38f832aa8cb0ab41815457907a515a195c32b0e721ea447854638ac214e2a30c08300fe49baa2fc0bd01620c0a9d9d3b30f3951769eb84eaa8b71cd447394599176234437785eaa8af23c439a545585aa5132a29c04f01312e065d08b8f07962e02891c7470d4a1adc8914211841e084438854518e2208441a5544f80f20afc866544d84020952a25c48507460ffc91b844aa89303bc262544783ee1e4298ec3a9263945f6244917ca88b18441fe544380f6121c45a544184de4002a1fc2cd03564622a1ec04b01ce0a8404c543b8e421d92a1cc0eb286f06c4066543581d650ce0d980cca8630b4c181542f8926130aa16c6531a2950ae32686471a21241648288e4a12b425439a54298b7e17baa13d405019a01fc1a549ff8e3e1cd24efd42713be0f3c4ff542787a20f244f4542588c6117c737541fa83e0ce2a11d1b52105507e0d8941ea6b74d6c1fb542188aa1a72a0fc52303e150762508778a83703b40728e74a6db11fc20b832fa6da0ff2193c3270dda0cbaa0cc67b22e9505e01c8463011950562998446a827014409654118c6a0952a07d1f9096d5036266909ca81722cc47e540981ba11f48a554078cf61b1aa02c08105ba0332a01c0f501f6397aa00c7950f5d487690e8274a7ff0a449fec1fb04e94fee02a93f98bf608ca9fbc7850ef14fd605c80b70eee1b829f9c2bf03f20a3c13b53dd891a18241fc517189324f7209ec19b22e204f29f8c67f069e09cc1a253ef8a3614841f553ed855e0c26073809886030c2405b8300a7d743a442853e9872e061c3ae53e78b264f96459890ca7c71e2c3ae412b8262006c09553e185ba0dc29efc0e909894f761d8840a87e70c7437b85ee87d30fa400f83f2a7b70eac1f553d9861a20f418c53d7912623f29eac5610b254f4e3509384a7a3223445d85e90dea13aa9e7c3d108ed4f3626b84fea79705740c953c990f222ba9e3c30d06aa0caa9e2c8dd119e1a0a9e1c28306954f062e88694a77f07941cb53bd869e0d1a9dcc55727714eee4578590a77305742a553b78ac214ea9dac07700f64e04266889b2767223c27653b18e361ce29d7c8e70e714eb645788b1111a23a427686eb0e714eae2ea85d300694ea626b8548a74f05749d2c4dd0a954e8e8dc8378a743078c0ee80cca73f04740ba539d919e23729cdc34f06f14e661418696a72f1d3c3738738a72b0a0c1a2539390f622729c8c20305154e1603d807927094e3e3be877b068a0b7c25186dea71b46d439c538b80ee01d49c4c1cf02e54e1e44d88e90e714e162df8682a7071e343ae5381899a14f29bfc869230644f48c4800b04914df603d848911694dee03e80e501994de600d822ca5cf0754973808aa6ef013c04b537580a208ca97ec0ed25f94dce3dd8862a6e30e8c20c936f87f24db6921806ca49b06cc076924c92032404862813ea6d71f5c3dc536982da022a9b3c71504654d9601f80db04de107c03653638bae1a529b0c0d508ca01148f9535f8ab606529aec03f08260fe49add24300d53aee76286111d754d66082882ca6af15f4843c4dd0a91150e2a19086a6ab182436253538e5e1dea9a8c2d706054d3e0d3832302714d362fd843507d94d2e26e85530ae215228e0c2c703f647029a4c0d7008a11ac04752e38d5a4b8a8bac28f22e94d1e18180cb09854d163d6806ca40f0b1c0fd8323240d4d0e0d7838503e14d0621b9218a4f703bc18150798bbe49ea837d06f0902122c836506fa0f211fc837533f8c5618c4388533d81d606140258096a67715743ae5339876a0ecc388515580f20b248aa51a180f20b248d05141a282092299bc5b3097d4cd616b837f263d4cc60c4933126670e443ae53318b4a0c1c997c0cb09894cb6249840aa65704b42ae8190a6530abc04c532791aa226c29b51a9a35209ea992c4cd0a6d4c8e86d8232a64303dc0a7518183ee47ac8a0824684974604125531f81de0c1a97cc0eb25f14c76214840aa6371eb498cc48111694c5e02b81bb01994c562fd8670a627236c0178126a6231cbc3c285790ef94c3e01c841d08d601ac986d1cd01194c2e3db8889097545463eb9150a61317442fe530785b20c0a92cc05724b14c161c2930385ae4712980c2cb23114bfe2978152a5fb169c0f752fb8f0e1dea97cc385060d) (q (ReplayFast.packedGroup 6 0x460c8619189001204eaaaac58d2aa9559e2df86a10bd5559648f90851291558e2e785feaac3074c11b555f8ce219bc2e78602aabb030c05986710d620c0aaaac915066e5552aadc2cd2451190641a831e8c7b1904382863caab3030405981f0aaab260c20680c5016655542638f10aaaf3d4c0a48fa4aaab260c2068915018a02cc02d852d09fa131caa85553811a3ab2aa8d0452a9f104c81e5515881a544a94ac027002e4a527bac5fb2a293a1e7438f7502d63a3a743c16d02ce3a1a7c5d05712063e2aaa6c5f70eb9552e02d80571e72051c772554987da13faaa3c9111169551638d8762aa83097c48f413d86460b3409e553f870207c2a9ec3a3088d45360d0914ca3eb0c8c16689130279281647389e3906a0c624c1c4ad140925d606080b303e2293a48ac98312ea278c3a18915018602cc02d8059082e3fe44c883072a2d2456a9e8525018225d405981f113c61d0c4c1805b00b2015c48a89e713623e9c7cb8f371f5a11fc19180dd026e3e8c94c8fb1059e47d24f1c9751306250c292851f018202cc0f8953f0046005c09680c1016607c44f389e32a8225e2aa1c013000a4dbaaa0c11b2a5954fe02d80570842105c7b581491f7d438639390e0aa7b1494493553787b2216c3d7552b883a3d824bac97512854dce02d8417083a3c7a527c0571e3925d628f898312ea4dcc5278743004e005c29283ef13da016ca8fc417083a40e2527ca4f13214dce4ba874300b2015c01180171e8a051c0968efa9df31eb443083f69dbf4dcc04649758a4a25d24f4c6b1219525d63c5898313d23b2420b805b00b2015c2108067201a25d47b54ec98e561d124f4c9e9136127ae358875c93d327ac02c80570046005c395851f13c604b408d89e91d9127ae02c80570046005c395851f2946278c4bc812d023627a4781826f02923be41c58ede93d325e400b8025048227aca8e89e9046608841338ef6a6bb046c27852dba3d61eb412288b4a4430c3496d4a4f8cbe293a7e4c39f26b93f1e02d80591f8e09a47f74a4f939209045274fc1a9060c627b7d1e905e53da60a38942938f247ca9b89249307250c2928983138d3c7678e814902963b2a78ecee1028e3cda773d221049d277e01180170259260e28f85071ed23b9c3a195131306016c02c8027002e0fac78e8fc11f7a3edc7cd952b0c1a278c4f5951d13bd3c7602d805702923c744f34f698182147c28380b30046005c0f8951313063da40968f109ed3015c7a5c1471ead260e3a18fc9130625e24e3c51f138d3c6e0a48fac938f14944e39513209d3b9e06280b3098e547a4e3c52512861cac02d80570a321c2c02c87430c7e271c7a58023002e04b47b4814702923b9a4e3cf4b018202cc011801703e20e04096805b1ed2051c78d8f331e560c8c30689c69ed3016c02b8f6f1ed2106413389789e97016402b8023002e3d2c0a3812d1e0154ee1b99530aa73155c0ae818e93cf279c49381d113a13b3e0a4814b1d9d54ae7db841f1f813c767b384191ed9260e48f805b0046005c4c1812d02363ca420c8f3092eb25d448f87430046005c0a481470646147c0968ee907023c727e4c017004a3f24119951d00b2015c03389b113d609048078f4904de05247f8838b2a5554de120893caa6b15741f5553380b6016420c8267201554c606180b3060d53561b38398a9a7534ca6a552f8aae1d72a96c0591dd2099c76d552b80b23e6c1338fc09f930164a95826d04ce3f22a95c059201e097c7f4552982923e9aa93c26304be3f4aa92c2372a47004c1ff552184c6247aa8fc0571eae05247d5551d80b60164a8dc5cf0c7d546602d825f1fb5545e02d82632045545600b80250465544e06280b3098d54463d98867082e0fdc003806aaa1f1a443498638aa1b0b0411b550b8f260922a79c70b0e1e084a934c0d7034a05ac29992df24d253caa84c1f72a0f0b3c124520b896a482c441550590ba21caa81d0bf08155406250840aa9ff175c34e54fd8c525132a7dc0c9017207c2a7cc2db05460c0aa7bc0b9016e1ddc37254f587561152a79c0f702d60542a78c2c501aa4622a77d12122bd53b62998152a40b06ac1689204a3ef06848fb54eb83524332a74c4df07721c42a73c5450b5d5396163824ea9c3069c09f444188821b12a6cc71f0e3a31b492394e50d6a1b9c37486a329c2211446494d8a9cb327c3668ca2a9c7127434683b908ad538637386e908861a8ca6fc8dd119e19f2a6ec8cf1139536e4648832a9b3491c35a8c9f19121b349a58ca3087619f2a6bd4d714da046c59a54d7822e047456954d59232047449654d3822e046c4ad54d180b2095401580cca99f239c45d85e8a99b225c0b954cb8e5a1de2a60c6a729810fce1e783f309de1bd437c85ef29060c6a1f9c891112a22fc41e83f2a9931bdc18e54c78b7e17a2a62c6eb0dda51d2a61c4dd0a9245c428c54c18796194c2f454bf83625012274c6f509d217baa5ec75b297706440c7804b0131525e2e79496a7b717fc2fe805527b552e646e887b08f152de2b08536a96b0f741f28034a9670d541bc54b1809e0272976c08301024bb2a57cff708263fe2a56cfeb1ff619ec80154ab84824002a54c5cf294f101431f54a58e52528e3c58744a94320d418e549f82220c72a4ec79d293743a418c549991a21bc42765141a28201b2a4bc6610bf9) (ReplayFast.packedGroup 6 0x108474b8ead1be603d4a9d8ea69d5b016c2068059004e005c71190071d5a40326f9c05b00ae009c00b8df31ec23dac756c7432a6a3b5a753c14b01b200ec02d819b238e07548e783230ffa097c82b905d0fa63f8409084e725290e966ee958d03fe016c02c8057208a402c7b380f52a620dcc1bf83a5238d3a5e6ee81ff029624626eed58d03fe052c06c80b300b6016402b801702ca05b40b38ddd20163d9c75e8f8f033602541468e97231e0a847f2901d23d607dc163921c9d2f015c02d8f6700b2402c8188f292326098c91487ad20b6467c1a093fd203937760ff816d02ca016c0598057002e377404b8e7c9bbb05940ff816d00b602cc02c80171bba025c74b4ddd83fe03d40b2841d084205b40a5805b081a3bd47568eb71d7e37743a18f2d1dae3a9c798d29323253cb6013801709f20faa794c05b05820b34163902b06824052792d58d03fe052c02d9045130624da790d57d00b63f1c12f8fd49e3f03d48a44efd802e4ad277ac0b3002e025a4efc16d13bd37ae03c81fb0f29277e069808c91e701040b5812091b7009c00b855907d52066024926889eb1c2c27f42a780b60164398863e83ff07fc2af840d00b6016477a88db083e0a9c7fc8efd09ea4032153cef5054e206447985b10b56016c4ef8deb0eb9277eab6875c91e7545440cc8db083e107477a81ff0abe103402d90451e5213d483945b9864623ca2b2c149233601a227ac74300b6015c0118017025a13d433783258e621462153c8db083a3bd4206805b004a16e440c856503f607dc192901d054e3f9240cc05b064a3ca22dcc8db083a277c20680c50166016c26195508acb236c20f841d1dea103402d80570aca3dac83995131f7e052406180b300b6247c131825f206651947f3456591b6107477a81ff0abe1034062805b00ae009c3a1955d064a3d9c81885650352036c1318819122219c4303950d0d5a121c22b906e8acb1d6c3a9855f00b6015c7b390311f7a16e40d481490a5a243c49b84f52b0a159428c872f1295393614a808e9033031406180c10166016c0138017004a199c35686b10986115c36f828b013241b483a901d10323af246dcef513be07fc206805b00ae40e478f8e4d1ec206a4792905f01ba120421090610e863cb47908fb50b5a16d43ae88db00b60164803955d205a098c1608f3125a2092246dc05b00b2401c01281fb03ee406c7f182a7854e236a798c05b00b2401c160880d227a4624a27807520363adc154912e903319ec40c4f2180b6417c24080571ec205247904f2d80b6417c24080dd00ae3d847968fb70b1e052449b4f2d80b6016480380571ec2030405981f103d60e040bc8f8a9e4b103406280b3098e016c4ef8ef500b2401c02b8f610b663ed40a48f2504ce247a793c5cf0bf93c964ef8ef500b6015c7b085b31f6a0524253903920c2108c3a1886d129223b439d4f2183521634291851b129224b439d88e7111a13bc26884cd02763c662b588ab0fc13bd620b841313be103477a80c50166130c7904ef583fe157c78c84170826277c206805b00ae3bd481e87432a8214b427a85190e623c92190c0d90292243c4a491f50642252a792c74326e53bd606280b31de93c6620c84170826277c20680c501663c948348ef5aa8213024efc40d018a02cc013801713be0fac27e8ef5082e10647988f07a7de130277ad5891de71d0c19b4ed7aaba3b36a98838d871a1d724efd58903fe016cac689df1e52260c02d84211e5a3c1c3a180571d9a06a424080dd00b23bf42068ed71e4e462440686710bf63bcc12f81f722c6091c7728323066a0e0478c4ed780b6015c7668ed71dca052477a4ed78a5e016c78380571d9a06a424080dd1dae02baacbc8ab0ad53b5e059805b002e01d403b8e711dae56560bd80969e0f016402d8efd05820b347838f192b270dfca984f27818a016c03d94f51e4d56463d3873aab1f016c02b870b0e0a1462ac6c40d0649562e41e831eab131034013801707d65624206958aaa2716cca89558b818a02cc28d84c6ab1356244ef8f10ab13105c02d89df1e19561e38787090a31445e39a91170635561606d82630582560e45a914b0f5a000c034432186422362ac0c38b263d55fe0fd8236a2ff0b1c8bf518184be4602abec2e704c63f1aabdc1a7245155e648291acaaef0a54899557584ba5432ab9d45728fd55c601380170e2e1c541f7556d8046005cab6556f818602cc181556d8e2e04b2192c0c50166130a0ffc1ff2a820c92ab5c027002e0faaaaacfab082e3e9a7dbcfb5082e3eda7dcd0670b663ee24efc4fd13bd550628d89dea6e710343374f3384be3f72791c6ed06353bfe473883528fd0e96191905a83ff07fc192d555074907fe0ff805b064a3ca4210841d00b6015c7668f2b0b463b940a48f2d1e1a1d0c4a4851b125a15e44a591ad11ce22342784ef580b61084796937300b23bf42068027002e0fb42fd95411de50c9602d81ff1e56167ca8a41ff881a03140598417083207fc79892bd1e6507feaaa840d03fe544c19243a784c6262a192c413082e0c9479043a5926e019c4c54325864a3dd477a432580b23bfc12f898a83ff10342098417004e005c0ff93ef1e4507fe28d8027002e167c1f58f2083fb07fc0fe86fa86431844167918923060ffc00883a7074a45ac19283210e6a1bec472556990ce)))) (q (q (ReplayFast.packedGroup 6 0x314013813d0aae1154831807b090a0e8c47a914b0fb21f843ca886b04860ffa09ec09500c6104c20b841920d21d0c02c9009033603640ff80b3002e025c75c807502da258c4b7873b11de22cc2c8848b027a561482c9593205d12a6ab88e4e874f037c8a5409583fe044404a8a4f00c6103402b84172a263d2a0f9c5b50eba55ac2fb85290ce1025604a8065123d02560318419082e016c02c809503e655447fe905123d63dd47ee41f383fe02540318413081a031406180b300b207cc71d8ff723d6464c7ec902106064c7c15684c70b564e0a0f9c40d018a02cc01380171e0d02560318419082e103406280b3012a414490483a6812b1eb43eb87af00c6105c0ff805900ae02541d384a91eae3ff407a934f206e07cc2d180f9209d07ce0ff8063082e015c7ab80f5081a55c43e8803b004e005c1f583ed09ce13e42fb812102ca07cc2b2c3890eb912a63e983a7ab1a07fc02b87ad0fae018c20b8fab1eae0e960cd837b81ea04ea182c5b10b561d7207cc1a9027502563d687d700c6105c20981ff00ae40f47a980f5012a16cc47a8fa4812b018c20984172a2a40f2031c40d018a02cc02d809500c603e4a8f830481f3016c0318095081a031405980f920921084182d209208903e60ff805700b6018c7aa814700b23fe404a840d002e0094a89904501ba03e43d691eb27f23f6a07cc06303fe015c02d8f55028e03d420680952a26411406e80f90b46411c0d4848106f616d42d68e3d074a408c1c283050eb90e9602d80591ff2098c160954681f3018c02d840d03fe025402b8f55028e544c82280dd00b23fe407c9047035212041d290230aca0b048c995470f590e9603181ff00ae016c7aa814701ea103404a9513208a037407c9047035212041bd80c101660e140f781650276018c02d840d03fe00ec04a80571eaa051ca89904501ba03d402c8ff90fb2430c3e887b3024247ac27392951fb50dee02b805b1eaa01647fc9035059a0c8c489916c81f3018c02d840d012a015c7aa9513208a191402c8ff90abe24544c18a3f01f20dec19189c086f7016c81181c3206a0e144eb837b23721cea07cc05b00c6103404a9513208a260c02c83a71ff1018e206891703fe02541d2805b00ae544c4be87431eea3c84254814700c63d347a080f91ebe37ac73e8ef51bba05ec07b8f349bd7015c02d8059028e3d1c08b82c122ee0dcc19a4ddd80ae016c02c8f47058202cc00b8ef51bba1fac41892b305e5377602b805b02ca05ec97b8f3481f355c40138017070203e42fb83ec93170a5404544a983fe02541d2840d00b6245ca89897d1eea3c843a1803b00ae262c06e80690f5a1f5c25495211e9a03d49a78ddd205512a6206805b2a2625f47ba8743074a00ec02c8fef00ae016c02c8f4701ba243c79080690f5a377480282c3034e22d425489289bbb0e0419a498b812a103402d9513074a01648059521206125f61d2805b00b225f40a380f5121e262c1c095590b463774210900b206241c48c981a9248137760a3805b00b24034839903320ee0b0406e919303524c6a4c5c97d00b601644c5900d20e640cc82e82c101ba098cabd498b80b601642109533201640c482d82c101b655ea4bec05b00ae3d9c2108f6a922f02540ff87d31ed2016c02b952b1ecd1f4e20695128f831f0420e841f20e51f0682f842120c10c1606180b3004e005c18286b107d90e961c5953081f355642d692aa812b07fc02d805901f23e9c7cc80951f420e94ab782af05563e5412f80b3002e025c02d8e01081a0314766897d0ab613044c584ad1f790e9602d80571e7203d402c8f990222552c01d840d004e005c747807501a20e943e087bd011602341468efd1f2a47ac0fb87af0f2a1f441df81211f6a139c1f547c1874a016c74780d100ae3ce407a80591f320444aa5803b081a46643e987db00d247ac090934f04ce3e542738fb31f7e4a5499a8fb5083a3ef21d2c05b1d1e034402b8f3901ea01647cc81112a9600ec06180b31d0e1f047d981a7059a0c8c9a792290fbe097c4258f9506ba0dcc17f828d053e0e947ce47c1818602cc02d837f06823e748ef83a580b2016c7cc81fb058e034403a840d004e005c13a881b23b646643cb87c100d247ac47182671f2a0efc7df92771f6902560ff805b00ae03e479c80f500b23e64088954b23260b043d6919f0fae4d3c7d983a5012a3a3c743834127fe3e7204ac1ff01f2016c1d281650222552c02c8f9923261ed441882c104c6036c059801723e202521d2c05b00ae3ce407a81112a9601647cc91930f5a1ebc3e887bb01b600ec206812109ce55ac7da83c9078202346f58e8f1f3a474c7ca8917288d03e60ff803b081a016c02c8057029656346ee83a51be602a40cd819d1eaa3d1c7b38f4d083a10848c982631ec23dac3d687af0e86456c3e8956b09ce048400780f9048e0cac4a44df383fe052c02d805900ae37cc8058f6720623a5e07a8f309be707fc0a580d90076103402d805900ae1074210898303ae1ff48cc87d300d23c8474b91931e8e401c6f9900c9d2f016c02b902d20663d346f9d29501ea139c090456580b60164a8b8ff8874b377406c81ff0076016c08880c30166016402b8e97074a260c6f98e3d1ff23d54792819b0aca156c9af9519250a4e0c8df4df39be60dfc1984df3881a07fc6ee83a5083a) (q (ReplayFast.packedGroup 6 0x193ca554fe381c60bda7f0c0dd26d924060d489009fb712349aa4fd58906479a7e8c0dd2319393e3508e4e9be3129c6f848038d5e200a726c0eb268523ce07b88f28087010c7264fcf834a53b27e3c48d28893efe323942c9f7b035c96f4fb981de50ba7dbc2d728713ed602093689f67035c9874fa1859209d27cec0e122f13e6606f91289f2b12248854f8f890a42aa483c1ab120d3d862ab8f609e6315547984ddd80aa37724bec47d12f93e2e16a891e922b06e448a49138372244a4efc04113bd3dde16c90a89eeb1a84a144f6d85c650427b4c35511ad3d7e0df92989e9b155c9d34f4383664bf2708c0e92651238e06888e29bbf1ab49e045998c3a16624d4c6ab1351150e0dc85428317012c0c54dd58d1e439a4d2c78321f1209e34582a9103f3d347b4809882e71a7c03d807500f23d0c35786ad135e291c111829d105226940b98ddf0e9d05ce4d28f430d5a291c503807500f61a7c03c86af135e088c14e882710fa11dc1e589ef07a2286c40f90f10ce601dc6ea8f7f1f9e05cc026855f013a14ec0ae8a2a9bab26947a186ad148e01d403d869f00f21abc4d78223053a20a4144910d1c221d3a4d2cf430d5a291c03a869f00f21abc4d78223053a20a434589a51baa1d3a4d2cf430d161ab45238a0700ea01ec34f80790d5e26bc111829d104e21f423b83cb13de0f4450d881f21e219cc03b81730abe14ec51585451eee436c886417380f601d434f8a0700f226bc14e882710fa11d43fa88290a4e26940b98f5f14561d2c3a7417380ee01d403c896b013a05cc026858f1fa13dae22c845709ae0eac27f4f69803a007c14580cb08ad3d9e3088ea69ec71bd429e4f6182ba15327afc75b1ea705747a7c54b0e1e0d2a7a6c0b701720a2c01984569e873d0c52a4f4b89463d2616f80cc9e873d0c3a4869f135e237403a8079104a0a7410e89929e8f43ac18d4f438e921a7c3588a47273a4e127a0c7470e9628d279dc70906893ce6111829c9427284c4d386ad1355284e35886af14892696503875b0d3e01ec03a807914721abc35689a5146e088c14e8823103e209c87490f110fa11dc1de83d114263ce427f8111063d3ce603b807b0996135c29e8a229e6b23a439a4f3182ba275a796c20122bd3ca646e887b08e93c961b3877a9e430b5412c4f07805e006c1194efd8e5e4bea77ac20104ad3bce00683f69daf11549714ecf8e1a18fa766c5d10d5a17fa75fc1492ab53af606d8ea69d73450c0354eb78702507a40ec28f10393ab624e82df0d221b7a753d5432a153a5e25181bf0eee162a747c1fb29c93a1e2bf93a49d031e143be4e7d80a204ba727c3d1285138066f98db10d4e35426f9c6a30d4235126f8c4170f8137ae1a5829f21b12dfe1e883cf16fd3436689942b1a19377614f85fb147f080c11849d789ae152a4e0c5db0069262e38d91270ec525f61d0845f088d258e3109500927b1a4422b49378412439248fc62304b1245624d85450b15236e39886388dbb06ec1b846db8db6032c36e480385060ad22ccc7050dfe1c2c89082d504a915e68ee81528643200c4054243873e11fc9a491570f7907fe0f5938303d107ce35385e8827b0c3484c40958c22541a031c13d012a018c0f981ff00ae103406280b3004e005c209841708320c8426082431e763db41f583ed12c613e4aa641ff83e604f404a806303fe103420983210296036420c84170076015c06280b300b2009c00b84c104863d247b683eb07da1d0c27c85e10bf63b5c7a18f4f04be07dc8f587af0f76200c254822725663a02254c16d13150c8602b95711be107ceac6840d00c604f412188db00ae02540ff8111082e10647b6874303e63cec767813d00c6106402b84171eda10341219571012a0c8476b8f4e864304f402b8063082e0164a908f4883e7236cab881f28487015c20984171ec504f6031805b0642104c20b958d027a12a47db85a31f7206a412144a9827a02540318413082e1064190958d20d21d0c20684a900b240240ff814703363a5c121902f20ce55742cc891e827b02540318413082e1064190958d20d21d0c0ff814702221034296956509aa23bc27f88b3027a15e2121c58d03fe051c0318419082603d424580f90a361f84291892d115625242b582430e750c8604a8ef30641243e26684ea8af3165c49b432183fe051c2bc851f012a15e439f832112fa0ef402d8057125a148c49b89150abe146426584eb111a22bc2cb4579881a009c00b83eb064225f428d89372aca23bc4598596864315e40ff8145121e559447788b312921634206852d09e6066c4be8063018a02cc02d805900ae13042c8855f0916563c28c82a70e5e24f44a5864d0e8e0c84807490f881a009c00b851f07d515e60ff8145126e148c0ff8145126e10340cd83bd01ea018c01380171292146c1f7892d02761f84455890f0af21ce4245856b0487239c2668242921f1c6438e951d127915e60ff81451292146c496890f03360ef407a80630e72239c472888d211215e44a590ff0ec6123416880d9229515e602d80570e5e15e428c84cb09d5260e0fb957492fb105c0314963871e556248fc38d0675245ea058596922715140b147d38e021bf428c43a783360e9a2d8c16d0b57034c973413d881a3cb409e4243911a13aa09ec0630826105c02c9009033603640ff803b01ea) (ReplayFast.packedGroup 6 0x587e10e8318ac3b3684b0e961eac47053484856219dd61802b0fc51f1b4d5876810961b8d4a30aab00c4d52c01586606381bf21d9579665590831b8d1a0e3a4884521e223744678561276e52dc0a686f50dd61a0c3b382732bc9585e9e284fea2a71d1c3a58d92904b1e7446e90e9104a0c7414e808522a5585608881c3031d2f2e6528bcb2c270874ab655b38e9656cab08c8d1109e0df2b07c1cf2bfb57f40bb4c9d8e3a1c7c64e560d842a173cb05c6450c0158266a886ab1871581e28f8dc0aafb1e0cabe55a39b62194c68b5039a0721e1cad156058e361c7c65356038756116ab00c4ff0222439284bc4ff0222425c34f90e5a1ca1b9c37989aca12f180c2fe82150c8a471a4f1d1ad212e239c37b89e29f831bb47e051c7a38e1ceaaffcc3d0d5236d2afec7f30fee43a43a786f30635577611195dc96bb088c1108b5ca557045c0e492aaabf7088caed55f9866e0e5aafbc5612b6d57d611193d8abe31c8caf855f3844608845b255f186aa1d9aaf7c34b068e0b7414555eda846326aaf5c30d135957a62568590abcf098c7fe55e5869e0d22791c79d21d213fc0888f23271945de0e79176abc71c341a255e1a35e1ce2aefc30d2bbb1e74aedd0e9117a0c74ae985ee9e8f0c3408b8f4702e9576602983ecabaf194c84b50e5a71a1e7437690e4976708745d955d58dda4acaad4c6a12b51574e1de811109fd574618692b2ab9f0154ae6c05109fd55762b0889b12164edc9ded119029a4ef289dc6b72aba44eca1d55cba1d255b2885d10b0515531e63b94ed17a91e963d28734a4430d5491050958d424254a6355c9aaba44ecadb548d8d522342460d48d1181571e111822116a533c61e883cf19e1571608d84eca217175488547a39b2630f46e2874b0d52088c3d155c3907a41faae0c3d128b956fe1e784eaab7b1a9447e55bb829a56e6139834aab6f1adc3908762ab6b0f24ad9c4cd28b94ebe18688df275d56c61e893d089d313a484c55af86160d12ad6c11b25cd56ae017828aa9db088ca7655a98d4a2fb2ad3c16306e20d22ad2c21d1741568e1b38f3aab4351cc278550da1d2223ca86559f84422d9aacec21d1749566e0af836f0a961c1c3be5599861a1c9437d5115869e4452ac9c655175156360e88916a39321548e4558b8b7608542ff45478a8e1c42ac4c223140b2814841554d82ba5532abec7270ef155ee7e085eeaaeb1ad433e55138e3a544aab8c7491802304c351955eaadf088cab6c30d06313d4e2ab8f52aad7544418f5565ab161d3aaafc8dd119e5572aa3c6a12a8d55762e286b70cf9554635a8638aa9b152c380875ca7b34f643a7554baa961aa43538c06aa9730c43558d42aa8f1a943518c04a127424c14e5541823a4b9aa9dc04d012d54d60e79288aa570d5494448c39182230c41e88932a560c72a99c24107923fda973d4c525cd4aae1aa92aaaa571be427755218d461a846a3551981d2025aa6dd4db0d05519608e94c528c93bae10a83189db33b6477581691cf5435e38490d6aa2f124422b5515810a0aeaa89c6470e69544641d883d11261d3c37884eeaa1b40ac27751dd8d464772a85c3b10932115a79dcf3b0ef9541e1a594f1868a06dc0b154ed8e9216fc35090bd0bd528161868a04a9bf1d242df86a129bd53962e794ab8e621c425ddc6590c9a2eea572c1cf03922b92a32d1c70e7151160918034a873072c48b505ba0b62c7aa16c0c906e150ae0e78a70a8531cbc388541f8f0640c24fbc06313ed27ce03189f293a3018c4e8540b86aa3c5a9ffd55f0c094ff60648142a7f300c49f1c01f02594f5e0c993c582220c6a9e0c34f06514e9e186831ca70f046c18d53858e261e243ae537389be00d288fc11b223d4db639183550ec94da63748734a6ab1e14a65534d8f0e1de29a1c7310c854ca644988c0a0e3537429e4f63908a41c48788f62a637426c9c0530f8e5a190a97ec71b270e46fa97dc1b5020a058a973c73925bf239c41a888d20594b4637c84eca56b08541de8602a567281439d52ab906e51fa81cc36720714a66473873aa52b23443ce88e721d23c8c39a52298cbe173c9145293823a49de0e781769e4f197c7935269a7ae13ba92fc14d069e2354920c30b068d48a63948638a43b1adc68a520b8d6e35ca8fac11d023629d28f3c3b700621cac8e751dd8b8a41c28e7c1430a31471e32088e6a37f1334a5b51b9806a0c5c8d0c4e10e2143ce266938121e613aa8cdc4e1021d464e2b09578a31b038c96051798caa497a8bbc37d23721cd2456d0f11159455600f8232a2930bf415d50398f0e40e2894c71327c5449e06381f0a21b132439d4905920a1ce2885c2030c053bfe77f9082a1f3225441e947e9e2f4e8c8414f139e123c5c3b08f12a1cf2d3c08e8d7aa1cb43a418d50ab835a033283bd0e928fd41c63a493c4a0df1d1c836c8d111ce46b2833c72b0e2141861698306a0bf239c39a505d8e6219ba82dc1cb155141667888ee10b1e3c4a82bc11d208f13c4a38831ea06710dc81950398efe1df43968eaca06710ac31e50318e4e1df2817c1cf19d1408e3a486a1204540b6276902b8df20c6a811c5bf278940863a3901d8e364e3280dd1b50e7540563a4938ca01b0374905500980aa4d32803c1a322a940160d191a0927b127449e44a981be12a27f7c0dd2a213f9e03a94f09fcb))) (q (ReplayFast.packedGroup 6 0x308c69d83c9095a517427889170b2211c426784d1023e067c21f856f18ca22924facc0b0e9e20f447e889f112605946aa84cd09da56cc08a811f07920f0c62e89f517fa346484e90910ac7158c0a787e718cb1e5c10c956c97a30854b0543d398ca0f4cb14968111ce420cb208c5311fa0f2444984eb13671bac9c643d398ca1d2c63a84cd0e965a04ad988fd0e9e508c47383d307920f0c449889f107a26cc62c8bd109da424484e81150ac6053c3f390811a1708643cb4c6598ca58a469b8c6319071d24a114c658e96319463ac69f1b561c7c88e4c658e96508c6364c198e3e342a479cda71b0234f4632467993a219e4b3d8c7519fa306469784ad19051f563a7883d21fa0c6410c82931ec603dc3ea88f299073584b3c88fd1a5e35dc221887d08ea021463f830d0e9e20f448b81c32ada592414981111ec605340c64c75acf659e4a118c7c8cf359ecb3c8d69284631d2043c9d11a4a021c64145358ace16aa043d1531b46302c47e874f108a21f444988b3107a232429a8d05191636445188c231a7636641e484ad061a517427894b90b2211c437a84cf09a2047c04384870ace0c6410c82930f2e19fc35e91888a6b211484488fd113e5a1c29a968f1a425a4c68c45359aa6356463786830e46158418685350cf21d8a6d1d1531b461a7cb0e96290e3644746d5cdab0d561a8c5ee511d899a0c3439c88e7106a223446f8319121e16ec95a4dab98d61a945e94da3a2a6508c6d190211919368e47e88b3284656cc6d183c918be4bf462c4da398e23144837856108361642641c9d11a4a059469e8c829b0b0f24685d11d121d320e8a988fd10fa224c44f8c83192635046858dab148259ac6c28da32d160c341e48723213a426422184772cd206942e685cb008204546b1c14f0fd21e6a641d15318cb23f4449942318ca315464183c9121d34968a98d252cf65a546b1901d1ac15a56b3d9694a1c7438c39c5695ad2a35dc697962b1afd5a568a99695284631ecb158c80ad2b40846984d25a2a635a463a8d252845426e84d968cad27110c8df5691ace24364af78603003a1d6cb44568f879256cab46c4cd0a715a2e6a0966b1b0a42446d15689831e064c0728098ad0f35949c08d5908863712b42c4cd2121442e885828b2d07007401983eaad032234468874b0de21d24b3f84ea9b031d2c3a48d80ac3759c486c85fea5fb110c97e51538e92454aa31d397107a58fc18c4d65899a518a69ed61b1a7a1aac6144d259a4a1a8c6b2567f9a6e0f24680567d8afe3d32b3dcd750d4a305ab3cc74b0e923572b3bc71f0e3a31e2b3ac315068959ce186871f065159c638685d52bdd59be096902aacdb0bbc1bb566b9b0a13346b4566989de35a2b0cc0bb2c31249e0318926accf01fc010965caccb593c1a256638e36328638f871d1941598624d962e915b110c25688acacbf1164b2bc49b093a55f2b2ac14d2cb522b62c888ad0a75417682e8710aca357bc0c78193003a078404c502bac8e0d1c791c1b1031d2746b2a8f2307ce0f841ef902b0aba1354397960113a2594403f965306ce59724e8c72f0e2a03144e8878706ce3bf43ae85f72cad59761a383490102593ab2dc55f21ad596603f80810691595e061951d0dbd59561b98f2307ce0f7c2ae902b2ca6135439796012ca202cc060945303e213f40ca5653816202ec0f8932aaca3593c01a81592bdd593e18a83170069593603f807d0325502603d9408ac7317541094f23a05658e4791544583e20642791c55d09aa13fc09281110a3a40ac39796010a3e582438a96490de60c2ca1495ef00fe3c8c4f99444ac6f0d241a380810e1258da9fed0d308b24ff428c50d7a1ae58cab24c31b2c9243a4373879cac970d9c1cb5649863626b487496450f39591e0c7819301ca07c2b22c74b0e923642b21c74b0e923342b20c74b0e92321a9cbc8f1272d58fe37986ed271958f639d88e925661bcc3ce563b85a60a2ab1cc57f1e6158de3c3836721da0d24b1ac2df0ef537561a28dd50e2144fe090913f03ad58ce3c383670ef9579642290f1212140ae2ae902b09ae3cc40ae854f093658bc28f84ff0a0e0444b0095ef061658ccb0e95e51b8a1d2487e55e5ac3a58d43a495e4ac6b58144d65633a056135c2ae815d0a9e3cc424d962f09fe141cb0095ef0616044428f963318161d1c87e5633abde0c2cb16562f8756115ab16c71b135958ae2218682ac031c5418a85d50e2140ae81596012c3b370c3528c40ac0340acb0e96010a3e371ab00d62b2c02365c3a488dd10f60f841de8d57088611c42568d1eabcb1e7447487332bc958ae8a9879d11d2581439c502ba0565826b0486a30d4a3022815d61d204240acb15962ca12f12b4681502ba042425cb0e902b0a3e3642815c3e1077a1d1c2ae85610e9e211441e90f12c5e58c4a5c9103010a070c0c88195029a04448158538ac6312b468b562f8a3e354ab03c5c50d6e4fc4a1d5097a12e581c28f8c0bac5e1a8c3528c0aac5f30ec3558d52ac0f581c84b962d8a3e3652b03d0972c3a581cb15c6830886147c6aa5097ac3a580484b9629ac121a8c69c56018aba5802b13c1e10731425e2ae85610e361ce447388e5106a226484490ff069e585c29c814d068e1c3c3869096ac2f132c37c9616ac3b58746d456258db6414aa22c55d0e1617542e9944509fd) (q (ReplayFast.packedGroup 6 0x39241918e269b47368c3a4948e9b4734dc695884115950866b04915311a2242410c8da31b5736ac681962b1a3d36ae256874f107a234445785911b560f24ad9945d18422ebc37c961e9b5735f42b08d5e9b4735d468b968f1b1d08666a88d571a7257dc6a5413d827a59f410c4d3d82ba155c69e4d77895a33ea662c74f107a59c486c830b21fa0c6408882150bfe18043ad8c8dad12302e02781929083046ca3994788d07300c631956d043a2e4229bc443212214ec37a855f0cfa1ad4abe4219827a021c4e885cb043210fe19890e08433199432f960904321d243a7883d087e3224610830d1b4510fe21f8ccf198e133c65c443f8e921d3c41e86830886210429b8c17087e2fea420cd731a2a10fe266843e8a6f110c3a48845119223f444f874f107a17148ee867d0d6a55f44d2855f069e14dc84f86f9051e0c62341cc0918da584c5cb421984321d2c6c74219ac121d3c41e8c391792584c651413d93a204f410c855702ba3d34b3896191b8a1c3c18b854f0936115c00f83ab18165a2210cd153027a172c04389d11aee331430385cf2c121d3c41e82190d063234612956d043a2ec2341c6070b9e08648a996090a4a35f468f95b51aad08668a996090d062344484884f108232246108a2b19a60c3410c93d88d07582447e889f11a2242484e8683029a110c6d58d2c998b35dc8a985cb13a233146be8d972c1213346df910b061a32aa885d49519554366b3895ef21b2007401983eb0c0133168a9960911a22424662910aa23b52d42fe510b9b1a1adc669936d191133163418561088656dc6628f6918d108669b68f6921be52cc10e82190d7a1aec2b39560a13b1a0c6b28561088632f47b48c609b571e74447874f107a13342b08dab0eb642062769615291d36aeb0d85ff1b030c2c775413d93a204f42ab815d1e9a58646e28c758e1e0c5c2a7849b08ae007c479c12d2d1104f604396091b021d2432f86650b9627440b2874f107a23cc1858dab00ee04f4620961f179d04f63a4960911a2242463a87490e9e20f487e908118122f7c6108723099a04f2840c3191b4608742668561213a2e5a6d5c7492c1223f444f8dab210235f26d5c74911fa227c3a7883d11a2242432f8c751b5635946d1d61f175d31d69058ccf26da31f2479c8f3029a31d41a38dc5016a06c4a5e48f38e92582447e889f11e6368c840cd572d0a365a6d1cda3183523ce3a488fd113e42044798daaa103368cab88c010886303a6e2c34b27c20d1a6d5cd65184123ce3a48845119223f444f88f31aca36326d1cd7d0e92211446488f31ae53606b048d771e9a157c6d588d11212368a6bbd6090b96454c4688dc3121235dc6c04dab8e8e370a6d1cdc31b03328c7b48ce49aef15846c74d3d8e1e1394af7801d2cdd302ea0986008b9734f46d087490e9e20f46158c91061a172a5e8d4a11211021e043815d181635847a6855f17a23534b04815d2ce2155c46889091b82371c65488d72b6e1c8c1a78dbd0ec60d241a386b5126e1c3c38486432a16153a6b0c3672c6d302e043815d0aae2f447438c0a9a772344457815d0aae245c2c881c30abe06447a7881f0a99302e0438f4d19d2157c6058d3a9a9b1d1c3a48dc49a77371caf88ca89a4b1644457888d29311da646889090ed1342e24d845698eb0d2c1a382dd22152f46043815d0aae3a1c0438f4d0abe0574b38855718ea342cb04963f25ce4e5c088883d2d12064c0c7804f038646bc5e84d218e922342685cd3d204236a264ec55f1ec131d64e8967b204235f2632c5cf1461317657f8c2d823651e22e5c319043a2eda2b1c731294d021e04385cb0ac636525e5c8db15470b8c8af4791861a43f22b1c791099a591460588fd112656cc27681110236045408f8bcb185a2a4cb228c0b11fa227c26683bd18ba1e7487481651546525463290910786427403b856298cb35342e786612c413176185830d2d22588c6374c2d877a133460589d12c8a1e7487488fd113e05946a08a41185a5a2c1e1909d029a0694b48814f06160c6468587e697975914605879d21d22f2c61d479193a235ea2e5c5cb2c521e4462e8749136623f4449942309da2a6608d8a9898bb58a46438c1f061a4e5c41e8319043a2eb25fec2032c751e464e88d5e8b97021c2e584cd0e9610345fe88fd0f3a508cad98893113e43a447483bd09da044408a811f0f2231740a696712d220c2c5e8c73b17a20c6262ec4cd21221ce439d90812c1a32723c8c3bd0bc22f4c3c8814d2ce242045e8873a8f2326d49c083a107b221643c8821921012ff63a58c749463101446d49f58abe1df2479d1230d6e17149f845cb8e962744b3d89f511e6172c51845cd98ba13422e5c44317f904f63a5879d21d255b4023830d11fa227c09e85cd0b952ff63a5872f17f9317677e86f52ae92ff63ce88e9108a23249c6873b0dd259dc322867d0b9e1014aa84a31acf628c2479c9f511e62744b3d874b17fa110c3418c1b19020c343ce90e9063208745d44bfd8e9628c660a8c7b061a1e74874959d063127d64e88d2c8b971d2c84e88d5212206942e580f71ac523ce4e88d669123157c33cc72f2c65134629b96550a79133e2668443087f0f2425684eb08e20f4e43d8890810f0594043867911e61d7c1e98c0b2c8a234447e874f115e21f4449883d13ea34146458d911462) (ReplayFast.packedGroup 6 0x526c18f830d1531303e6078c4b18e5316646889090e46235c84c834f2481315e111959e98a7321cab78c1e98a3088c18688249897088cae54c47829a063a622d3e721fd301e1df8087152a2fa46034c438ac20d141a5834f029a1d9c620c6eb0a71301e8a98c411b86237445f82231eea147c6be83cf0a4a347a602c11b18031e7487e888f25a12fe608d956497ef0ef42f74bf1844620925f7c18f2c8e031c0d890ec97d716fc33f4be98e2605742ab872b1e9a13742be854f158a115c18b801f2d122e0e28f812c958b5144af74ab5879e243a552c74b0e92307a543cb83171122b63a587491b0d1f563a587491b1d1eae88493eb0635184e12086128d671e0c4d284a3206114de9c094dd0cf911d602d929e877f1c9c0438a950a4a0efc6b083672c6605340ae89a50abe1ad435984750a6e1eac67c967915491eae29b8a95198a1eac3ea8cf11a1d14de54a8d431a6e2fc46954475952a1d2423a8537150e349c4568d5a950f2a946238d328a6f1d246778cff0a6e211223ac74908ea2a1c55a84ad07962b1460795f518e52b16221853710ee11c255acc612bea3002543ccf719d6110ca6f46b38f061c4c35944758e9211d41e787d5150e2a96256923c950f318cafa8c0291e7088ca4e47d59b565a3223ac74908ea0f441f98ab517e6046c111956a88eb426c67643f387a2110c87943bf810e2a5447983bf1862325c1f9874b2cfa361a1f9c79d21d255b41e6c21d17790efe47983f30a4a021c3a48a87152a2a9456284ad2b1a0efc69d8adc877f1d24256958d11fa21f442284430a6e11c423a8077079a0efc28f8749182231dc18687d4958b2a546024aa58a3e3332543ca9517ee316462b48f38a4a021c54a88f3150e2a945f48ac50dde1bcc62883cb17d6021c3c1871317f12fae60f82232af52fa6552967d19a12a963a58aa5158b1e748748ac5095a563454fca8f2ade2a7a562cc072ade31aa552cbef2bea312a543cac50e9659f468048f387e614940438a950e922a944798be9150e12b41e5879d2b1a22f47ba82231a762a225f4c74911fa1e7443e90e9117a311425683cb08e23dd421d822317d22fac5f2c55d02ba51ba542d3c908e123ce043852507e62a942df8749152a2f943ce90e9188605740438a950f3a23cc2ae84d71e62153c2af858308ae00cca4795ef03a20c2cafd8a849887314cab78bf291e723cc67b4be5996632c45f28c430aae135c11195de954b1d2454a8caf154a2a1c25683cb0886489a543c7490f3a43a454388d1109e1e0c0e8948f0abe4e6c8184aa5995e1d2454a879d21d22a9422194df0d6a55f42af8749291e074428f8ab2995f2a546578749152a23f43ce887d21d2311425683cb196b110c2384c4597ce55bc62246b38aba1aca657c5bf0e9232c46578be518861574111830d0f3a442c38795da87e714941f94c598f3a43a4ab6821d170930166338c051a7a1e72628d67d1a6d2fe62ab86b38d661d725f8ccf12b652b1662c95f517f12a965f8956f18a10fce2738087152a23cc1f98ac5154a33fc6c38add1a6612b43a4958c958b2a543a58ac5188e32d426784ad2b1a2bba65acab91c92315a623cac71c92319a562ccc3196a133c67043f3952a448c5528ac51a022b7c60f811b04460fca562c749158a311c256958d1512088c7274c4798a646bc55a4ac5958a46bc6314aa5954a590c62391af82361e42891ca950e961334ae0874b11fa1e7444990e9185a2a1a885c4430e96211481195bb0a6d34f65c990e92c2523ce0ae85571a7a23cc9dc854f2bde160c2c2831708ae4f8cb234a95aa8e552a543cac7150e55bc54a4537a1e2232429b45f187a2243c99485f0a17b1d24727d0bd1c9d23ce00e802f11e543660c78191009604b284ec2e329dd392618688409c4f17f402a822c9beb1d24ade4dbf8e72422c3b24da3819213026aec58f08e9349607681f10192131268dc4df285131d603189ec970707448e4874e93a3126c22c46838922116209ed0f10a71021e4e8813d010e08660ae85571e9a0864af796510b970074017812c8433155c0ae8c74810f021c09e85cb13a21a0c10c87271ac258cc292814d0abe58245c18cc50e96211446890f1115e5a342c884ad19f133166808d5d15be12b408d8d2497071d24422874f11a243c4464883d115e14dcaf48b828f570f242569107121d086634189d1010e08642e587ab0a4a454c68d814d2c12331268dd1531a3659ec6bc8cf91aba23442b084ad2775346e8a98da31a361aacb0e8bf91aca0f246d5c89b111e243a68dc84521e23594b478d1a9b47454cb14967f0f3a543408d8ade8f57021c29287aa9707314c5f9961317051eae8a989d10d06172c3518daa8d072744043813d0432172c3d587271ac258cc0a6855f2c121a0c3a587491a6d1a0e422874f21e220f4341968d1a591eae292960922a621143a7879d198a43c441e888f029a1a0c69684cd09da359408d8ad08433021c09e85cb0cca197c10c815d1ac23d342af87ab02ba35846d196090e922344484815d1ac234ec2568d1f2b6e34526d1d6312c12370c3a38d3a8f5758246a887491aae352c3d595b6843327443c58665097e582432f82190e4e35841b3963302aa05644d2855f0b0e050c36f82df05b20b8c1a283990616070c6d18dbf212e12b46bb8841157936fe8818df52c82))))) (q (q (q (ReplayFast.packedGroup 6 0x13a437686a5182230dc60e84cd0e36158462146ed8e92407461b9463043a2f0a2e1d4232042326a2e0c5c1115a021c14d83d52cfa2a54b298709061615743a488d10e9e508c87e884f107a31245ed8c85153a0444884831903a22fbc1a7938d06fa053437486eb0b85170604388ad0e2e2a54b3e83d5053613543979429158a16ec0a6874911a2213c47385c12846312454e81d122124e34a31837d069e1bac5ed85c38e920a3c54945c1a10632121eac08718e60a6e14d88291b410a6e376882905360f542e0830b010e2a549cb883d0632088c5528c8a8b831574185870f02ba4ee42a7849b176a04444d6967d2c090f5614d855d10521bb438783bf151230ec1ea8d4d17e10f5641483bf18761bb4544829b0aba1c3c1ea964517e10f5641483bf1876088c544829b0aba1bb418a870f010e05749dc854f1ac2160c5da8125066a08d47058bf085370a6c41488ad2c0a059462a915311aa307c61e89ab182a2f742668561181e1ce42e085c311ce239444688992112243c2768d6522320f5408a8c2e91ab454c35495f511aa329a62ac6ed10520a6c456870f2772157c0ae85572c0a0c5c39c88ef1166164c0e190d8985f068c6b14be393a24ff2414cbe30dda20a42ae86a10e921c3c5f88bdf184b1a846414829915a2f8c3508749203a1d244144bf58cfa537429d4be385361bb4185870f077e30fc2ae85bf0d421d24aee4bb58aba3daa376c6ed176a36825ecc7492bc92ed65da84d517c61bb42ae8c2517b21c7c1868c2f0a3a2fd2617c653212a574c4d64c25976a2f8c2df86a10dda088cac48c59184930a67e085ea984b147462a4c038e621c444e0c5d913812ed63768c031852088c354829b115a369438d89e30caa2ed2601c29b184a0a6c45686ed184630ba412c05525951bb64128be3010e300c3768a9511aa158438d873917ae1bd48bc8b608ddb300c412874b17c6021c37684d50aba31ec54a8c8ba8462f7263dc6a917e1300e5f18c251805314e0e1948e98872f5c39c4c038dda13542ae86a1104a1d2c5f18bf117be1a846294bf7899a2f5e47388e5113242249de8538920b1c6c482482598861c5c41284d511e6021c54a84e917c62f5c60f8d9304461c6c4f1865517592f5e2df84e918862f8c5fb8bd72106239c45d851d180653045f94c59abae194caea4c4397c61bb42748c4291ab1aa4810482597c623543af8825188531461aa81d11e2d310e6118c1f184b1a84810482582ba20947a648d597c61bb446a9629184a2a94a118bd6984b23545fbd58919112fc61118bf10f392f8e14d84d517c61d2c2ae83bf15121e74af98bf1917a43a418f831902221bdc5fb84fe97c70efc2748d9491e70d9c3978dd51df92356798815d0afe20962c08dc48f4719545e746ed853622b41df86ed22a620943d186a1199a308c61248298d42508c6118be2904b306c6bc959329d91bb614d88ad010e1bb461e95ff18f51bb64568d7d02ba0d2c13985570e921a843ce9023111e10ec2a78f610996157c840429b99660efc6d383bf053630fa33fc30d0e462352274c15d2bde057401985571e9a13741e3c57d08ae153a14dc8ad05360c2c1df8a891a9a23ca14dcc59077e2a244568d4d0dda209414d8d910ac22344422890921e235940a68347194a0d3c46b429b8b7e0efc54488251a9a0594111874f108a2374668883d21e222fc14d82731886322c186872309d20c7214dc22311ba22fc7ba83d5078e0f3c42288c921e21d3c41e88290b7e408c33f8f3905361aec06a808d0f721f0c3f188571112111c25b85611aca440c93e831e904b35346cc879d111e30b458146ed951235340ae8557068e0d2c1a7827318a21bb4652822310491bb60ae834b04e60d1c1a78557151223445f8902312121bb421d8c9d21fd31466288cac99a3088c85e4a898d521a8461d48258aae0574391830d104a1d9c139855f1e9d22b66688a89010e338445692e702362a32456ccd1010e2a24670967d115a4b9c08d8aee915b22b4352942328c608745b64ce198ee35ac3a48c110d4a1e7487495a52ad933465448cb3810e31ce1df8db6980f470c25a4a939bea211444f88c90a7231cc33f4a89acfa021c6038a9319662a94973811b15122a54666d46311a256cc2f39298998b038c25b4cb398462a4a658c70d11b5308e3548c7a9527301cb3e83bf2c8a32c461d8c230d421e744478c2d152532c61df967d2c8a301c3548cb10f3a223c62e4cb1877e59f46ca4caf90ae1ee2643c5870ef1301eb3e808718b2305cb3c8c0698f7088ca314c07980e57d463d94c70caa2daa639c55f0d6a1e02635c0e3058a44ca62cc3bf1af5314e3a59422981f1c7c9d74c078d521a8460a4be9a8e213ba56ed62701992a661e883cf19e50efe1df80871b360efc54c8da0953f147c6b34a99877e147c6158d6704461d2435088dd117e3dd41e785251a110efe04383bf1532325c577830d17d2147c6c388411ad52a661df80872a8e2fa428f87490f3a223c54c8d6d185a2bc254ccc8515ba46bc6ad43bf877e021c5f49153180e2a64aa5879d21d2223c6298a9f0a3e303a54fcc2d153d303e63d956f18292a662df86a10a3e21143ce90f1111e2a642b08c0f099a30b46b2814d18b22a82607c6a10f3a43a463e956f182d2a668748c0f1532088c5eb8a8918970c349c34a99a1d2) (ReplayFast.packedGroup 6 0x2a962ab8aa497d71a845f5404381aa010a7dcc42d1f713ed60698fb49b4b154c6d2415b8aae056a7a7c6b11e9d4a7e3a49494887b01ec21e514585a2451294cc0e9266147ee30891fb012949c620e803f00d5490640787b300d20014124522782923fbc20b90c311ea0044001935aa29b01dc8a6520b8b224f9487f51dd85fa0bec06651c98e5a1b643bd51a180a60faa8a4c0ed234d448e13e8348a2171dec16f829b0692042c0b15103a7461cd2876c117135942f61ca909585b250d21b4c36b06d20332840c1cf0b2541f632c8bc8a0a737043518d54a063158446b502b812245226cec07f00fa367280ec07f0106153a80ac0bb017a0dc4b3350138ba60f7c2fe4c1d8aae30727e6c85529653f063f287ae9f7b18cc3884f7583ca4d7a60ecc1d0a9e4d5c0dc80cc99df593c2ae8cef00693d3e2ea82290bfd3a7605b91269c9f06540c880ff2825389e22191dc9beb06c40c64dd5806a0564b2e4dc386aa1e926dfc1b11b8936ae6d591be9b4b15c49d244d987be136427f4da38e6246826cfc07f01020d2a4ced0131d3a3f32491c92312e6019c4ce4d9d816202eca224d37810634da307c1bf068d056e0ad860e9b3349c42a64d9385a60b6434b4d91816a368a659c5d10bfe32cc6bcc0550bf9358e0228fbc9ab71c341028e269a8706d469ec105028534ee01793789a6f0eac01a4d338cf609da680c3b708a920de41b831893571c3c38689aa99ff0b943724cf78e464f1a678c55709ca056c1e38557183a152c22b815b217d055e0ab854a99df048c0ac902a92f3018c62a897899db00f47f04ceb807601aa62acc552a4e3f12670c2ef0531334610e827098e731cc8274cb38ba21a6c8e885fe995b598c9c64ca5809e4a4264ec50f0a061c4262ac26918a9322e1718254990b1c6c6df4c3d987a591a63dc4ad0b2d31ce8298761206d317625694b8899f1a8c2674c59a052098c8004c55aa4e3fb2629c0530259210e421890a98a30404081871098930cc43a24c4384de099c7f64c3d8366063a60ec5570a912f4626f83ba93ef090486f498b8e8640f23b2cbb90482367a37dc0910321183e272854a8a77183c37d43938ba21abc1418697072614ec0ae85571e9e3d7c1a446dd837e0dc229dc7650e2a174435782830d2e1a6c24e8455076e0eac2fe86450c0600c401380330dba020c21d81650ce6262c36a86cd13ee31448af80cf01220c2c15b82e7289203ac5e887550aba14ec3328743187a08541468c1d1d623ff480b903d008a470261ecc91176e34246ce8d3f2a66359a60ecc3d18da2e5c60e8d4a987b12b462d8d151712307683e91b3063114ee6ca853b2826063229dc53b1136223c62e8d7a97a31d740ca87830cde1474a09498b8eca174435782830d2e1a6c24e8455075617f4013808317a215744c58f270cc214b24c5c6e3257e02dc4c5834897a31d941c987150ba21abc14186970d36127422a83ab0bfa1d743a0878e8ecb174435782830d2e1a6c24e84550756180c0188027010631241c986dd0d5e1744141869b0d2e127422a83ab0c061c542fe855b270a1d74621830b0f0a08540138083056e02442da8dc70ab61ad46548723183a03340aa8349031e0d3c0888bd10ec91b762e886af05061a5c34d849d0106115401380310756180c36e8c3d18930aac16c93a126be146ca094c3d8506174435786970e2a1a6c24e8455075617f436e855b0eba00c40138083056e02442da851b1879310e1a5834502aa492a61ec55b21b21ccc0aa80cd183b1b44290866e8dbb1abc2e882830d361a5c24e84550756180c1c987330bfa191410a83b70062009c2d7843b0e2a1b7404882b705ce03ac60e86cd0cde1cec4738835113230f4628851d042a310c3aa8c4898a30d143ba871098930c2c29d949f031914ee0a6833f0a76157c79d4c43a826065261ec73b11da20546448baf20fa363260ec64515120d1418592b28dbb1ccc1c985d10d5e0a0c34b869b093a020c38a89f70f1e1d744c5834b0e121b724fbc6d5019a0dbc61846dd8e661c543c7875d13160d2417290b70dba14624c5c1550306033416c82b68727174435782830d2e1a6c24e808318223074384839302ba155c7a78349225242dc4c58a5a87270a0c2e886af0d361a5c24e8c11010611540138c3b0692055406682fb056e060c0bd9129066e0e4a4c5cc110d6a1c540ae85571e9e0d24865855f216e4b84a8e86610c8a262c4fb4c3b86c64bca618c155069130be3578c1f8ab64e0a60ec08306960d140aa815d06c6033401384549823024417e82b697e3138c22b4bef8caa2d8a5eec7310c752ed62df94c0958b1c6c38f8caa93c7088c4f14aa582ba153a549c51b010d2a2605b80b506e126ae1dd964e91e719246de48d58ca619545c448ad85ae0dc2414c71b1b2d1bb61aa83768b8719545bd43bf87a20efa2e0c575277113a62b88f4c87ab21c444043cd86de05541a343bf879e33d214dc36d2c6a0d12043c29b077e021c6cd43bf810e0a6c1ea8c97010e0efc14d83d51b6630c41e68a0487ab021c54a83d505361bb427480870b822a543848749077e1e1c1b396330abe314cafc44e9810e0a6c1ea85c109d21c5c26a88f30b861c6c54a901489d322b427445c38e9230dc35295ec8b830f5414d80870b821d242e195a90d4a2f6c61b8c51151913a61ea829b010e)) (q (ReplayFast.packedGroup 6 0xae20f7c019005204a401080b125de522c39480bd00fa02040158645126207bc49187450ea60c1cb37891c92470084198491d80fa020415989231dde59aa0f7c0bb016207bc0408ed31dba24744aa81d112cd00860168997017a00840418019010200ac03f8645294a457c1a5965d0a02141428f830b06fe1544a42822d1f8624844c388411311522e20289969ddf0a4c1488eeea5df148c52f4ed981060204a7f4ecfa5de1a623e0c64508321f024cbca5f1d9e265c1984ecf804202ec05f80b1017a52444cb8645017a02c41838c591329265e01080bb017e02c405e8645292201f40148019010200ac03f965906ce0d2c384870d1d9e528ca45837f07021b949958127290a08b47e1898f132e2634490894f0d6e045c76c4fc384ce09bc1368fc2acef1ef4b38d183274559be15b822c9d9f1c24767566b80fa02047338e63051e39a2a45c0bf017a020c040948aacd305a40eb566787e210e2afdc5cf2bf559563a486a311a1594615082d7069606dc066564b8caa5772b24c5d100620a0c18b92b525c60d2c24e816108a95916040808325c5590e14188032c7f0ae404bc0e7012d0c461a1871082270c44089831aac6b58d472b563785ca1a5ab1ac4171ca558c60b2961aac5f33745ee4c278d4e30a25d9c0dd01b638d25aecb5d1766309ab15c6f706312b768ee8adcac53490c9d1562781d2588e24884c2abe31aa4af8562180260922b0ed24300dd21664308858ac37035c9d184631dbd58662de8f70ac2b0374938560d84064faab05c7031b3d4d0e6b686471ae541c638a87132ae12fd65fa84430d021bd48384bf58d46110c5fa4bdd97ba4d0c2028670ac0b1abc8d9c5d70d2d184e392861299a346cc66850bd86ce1acca0f89a50f0e42f495955ff8bae1b3434b533b8e2e4ceaafdccdd0c8557de1db854108b957d61b383948423084414555f1844630a29e8d3d120bd57b63219161a2424582af2c6730886116c83155df84fe0d2a964c01d259157761108c28abb71ac42ff509589464252aebc72f0b121df2307c1b90c1d18ee39686cd0c753fce26e8d009faf1c549e486b128a53f2e7e5826304be3f5a7e5cfcb04d23fcaa50c0db04de5282aeac0db057e494aae5c50329dd5706a76826923d1278e38d86a913c556f638b85550eb955162b09544ab7705b402080d301161aac4ef513f81ea066c89f55a58eb60adaa82c3a1089254141ec5291809a4a422a3c547069555ee357828306920d14386810b12261a6a908c4a324213a16ad2957b1d0956d641782f2ab6703fc081854aab53157427f55a582da3a12acfc2cd0499480630682cd24013d9e2468f66aa6f00fc1d084652a6e5676068806cab27067407087cea0531b6c36f84a30ef909861308fdf205209748004261ab2609ac1308fecab273f4c1328fc49883158484490f118821d8aac6c78706d21df2ac4c3cb03e53a1674681671d0955ee0b58f72aae355d4ab88bccaaeb55d4abd8bbe97b7088410e8bdaaaf7191c5e255758c9e19546d655719b6e192c6de556b8cae36daa48d491019953b601e94ecaac309bc0385551807a01aa920c2632481552e01c808aaa8f03ec0a842858da20a1434b553389361514a7a55278a5e547624d94f4a3d347a4178514f8586453aa86c61d0e2153b61348068a9bf00e403554dd816a032426154c7892258baa5cc01b297152f603c80771d05205e7348e63102e399aa5cc03107d9481e7368e5d1cca481c73354a789060a54635513580f20afc1479134a9430afc17b485f90be1f0aa4fc6b10bf926ae4d58344a937173c32f85fe99bb082416d915e9687591c0d7818e964b4dfc1fc8aaf801a004c11b4a7594ea337455781cb164929d653a8b4303922bb253ac1d1039e29d2a4cc2d9243e16daa4ac59928aa180aa39c6a50d89164624784830b214d6e356935aa8df154c2ba854aa8b70b8c12c54518a96153c24d83ab18765972743c5551d0d3dbe06d8f6f00d9511e23e84b6a88b015411a543b823213c2614d45b0dd230a2a00c70b0a96153c1dc8d0aa7fb126c22a53f188a615229f5c0551a6d4f9e2bf8f6098b3310c62c4ebd85823af29f2cbc927c71a8c5cb4d538d4e354a9f0c28704fa021a9e4c1890eb94f1e314931ca77b00ec07b816701b205447e0806aa77706a41bd53af81020b6c06653a3890a0e8c1fb539b81ee06640a85399820a244a9cbc1a9027d4e1e348920ea6f303a42488097003e11529adc5d10d2d275e2aa89d693eb0d3c4fa534581b601b2979c25f25e54b06301893aa3f71ecc0354f598bae4ad2795c15d0e1e0d1a78dc48303a64b02780c0e306f93b9678d8f589d8f05741a34a53891a07dc8fd4a2988761a524a1c11d28fd1c6620990688a7714ec031851d13d914ee39787310e561c64283894314a6273c1868a3b14ca287406080b300b6016402b8023002e2524096811b0a7628bc7a6896f03d651fc0e588331d8e3b9476d90890c220c8ca1d453b82361d1c2b08c2d099a3c04795853b1115250e4a189b72b5a24924a1c7190e72239c41a934526b628a4473888d143230b44a1535b8a0e3d329a2d4d328fd4cc6397805b00ae13742bf8518a5e700f4a239344a5a3500403644f58d6213d430152cba56a0a0caf152b58d5e4e62254c04109513fbe23f8fee9fc70b147f143a5828a0e92959c7872c95) (q (ReplayFast.packedGroup 6 0x5b4e136967eada339dc247912b1cc6458cb67ccdd00f2399ab66c29f06050706b63819700ee07047388609091a10643cc96cbad9209b41008e628383070c099814d0382373c97996c9818e457ab63c0c70596399c104915ead8b0b3c133847b093e124c24c86c91cee39d4739842101ba3f6c2b384baad5f03749064a63836206fc7308a631ced14561658e7b057e39a428a96aead375a6c303945aad37028cb628e6922565a6c73156c5857e5b0a909c60724255b0e66e8e66ad83126c73b56bfad1e09b4b5ed12b1cc55aee23e83a108915ae60048138ad6f103420f840b075239bab5ace7b0906038c30382bd0a1a39740d394211cca0b6c733944f11521b243b095a4a843069c1918ee7231245ac406800f049d3b9e004800b1dcd42b617096791cc915c673d80cb016e120c246848f091239d47388e771ce6101c20290ad0bae50842b884c6a15b1014869857121595ace159828f04d22d52b58d6ad03b1145631a8e710c4639e4067803d083209b403687ad0f6a14544188e691fc30afc14782f28a2b03bc73a851508fe120c73886351cf514560778e75007a181c28a8fe11ce114560758e61019e01e431a8e7b0596458c45a8e5d033e1452b57c0eb1cc203bc73a80cf016e5abc73296b32d620952b59c0cf01de39d40758e612d5e399405b96b51ce25acc12a56b581d639840778e75019e489ab59c0cf01de39d40758e612d5e5a4c73256b19b9e11fc2408e7125e639dab57c0790292066c163825f22c6556c24084831cd639b473b8e7b06fe3d7ab56c1491fc55aae15f828f04e94d660d481a5033e397472f93591cc15aa6430908f04b639c4303862307fa106473c50a589024292b53c42b1ce95a968968e62ad47003c12456a1882e167c73a569f833a0b0c45a569d80f20b248c4523985820b1c73492391ccd5a5e734826901c60b1412d82f326af0a3c73352f9a836105c134803d2d1d3e2e128820b04120804159834525f2082410082b90d5e1d6c105834b05660944019802f00b206540b18f8b1cea03bca8b935729213e2e1058209069600bc10082b90eb606540b18e610d620a34733860703ea11fc0708f8b1cf60b2cb4b840d081e4b247374f8b841208041598dcf1cc6181c105820d1f1618cc73c85471ce65a6e136803d26e15a661bf8e6aad2f09d4a42881aad2b08241058344ad27373c106820b280d5a461c58e6aad1f0374036568b81c612ea469d6791cca080446991832d0e181c12b5687882e5a0624683fcacff3cb4731557f80f255fab3dc5091cb959e607182cf04c659be20b8f66acd7531c73752e5a5ca57be246848f1ce256962828e7684cb182c13291192a3b01e403b94ff9cce51ce1a08e5ea2330b0411b90cd226607d40fd88a9051a399c36283410ce60cf4af74bd98c1644645ec51418356068c73b85451cbd145628a8e76a233000400591409fb701ec23e87c49ba311fc7ed88d323060fe41cf8dd11cdd3f6e0cb82c501c611fc36286c90ce61d7c7ed83f92306220c25d858d1a1624540188e5f03423f8e0a18e5c9fb70e746854dd1aa3a151472f81a1118f20b472e465d84d2398a32dd4ff0cb609bc7f1465b84de53fc3048415058a038c23f8dd105e656941fc88692306231c45488830cb619747ed86c928e612eca468845121223249e9918906ae159c88c55a5858a038ca7f82f30c12105423f800d07fa21a48c188c71152220c8c4865d0d9251cc25d83570ace23faa7fc609082a11fc4179485a3060ff2416d4851cc220b4a55c1052917397c0d294898a1239daa42c1991a86397aa30c611073e12341ff461f8556329230cc61f0c31511e2148962981b1aa43538c0c9d0b3a14a4454078a16140438852f38a22144c89052efa106326a8cbc0d9232d2b6e8fa8ada82af155c0ab4f2fa5de3cbc2328e74a5df11ac22f8e729f970e7c9ee4fc38fb60e923e5c7150f953bbe02a83f0825f012c0974edd88be366433d888110e21122769c053025d366622f944697b30b3c13387c494cf29ec08e8a6697070e8c9794b79a38612da531c48f22c5295e16594069493452cab48a2d80220fda504ca031fbe097c8004a0384ce09b47e249cd869606dc1a249a99ab608ba4cbc215100526262c581ef019926067e18fca92e7571c5bc496d8d560a724b3c4cd12ab1a8c5ec494789aa52aa498c11d21f9248608b90e480432484010807d00fe04440c6894680430084498883d11e2420c4e64931810201fc18d830b0695248e2ad927e924324c405d80b1124207a42ad892302225932491c92312aa2824516874b14921a9c87e830d13992556504964514ae008435190e4924324c40f28921128f251c08b896c924300843998337003200a449881e5024e59641c294851e0a09bc4904931926202ec05881f103d6008403e80811b3e59641b3830b070a5694159964d042a298c088831d107a23c49d84931804202ec05881eb03e2020c04089311b3e596404383670e1a0d3c34e8a630d6a1d1c4a7c71b11ed248600c8029024e01f44a78981124225cc08b80891cd524c650189a91811248e05d80b1124601fc6d281ea9247155ca3040218042297a0f7c0bf0176020c03f8d988043265c0168029003200ac01085252a05008697780b103de006405d802103e201f403f818d00522e0a0f7c51f03dd247603e80810ea6) (ReplayFast.packedGroup 6 0x16bc7e3c52f0ad53dde16c91a68f931f240d5819f1cda3984b4c93028f93123416580791eee1f2430889028f9301e4165848d01ba1f227bbc0dd0f9e21ac9094eb9881e461a13cc2d506060a3424d87c51ce6486c431918b19ba399c165867b04f134ce73381f517b30b2c69947c58c0e1f14481cf211cc91f16303847f01ba07043088e7b09460b6436f85b725c219cc3af8e6d049648d40668e6700fe07ec8028e5e84970b3402b8e5d034e0c8c7358f772a6239841b9814906be211c42487db2d72494a122d56907ed083689e8e8e83830914206824b1cea03744818e7103823994064841d084239bc73c931d0a0a181c310850d1cee39ec72e91ed041a0b3ca10914d1cda06dc72f4245849639d412284811cee240c279c5051ce109162798e61049639d406e81c11cca091403b80010012397c0da81b71cba39b40a48eb9269d09161258e7501ba09140e08e65032e2f6473c8267214e1f125ecc9031ce22f6473d86211cd610bc90c4bd9849639d406e89031ce207047328197041a0b3c8c4919900d6000c8a5958089e7092c73a80dd048a07047328197035e06b40d88e5d1cbe500c7368077059a0c8c3e2916d04c639ac1068e691eee39ea122c607120639c41258e75038239940cb80c9048a2f642059171073a0ea47398e6f00f6509401f9189241a217413383d91cd639e42f092d4848b070473282cd048a08fc73692e9228613ca5ecc607120639c40e08e65032e10bc2138e791cde099c5ec803f1cf6483403c807b1cce3ab47394903838239944818e5d037639b41668197036a397c03b824b1cea06bc73080e1037a39dc20b847f24a6229c8c491830b1e03240638fc70ad949ee20792ea9f8f0ff47e3875f0c0e1b8c73d4903849639d44818e612407038423f92269207092c73a847f038239940d681b11cbe39b406e8902a3db122c8f68e70a403430c47a51ed891e121c73d8e730762258a125c24b1cf210dca6e4b25a4123982126c29f24f5092e0e08e65049a2c9406c8e61035e39740d88e6d049647b4738424b8646099c30684192402004c1254b25849a07047328267032e480c738860d08322c94853c2cd1cda4ba48539143a28601c2ac0c50d1cb94ba60d881bb1cc2052472e5203885653725ecc267059e2f62126c1c11cca099c06480b5049a3afe20684c2849b57bc73d80a51d7e39dc2458e71049a1eb42438e73076201b401b803f085639bc9f78d909d7f07047328197037a06fc0d98e5d1d7e39b2126d15b0fc61f5c05681c11cca480c303917f04920934733800f25d239741918e6d03624bfe47a8e60a5d3065c06481b5037a397c73b84871ce60ec434892ff08b9480e3eb80a5038239940cb92e91cda480c73b81bd0366397475fcebf1cc14ba60d881bb036e398472e940311e9480e2438e73085645c246dc42111b5429e0cb81bb036e429c72e515d858a0bda40ec0db29d913ce0d881bb036e39848ae8e5c838307040638dcf09e6083473d82590c66572a279d2e9038206bc73080d9037639b427980b5018e01a43d687b5233e20c48af8cdd03ea08047338e63103a3e849018e68a5d3031c01e967e94c75a4c1a6c62904a90706063915f069a070472e48db890248321a6ce61036206b410582090699070627980d90292298c73d96c9040208247318e67007a01a43d687b50fae20c49748e6d0382207446d52e9832e4ba2853d4030275298e1068a6309e713cc063820d1cf63cb485352e9827606dca015145891a39ea279c0c704b25b2c73c81970c0e188c3148e7b1ce212342798e5d037606d40de81af1cda397c73b8e6105a21d8403b80d90f9913ce05a80c722be080473182691cd20c1c73582691cd20e2c1bf84f31cc1429e731826d04d2236e73c92e91cd1083610688db1cc108361068e79018e373c0a48e5d214e399412c915f0c4e140c89050a7abde052472e850d1ce203640cb81bb1cda0b440da8e5f00ee46244069183214e3f1c1ff80672c41429e308916e91b757bc06381af035a06c472e8e5f1cda429c7358e651206036c06e8e692b0239d2106d5ef0c8a1ad406391451cca429c72e915f04b2083428688daa28b182c13382cf032e451472e81af1cc203645ec841922df14347385145859e065c0a48e61035a06cc0d88e5f1cee39b403b8323049a45bc40780db1092451473450a78292398473580b5018e57dc06d90a6abef06c473682d1036639dc3b0848f035a397c03b8197018e1f3c42686c90c0e09628b1c4372411429e8538e6894c7031c8af8cdd0402399c73180790596298c66e8e67059601e4063915f0402398c12c81c122c639e424686291ce113ce0e08e7901b239b40cb80c71b9e3cb48af8cdd04b2398c00e8033041a082c73386070c52189c31187111ce239ec246969d1f9246647379551081a13cc1f552e9819202d40638623260e1b7c12d92e88383031cb6996d1038239ec06c8e6d032e03240638dcf2256398c01e945b22be337403486070c6618d40fa8e670f5a46648908e7105925a748cf9371091639cc73b95f70ce609ea8aed15d1cbd5b460e08e7b018e39a4b63c26f1cda0dd416180d91e5a398c01e95c1051a0a3c7338209211e096c1458e710c0e1a449b88e728383036473680c7038239a41378f99105e3cb48cc94ed1cc5070606c81c11cbe06e4b6380c72da2)))) (q (q (ReplayFast.packedGroup 6 0x11ec24f84990926095473b8e731cea39940d4807b01ba0c8c7368e6b22963adc0a48e6086bb112c72e810f01e60d7423d849f0932124c73b8e731cea06a403d80dd22d50d761ae8e690a2e39d4018844509c2102c2258e5d01e6141473b81a9027e430c2b881491cc2506c904457181b6181c2258e5d021e373c9208e650c5e18d40858e7b1cbe123c8a6435d8a2e39d401884450816008c01481c106ba03bc47c8f77246a15c228bd5a501ba00c4222840b0c0e13842258e5d021e03cc6e781a9090245ac03b8ee71cbe3994085862e888b145c86187b30fba39942228e69084e10bc31b47eba78e39e2222c02f03820d7416a84448fbb145c86187b30fbe44f4206810f0fd61f7473480a506b91f76206810f0fba099c408c42f1cf11f763ee806c8fd7098c85387dd800a091a28bc44b1cba145c2b7c1a92b49145e2258e5d01e604fa1aec44b1cba043c079803106ba0b5416b82d31cca39b473381a700f245a48c480dd1cea10ac205860729c20d863ee8e8e86bb112c72e810f01e600c401180290382373c06688f9019e03ac73a8e610292066c09c916d218601dc00087b31cbe01ac085810d081a10848608e7884eb09d4734835d06c23992222d2d5282239ea1b0c2d50c590d762258e5d034e01e4087832306ba11ec24f84a124a639dc73d884924090d762258e5d064607ec13a8e69034e01e408780f3004600a40e091691036211c8c4827b06c219cc3af86bb1cf60b6406686e501d618847308e790292099c4084275888a397c086810b1b9e09d4732862f0c4d09d62258e5d034e043c07981fb064645a440d884704ea0d741779137101e430ca704445889639740d3834f04e603cc28b81530a5e15bc73284451ce6434c3398263240d1116079844b1cba069c28b8153021e01e4297856f1cca0c8c0fd916b23ee11148d4456f821e112c72e81a70ade513c454802f1eda39ec31386070b5e39cc33d86c48c4f00bc12b456f805e3db473d84890b5e39ca28bc44b1cba069c1398079021e00c43f387e923321f6c929847b0a2e39942b782e31cf6120c73a86270816428c21686379cde4d9473c462785c615c22b7c47b089639740798023005200bc0e080cd04aa18d473d848328364bfa28bc7eb1096476c3f3880d03f60c8c7d0824705de4a0a225c517089639ec16f810505ca496a225c517089639a408282d705a6496a225c109020e00bc6e7856f1cca112c738862f04ad112e2b78e6501b600bc08381090c4e041472f81070212043c017844b04ad189e6e7826f1cf2095c313950c8adf098c06d85091cee123ca5581051cbe01dc08791892306433489e850d1ce21844a9180948a2f45bc2b78e7b266a00a401181c10a2e0334067862d1cca041472f8077021e184424686371cc206649bf95248c6f033cb37941a8adf15bc28b86e31b9e041408381091f9e4d3c739933f0c6e39c29a7c69106953f3e2b785170dc118de01480230382145c06680cf020a397c08780f3090a522403b81a524a61fa47e7456f8052008c0e08517019a033c31b8e6d020a397c03b8109020e043c0188dcf0ebe1dd43bb87111cee06949a78e73090e14cc92988a70add4cd628b862d1cca042408380311b9e099c73c93351ce210bc86053358052008c0e08517019a033c31b8e6d0c5a39940828e5f00ee043c0798031266a39ec3088263091a39a47db80ef1cc239d40cc8e6b24a643347e8837f0fd222a47398a8902a61d7c29786cb0ce6117299ac62d1cca145c1338e790c6e39b408481071b9e186499a8e670dc6041c08486192ad21b7a99ac105020e56e228bc5170c6e39b40e080dd1cea036c06c8e691cc20e148ca51eba66a39aa28bc82d08f602e431b8e6d0c5a39940828e5f00ee043c92990cd23121fa489e91830a2e39ec8f58499092239c473a861111d6004c04a82631cd25a6418351eb820a397c03b810f08f6494c3f480f31ce63f3ca44451781e6128c24e85171ced3ef601180290382033c06e80cd092e39d231bc105069e041c1a3462f8c5e18dc388444b9b9e112c73d848d0c0e01dc39887110c3a39e420c882d0f31043e08782bd0c5b00bc8af45179f9e39ca225c62d1f79043e05182bd01e600c400d80230052070473282cf059a0b041638e7b1cda39a4733844b1f6e0334730964f0682397c0878deb1cc64fd437086df007a097c73b87750a2e04242728e5d08ba052473991eb1f823f3a28bc6070146373c388933f0c3239c473c937129c639ca087ce65058e399c1668e6d068200c401480230036593c1678e7b005e373c34795811cee13848dc8517021d560673282c71cce0b3c73d86911ce60b3473683411cbe0b0473480290896008c7db8e61247239d405680a901e6163c2998fcf2b2e1fb2225ce65059e39ec24e8e73094239c41d184a31cee008c1638e67058239a41668e6d015a029c0798031003600a4b2783411cbe14cc7e787e70fda21d422586731bd6398c0fb803d0f2d48e61678e7b0382125c91c55698eea1a3c3885425aafa0ce29a7c68d08ad42960cf90a4a607182c16782670492204c444884d2d894ba633495711cf14b56241848d091239d47388e73010623e22ccc0dd1b9e01ac20b84211ce239e42cc9406a427120c1689188a34f399c03c87ad116a461e7369143834e231a126c2d30499429e1319344a00b) (q (ReplayFast.packedGroup 6 0x98c73245799cca15be171862329a1150e076849722c514fe1d494468a2f39e424b80ef0a2710dc2614511821a07040a1445d81b2398406d8e6901ba39d40e08e6b08970e2c8ca4357838201649d78e670f6a20c43d6886f0042033491882e305c239a473d8e6d01b609bc244937d22ba0d5c52b4383833e510a1b0c4251cde00fc2168e7900421034249805b0382033447c80cf1cd2542c03686730f5a21bc972435d891639c421691ec864b083473b848b1ce210ac25f427581de3dda106ce61029209d41068e691036029405680591cca030c059847b1b9e0c8c8c08e6306060ab42cd84c484eb0c940e0827505b2493a192c10d005600640168083004239cc73c84851ce218842169502841b052405280ab021a070402c805b1cca39c42dc8263090a018c7368e7300e23d7c3bb87b306e608343ff94031cbe5ac42c6832484eb398473482751cca0d747368375021e052405280ad2d8e3cb473c8e630c46570412d935686bb398413a8e65021e373c3bb859f06ba245473984851ce218d4979825486bb500c1928e5e84eb043c0a480a5015602b408681c10b7239ac7368f5f06e60e0c13a94031cbe0c942c696b125c21ffc3039240864b02ac74b852f0af223d213ac77708f60704066810d1b9e0cfc1068e73090a39c413a8e970a22144c29f933f0e221d7434294f684eb3dd49708543267d083648a8f751225043e17182e51cca16e4736410d9b9e00c413a8e710ade397c085810d021e11ec246848b090a11fc73d8e771ce639d42a2845d0d1a1c443b9859f1229043e2b78e5f0896397408780f3004600a40e083251cee083428b8e7b0c62128c066835d1cea506c9308e611cd205241d3435d86ba1874730435d84ea39c41b08e65082e00a401185171cf60c9473b90951cd2189c75e860708963974087820d06ba18c496381a725c239b2313c5171cf60d8473283251cee008c014861d1cc242541318e688c3b08341928e7706ba09d4738844b244e397228bc3251cee08341ae856f1cbe09d4738844b1cba008c28b8e6924c239d430e92271cc1187610683251cee145c734844b1cba0d84732835d021e09d473886110fb9145e13a8e7106c2399430883251cee08341ae844b1cba043c011802904c618ac0cd8e61249a59e473a420d86c2399413a8e7108963974087861d041a189c73d8611284239b416b82dd1cd2399c13190ad22fe39d4409886b22fa518473990a11cdd083606583611cca0c9473b82751ce2112c72e80f30142037406d8e751cd2145c16c82d3027e39ec73387df0c220832313c3611cca112c72e810f01e60b9416f8e6d1cce069c19188648c3b0d8473283251cee15bc72f844b1cba043c07985451ce601ec30e86271cf60b9473681a72449189e30e856f1cbe0c9473b85451ce614bc1b08e6504ea39c42258e5d021e1844a10944b1cda19ec16e8e668c3b032c1928e770896397407980a101ba036c73a8e690a2e0b64169813f1cf6399c3ec88710c390d8631386070896397431682d51cd2036c08782db1cce01e41708e6d034e46248c1856f1cbe043408582751ce2373c1fe873108320d8230ec56f1cbe09d4738852f0a8a3e3c73943618e22187473c435d804600a40e080cf01ba033424a8e74864b0d74732844b04ea157c2b78e5f021a00bc192825686bb112c72e835d0646211c736435d8c5e39a413a8e710d9639ec3088361089639740d4810f01e60d74773916a908f18bc73482751ce21b2c73d861106c2157c0e08e6b06fe50941b843618896397407982d305ae399c736832306c24e5a40dd1eb1cd91f76a108e6d1cd60dfc8e246cb8c5e39a42258e5d035215bc72f810f01e6070416c8fbd0c6245ac36583231cc239b41c280eb02b207a2318c56f1cbe00c431846cb8c5e39a416c8fbd089639740d4810f01e605248a546378c22098c315462f81b6112c72e81a904ea39c42b78e5f021e00c4131862b0c22183473d8e790c5e18c603c807b1cce39cc24e869102c21172317c44b1cba043c0d48e6b01e6452c8b5814906463984736838123dd18ae9bf8aaf07fd15be014802308960534018801b2c9e466a222d21b1ce50d7613a8e710896397407980230052070406780dd019a39d424a84911cee24047394275889639742b7844b1cba0d7413a8e651cd60c8c736862f088a181c08780310036008c01481c11b9e18dc3158e6911f20dfc73a837101ba1d7c396964f0c62099c12f8e791cc6186c31087111cf6043472f8077219a22a436586731bd518c601880290046006c2258e5d06ba0c8c736810f088a181c3178637038218ac734964f11f239d406e957f1cce0d048cd462b888a1f7431586310062006c0118029005e373c8dc47dd821e036c31784450c0e098cabf8e67089639741ae83231cda39ec88c807728e518de16b82dd1cd2399c06d82632afd09d6017825319ba457c7348e6705c2036c13a8e6c8c5f1114018801b004600a40178dcf2bde39ec318862b237115c6af78e7a8a2f112c72e8023005207042b844458062111420585172d4d15c697880ef1cda48c41918e648a2f569406e844b1cba06a42408031088a102c206844b1cba043c07985170276452c861800123f5145e1ae844b1cba05247358e610c4e399419192a71cd913861a08e66888b0d742258e5d021e03cc01780cb0172) (ReplayFast.packedGroup 6 0x39cc1908e67010248d49188e6504f2015c72e835f1fa20b34316435f8336069c1af43219ce20cbc73a824b1ce6111423a8e65058e0c844638fd088eb02540e0805905aa5242222c24b1ce639c473a844523763992222c32f2436218c8c581fb058e3f449248e7b230e2f6416b91de849739c473a847f082e037404a832f049609e4733830705ae39b48c394852d3909e60e095312469092e04a81c1010648c47328e7108fe037419782791cf60b6406680571cba0c8473393870ebe0d9c1258e6c864311fc06e8e6b06fe39b48c383232d3a2034747427988fe105c06e832f021a0704167844504be398c735838b06fe3984736819d0d96399c8d3969d23060fe400396ad00d5025673880cb012a0c1c915847b065e030c13c8e652d22398406c84751cea129473d84a3093a0c8473b8e73230601eca1f862dad3239b2252c2cf088a097c7318e6b053e0dfc73391870f923f443164475ad22398406c847b0196031405f81c106ba493c24892391cf639dc739819f00f6488a222c0dd2cdd0c861ae849d088a39d213cd22b0eb6093666e912b0571025673880cb012a0c0c0e0824d055a398c12f8e651e423e2c129424d81960c1c6e78320812b0cbc7388dcf049a39d404a930724921274739921b10d61edc225803d1cc60ab4190409588f639c4197824d1cea037420b87932a86032c6e78e7b012a399413c8e73093639dc3e48e6729f20c1c190c38d1cd509e623d8e71065e093473a841701ba550c3c98e7b012a399421d827909490936061832f08f6032c73c835d263e124473d83031ce6093401f803d1cde398c21985fb055a44a4338424d851a4c7c3e28e650642398c1268e670cf62382190d509064211d23e2c3a307fe218c8c5825319ba34ca23ac3a3051a54240fb8a531016089c206918b0bc219c45ec91290546399a225c4172d1d0d7e3ef8e6c865f0cbc73280c31cf20d7c9248e7b0c2239c423a835f20c2112a31ed6ad1cc11386985968e8897030c73c835f249239ec1978e650c2239c4303844b22e239cc733845d1cde4c74065830688bb19ec2538489007e107479795050bc219aa1afc32f1cca181c0618e7906be4c1c1818e7b01960b4c3088e671ce24c74737844b081645c41ce8e7308ba11d67dc8e7488bb122406e841d1db9112e061881086bf030c73c835f089610bc738444b86be1034061832f1cca0bec22e8e7501ba0a34303861108fe1f1473d8e7708964ba423a8e671d5a0a7c7398e6304be00f4b14806c88eb39dc06e8079058e07ecb4c8e6d283e06ac36d90cd0ce64a3a225ce7508fe103406e828d018639e42f0844b1cc617ec14f8e6f1cce0e7c03c96991cda455ca1f435f81860cbc73282fb08ba39d414686071cf219bc33585e106be39c430884170f8a39ec2258e63053e5a64a0f85b70db61274971444b84be07dc01e968f044e201c3da435f818639e4303866f065e399422e8e75038245c4225849f06be128473d435f9cee39cc23e807b01ba0dcc35a82cf2afa5a64736876103564334425835f04822f3a225c05b0896033222ec6071cf207041ae8e7b0c2239c424988f9085a112e016840a865f181c79040c38186181c48180c300420704305860d1cf639c416c8474818739ac197844b01864752225c0591cca099c02d8e7100ae117472e810d038239b416681a7108e556c23f96ad1cd639d42258e60865f0cbc133826d2d7a3992197c81b1cf6008432281c110920cbc732863d09c248d40668e6708ba0b5c03c917f1cda203428295ef287e39da197c8490042070491884091ce244ac731845d065d2126424890290cb448412a432f883200f423d832e9093206c73d81c1059e138491a8e6708ba45fc8ad87ad109239c4246884690935adc036803f1cde0ea4213840a89c30b3c01081c1019611ec22e88471ce223e424f84991cea39dc73984211fb64c0c0d281ab03f6397c2708e6c908f1064753481b8042070413a82d91cea033406e842108f6128424e84a31ce239cc73b921b00f621a48c1886b227a1edc423884926e200f473194551cca50fc8bf881b1cda399c3698341067a37aa424c26704da3994a2a8e62908f070401082751cea127473984a11ce2486c43587b7230601ec2518e7708f6108406e82d90dae206c73296bf007a5af240dc10d0382099ca1f80711cda5ab41b887df870a39823eec03508370ea41d88e6f1ce6106c6cc47739cd2398c365c2d32d9918c616291888c5f0c0c1468bd88c5b5b04739462788fe103c95445b99ce2399416080dd08f659e473d849d094639cc73b807b0746105c2dc461d83523f8a104ce7b093a39cc2518e77082e0e8c03d80dd08f6082473382bf0b734d648ac426b9cd2036c25084991cf639cc12a82010412398c733826b283115e606e82e105b60b8c7368e671cf6069c03c92128adf17443014517807a0b1406d8f6700da39943d68059233e070416293f31ece399c9d78e6486bb15bc28b8e691cf239ac2a185791cca098c1608e6101b604340e085b90c0e188473884370e8619c41ae8ea7082639bc2fd8e6303ee09248ad87ad2d5a53b21aec35d1cee0834b3d45b99cf24d047354579816e247a2b7c4971cf207042bc85171cd20b0473c856f1cd6150c73080db092e10dc3a184c70cde167c30386211cee39c41ae819f0c5515be24b81c10ade))) (q (ReplayFast.packedGroup 6 0x122c73b820d0b4e092c73690b707025562125c2630646567c407915b21861eb4a708003214d08de04a80c31cca0b0406d8236846302540618e650582036c1188e7b046f123431b42319cba082473a809501863994160826306ba125c306841914a23af48f191911ce639dc10685a71d5a399c8bf915b0f5a4d947378431098108261fa809501863994160826301b60704b3c85b9082e11fc73d8ea70c0e0824733808105be033402b8e5d046224449634231834e08dc73642098186399404a8263058211fc06d84171d4e181cb3c8e7b07ea16e41048e6d05ca08c411b8e5d262e01fca45423783524b8473b42318186399403c847f082e0254160826301b64b1a104c0c31cca01e423f8417012a0b0413180db22864b1a061c09501b6030c15e82e305b60b8473d8e671cda01e41048e75090608dc73884170cb6092c73c8e630402234c11886070d921b143b0867b1cee39cc9fd8dd11d7239ba118c09501860b8c73d82091cea08dc738865b1cf208c490c8e6a846f08c41048e7501860b6c73382e31cf6032c11b93c70c5239bc8b8845d1ce508de1188095041239d473c826f08422e22118c0c305c639ec04a82091cea120c16d8e6700f20b8473682bd017a016406d840d0496398c1008251046239c42178e792b4a04340d588db116a00dc43f87dc846308c43038ef48463196c73c82370461094604a826f1cf210bc738826b1cde025406d80c305b6399c206824b1cc6082473a839f1dea04340e0860711d6050c8c185791cb9082606180950412094413784371cf1094615e82e31cf60b6c73382e11cda094406580db038209e413d882b1f320bdc7308373232909ee03c80db0382467c42b886f116a5a7c36381ab034639843af8e771cbe169c2c5827b122a14bc0098f951ce509e6171857084a3036c2068079021a19cc33d8e73298e39bc01f806d0f5a1ed441882f31f320bdc1468e6106e6497472e81a7116a123c73b85a7010e3d0a125c03d04d201b43da88311fc1082606182db1cce0b8c73d809501b6082473c826f0496398c8ba8fe10ce619ec4178e732332531c9b28e6e849702541048e7904de0164086820104964fac737841f1711092e100809504de030c16d8e6705c639ec15e80cb017a01640868e730cf60d5c9b28e6f00aa00d41d483af1ce21a7420c8b868413030c16d8e6705c639ec04a82091ce218a49969171076a39cc34e867b1dea399c1738e63056609a4125420981860b6c733807905c239b41718e7b057a025406d848d0412094473994c707564284339935b07da450402a90cd1cc6476c9f9425181860b6c73382e31cf619ec10482e11cda032c04a80db05ce09ac1288e63102e145c1ba92751cc109ae1348e6304a308049fd42099cde104c10480c305b6399c04a82e71dea5acc731420981860b8c73d848d05b6399c03c82e11cda0af4065809501b6181c12882791cde00fc1cf841304124dba125c28f16c10826303848d01b604340e082691cc64fec737841307f2460c0a19189034e3972061c059012a07040618e7522e639cc1358e7104960822135c0c31cea01640e08493019a00b40108e790c5210b49964209818639d402c80950382082473b8495275e0334733802106ba39ec33d826b081a145c731944d1db2263a135c495098e5a844bd4209818639d404a810d0382082420c835d1cf6187416283a3090a01ec06d918923060ffc16280db26fa20ac3d6810d0382181ca268e6329da18f4162919d23290826242807b018639d402c809501b608241ae8e7b058a4d643cc920d0c0e00f4a268e62841302540e08021019a125c73d8609058a4d648f140c380b2025417381c1018639e401080cd058e09ac738865b04120952163ce790842025413782c71ce2100c5c442c78c0e11ec210809504de036c0e0865b1cf6128c24e86cf1cee39cc90d8869230620c4441968b1f3a163473081f106e6528417c8e67051a24da061c09514c639c406186070c4639ec16282370462092e134967e8463036c2258037000e00fc01e88eb1cde398c43485fb040220c48f88230846f1eb443096868187298c738809505ce0704a268e63007a09a422587b510625a5c12a820929a1025673480c31cf2025411b8e6505aa298a11bc24b1cea39a404a805b03820c8411b848308fa39ec73982d90106033211bc3211cd639a404a805b038208dc73d82d9249203341bf9658846f39a419782371cce0b1c1258e7501ba0d7c03c9189101a3a3c190809500b604340e084451ce6020c06682d708eb39b41918fe2888b08dc73382c7049639d406e835f00f243348ed81fb086719ec13d435f9cd639a497a9186864308dc73381fb058e092c73a80dd1cd20254065847b093e12642508e771ce639ec9ac8079219a476c3174237846e097c3b94237849639d406e8e69012a016c19781c106be48d4190847b093e12642508e631cee39cc73d81f700f65424167913d088a08da1afc24b1cea0374734809500b60cbc0618e790382399c03c82c722fe203489e843306be033423d849f219a39dc222c82d29d639721afce67010626341af8e728867399c03c80dd05b20b5c73d8e6d230e484a1afc61b0c421a7473d867b131d0c863658e68849739a40618e791f7202560618e79012a144c12542798866130a125c0951ce20cbc0e08e750496) (q (ReplayFast.packedGroup 6 0x5a8c47a406d8a223974244848700d9000e730810d1cca144472e814903ee02540788e69000a02ac73880cf00d207ec0018e6f2146181c9009240821b025405b967f0a2239740a481f71cd2025406794ed0f5a467c104810d1ccd08263da88310f5a21bc0fb8e69000a02ac7388095019e096c84786071cf645741798f9906e60a347368a89126e1d7c33986c2801307dc7348005001219720fbc005012a03bc0fb8e7483f310bc4b141f7815639c409cc4812b4902ae2888e5d012a11fc246848b1cea506c036ce7b041a39da004c201012a02dc12a80091cd209bc73c94fd0c4645147384009812a02dc0e080ef25aa39d473d847f0c6a39c2002c009000a399403685111cba025406780b704b244b4731826904da39a473c80ef01d618a473a8e61244e39c2036c0090a223974055806d046e1eb48cf85111cba068472f8009000a3994a8e81391cd20d0473396a5021b07e4b55406d80120014732951d012a033c1189130800b001473181f7012a033c004806d021a1eb48ad82470422467c1048e692d56399c12485111cba54741a092db0342397a108c0051cc607dc036810d0f5a456c1238009012a033c125951d116904360028e63007a01b400485111cba025406780690157052473592a71cc1001603685111cba0254059810d04220524730941b049e1eb413c8e6f000a204c89e886b015601e403d8e672c1a39ca055c0950a2239740a48e612836033ca758e770a0a39c420b92c50895001603680950a22397410881491cc2506c12787ad04f239bc02a800510fe03ac73480091cd60e040678249048e181c12591ef015639e473882650836109ca808e7a800b09e47378095016602c408681f5000a00d422583a91ce1093e00485111cba08440368095019e456ca8e88b50496068489b94fe842301b404a80cf041239a412783730f6201b404a80cf00d208dc0008210849f082473480090a22397404a951d042206a40cd8e771cc2506c1288e712cf23d7c73d4237812a144472e819b1cc2506c0d48e77019e01c420b84f28423082473485112b0a3972104c06d0012547409cc5111cba02540758e610336033cac1406d8012098c1338e691cf239ac1bf91ee8013144472e8095019e02e473681a700da39a407780eb1cea39840a481391cca0c8caad8267230239e40048e62827301b47348e6d2256398c01e80950a2239740758e61029203bc73a81a7019e094c66e820b1cce5a748cc859880db01b413482630412398c1008e6480db025406785111cba39b40d38139231220343ed806d1cca0c8c108800f29c101b60368231807a398c1008095016e457a036c5111cba39b40d38095019e04e445a87ad03f639bc05b810d038244c4b568e6128363cb40368e6283f700fc0fd41399cda144472e8095016e02cc086807900f600040058e671ce604e4731820327d639bc10481fb0f5a456c1088f2d1cc9084619182468413025405b826322be39920fdc095019e04340e0827900d2506c31e41398a22397473682692d9e3994191897680db09a404a80cf017201b497c8e7108421faa004c009116a46248b687ad101a000c007927100d6093c73784170c0e4c747384009812a03bc73a85111cba033c03c80091cce04e46ee90c31cde1ecc938410f8a4a0cea061c58f0ad902ae04a80cf0c5608dc73a8417258e00042254095812a02ac7388209046102561358e75021e02ac738805b012a030c73282c104c6036c08681c103f6399c1088e6f007e107413c920d0f5a01ec005915b1ce6091c24c940508e908460fd8e67010209ac73a810f015639c402d80950186399416080db03820ea4108918900f639cc24c9405019a39b416f8e7b2d6a02ac738807b1ce612640618e65263a29443058e78842307ec733808104d639d40558e7100b602540e0827b0422102ca0280cd1cda0b7cb5a4211812a036c0618e65058202ac73884991ce6098c24f8e77288620ac17b8373019607041638e6d04221d7c1b84211812a030c73282c101b6043c0558e71093239cc03d87cf109a098c2508e7b22660a3406581fb1cce373c36386730a02142c10842c7812a030c73282c101b6043c0558e71093239cc03d87cf1156098c24f8e77288620ac2508e7b05ee0dcc3b08f990ada39842c694fa83f709ac73a810f015639c404a80c31cca0b0413180db00f207ecabf944f2312181c8ed919904f239bc1d4827b22e2540473984331cf509ee04a80c31cca098c1358e75233209e473780ab084e39c213cc03f083a5a3a135c26b015650bc738426b815610ac73842518a1a08c62828e5d035239da087c2091cba11ec0558e7100b602540e095ef1cf608c473b8481090e39d4739842b22e6043c5924231815613ca104d16f015708240558230841304340e08fe30462450c73680950186399413182c1041239d411b80db1d4e07040d4819b1cee398473596a12a7d092e08681c1026e3f8a11bc611049508c6118805704a212142458e73046e39da128c2091cea02540618e650582098c06d862b0c6e092e306835d1cf508de1048e75092a07048b98237081a5a842604237841239d404a80c31cca0b0413180db1ece39ec1ae82df0c1a399c8bf881322b621ac3d683fb000e429a118c2091cea02540618e650582098c06d8e5d1cd608c430382371cf60d740108419108e) (ReplayFast.packedGroup 6 0x3cf6841908b26d93ce616d811d14e53cbe241918c9e33593c6e24f09817e11442a6854f216e1c2c34e4ee78ef642543be4edfa2e2542c76ec5d7280d01a601d80d9029601a274bc4131d2d3b6618090269d7b050c0d78faa9d7301e415f91889d5b03bc2634ea7aa220c6a3e2c7c51b8d3a5e975803f2c392e165c2923727453a3e3c394d49cf70a0c9ad4e798d521a9c60446498c9216f4ac44e778e42158487f4e75a8e251e2739c83513e939c638f911698d71cbc1d48c6b081539be2af90809cdb1b349b148118ca61a9c4084e618b763982735c71d0c9e1cd2734c6612ac5399e6ba86a31a5927d6457884f03a227d48844e658ca65644adf4e638b9e091a4fac9f50b2534de06b8d369cc30ef41234e5f8b8a184a72ec7d7074937d624e84549677095412d82d505652b6e8fa8adb022e2cea6f5c6d126c537767a7911c9ba301542fd929c9b9f0344a354d3788c611f48f94d33823629ca190c11706421be487e4d0d9dd2051c79e4cff916610842cb4cf1a0ee1fca66ccf091f4605147a84ccda97213fa166c11716650b2616682c91fd52cfe4148cd9167e07245734b2795d22ab40e78a72963b369c8178b4e94d729ac58e81d1164d3316a71854899172d1c6b695411b6d31ae2c3941c90df06644374c498d4e56c22f6c1990bd9251e38b8946988f066c8cb4c1d80f257525ecc0db2ac12eee2418cc4920300bc480467f8e8e19fa5c3c26328812e16242953c91b710ac46d4b8188be5aea5bfc47f24f50bde2c682f6864b1cc41924b61854a443a31dc1af2329176e2eb863a850b176c1424b3981a2537a592c0392b392c8624893de955f12749c34a8582ce4e6a47ac02d11e915ee3c2857a94c715549d4442d82f210b252bc6ad2611294e03a94bc93d703a49bb498f8e8e54aa4c6c36d221525ee3a58f628487103c121493789ba307248fc74b199924462418c6a92070ec48f34901803633c22f8c6a70be123e63548f3891eb006480a48f38b0a566a470c5572a990ece1d483b309fd236e249926c91a73c641bd44a18d2a1a6c2508f48918f03949bb48bf884a4b5a45ec0e52b2922c6028911090df034cb34484b8522552a424c04f07560fb2423c0d52aed0e1e1c3875c905f0b7c34893908f9b06ac3b087cc905b547c822425985c20962414c829039607445904829a8562aaa40dc73b11ce22ec47490e52ba6129240bc3d127a1204e886911a90231e7439b88bd0dd25302407d5e9115e22c445d88e926d25302406c5e10cd1202e2b0920a900f1ca4914951b2ac60b8c796413382661462377c7370e6a1bbca6747ed8cc652923f5c111188d1f7e72782ba8fbb1c544f547c98cba096c1a247c59b7a1adc6e047b19f6205247ae479f983a114406681578b02055a3ccc7130e563fcc38847938d361a5416f86e28b3313f42cc477381d607c2109c28904251b1e02984fd21ba04b2361cf9702923d1232ec2e104a9196e0db83708c7b1c7c39b463786ce15b62b696328adf1ab42b746358f0e57d2319c47f096d17ae46e874f117e20f42f546318d52088ca2c45ebac5617aa317ca9919f60f2c696462d886e12fa315c19b03ad18763bb92108bdb052c9de45e98c46516a2bdc72d0af616e636b87788adb1e1c1cb8395212a1dea28bc5170ada2e4a2ccc05327f20fba2bcc0d700723b7c90d4571810a0a444ce456d9702145c1e48b848a2f2dfc5c0409b81ca026a28ac72d0ef9029643187af07ee0294035451389221152288c487282913ce225847f1df1130e0c8804b031d12f6028804d032512963ce86ef0bd1127e081937288eb0a0cb2483932a0d117692b8cff0689111607f81628867012ca8c442d81fe06b40b1441ba12e34e2201c49d29e9025604a84030ca62eea201c8f31b6d0fee2568a8518f50fe62bb8156865f0884197831e86c33f2c246879e86bf1abc14182b886bb22ec41a94c90bd50d5e1b386b2865f520c2f643258bb2101c31c42f785ee20a2190c11927650bdea6c8d8285e700c400f812685b7046c08b8b38859f020c24d9432858f1d4c1ca427b9eae051c788426b9a721a9c6c4426599161a5a128c78d277d093e2eb85d10ccd092e18690ec84930a6493c8318848f1ac43014237a176584a118c6ad051252d4984421181be44ca106c3552cd9082635782830d3507ee3a5909a83ef12040d588b483830b94a1b413981be18c2086c48101ae118c29981510fda1fa443a87bf088e001c04640f18eaa0652056c1b71be902ae0709318812b34347df8d1c80db013c69b40098db61b8c24e869a800b039c1509430800701b473285111cba000c04a80052256398c28a96c2800b01b473285111cba00247308149000602b404a80cf1cd203c416282bf000a39ec7338e7106ba096cb4d86450c0e18cc7398fc92a1e59aa036ce6b00060b3473682c11cd20dfc8f7809500060b0473482cd1cda0dfc1678e7b03822a2492583330eea3122004c003012a03ac73482bf1cce0b1473d82c11cca02b400496a90f59002604a80eb1cd200147388003058639b41608e6525f25a92002c003057e399c1628e7b0582423c7324003812a00140558e710012000c09c941a801307dc734826300123992001c00503ee0254078806d1ce639840558e710a22397405b810d1cca000c3d687d722b607ec25e8361064a39ea0fdd1710c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51d2320c5f10c821d2409b8cf92cfa2ca408e892c8c8324a432085d10d5a04dc2f885750f0a154c11e89251d021c1c2a4866f27b50efe67e83bf1a2519063208929826e14b2470c0171f324fc401a46418c8217c43c28575047a0ccc04a86671c8d05867b088e10d163d4a09bc51f0be2135c2aa892909fe04dc02786410a3659f40f683351bd2376c6ff816d14d504de4a581370be224a43978160826f1d2455d85f112521554320851b12761e0c3938137022e2ca40ae8c3d1e6124ee3a486e71a3224ec39c494b802e17c426b85551252257c38b894b0ba21364b279428929717c426b8555125213fc1f683ab0afe298a4a4c9330e2124ee3a48d0f0be2135c2aa892909fe0ef43a688e711d222ec7e784a482c3005c26b855509fe257c38b84d907ce5804b2780350e220584a0041378c821d243798cb7157604dc68349298a3e24a2499c01720f124a608885f10aaa135c38b872f0afe3a1c0af8929125a02cc2eb8310925b1d243a690e51a3124a62bf872f228e530a492c641066617c42bf872f09ba59f41b787490de61b9c4928111228e04ac4d685191d0e298c68c9171068202ca492c57f0e5e1374b3e8dcb0e9237a44928e8714c60cfc6a18edf0a31249659b852d0f0a154c11e82a692331b347ac48918aea4fda320c74b0a76340a2f8c74b1a0514ee2bf8678887b58cc383855320721522153c72f274a350ca61423d8d9a532a11dc57f283d04de739831a826b1abc3ae40c5a226165a060c0171ea64ee413f8f988167175c36686970ea6532a031c1ad02f207a2030c0170d5e3d7414182090d321c344e6827480bb03ac8304017a0ee005a02dd471274d01661cf83d680af08545024017802e2642013c6a7136100963c69166802f005c63a40238d463b8a00bc3370a4214ec0128a3b018a0304059805900ae009c011801700c614740968a4f03d605f42ab845500b6273c50e8a0b145e046c77d8ecb1e1e018402e823d047604d409b843c80b70314013845500ae005c011851d025a293c0e1805b054e420c47388ef111a22cc2c9855f0a32132cae28a18854f293c0e189b7137a046c9d68f0f1daa14cc2c940638a4200943ac87550eb6018c06280270a3a24b44a495411232155c494845512661d2c26685f1072e0d3c4929083181e239c47285bb111a20fc487967307a2271c49d8661054d17c64998a3b2a8224640e193c9124a420c47388ef111a22cc48794870b2d009628e80250be21902409d0c31fdd19060118017025202cc29080c103d628ec02c833729a63bec82c8267086e3c522f8c0250a42008c00b812929a602cc06081eb0abe28ec02c85f112de25240e5911b1db622bc12f86408be3534c9738023002e04a44ad892d0396204c322952c804b27242f8806313da070c2908a3b004a25244a5871f11225782012c5f113da070c2908a3b00c6009438f908311de22cc50795e10abe3d3433c911f1465283e0318a1f06ce425a012ca1d14ca0cdc01245f194b614844f6908311de22cc2f881c3211e28ea2f8c521147627b40e18a4b210623bc45993d511ce223402d80571e9a283c2f884cb2b89292e39189492bc2157c2b08f4d126517c629d8518804b018c4a4878703861cbc9988a2f004a0e1484d877c804b016400b802518b2310c62a821526ce1d742fc8a4b0be2282a84dc55f0b2622bc4468c2ca12f018c3c3872f0efa423e2af859293db018c2908a3b0046005c0968337149e2524496892513da4acc4a5508b8d5e1a5a4f6d08311ce22640c7814d1aca54e449945e38ab249fa087c5552799018e2f18063021e27b2738c47f07ed27ce297845493b31ac499d49b18e961e724bcc30d1ce125d6351929e924f028403548178d4e205a2f1c9750bc625e449645e392ea249c83b89d90a4214ec51d89490bc6157c4d8871f124926c6871873911ce239444690891362252c99889330e96243c9c684691251178e02d80570a32563c49284cb09ba1c7c1868a05210624cc10a88e70e96306446888df077a178c34f92c093cf067c0eb49b19ed224924bac9270046005c4bc812d0a4225d24bcc51d124f26c44938023002e04b44ec907713e6018c28d89e712f126c683b89f313b2070c03189799362420c4788855140a0df410a82e712f1420627e8c52924f015c78e892692f301644bc50778a4a31d2817c6cd261d1bee0f086faa02b1c3c7cc8fe385120d2a605c053181537c6357828327860d24381870d037e1d7492592b48c6f0d9cb2c86369963160c4eb47199be21c64839463f8e1a1c24387863f213a32c27f0d51106361bcc37c92688c031c143004fdb8e2a58048dc4fd188c6238a7e7d5a31b813f2e03f90aa9d273a4c75880e31d493a4e06a80d7204d292652488d51a2219645df4a499a3a55ac5e64245851e3a4a006ca49001a0912744c07500f63a227e0c7110a83150424d8d009e87163c7a146c989060b14364467b8cf62e027dfc2ef187d3ef623e8463096a470c0474fb9873e3ec624691849f33139427180349f2b2d343518b308b87338c2e18ce89da7120c25d4deb8ba237ac3c94e7d9cfa3b4c3014f8f8412127495a4f8b809a08ca4cbc2e7132d3dde5428fc100d13db621391709ecf1abc2ef82810d2d3d8e3b08a609ebb0a0c9464f51823a55927a5c0811e953d2603b92509e8711f407083832535) (ReplayFast.packedGroup 6 0x13ca118c0810461092e38f824a8ae30b9c2b8457988c615e27ebc0df2d3d02ae0cf80aa8187067c061410d834a0432659c6af2c852cf60728fd6963f1ab46594a65acb22992536cb1f14da074459e50ffa08241242079050a1471c3c851946ea1ef4a1c869c05307e12b0e1e783cb1585346e388928709ee4682423c075108d17662ec8d1a9be7101c32149c786de0db44e345879696406a1b4cefd0b0e0da2632c5572a724f2c0e180930b26157c0604c5f9be636c2551cfcf154631925a5cc5f0a3a2d2a83eca5527a6291a5a5cb4b2216404c4d6910c96972d2c62f864520fa43dc5e5808686130aac184507da0fa434c4d690fea21b2a0432a8af0a21735b432a8ba6a1ff2bdc3278a80a13734e43518d8e969743fc5a5960921362d2cb04942321c5442664c8647193d438e8718c7ca1a7434c5b85013993219545b84b4b98be19148098bcb0a3a2d2a809cc5f0a3a322c32a9012a1ff147462f4b4b9696404a87bc52118bd438eaa08b18a1371d24651909b1ae9434e3278c9e979710147a785cf17963f3a860caf5153a0d5455441bd837a06ec3be460f82be43042a6870f0c1d43060af854e8c7f1c0c31f50bd884e1462853c15709ba056c8e747cd891e1f32653c7470e92329a7e7c73129513a9e186811d07a23a9a62fcc5f1f9d27b60ac8a2f03260d2c0c780910b6a0e24a7d89ec998b154c6624fb79f6e0ad2832c11d2b4133163828cc498bf429c83287330c8a317c2e790972bb542ee065915ea16f039415b50ad8e66317a853d0a720ca04dc3529422a15704dca1150a7a0ca316a851c57521452b16a6c8ac4a1470cfc74050658cb22dc45e490650e3e4f8c9c64ddb8e2e376a460c421083241123d3c71f0e721e9c275c4eb118142763a48ca2a1371c7ca1195eb0e9204745a646a59a2e1a945fd5097842a281462d44eb8de213aa6f9c71f0e9237cc9c64211a10623c442a8f3d091e502c376819f042126b638f830d023626b284ad47f19ee0514a05508f9dfe326a195c1450655421e0f28086998b1c2c2ba8cc51121405612d9014a0fb2e9c3278d72a0f301340288194a0ef56b4540506b8afe1554a6150658e9241f409b50618afe421a82cc6b12705040e0818c5297e31ac45f84b4b8c9e2d2caa08d72a02b095416a82b4a0272e9caa08b109fb702dc9974fcf9f9e2e243278d149f9f19643268bc49e2b512487b84c48c0b181432290130e2a00842fe870b0e0a3c527e5c7550321099612d82649f6f54ec15b46058042191430285ff07ce2a926adc70d1ab617fa7ccc6a30886557a7c6c5530eb93dae26a851882af13740ab4f61a3065a727a5c1e1031d3cc638b84d70e213cae08b81c91dc13c8e15a8f8b056d3c6638d856121c53c5645884fe956315847a68d888db3128c55846d78db21b5c0664f0f8d6a3212784c2c303ed23de3a388f69dcf1d1c3a48db49dc7045c5784c8b8e66322a62fca4918bd3b7e26f8b2897e715847988bf298bf316c2558c5f11ce20d4688830d063208845c44edb81260fb276ac145227d3b2e2b087669d5f047488b4c5f8e6a46b438f8c5e9d571b3c36880cc9d0f0adc85c8f8a9ce74ce48604e47a99a14f25f5d0290ef522e645c88c917d5377639686369bb713545944dd58e5a1b343c04925a0923acc8288243208112ae492851f095532c60aa8a4e98eb161c0664be5866e4aca255c4ab13df1cbc49dc3370c6d24b63c3838518e91a1e343892d08c6117c755492da07611ac75746879d624134232903c8b731cbc2c385b88957249428f84aa896315740ae8f3117ca32c46f88f6a895724942558d1119722af45fd892d0a361a1c68444ab99720a344928d111a3a2af428d8d0903a227bc09b893b19e6592cb089289122e523c16184b1095606ac8994d139d66343e01c80d12381341e93282b49687350c5a14b55852a2d520dbc1b71e4510f62ba843c802f005c80a4cfd802e3d2a67cc0171f9533be00b8f988c6f005c31b4cb7802e3f6a458c017116131d600b8ee69877005c7844c03802e3c62250c01709412fc600b8ddc966f005c85e479f802e1e7a2b6c0170ad908c600b8230859f005c167449f802e127a4e0c01713812ca600b8c0280db005c0364add802e4faa13ac01704e9070600b81c09577005cb284ab1802e2b72552c0172755262600b8988950f005c8dc4a6b802e5632532c0172cc926ae00b89aa94b7005ca484a4f802e47721b4c01706d1292e00b91489477005ca284a33802e4252517c0171ba924de00b8936943f005c6774a1d802e30ea50cc0172c9d283e00b965c9417005ca5a49ed802e52fa4e7c0172869272600b9404938f005ca1349bd802e3eda4dbc01726f526ce00b93a09323005c92640cd802e033201ac0170069136e00b84da924b33ec09b8d11127624924b7c5dd1a35256e1e88ab0929724cc95a476f8ede4ad249dc6a719e524b63548bfa925315d4a378bf10a990dae2bf836a8aa3542c2a84687826e2a1a1b5c4dd283e0dacabe87270aae056c9f3912902861a1ca858518924b301455e48c1936651720f9c3d1102e1ba437588c103e51a762eb86cd0d391c1e83590650a663e32320c70d1ebe1a5a2f8c2832bc6082204ec09d2962012c27f41619e562a9209bc7471a3e04dc3a48d16826f17c42bf86410be21e0c0b0813719f61bcc3788b2b023a)) (q (ReplayFast.packedGroup 6 0x3324673844319a9470625e9688a3771b5436980cca37331d45354309809a0c228d8cd2d0d56305a8ced19d177d46a65ef86ab18d9469e3858694a33f1a9c636519d8d4e2e5a8cdcb630d562e5a8cbc4551bbd46363228a57169535a68c68c3e9a8335a41e88d40a14f1cc485384050a59465626e9428a09354846e05041a092104c82043cf85ce54521dfc3cf077d11362268d548ef312743bc4ccd8e161774aa4465d89aa147466642e384aa197417151918d2e1a642ee8454a31b1aac6aa51879966012c1af5185921e34b28c0d14515793416b04901a889700f42254c0d981a34126a9c6a70e9d3466a908d529a0b35243558c3699eb346467a84431a09416e1a289cd06e13abe27e8eae956745c4957869492b72acc4ad8ab89d5f3abc82d46858bbe1a128bfcd430a12275a8bec6e70ddd1a1649986850102421285fd0bf1f4945d60ae855709c6114c2a7516f819650b2833c4df20cd24de8b78db68d1f02dc05c86e28d0b1b6c499868f0d0a02f449b516f8d4e35526b7d63f05690f3e8b783cf1add45ce9a18d7a879f0f241e78d46a2df0f2c1e78d2e8aa314142a850bf88263e9a1ddcbe30775321e39786d3190d24de2ee9085217e1b8a226c3d11af5055e0ab844d126d3d6e7d781491eb539e673c8c330d5635128b4d169152145b6b318738a2d71c2438791b0a2d31aa45785167885e14628a6d2ed2299458e33388c0a0ab1b6c82a515d9eae40dc1918ffca0ab320c82a515b880e18fa8acc7311382190a5f1cbe30062116a768c0f70219186e30d94069a1b34340a581491da145362eb8ede94df09045374edf9b463b7c01a4fbb8bae251a1f7c03107dd3d965db84ad172d2e367dd81491ec92e2e5c5906f171945168a28ae8a29333742f4935a889b11340664c839906345a8a2c4ad1599450e2ac9382a2835abc90680d11d61412e8a0860b0c1a412a8a0cff90c12400a89bcff9082e3ff2004c0090d2d446e84285b70012177485f50858d2e1a640418932a0b7014c1f745a58b4a4a2a612cc251f553abe018801f02513ab605b80c703d539868378ba897fb0a7c5fe4db589263ab26c3d1fd03d51f0606c81d88e331f0438c4ce581de4d1a607cc0f0842107482048c191823392416c82d2a3e553a672d051082e4122494c5531251335e32f94a49907487468f4c65895a3552612c41d1f49306616c86de982b3f7412f8ffc981f414420f903c9683155c3ee4b3f9366130a57ec4d7078e0eac2a744c998f613248424a7194e21292171c2e30ef52b9e3a48ed320352b7e35086a318cd129647388e91176129256bc55324fd2aae37a84ee9547020403e82b8951f198455146138b8a1adc3094a7f861a3aba538c3bd021d25067e78710903715d49aa45e39416091a1e3c4d7078e275a26cc7490e6d08e626d870f168209fc11c93c1068912c66128ca3184a2d2c38f873511ce20d42588a7f09b2584c54744d9984a12c45558a7f09b229c45a5871f0e6a239c41a85e312862b5a2f1c717184a12c45558a7f09b22d2c38f873511ca20fc4738835226e44fc1aa8cd715fa1ac42f18b4b0e3e1cd447388350e660ce461284b1155629fc26c913f19ae1ac4ab6821511e2215459f81ed223513665a5871f0e6a239441f88e7106a136456b894116961c7c39a88ef1166239441f88e7106a55b4a3f9137227e416c10a811106aa1c543588afd12462b9c6328adf0e96133460c8e61181d13664a08b4b0aba55b4a3f9137227e0854088834f15de13d426c83e7145e09fc53244b18962309457c44b189622d2c38f873511ce20d46128c4b10363054b098ba490372a4c258cb4b0e3e1cd44738835184a312c6ba873316961c7c39a8ce511ce20d4478885509620ce440d851b1905206e6128bc889632d2c38f873511ce20d4672947f0222312c472883f11d230948a08e01103644dc89f83551b6a26c42588d8690372d2c38f873511ce20d46128c4b228238042ae88e9177a26c45d684d7103545066b5913f174933966128ce4a27f0884ab64c25984a3b4c5a58f38a27b59545665113947a4e2c4b54c259696309438f873511ce20d43a4901b0d46444a896c1c916453096612912ca26f1c7cab687a504ba59ca896c749159a1a8ca114bcb8cc22f2a612cc2516961c7c39a88e7106a1d246258e672719309628d8c24990755b4a3f8215022244b2612cc83184a2d2c89b8b4b0e3e1cd4399833911e2215447388352ada51fc10a8111010e44b62ae86b116863c740e1912d06f944de3a493e30c7944b61738c552223337415a4c83a222320a86cc4370ce1317e480815d21b130966128c5ea2530b6c770511d8e9218f288dc37d05ce097415a8cdd1f2d4466092812315493ce63a4901a982b2a3c6258c1485b73ce416d8ad8a22751fc5988117159944463518cc698eb162463a50a38d560f24275505b9ad6312c5774ed38d4631b25a0c4db04fe53ca591cb2303a22d0257ccaf904962d3266bcb4529022bba536ca6d15ca416c66b40c1a9260302071c0e31da5203e329880e9097034442540c38902030a7e7c709214513de3308fce820713dc081510f8aae4f2a480c03112013a2603b8e88830f061c27d812aa21b1d24a33501d8a5e579251dd01d14753cbe1628f2e957701f455d49abacb226aa4c6c0c71319201e32f88068f3f13743cf44f3882e) (q (ReplayFast.packedGroup 6 0x15bcb22815d22ea302c50c80172772141c388421993622eba04bc0470ab61c5404b86b104324e0c2584219812e0e4c02340978432011c04b84b10e6616c210cc51b012e2e4c38f873511d208648a996090f39086604b8047043212c204bc7330d5a3b342b783f9012e478a1fcc51b07f1084e2e8821287f30fe42b783bd1d9a2e4c38f873511ce22344748479124229fc85187470d56198465643f98d5a011c38a96450ade307c2ad815d22ea2b5c605801707f2300a11cc4f9008e13ac20d830d0e3e2e4c399873511ca20fc04389d9123a08e427ac55d048e446427a423993b2247438a83e107be0f9c50c82390a6a17cc82e4535923a28642ae95db1e9e2a9409189ec89f3146c20d44eb808e106c2b783e1172639841c98bfb00ce2a42264c5b92371106e02385ab096213ac358871509f2307c3ea8b930e3e1cd447386b1061a106c1de82470b761c3438285cf11be13241b38787271d13265c9871f0e6a23b446284c9099a35f457c8d2c8993365c6c786131b19106e5c9871f0e6a239c4658899111a0dcc358828d02ca2b9c23c841b06ce13246ba8d5f08861732264d35d121e2b8223cd1851a71106e5c9871f0e6a239c446892115ce23bc45988ed118a21e457c935d09e2243c08f8d831b1e184c6c68e691a06106caf484c90a6a11e257ccb930e3e1cd447688c51aea359c6af86131e3235cc7348d7695cf399c487909a9243365c4878d7c89f3011c27584f90b5612c439985570e2a1ac4865902b168224740ae87eb27fe5a0c6058cef147516ae023839309d513e602385570d621c54399938309f212c2275c04709d612c4043821903ca156c38f8b930e6a3984473888d113230e46048c170b563082275c733008e15bc1de8ecd22921ab45c9871515ce24842754ae78e3e1cd473088e7111a29fe60b890f184124862ab917502ba302c50792cf070e3152480c6ad0e2a307c27547eb8aae24040f7815d2802091c1f283dd1416189650c95de8b6307945f245abad0a1faca3c44f9872613ae7669149060213e226cc11d298a4b7c39a405f9726406a023c04721c6011c02f8b9309b235d4733911c89b31c7c02f8b9309b21cd4473883512863e5226ccb9309b21c7c53f44d98e3e017c5c984d916990e3608e8be91285017e02f804721c5025e2bd86cd0e5a39b444894f480bf15bc5c58b930e3e1cd44738835008e017cb098c1712862c5a02fcba712862c42023c04707c215bc5c9805f15ce328a02fc71f15f21d246ea901a808f011c636804712421ac439993ff07ce35bc66e851b071a017c6798b3117261cec47388352ada51fc47788b30d621ccc9ff83e7097e52048a2859702da09a412f8e9b012e3fc202fc0470a3634fa023cb9312421ac439993ff07ce35bc1de851b008e324402f86250e7623bc45988e710f212b4af484710abe10ec5318c890e96406a02fced30506328a023cb930e66248435893ff077a0e34275828d06e6011c2d890ab0e7623bc45988e710f2132425695e908f2067c02f806718f616aa2d8c7330a36248435893ff07ce35bc5c9873b11ce595458a404797261cec473883512421ac4275873327fe0f9c6b78cdd0a3612fc1c6828d06e61a8ca3f956d162a40dc04b80470506345a023c0470e7623bc45984c9095a57a40cf806704be16c474d503799ba13e258ac2831b4113e619b8c54871b2dc449084f90d62146c2758b1505fa0e345cb8b93206e2c4463dc71f0e6a23bc45988e7106a51fc312816d18f50e365c9871f0e6a23bc45988e7106a51fc5cb93e3097e1c545888b8917923d9463d856f02da4ddc1c68eb0962b146c49086b10576021458a8b97206f2e4c38f873511ce21e441a88e928fe595431289b102223d9487683bd08f12c569f18803179113e628d8bb6871b13e41c64a8b8e6a239c41a961f0de61cda490c51b097e40dc5c9873b11ce20d48ea91df12422fec60484ad0e66406c19b8e429243146c58a89211515477e10e9462a3ab46a4b0991dea1db15bc5d6c10f175940de5c9851b0e660cdc8cd84bf203618947b28e42a06b1ac415d4dd59da61a8c1868b3121da2b32275c4b10ade2e2c2754bb1a06a105c81b4b8b9966013c1af4625826e406a275c4b10ade3b348f58b8b22922ec431283010e660ccc1de8b9318aa1cec473888d233613aa5c5c4b11d9a45243998333060231542588ecd23d619848a48bb10c4a1ccc5c9919b17160ccc6ea862d1eca390c80d4dd5896215bc1f383df27dd189638a91d509ba15fc312833d1ba947b63988a8697631ccc8f584b10ba23b348a491dd205e0c041998b930e7623a462a8bb084270c541094bb1a33641bc4d88bb09cc30874ae844eb89d63982851d0a3236226c46af50a3921e428a79ac6e71e69428e69c8d03214630828f5c4b123cf15bc766873323c710d433751df962e2f7ca408a90a3bb18842d78dde84273b348a482129f1b1e347c64bd38d4e1aa45e94b5f8e361d1c8d6873711ce2d7ca4686a716ad2e4e3228ecd16952d7e5af86ab1725234e0d488d29f7f186499f8719087212aa34ecfbf179902ce05985410d392a5654a901aa3ab1b349ad51cf9fb64c7a571cae308862b3a5ccd1712a021a625b2cb13173202245b24fbf9f7e33a28e1cd471b16110c6d946258bae1b342ed8625261d339e32285db2ae922e645c956699ab) (ReplayFast.packedGroup 6 0x5400b85c30f421e6c61947a18b86005400b8ae48f37022477195fc86a70d4c31e46ef8a3618f2374c0171c0118f600a80171915170e00a8017168d149e00e8017002a338a220c3d109dd0f1642788511e6a23421a9c01714fe39e210dd395222a200a0e2c34f05ce1e92089c71709ae33144a04015802a19540e2871f0225073641a913e838b467cb2541538a5e16ba089d457227d00565cb801d096219cc00b86a7002a191c0a98b1116e22f140898c230d9a339c2e68cdd2c09054e39985c282272f3c4c981c4802b1a9c0898c2904360894af8801d0e660ccc258906f0dce29c41de83d107960f140888153039a18f43a58dcb026e00541a9810f0a4e2eaa1a9cb9f17522e745ac87850aa604d20e6d5f1003a12c45b58a7f16a1054e5858b05021e18f43a58b0c822700742588b69003a2c1caf88ab916a629fc5bb40158e3e1cd4478885511ce20d43f8811322ee4e2c88080150f360d4c1a888310fd2054c3d09388838b1d1c4c78355213e07140e6894f11fe0b1424784408dcf1bbc37486e71ee12ae63538ea69563037c76a48118d4e20441e5917c95172b1c56983c91571256e561895a94e34a5437386f3222d28a62f08d1882af00b40ab49218e26419a480c55515f90f1e2aa83c68adb1ab42b648e18e923e623e6c74b264d104616887cc86c310441b048cb81c2429245dc72f20d5190619e86408b7316e4470456d819637aa059c0b91875007600e836701650d763c38c8681670074399856d0f0e1f5417e82fb2cb202cc63a851481670074399856d0f0e1f5417d80b306ba1cbc814435d9dfa0072059c56d003a005c0598abb06b915b600e88bb11960d9c3c387330faa517c9168c190e5a0cdc2b648cb802e0074059835d11760d9c39986d50f0e1f5418181e12bf122ee00e83671df91296397934c81671e1c3998b4b2ae2339c39686cd0bae33743bd80b30d2e1d5c8b0435d86ba007400b88bb233a24048ce878706ce21b42528f3916dd12968ce871f0e6a239c465871f2ae618f425281110e961d241de8bac919734844654901802e2c3c5b695410c7a2e843a48a7f177922ee00b801d0f0e0d741b3886d1c02592c00b878706ce21b47008c99223a36c2436c2832af63cea1aec35d002e164e73c964b2be22d445ab871f2ae607cc39a8593022229c45ac4593abe21cdc3a58b5a88e30874619435d802e0d7438f8c9886bb2efc73c8a8b1865057e3669246803b11c400e8b4b15761ccc00b8471003a2d2c0108803050632cc17e801f2ae2175c7ac8f8f14763aac50e815f069100761ae801d0836592c5e74423ac962e6a20dc6a71aad0d7600e80171b710076480801d235a239c45d8471002e2aec700835d0b26248438d8747084616fc8bc841a884746b447788b311da21b4473887911763684211851d1a2d164e6a291ad11de22cc6cd8ab12bd21474688435d802e11c400e8abb1c0224048d688e71176164c514835c8b272aec00b8d45235a23bc4598d6d1b62366c55892fd0b2636240e1855718bd2ac62af8ab11b352aee357880306be40ac03e80930fd628747c7870d126605649e1435d972e0884ab3835d1596046c6954a29a35a239c3a389ec92432e5c11095671aa1240600b8471003a2484a3d8c2f0e061bfc480401da35a239c41a80171452007253fc28319662e2c8c3801b003e043c51d870d29e24f0a00ec71b0e8e1cdc23880170e6646747008c8b100632cc5c59187066e007400f810f04a628ec50485d70cd128a6514906e947708247c784549453467489f919e93db1a9c46849218e361d1c7008736923b1c7c64049018d5e40ac401835f1f1e2aec3f546498e2e1922099c55f0265232e5ca81f317491fae14185f106924b2c24e8cb08c931abc8a144238d4e19242114471802e11c43f587a38f4636e23f5ce79204117365f78c3288e3005c46580170fd611c460695dc88e3005c3f591ad11ce20d42e64423abd212b41e58bb50ac211c4a2584228fd7232c3f58c9b1cc230da465cb5f16ce57c45e147eb9cf241ba2e6c5cd20dd1f5619b83948b9b44fc5e945b980fe020c2a645b182ba32322d5c21d1fa514d606b8fbc88c31ad451443f98e164464ad4423991ce084e39a91ad1941025e6288e7c80bf3b7c01a870f080e1462023c66f2bb5005e1098047002e12c402f86b10aba1c5404b405f8426011c02f80868427011c109801684331e1c99d42138ade59141c9821307f1017e28d8017802e011c10c84b1047213e423087871682590402f4461802e086427c8b9308c113e67698ca288c3329c80d4239802e086484e8b931a0908665c980170ade0ef410c823908c23b3421a873309f1118663e8c6d192232246558dab1e32118483744f9a29211e433744eb87ca0f7451744798ba247748174239808e155c2b78ecd072605748ba8c8d086a468210cc0170d5a011c38a8b930e660e4c4918901233641bc5ba4097a676247427a83df07ce0eb413f82b5070e299200bc2390432005c04b43ad9432157401a84fd13d9025e38f8b930faa106a00bc017008e086425880970759106e9f28736875b1c543588557219640ac0ae87eb2802091c6058afd07d60eb451d4219808e0e4c00bc047002e025c0434017802e2e4c38f873511d208e48cd821887f315741f383df006a13f40ac8c8c802f011c38a85570ba2)))) (q (q (ReplayFast.packedGroup 6 0x42e458a4bc19ffa44dc20e931d1fed2e267cb86c30296451c77d4b3182ba0a0c5984aef8d5e0aec952809315dd29ee585811714f52c9e77b825f1e052c8e5918b26879f073c42a87f706fa0f3c93b4b6b9b263eda598cdf11ea517c63578283259617c4abd9039093a1a3c2db8fb696571abc9ca82830e1a0022586c1172902072c58648c3863a230c41d85ef1557224c5554529897e14a41f44abd81b24b0a4a0c941045d2a1e2fd83e893e315149fe4511807203442888caf0119272603c930091af32a43bc8c9890874bac1fe90430c223fda420c1e1019920e611786a51c251eae83c822c89b7049426d4763905a04ca352d5f31782087461a4617805a456c76f459d8ab6393a194c1bf139104ce19481330c8a34748568b4b212e3b32194c1331a3a316c1948d1f0956132e00b843f842a5742194c1331a3a42b40998d1d235a239c41a8329042a55b462d43298266005c68e41378e9e570c39b4133957a33cc0998d110d4e04dc62d91af190d04ce55e851f18b60c3421f8d1f0a463424099871319f6046c39584cb19721e2c5b58d15171209042ce834f04b20ca477d855f0ac204ac7a68d028b3b0e541cb8f211df6061c095875d0fba3232194c7230652210c46b44cb861a0d543d541338b3a345462d8b8904821a945fd843f0996085411582290c2e210462d843f1a3e1c8c1868833107e0ca41a790890d4a2fec358872b0b3a345438989f1026e04cc3b18d170abe174414185f1150e002406389028c2f2af462d93a70236321a265c3310f16167468a8c5b1712090455e86a517f61ac4395843f1a3e1c4c09b89751a2e320c2e2813329022cac28f952f19f6340c2669599111630b2099c5c50e460c3441c8833118a422441f95990c2e56dc19684cb07ea04ca4bac56f07262e2a420c6b51cf6320a352cabd18b6210441d883d1126147c67d828d026e1d0c3a786a526b921066258c868b3b316c32f859d2ac61a7c09b851f157a46bc67d459d826e08542ce869f0a3e2af45fc8cfa8b3b085479383bd0a3e2af467d811b208d10fe3938c5b061a10fc65c9633157a147c2bf8cfb1082340a1abc72706ae58cc3c187130d62167428288068b3b0d9c63386b10ef658cc6518c19016e0b7c1cc82b72792167221fcc5b095610fc5fd89750c8a197c68a8b89048232824bad2dd21c11a9659886a4887f0dcc21f87130f0612ac358851f19f6316c18687270c8a197c68a8b89195a250c595952f072633cc6818d17099a25d2656c725048212ac41c8833118a20fc194834f0ef6319c35a8e5f1a2d328e6338bea9943584c1778cd0991b1ab404349f5823627d4632c835111a3192643c51f19f531ee10a801c98cf0e4c4364c6586361be4ae24c5f957228ea5b4cb6919c530ee61082ef175d30e614195a6985308ac114803495b71d1c56d8de882171c4485c810b15b9303606c807097df01ec242918897db11ac406c40f10190bc606f829524ce0724178480d8f7a21748c1839f0c4e0f64303880c92e7571c4b9821d17d92fa628f812a96472c8c0e5912d19b52f9632f95da97a71de425847eb969641b2325c78706ce1fac4364615a7861c3410445bd89aa0f7c1f38cb68b37192c2de861487ab28b41ea897c85634a44158859a88c3239c47288992112118206ac0d51d712f466289412945b11f422f917a8c67103c319448b8fae21842458a2d01f12ef601f806b2c2a03647cd4aada5a64702553cd4918ce0d546614a83955a2a9c5414aeda9f61a3c89386e2954f0bbc5484a9b95da2a6c1aa8aa6955b0bbc5564a6f8196487a534ca6f14d12d360ca8b4d03252ed63b980c723892eb66df834687df006c1f74baba9d211525d2d4fb245d2e7e05b91d8973b0964a2d89a4965b32ec5968f2b157d2e5624b86e296ef1d541cd4b75894649525b7cff909163ffa5b5c65f0e892da65df82ef18652d9e13f963896bf137c5e885190936162a5aec2b900ba0aea5add6830bab1ac42ea82290c052d6685b8fb696a715848839478968b2d149ea4b4d835a1dca5a2d10528f12d062e8800896630ef452b4b1580aa00d2250c499094109961008264846b08d4a2295cc8cdb19b45044b0f9b26446a586d0eb02ed2c1e111822116c529de111822114ed2c163a9839a95fb15740928c0b2b510f8e09283e32b511c661f4871895f3369c6328d1c90b3216402c4aef850216e2573c08100fa0ada572c27f2ce91b9606380c90dc92b0e0ac834a8b73155c0ad85b88ef32b0c36cc6550ca617848568a810a3a1784809908311ce223441a910b02364d742f393a6879b0b3c3bc429b8f0e0d9c1e6829b2c661b643bd4ad78cd23912569cab911611fae3f58f5c9597163c5ae4ac7866e3912561c5c300392ae6019915494e3304450e4993a3764b2a4a7cd4302860c5c1a34941a5a6393a47fc22f00392346aff8cdd0bb51e86185821504351e6e0d88f128ddf0d9c43646e98bae1b34aff840519ba4c3a230d54508c252da31ec2831eb21b4482d45c3842a30a4ae8919e8b0f170c32a8587172d170e00a82152ba2005410a919f1851161e00a82150d4e518a293c4ff00a24a5c09343539d562f7200ac01506a6005c6a24353802a005c1a98b4b0a4e29c42e181170b0e1d24577458786a6149c2c345c3802a005c5a58f391689149e37483538c7a1bbc1a98a7f0a4e) (q (ReplayFast.packedGroup 6 0x3ff424082eb019e004c25a900d110231543dd88e3051a0a443bb401381d63fb403a80ed1ffa120417580cf017202d423587751fee3fac1d582bf08ae19cc009918b23b61f1ca7581a50821004e14882bf04ee4fcc0fa80131f8a2b748ab80d5034a06a47bd81051e891dd6235893d07563fda30dc19f01da3ff424082eb019e02e42548883114a12d4231846b1ff63fdc7e394f48953070c17580ed1ffa460c8cc8b390d86052c77d80fd16fe11768408ff68187400c22e8fed01d63e5c17580ed1ffa12a47ce888310fe186c45186c10185186e17591832d0112a67cb807501da3ff417588ca88bb01d40768ffd09020bac06780b5058a038c43f88b51e9206a4208cf7b1a7a3d12055c2791ff23ffc17580ed1ffa039c0728fed1f2e02ac7fd807b0822400c16288ca88233fec1d180e51f2e039c7f680ed1ffa3ffc17586b508ba10447fb445d890200fc516845f201a220c4408f4304de09a442e8871057e0f6445c8b8088233fec1d180e51f2e067c0738fed01da3ff424082eb019e10447f591571d7110460278ffb01ce03b47fe80b70822112c1529391147e17ec58f444b98aa112c7e24411874603b47fe848105d63be2055c0e71fda03b47fe848105d65a2c0728f9701da3ff424082eb110621fc8c184111de602aa208c0e71fda03b47fe80b91c360b0c16282bf1fea400c7f5869108ae0e74a7488eb0eea181c22e42799ffe104413c8ffb076212a474a80e70c3512a67ff84a90821186e30d8fec895309e47fd88431fda03ac25448438762186e16282bf200624f47f544a984f23fec05480ed1ffa120425487ad11464012254c2eb0c3509e60768ffd09020bac25488831102466442e887104f23fb407380eb1d2a186e61a8b3884f30bac0768ffd05860b1415f8ff520063fac13c8e950c363fdc29f85288c3725f42998b148a532e1c592427985ce0bac0728f9704f2400462c8bd900d21b0c9518efa84f3400c17580ed1ffa191429f8ff7007e117c13c83a117020f6413488b889530bac0768ffd019e12d42318e9501ce5a2c7f6441181da3ff47ff8481015e3a5407380e51fda10447cb80ed1ffa0bac0678c35110621fc8cc80ab000201aa208c2eb01da5a2c7fe40af81da3ff47ff848105d6033c03a850d1e8a06a405742f180723fb403a80ed1ffa120417580cf08c614d425a829110fe3fac7a481f71ef60d047fa40af916a02bc43f852f096a118c17842eb81da3ff4175842120010bc62d78ffa85d70bac07680b905e218845e042f185d603b47fe80cf0172386c1788fff09523fdc98e83a90c0e186c2868f45035210447f680e701d63a547cb86c30b1e1b7c77d80530a511b7e0b69151074914a60588a18882302c42088e95009e2862208c0ed1ffa400c1628fff0906033c05c807529d610444548ff50d8a19cc19e8457295912a6076841d1ff90bc628282eba26e03b606780ef01d23fb474a803910860bac40e806b1b9e3f142068b8701da52bc2fd85290ce103b6178900301de3fb40748e9510860bac6e78b870072033c03580ed1f2e2fe4206881d1f8a02e405b8e1b0a0a14fc31089631ffe3fdc286850b22e21b7c337839d076a3d147fd86730a3e11942438bd108923bec78f887285d7210c178900301da3e5c0748e9501de3fb425380cf017202dc3d687af2332215c3dd84a9081a2fe41758efb12263ffc62d8c871fee107c800862112c645c436f839d1ff619cc23284870891321e27e8c838752468262dc40d00ea3fe4a578b6f083213f47eb80d520023fd47f58a871f8a499c0b48b1586823dea489c59f0a0a3fe420c862d20011dde4178fea895303b47cb8bf90eee10ac09942eb8f661ffc3d787bb0f5a38740b684a91f6a56ec0eb81d510963f1414682eb1fd620bc91e83831ff51dde7fc87b30ffe1eb43eb884305e2400c0768f9701d23a540778fed019e2c542428b6f1ff6167c2848f45254204ec7bd80f3122a244c3bb8165248a3fd258ac7ad10c2466406a8feb07ee4e8c1ce893d1ff5210e07680b51711123684094ae85e303a474a803901da033c58a82f11ffe210ca57848d00d620ae28486c2891b210c7fc848d05e23ffc0778fed058a03a474a807501da3e5c06787ad105622d40cc8f7a90870bc41d3c5051ffd0bc658a80ef1fda0b1435a80e91d2a00e403a80ed1f2e033c247819f1fce1f1c45a918323321eec3fc8843295e316c89882f11df605b47da82ef03a90bc60768f97033e03a474a8075091e033c0778fed058a2c547fb8fe723321ad48c18843295e316c17880b11c3601442868f450a02142c1d390b901e600d41d88ffb26c20a348924c5b81da30d628686c290872ce4361850d10863fe2415c7af0f761eb458a8ff701de3fb416280e91d2a00e403a80ed1f2e033c4158fd7116a3fd40cd8f45186a11947fd939902ca212c5fd4c35811e0a445fdc3411fd520ae24684891ff2539c7fd42f180ea22d441587c70f7600e47f68c551f8a0bc48984b1581da3e5c58a8bf9833e066c7ff85091e892c5658a8ff9091a03bc7f682c50d6a03a474a803900ea03b406780b517f22e248984bf9886203bc7f680b1170e31542fd805507da00c48ac866a962b03bc7f682c501d23a5401c807501da3e5c06780b90162386c21283a9218e141428685011ffe3d14361848f033e44c41d38c5501e6) (ReplayFast.packedGroup 6 0x39c7f684111ffe004c7cb819f01da3ff42c7848101561c34384870f019e386c188833d1ef63fd403b8375229d02be2088fff00263e5c0768ffd0b1e120417580cf018612d444087bb015e00e404640af81ca3bec0098f97015e02d40b2816901a9030e0768ffd08d6030c7fb40e581da3ff42088fff00263e5c2c7848105d6033c020816d0c423fdc0618c070119030e05780ed1ffa02e423180c2802710447ff80b9016a02dc4db80eb1d2a3fb40728efb00261f9c09785351ef606940b59320825f004c3de80b5016e02e44db8e95015e03b47fe93491fa23fdc061d4f51ff5004e0728efb016a02dc05c89b71d2a10447ff82eb2306466459c81471e8a14347fc80132746030a072c0b5016e02e44db8e95007203ac05784111ffe02ac384870f05d603b47fe80b11c3604042168f7b034a0394097820511620e741748c59046608b42f085fb051a3fdc235934910be0f62174c0ab016a02dc05c89b71d2a01d401c80eb1fda03b47fe84111ffe1204175914105860afc7fa833d1fd504be05a80b7017226dc74a8075007203ac7f680ed1ffa10447ff848105d6033c62a8fc5164a450414a87af058a0afc3dd90031fd63f4404787751ff503960758fed016a02dc05c89b71d2a0bac0768ffd00a2014c62a8fc51fee2c9414a91cd269102be20880ab0e1e03b47fe852f05d202bc7bd854b0eb6039474a816902d63e5c77d80eb1fda04bc028805318aa3f1415d8ff7052a11ac5ab412f815614bc17480af1ef6039474a816b1df6040420889d72571039620880ab0a5e02bc4eb8f7b05d205940728f9702ce3bec080812e815f03b47fe84111ffe120405580b5067e3fd41a181ab1fd602bc74a80e701ca3fb47cb8c1d0b1e0dd43ff8b890f8102be055833f1fea0d0c1648feb08223ffc0d580ed1ffa120406782f11fda03ac7cb858f015e5a742548ff885e302ac1a18feb00f20cfc7fa82c908223ffc0d582e7052203b47fe84111ffe1204055870d0e121c3c17580cf1c3600e4b578d3723e631547fd846b02163fda174c0ed1ffa10447ff848105d6033c2228e9500ea15047cb80eb1fda00e417880131ff21a342868f4505d2551c7bd85350eee022c7fa8f090f710ba601c80750fce1fa48cc87bf24a62c94174808a8eef0cfc055468d8822004c7fc8fff0c6706a42b5c50d1e890bc62a08f9701d6111474a84111ffe15ac05480af05e23fe4061c0c31ff515ae06780ed1ffa0bac2088fff090215ac4538885097515060768ffd08223ffc24080ab019e02d40e1858f033e15042b588ab10021b0c0eb462188d6301c6b14445815602d42228541820e050a222c0ed1ffa10447ff80e51f2e163c0738fed05d6033c05c8f450d8618ac3fe87f9100246642458889177a11147fc80e31fee4c7431090028a6b02ac38687090e1e386c1488534882303b47fe84111fee18ccb0a87ad10c22dfc2a046338a1210447fb80ed1ffa14147fc80b9016a02dc36189b71d2a11ac319441181da3ff4208847f0a8314147fc453586223faa222c2eb1672303474a80e718b1104605580ed1ffa104428285091ff23d142228fef21864a8419f8f7a888b02ac0a38efb02024202208cff5016202e405b84451f2e273c7f682c308223a5401c807501560bac06785050a123fe47a281a7001a1f3c906814710d6315477d93a3040a040456e8ffa888b03b413b8ffc882303b47fe80e51f2e09de28284111ff103562228f7a815714d474a80ed1ffa03547fc847f01560bac05c80b5016e02c43bb8f970b46273c7f6854104ee210c3198ff7086a1a342fd8ffb0956162c2978b84910f221c3de463381da3ff406786331106221e8c18b7e90873fb47e2844b239a010a346c3ab2011150605880b9015602dc06a8ff90a6a1ddc7cb89cf1fda3a5417580ed1ffa118c2358ffb1fee0eac2a091990a5240242254541815614d474a80ed1ffa118c7fd846b1fee0eac4f88f7b2cc2150405880b9016e03547fc87771f2e273c7f6847f1c36141c28487111e8a1a340d08fe720051dde07684111ff9186e7bd95331ff514d60768ffd015603547fc80e51f2e104628492031e89035628280ab81da3ff405c80b5016e386c7ff84810156163c7cb89b701d63a547f680131ff2035413b8279885e142c2808e7284ef0bac0768ffd019e503c29440d58156004c7fc80b5016e02e40768ffd1ffe163c7cb89b71d2a386c231846b1ff63fdca858edd1ed9004e05a80b7017203b47fe8fff0b1e3e5c4db8e95007203ac7f682eb01aa3fec13b846b00263fdc80183ab29ea0b1422b82791ede2e1c8048c5484f33ff42358ff71fda0a3414a829101123f147f58055040628fc2dc85fb18b22c4213bc0d51ff602d405b80b901da3ff42c78f97136e3a5403a80eb1fda12041758277051a0a541488fc51fd620bc9c890030ce60b147978fd50ace4adc4434277816a02dc05c80ed1ffa163c7cb89b71d2a03ac7f6848105d6238c3de9183233214a42258b7f07fa3fdc30385fb086a19aa06ac0ed1ffa163c7cb80eb1fda02d405b80b9136e3a5424082eb07460354b3b8fd081ab03b47fe846305d6033c05b828d052a0a447e28feb272219cc2248857242902ae0768ffd1ffe120417582791ff202ac74a861b1f2e03ac7f6803901863fec23182f10a6a0ba480640c3807203ac7f680c301da))) (q (ReplayFast.packedGroup 6 0x6c40d781df1e8a07b40a3926b267a3bea031c0c30086003c7cb809b0026030c0078f970262077c0f4810d014202a43c683731c36010c0318ff9051a07fc96982af1fda31548f4844a83bf003c7cb81af1e8a030c0a38efb030f146c095410d8186010c0078f970136386c009800f1f2e010c061813103be03743c6837300c63fe423f92d303fe3f1415482af021904c60078f970026030c0f581af1e8a010c045c1470115030e0318ff908fe010c253800f1f2e004c70d8165030a05ec0c48efb1ef603dc89b80dd028e00ec7a281af018607c40b481311fee0e7c2848fff030e3fd41fb807710c6460c3f291892426054415e90030a6626dc24e8ffa830f062401d85651c9a0e24287850309e6316462a804d0bf24b4c9584169834a14247ff413186e6037403b8e1b026215949998ff51fda401c1618feb2d5e316462a85fb16c104c60278013250a3f14a2993ed055204367f68c55226a3faa061c043001e3e5c06e817b1ef606240318ff908fe004c70d85a30b6a3ffc3ae81a501863fdc027928527da02642258fed0552466475c8fea8187010c0078f9702f63dec0c28efb0b463ffc2da858d0076018c25391371ff2030c0868ffb0a660f52086c00f1f2e010c0c48e1b0eba03740c28efb02f63dec07b816500c63fe423f8827155a3fac62a9007260a3fd2061c0dd08fe1382057cff927460ff47fd84032095018e021800f1f2e018c045d2171df5018e0a3856a80873a540078f9700c606b47bd80c31e8a010c7fb81471df613f407d81b11fea022c05d80af01ae04ac0b281db200e01747f5406380863fdc04580c31e8a3a540078f970026051c77d8053260a04c40f4877300c605942d18f7b1ffe03ec0868ffb0756283a098c00f1f2e010c7fb808b01863d140a38efb260a13f4029816904a204c20b4c08b001e3e5c1c880c31e8a386c00981471df64c147fa81a71d2a035c0f5816502f24fa47bd80fb02d23ffc240810d200e3fec7f5868b0546021a0b4c0d700ea004c2828ff908fe401c7f582d319fa0b3c8018ffb05a22024a0b40c38a1a3a540078f97035e451c77d80411a863dec0b5808b094e3fe40618ffb226e586a061c00f1f2e06bc6a181430062006c0098a0f035e050c01482d7070a26f4726916f0e5e1e141e640398072014c25383ab07523fec7fc91372c624342046d46915a5022e25381691e8a022c28691368117030c0b28e9500723fb40458fc518aa499c8e6968e8117030c0b28e9500863fdc01c8fed01ae01540468ffb0756402429487af0f76212c0c3808a811b030c0b28e950072118c23e808c82d3030c0b28e9500863fdc01c8fed01ae003c7cb81471df6014c0bc8f7b034205a48008c5908425a3c3d787bb24ce212c0458fc5030f3fac14691d082d313f474a81691fda01d429f8dd120063f1462a94a682d310d474a84a71ff244dc0b495d90cd60eac30385791ff505a67f68e950bf617dc7e28c5505762d52076c0fd2101030e0218ff70186400421a80ed025f019c09940ed801e3e5c00992731ffe1204061900100863fdc7f68e9500ea129c07691370a7e400c16286331222211c1468fc50bf62092076c03901ae5a3c58487b50f6e20c444484b701da12ea061c0c3084204ca076c58d011207b41b982f8818710347f680431fee3a5403a84a7001e3e5c0098c4300725a3c3db9273084e22245b7968b0b1a07ac0cb81b122820b0c7fa408d81ae2de40464043883a3a540078f970086030c98296588187003c7cb80af08d6035c03a8e1b260a3fd4061828d26921f0c3dd888922f616345da839101da48cc0cb81af0f8e3d14164814705463bec0c3875c81db003c7cb8391051a4d243dc8ff5015e386c0ed8a4f01da0b2416882a320061d749f48a33093a05f477d8fff1ff620647bd40ed9fea035c03a80ec8187003c7cb93051fea02bc06b80750026030c0b28d630f720c0c15e80ed916a069c06ac1a31e8a350c7bd40c3801e3e5c9828ff5015e11ac06b80750026030c440887f10e20c0c15e82d305b222d40fb8feb2006069c0d18fff0cf63d147bd93991ff5030e8bd858d1b0d010e74a8fed008621747f68e9500864664294918308d6030c4f08b7f085e3fe2021c46b0f7a21cc44188e300862eec14682911f8a400c7f58203105e0b7c1458ffb0ce65aea061cfed08d6011403a918323322c942948c5501863bec06a8b7f1ff2143470d8f4501ca3cbc80181f9073a137c28583d90bc22b4a072c1a9074d035677d803101fa03fc7a28f7b03423cbc80181f916fe3fe2061c1471e8a2dfc2868ff8815f120c240900314663ffa007c00f03861b0c05780c303760d1a061c1c3171102be0e18d430d8502ae07e90810a1a52ba007c00f1d2a070c4158fff033e052c77d86c301fa03645c492a31a8614340638f7b1ff22dbc0b4848d08ba3fd401c807500264bac43191830f76462404582c3051a0c0c7f6400f838620ac7ff819f02963bec36180fd01b2012c5c481bb036a3dec28690d516de3fe403b8ff5009601f40b2800f041e00d41ce80ab07ee460c8c482c3287a3fb2055c40d29ba44da007cff900ee3fac16490072d3a4334008800f2306476c7d083f7051a44dc65294ae802702d40098b89015e3a540738fed08223ffc0098f9701da3ff417580c301563faa061c079057e232a055c0af1d2a) (q (ReplayFast.packedGroup 6 0x1041d5800f1fde01ac3f487ad10c20fdc00880fb1e8a14247ff81291ef606940b5814e80e300e477d816d0b1e01c2094c3ab1ff203b406b800f00723bec020806b08fe1eb443083f7002203ec6a18f44821b070415e81f71fe903ee0078fef21864a8407c8f7b13e23ffa076c4a7226d030e2828fff0186103424c80130b5e14bc07696231ff903b601c8efb001e004c240850d1e8a234c259858f095a03b47cb8e9502f64dda076c07500723bec007801301ea06a48a5837b057a1f6467c87bb13be3e5a061c505081a45c41d580130b5e36944eb93a5117e0fac1f4875b1ffa0154a4d801715f102ae0558ff900723bec06c80ed0f5a1ecc43087ff01f605940b68e9526f227ac2a28ff7295e030a07dc49100261314007858d0b3e075c0cf8ffe81db036401c8efb0076124400780131d7e01aa055c0391df6003c7bd80f702ce066401d80d901da1ff43fd91990fca01ac0a880ab295d03b606c80391df600ec7bd819902ce1244007801303ae1634260840d00d6466401c8efb0fce49f2055c52f2141018e9dd8f4480a7118c1f5804f1d29010eb0a91f9145900e6021818700861634007816500723a540c2817f1f2e3dec0cc80531fee018c7fe80e103ae1ff48cc961480c7014c7fb80391d2a06147cb817f1ef6066402181650b1a003c009803f01b2075c3fe919900d61034a1794ae80a700e474a81851f2e05fc7bd819900960594021801300c6014c2c6800f1c3603640eb87fd0ffe46640558fc5103a3fb470883048157329470d861f054a0ac47f68feb16de3072031c0391d2a06147cb817f1ef606640b280430b1a003c7fe80e103ae200444480631ff211fc89b84ba80c700e474a81851f2e05fc7bd81990086163400781651ffa03840eb87fd2332156c0098063181a55447e29285270a0c2462c84292629018e1d4840d09fa468201cc0631fee00e47bd80a181fe4202038c0d1001e2ce403887b31ffe1ffc4f34053884a50ba01cc0391f2e018c7fb80430b1a003c43787fd23322ce420686c68073018c7fb805302ca010c0bc8f7b01423d142d98ffd00724fba050c00f034202842d38fff25421f643f295470a5e14cc8508ffa814303ec0d0800f247e3ff406887b9282e3fec1d593ee80c7034402180631e8a0ef40b2858d001e004c7d98ffd0b663e5c31587fd23322ce48f294af2002124c8d54063808605942c6800f0a123ffc7d98ffd0b663e5c0cf81d70ffa46640558b3880b32ce4068930c808703b4031810d1fee03b4050840d00b23fec02180fd086e400409d8129009601440988e94827704347fb803f1ff60284206800f02ca04ec74a8b3901a21194986413b808614247ff8ffb01da003c0c5817f1ef615342998ae0808703b405084371e8a010c7fd41319f8a28242f39536808704347fb80ed01421034007842b1ff2121401093a31d2e3a544338c591412430c021918e821b03b421880a0808705fc021407181c2003c59c87af0f661eec3ff941710de186a003d00107ea003c8c19199167201ac0388e95000e316450488eb20960b648db40ed9ffa0434098800f01da3fdcb0a87b30ffe3e5c07081651f663a540bf8f7b0332075c2c782771ffd03b67cb813b01da3d1209dc0a1084e480c7fc410d9ffa02842068059001e004c0868ff700a6109c7fc813b24e604a48588fff01e63d1440980f882773ff406e8ff9001e05940c281791d2a3dec59c87ad0f5e1f8c3dd94171ff6420407680f31e8a068424581512a4e3ffa086c0590256003c0b28185021904c602c812a814302847fb84bf01aa3ff2086cfb31d29035620e813281872dbc97540a9a3023ff2050c0a900b20fbc0508ff90a5a003c70d872b18a217cc2fa90011412106453c40a980b2314a050c059190501165bf804508d6216202cc51d01363ff402c851f0141016604d8ffd09fa3fdc20e84e7001e2adc01f96150f5a1ebc3eb885b00b20f5c1ed8ff9002217842558505158214347ff856702763d12050c4fd1fee04440078469083a439455f409b8a3a12fa045d3a31ff1018e00984910989010e9508f7a80430e8c2428ef91671003e0318e9501a201d40218ffd001e3e5c00985b3004207ac939819703623fd4045840d086e10ac21890011ff22dbc7fb839f07ee460c43591890f6e0b0c1648b251fda1b2c501408b801e3e5c00980431ffa16cc0108d9103d500860078f9700863ff42d984bf00863ff42188ff708563fe41cf843720020084206800f1f2e16cc0318e9501a201d4009809b0a522c947f68a03176a4c1404586cb03b63fd47bd82c904ea05e48018efb06c2051c06a409b80863ff400987ad10c24f7480184970989022e0108ff900c63a54068807500863ff40078f97176a4c140ed8ff504ea068c801904b05a23ec2031c08b00863ff425f800f1f2e018c0c28efb028e3d140218ffd0c7614247ff88db035e01f421b9001013609d41c283910612400c3bf904b20663fd45048bc68137010c7fe800f1f2e018c0c28efb11b63fe42188ff7073e10dc800840d028e3d142848b6f02f63dec0b481af007601dc07b807d1fda316406d92d1241a550c15e8a4b2095022e0078f97008616cc7fe406380863ff40078f970026018c2d981ea80c7003c7cb81af01163d12021c0630186003c7cb8013008616b40f5404380c6030c021800f1f2e) (ReplayFast.packedGroup 6 0x87453e4059845e0164619833b00c50166035859300b101b62ad801480d7016411785cd0666404c03186a92ade088c41e8e0b0e9d018e1808b690b562efa02cc3010d3a08bc352833b1fa501364d9857511220b9474040439e7e05247c9403b8f0e3c9201ccf1d15fd00863a98b0526a20e5a009c36909490046807907b0c2241ca007d0110c1a41d2003c007081a00840088ffb001e10ac2138ffd1fee0374b0a87b711123662003c03b1ffe00e47fb8021000e3e5c007801300c6430c3d996151ffa124c904403b8a0a008201cc0391df600840038f9700223fec03d800f002600ec29f90030912010c7fe80dd0a0a14347ff8f4500c603d40d487d90fb6502490989c90f760af41628ff51fd63fb41c282ff051a0a847e88e9480870084009942e807700840038f970076236c7fe403b804215ac0079001084200e477d803b01ba01ac3d687d7004203941bd4021800e3e5c02c80211ff2106480085b30c59008601c8efb0076016402180111ff63fe41d180071f2e01ec0078e1b00424e8c0528e9510d605ec3db8f7b00de33ac07b80db0f2a3fb410b92991f8a01347084059a26e3ff406e80111ff63fe49d1886b0f6e00e477d800f19d5010e7fc80111ff600e477d800f00863ff489b803b01ba02a2021c0071f2e16cc0038f97008606bc00981ea80a7058c00d803114c9010e7a28ff900223fec01c8efb001e00ec02180532745010e01c8efb0076010c7a280f500223fec7fc83a3090a001c7cb807b001e103489b84192002150c80180af1ffe06a407c92d90fb21f840fa887110d611241ff8673295a1ae48a580db01a23fb474a82a12c75010e01c8efb1e8a00447fd8ff9090a003c0218ff7295e0124975805390ce21ac86187b7124e0dea021cf4500863ff40038f9708624cda021c0111ff6001c7cb801308c6117c74a8ff7009e231ca2988bd02ca3dec06e81a100723bec07a8ff9000e3e5c0088ffb00861f643ed87e517de054415e85331ffe06cc4db84a320060b141658fed05423faa021c1a100723bec007837a800f003c009806d033e022c7fe805901c2163c74a80431fee4ddc0b281d70ffa0364036808b1ffa163c07080591d2a010c7fb801301464ddc0b2804f0132001c03e81c300223fec01c8efb0752014c1f684e70aba1f740c780ab1e8a00ec76a40ab820a28641d68c2916cd028e0518f450156143406cc08b1ff244dc0088ffb0746460c0458e711ff902ae045806d1ffa163c07080111ff6220c85a40a380723bec036808b1ffa163c07080111ff6121c25c8fc31105010e045806d1ffa163c0088ffb001e010a003c06d01163ff42c780111ff6003c00380431fed001e00384271ff1001e20680a3000e3fda051c0111ff60e8c036808b1ffa163c070848708be12d444191831ce1001e206808b00b23a540368ffd0b1e03840cf800f002610d400387fd0156075a045c08b01463fe4a5780ec8147028c0088ffb00da121c0cf807b00c6430c06c925281db028c036819f00223fec06c967117dd030e65784468147028c01c8efb01163fdc02480111ff6003c0618f450a1a3fe4a5780a8818700e477d83a521861ecc3ed87fd01460af401c8efb01163fdc024806d033e003c009806b00d252bc2068493098e163407d81d8811701b40cf80391df6003c061810d1e8a0e943ed90c30ffa1ecc04582bd014607541b980ed00d104360868f7b0252022e0088ffb01161034061806d090e067c03d800f157a163425f4129836a01fc00982bd019a125c80182d105962fec7fa410d81b200e477d80c300223fec0368487033e01ec00785331eee2a143f487e324a61fe415e81d501f70dcc076c2ed263e3fb2045c0ed1ef601fc07d81b500223fec03680391df6003c009803b01b201ac3d6886107060af40668493011503ee01c8efb001e3d1401d80d900d639743d640ed80da00447fd80391df614cc2f640c380723bec0b2816d13d63a52055c16526ed01b67ff850500da44dc7ff80ab015f004c24a92bc80db01b47ff405980723bec0b6805880db14147fc80111ff600e40368efa815714147fc80111ff600e477d840d00db14249d180af1e89004600880c3074d00460088e9500da3e5c01c8efb02da02ac02c40c380da3e5c0cf80111d2a00e477d816d00b21244069800f002610ac2868f450dbe163426040afa18a0e92008c01100da3e5c055842b2c4d01b6009806d00233ff40088ff7001e02bc3d69614815f00447fb88610fae2dfc0578ff880db12442d984c4802301b40088e94815358a403540599ffa035c01c8efb0082003c0548ffb08c6505c02c87bd226e1f6c057c50500c63ffa054c0111ffa3fdc0078fb280e3221c6b1406380723bec007850d00c501b6041801328a64ddc027806d084e45c428285af2a161abc2dc82850f3d01b602783ab001e4fbc0369627015101b67fc804f00264ddca2983ab00723bec007840d086210d428e8ffd20020fc401d80dd08fe3d3c035806d0f5a03cc43080fb015e3d14284815a80230eac041800f002601d4061840d084e10c421a8ff91ffa400406e8b3908fe1eb443083f707fa004482580fb093a3d142848fff00e23e5c0869258818700e477d800f01da030c282850d1ffe3d140d4837b21861ecc59c40ed81da3ff424880ab24da3e5a076c0d701da3fe423f80391df6))))) (q (q (q (ReplayFast.packedGroup 6 0x19047b5438385064bec9e18349062e0dbc0a14375a2fe22ea0c3c51f030d074e74382b4830f1cbc0c3893b0961061e1ba967d06ea15740b2851b0e5e147426a81d306720e0c5d28af917c6061c8268cf5073a56a481e842d242e0e847c38eb10d0e20b42888505209d0e7627e83998aba2d0c13d409b8a36026a1c1c51b0a3a12fc1ba81d30aba146c28e84d515f21cbc5f183391f56061c8268cd503a2369a0e9c3750aba146c28e81d3097e2be4524837d8ce20cdc828437593de146c28e833903da2c7425f8af91f550cbe8eb82ba850300cc140402b8056591419742818d5e177c14042078d5e08cc103828185020c821b5c62500690da676d95a8830f41840c3904c81ff03fc3b943618ce2303a1aec0950cce4152197c75b04662a8a190c6971bea1a6a07fc01d15f212fc7f4900f04be015a025c6af09aa1c5c6cf93c3050603fc02588b105710c6e5be8b13039e2ee2188c8c102650c166748da724ee2d3a181cae5010d004e1ae872f14d6004c36a8c7485ff379c3ae418983122dda17ccbed26910bce1008f8a85e3337479082b485db088435383d111850bae8ff815085d30b4c05442df9e0e504a169c2591e420e52167c4d7021e21242a742cb817e27045ba42c9938e0d1215fc98100ad0ade08d8fe0856317448458b410d1e2daa153cd471b1636cc4708dba854744f438d86731696417a0ffc221063e0cbc555883a83f315843b441f1823629ea0f5c55b0fb901be10a801680af05dc0378be900ad05de03781f082e301bc58881eb176e05c40e58a8082e3015c088817128fe2dc20b8c06f00ae04ac0bb883d107607dc0378015179a1e2c0b8919d0e9e1d1c3a48bcf0dde2f220b8c1f70f16015c088806f162207ac5db87f502e2053445986b10a5656f40998baf1eca42cc2ca965b179d05de02b811100de2c440f58bb710761fd40b8814d02ee22cc41990f103ee2e5c0fc81ff08ce11b42ca855f13ae2ebc2b0853109a22f3a0ffd0e9107a26543a789b10e922ebc0688bc883f3015c028932283ef01bc5bd81f7150101be037919d23364f8c1c98bc880df2dc402b811128fe43a403789b12cfa2eba062c05702223bfa037cb71179e1d1c037919d00ae04443c8406f979e1d1c02b811100de466c0ff406f87262f249f186b1179e1d1c02b811121fa1fac46e88450f3a0c2c5e688cf211243a4b03831f00de2f1202bc1f916e2031428f8bcd0ef2015c5df41f983f203142ae81eb0a3e147419c8a81168604cc78e8f651a4a09ea14ac75316ba03c20fcc0c503f22a020fbc1f7162103165d380c520ee2f3202bc057002d031629280c4847739d4a3f40c5974e07ac5db81330e262a0408d80c503a2072c5bd8b110f160a8c5e7823b175e3d945a9423b8e8e0ac2062ca81174e046c395813303d62edc14a80c50f0627d45bd82a3054e2ebc11d838116e237a415b42a79c922dc2151c72b174e07ac5db878313ea0a8a062ca81174e046c0f58bb70e262f3c3a38b45175e2dc40628b7b0f160a9c15bc30d150207ac5db8b1106422c34832846f172d0ac6a97869f03fd0a5614a8a80854f54bc34f879085472dec5b88ba71c920dac5d74295974e046c770874316e23ba4186841f2b4106ceb2281b2808b103c02242918b9e2f9202fc73100bd0a2e2e88ccc850b11e42ed42778d4632d213ac5010aa108f62eb868483d707ac54041f7822e07da115c525026507c60f88a80841f0f2409941ff8f222dc20fbc1f70a4607c20fbcb1103920dcc0f88bb703da07e45d3812b1dc2378c3a183211dd21a7c292813319fe20ec429831f06360df410a81f70df22d8c27683cf112907e628f81f083ef0a5414b960e83e307c45e641f5842a00520f8cb1104962dc2062c0c503a22edc4d685231799031606281eb83d6146c5d341eb8a4656b45e640c5818a2e9ca59885111d24ec428f8bcc818b0d543918747176e0744622855f0ac22ebc0f58f4d162254d4a1d80c508d22e5a0f5cfcd112907a62e787150d623d3c0bf861723d9077e38f922106aa08545c987a483b31744104964915b9075e3b28c928047171401141d58d4651da01dc6cd0e5a00ea0e9c71513d106d6608875b0df506ce068897483632a0c54041138e863c4202dc11b00b64d72026d34b036615ec2ba8785047a24a428a872d009a10f42588341022633147e781b10a46151c87392ad1bcd01360d881b30af61cb4a3e804d2a7106c6b3e81b30362173c3968fcf1e6204aa0d8c5530aea56cc0d9881b210206d4b3e8fcf02561c5c26b81b11f7d06d62a9857514c615340ae812a836306cc2ba8785047a17040d841b38aea154c29082a683630bcca8b41af8e3212aa0d0d0e70b0e535a0ccc64d0265065e8dd894a8317364c931418795c62bea0c2c051262505fe6bc85fe82db0f2482b416b98f22e8cb098c1282d3174c3014167a24a474476b415186ca0e6209dd12508a904c638a94e482532f6c5a8822316d9049e62b8bc3043a30da031ca7700c504363528fde81f71d74381834481db15f47a640e59d563d62070c1d31e02165a06dc3670f0e319a06cc71520b103462e88209045208acb248453006902be13e8363069102ae26684608097012c07f817f024d02a61208006814b024c15b40a39e4e526c40380552599022e7938427100d01be10a949a80d7155c5984063951a) (q (ReplayFast.packedGroup 6 0x3bc7d4848507460114297895f0aaa45fc307808f1f562e7c03083711e3a12c48248fa3122e2a6a047c0d708c6030c04740458a3a012c016851b067207b40158ee101d23a340678fa701de3ea407f83a3090a01046ff828d09ce011425f8fab01ae118c04787bd0f72460c42b8e7107fe112420a867309624124b0c91c2808b3a3423280451f5636445cf837102c63e8c7428aa70b0e2cca07fc02b067207b427394b91f4a11940228fab1b222e7c1b88fa3154e161c1668ace81df00b428d802b03da0ce407480cf1f4e3a3428e84e701de03fc01894b90a263e940228faa81ff1474016804b0a3603bc01581ed067203a40678fa71d1a139c07f8fa5008a3eac3418d91173e30e207fd4f52c06032c0648c3881df10ec28d802b067207b42aa917f021e19741de92c915ba005478e8b2d15e62bac56786a707f5033e016851b03da012c28e84d5051a1c5c286850b0a0a033ca8585af22e2175c08789d702162e2a067cf371f5a06a477080f51d1a01d47d4848701fe4b5c06780ef15123e7c7d18f1d0586452a07fcfa91e6e3eb40d48ee101ea3a3402080ff1f56035c69b8463057a023c3de87db06f604fc0ab865b19b1055e1ac8351199503fe7428ee11f563eb47468f731da23ea2074c02d0a3a03a490b8433066a13f428d802b184a04ca074c3350a3600b4025851d03da03fc0158133184a42fc07492d681ff07b403e94b9259227ac0279377109200d405a8a89075e0ea40a18f1d02662ec4aaa8a9b163a29d410482a3105100b628e84d50aba03fc016851b2b52064c0ab873102f62d0c61e8519073a0ea41b4417b82ae1cc42ae802d09aa56a4b26817b0b9e16f20bdc0ff0aba00b40c781db0a3a055c398819309aa56a428d851f00960da4a5c82cf0766050c7b591a50ce20c920abc51f066e05ec07f855d005a14740c7851f0e2e055c358866f1e9e4ccc12b8c5900ad055e2ae802d09aa147407f819306d20ecc0ab851b0a3e012c25f916306b905ee025815709aa00b4ad480ff0aba064c48091530a3a0ef40c7851b0a3e0ce425896471d3a36f4372839d06d24b2482483b304aa0a9a0abc55d0a36147c0258717026a1e3c55d851d005a146c07f855d032612fc0c78717026a0e3c35784d52b522bf41458ab3054a1a6c42485fb062100b628d81230a3e135407f8afd0aba012c38b802d0d5e04d411e820905063e3c3c78083069206d450e402d8246147c26a80ff15fa05ec0168a5f06d500b628f851d0a3605ec57c84bf09fa157407f84d515fa048c0258157005a1b6c33787c520f602543588604805b00b439889c1080e0eea0abc27502ae0ce43b141578df602bc0ab417b8a3a146c25f81ad01fe093c1a3834f02f5093e2588b4b0e76239c41a8111061631ec18e41ad89fa048c26a80ff15fa157438b83c7035905ee0bd804b16961cec473883509fa00b415686b1049d0ab625887791b71093e09181110a3e135407f8afd0a3a13d41fc85fd042a19bc18e830b1bb505ee25880ff015e2d2c28e851b097e13f4091851f09aa2bf42ae87172af232142af86b5274a06b4016817b0d6213d41fc85fd0cde3cb43988df282f7147428f84fd02f604ca0d6c4b10ef21bec507836b08b601f499585651d6e1ac43438a0082f70cdc1b040ff8a3e05ec03f80ff024a048c4e0804b128e01fc092812313821cc46a1815d02aa2864203851b09fa2d7a0bdc09b0a3a04cc28e817b0cde0cdc607417b89fa03fe26a95a901fe0ea400f80310a36350c025871702f61cc47b581b902ba162c06594ef059505ee156851d0a3603fc25f84d52b520f7c01981ad0a3e350c333809502660acc0bd824f05f60df4854915f0cda3d92127c24f05750ace25f8d0d23020df2156c4d52b5203fc1ef8ab8849f0acc3a9837481ff03fc1c9824e81ff05640d6851b00fe157428e84d50e2e03fc0498369006a1ac4614827f06060e1c15a40ff82aa146c0d6855d0a3e147438b8195065e0e4499993050fba0ab418186711492094c07f432f82b201fc2ae84d507320aec19795cf185208ca1ccc55d0a3e06b428e84d52b521d4c35883ed2b9e0acc1bac3410fa906b626a95a90aba147c28d804b0a3a0ce41ba84b1035a05740aa839d07da0da4ae78b4d032a0acca7d8e9d245e0d042c58af90dc20e646398b02873b147c28d804b07071e3c4ec41ad8aba350c28d851f09aa56a41de8339096235341ef9049070606540d68e9d29f6007c1d783a9006200cc03f871702ba162cac3805f20b61f2492b8dbd054f412cb0c82a6870702140bd8f1d02662b3c62e8aea86eb157428f851b00961c5c3c78134849f1354ad4855d0a3a0fb41b495cf06bd061e205876280572c742c38a6c80330064015404b830e1abc025878704321bba025c18705061abc127933b00964f0c1a4870d0edd012e0c3824f2cfa147428d84bf0a3e24641c980950cce0ce42ae8d9d051a0554025870d067e28ec1048993075616bc04889248097093c0ac81870a3615746ce86af26761cbc26a871712de252402580932b9e0a52127c1870506246428f86af0a36147426a871714fe0ce41ba84bf07060e74a14896f139a11d41278b9902c612ac04a94b921fd0e7638b872f09aa42e40c3870d062e4a0419f820915ba13fc3aa886c8707061c28e891906ea0e0c14186af0e5e4f0c30a83490b5e) (ReplayFast.packedGroup 6 0xe4c96594e318bd030603b807500f2274448a82831d05029e0008075013e000c005807700f601e474f8e8906820a0c75a80c101de53ec0ca8e910aba04fc07f8ec3014e24d4495892f127e1a8c0fd40ff80ee01ec03a80790ec23b1424b8ec10b1e27f45118119147103be000807500f63a2403c8e9f06823ad40aa8283001603ba060ce890e2601dc03d807500f21e0ca0f89a50abe1ad40b9875d02fa3a44053893512562fd449f40a780f601d40a285091cfd027e00580010e2601ec03a8079013e3a7c744834306820a0c13e81551d6a029c06080ef0e4e1e0c2ec8bea81df01d403d80791d3e483c2c58ec51ec63b0a060c09f014e0004744818100f601d4005842d1d2201e474f83411d6a055413f82830e2601cc517812502e61d743ef8783239e483c2c58ec11d8a3b0c2c787611485029e0008e89030201ec03a800b085a01e474f834102b209f413f8283068601cc35980a7145e04940b98a6f0fbd029e03a807b00e6007c49089c1076a294436d8ebb04aa3a6204fc00b0002027c064849b01fe0d7c1c9844f00a2081a04fc45906be0a041c99374801700042ab815d00d60644a7d851f00e6443c0ae8e8902e64fe4685855702ba0644887815b0a96504c38782bb137a0d1a000c10b0f0603bc0488093051a1c4c04f800b0002029c039807700f601e40bd80c12cbe3dfc15282a102de3de41488f830bc2096c7be825d044e2014ada416f80e61c4c077810b0f060304049809102f601dc03d80791c0205bc512897b1489030604880930aae23cca9780c10552160c1a4836d019905be0398093012205ec3c1807700f601e4b2f8f7f05524cec0b7417ba7860a0c18b834906de065a0b7c07700f601e4700965f1bf2211481190f1142e4e04513413f9e8201dc03d8a35141a28849c090f1108a1a8c3538a5907262932085c10b00ee01ec51e89db14c228ac9db8561113e24347b489ca821703bc51e89db140e29842928133095a042c1aa89ca8217155c0858091012601dc03d80791f223e047c482dd0182126c0df898882172c8493740ef82ba042c07787830ea6024c03d815502b2055c09f855f0b16128c28f8a3d140e05bc5308a551456286c35184cf2b9204cc5288663146105be03989c1154a29447008a6100f6572452a4157847a082209fc10b01de1e0c51e87130e5629845158159012601cc03b807b00f24edc2b0889d203e233c1528343068209fc83e8a2f154a4a1c12341198d4625ea085c0ef0f062454085811901de1e0c48a8753012604fc0ad85b908a208f41028798827f03bc3c189150502024c039815502b2240c01a411981de1e0c3a9807302320396048809300d605540ac828310060394140823d161d04660778783122a042e0aa815d01ff240c22d40ef83061c4c0b9875c805700ac074c52314b903869c08897273d033e357828314e100ae074802b14ba0384067851f1435033e03d80772702226c44790f3185a033a070c9350a3e149450889e5023627ec03d807501c103a60158a411446147c6b3893902364ed2015ca5d00561e2c38980e902e654bc48d40e98f1605ccade892f00ee01d408e939f0fe6223c27880cf8a4a083c495402b8f161c4c03b8075005605cca9780cf0a4a03a40e5811902de1fcc874888f205903a603d807512ae256408d80e1895a0f2427883d308e5033e03b807513863d1c4b2402b953e1e2c389851f00ea26e40b98b0d2a5e2572006c5e10e661de4061802b184630ac0708c23018600342f080cf101e42b2067c55f0b0e03a40678bf317fd03a62f080cf095503866118c0901861de42f080d78e6600aa061c00d0186035c46a81f281af00342f090ad01862f4c2c38779184639942668d3900d63022061c0c318c2420c4738c61039a2e3a061c0c3019f194c40840c3801a178485640ab97a6161c2e182830d5e200c1af821b15460b9c0738093062e1e940cb834f18610036061800d0d4e14748108cab1afa1a9c1e887a6801b1de40618bd30b0e308c0068ccb19822f9c28e8cbd27621abc0358cbf0ac202ac3868bf6801b147469f80c3081a308c067800d18e2353ca8988e7106a44fc5cd400d8ef2161c6048bd3001a34a4630864706aa55e42b0806b1a4500365e985870ef24ec447388e511de226484488b3001a31a44da806b18c655146b28f1927aa39dc36081a31e350036b318bd31e7a1ad47b393b111ca42247b485670abe23bc459859106aa40c44788855107e23b446285871e2e038437681c303a20b9c16280d71a6a27ec89982410b36003419340d78aae2bbc83c85b8819f308c6048bd30bae34fc06185870e661abc067841b233e34b41aa93b10156241469c855f214d033e06190210845030e3bc8bd30a3a1ccc2f080c3019e161c06b86a703e6247c323967d1b19035e35385870bc21ccc8b9901b0e9659f46af40cf8e6617843bc8bd30186433c28e80cf0b0e592c80d874b2cfa2e42067cd2d233e0c3438f874d0b0e574439a85e511ce237c266967d1a71030e37486af00b1023e14680618e660162020c081010602f405f8ece805700ac016851b03d900ae1998041005a146c0154045850208ca020c0e91d1a0104016851d051a026c7d58133008a3e9c1218eaf1f49011661283a92bb10106074802d00961474146851b03da0ce40158dff1dc23a3402080cf1f4e))) (q (ReplayFast.packedGroup 6 0x30c6c440ab81560184061c017042a281464440c1984257c46c440ab818202ac0068d888157030417b84b1123236346c48cd304d6191c1e280aa8183005c1148215096207648c695d11911009e1b38027123217c2053c11b18c901ee4ce857105263f4a03cc3b10772190a03bc50d208901d6aed85e30cdd01ce80d95d1235101be1b2815502a2063c0c8943d0691009e1b387870c960a0c79d92cb01220d240dc91ba801724c43d08f508007463480d4001800625dc00080c50007000c53080010016009c47389cb0e3e1cd432c865501c239ac52885d71212213c339936d041a1ad450992b50d2e266c03789a6800703840058001004e239c7358a51123226bc00189ca804f0384039821500f2009c000800b06e6005403580750e7101ce03980e100f21abc41a800100160dcc074871700ee26d40b7831901862714185855924fe309c31e910880ef20d4ab6407591320004375871f02e901ce053807910f21fc4070800b06e601cc03b807500f601ac06880c102164e7c4b440c180ee01d49cf895880f701ec03b8899270220d4ab689be814f01ec03b8899270201e443c80e100160dcc00080150232042c0604079814e01e44d78223148d01e6053882100ea01e406b829d0d52291a053c8210002005c10a80a681af20d407740c38002003407f40a7801601d403c89af19c2015a013c0a7113220d4410807700f6035c0c18027042a0c7c18c81110df2043c09280c30a7a27ea092c07700f614f44d140278306035c00080a711d2226441a882100ea01e400b80150aba585c092817311f2267c01389a2824b0384039810f02ba45d4092812314323f8c01a418381ae000443c882100f601d403c83bd0306005c52388f9133e1a9c23b4183906a208410a956d136a030c4cc417580ee01ec29e89be81af038441a80a7001600040b7837301ad05ce03b807b0a7a28920b7c975042a04fe18c830b015b06cc23a40a7814e27e405380ad00f601dc44c93810fe20384005837300ea27ec9cf806b12b1030603589fa815b0304056899f042a208400580010e6601d403c829905de05da060ca47104201d403c88f9133d029e00080a7018204fc00b8a46827f20d44108215018603beab68998818301ec03b889901de4e0408c821501810466070800b06e6000400b801500d62892060c8350fe20384ab680c107262712077c8350002285400b821501d355b44dc40c380ea01e44b640a791ca422447488791042002c000807500f21a9c0858587018626e4074936d0ebe1ad405389a1053a087c4c240a781c2002c1b986af05064b2c03580a681d3288402689b114210386000800b06e612c2005c00113b6002c070406f99ba13da005c9db128a015c0058a6100de00043998e6b14a200ee19b8ddc8017002c515806f00021c6c8d6911f0cb2463450d83e10265002e00089db0ef201bc02b89cb0e3e1cd47358a51148e00045a58b93042a03bc50389af00761aac0058a6080df276c03780e8821701ec03a86a7279d03feab689c481d30004070c779148d01be473883500dd030603b807512a24e7c4dc406f93960004037956c815b005c000402b85060ac2005c74700ea01e484940018056276c0058001135d002e005821d00ad002e00582ef00ad002e060807500f20a6441190e9063e045c4a24003861a01d403c82ef043a0922000ca5d0a3e03a452e80030f061c9c005802b00ea00040568d67125e2c344dc40ad815a288c4ea89f5126902b603b807b00ea0382000c0e900160004015807700f6254c4b0895d270222843fb91128007000c0748a3c814f45bc8c84003818200ac0058a5d00ee01ec03a8003146a27740e78e47099a147c510400380ee01ec001938b0fde43c49db8a2b00172974015807700ea03fc4e5800b0f06029c08589d3273e047467840a781fe029c52e800b2716073c3fb87f5116e214c1bc834f1cde507a053c00b139603fc03b8075014e20ec3fa80ad02e9029e056947e8017272c07f800b0232029c521411980ea2c344a640a794ba05cc05340ff8016297400089710f0603fc085c1732b7903fe015800112a6002c4b8804d12ca29743c1872712ba27d448d40ad809a045c49c400b8056276c056800b0e8e03049c587f7140e354c077c1b3148d0306000896a815b002c357874714ba00040d980a713fa28dc353896500ee01ec03a88dd0e9e21ec3fb847702ea0ef41e88111021e359a053c5532709002e0018a5500162974053807b00f228f42a990230fba291a053c7891479002e3a38001140e25ac351938b0fee1d3a001c02b13b5000652e802b0a46002c51580030f06000403b807b0e9605cc99d80ad133226d405389b8815b000c3c1800102e64cec3a580ad134227e43558237130902b63a5807700f64e0444d889f21d223f44d796130d5625fa053c6ab2635027e08d8d6680171c4c001878302e654ba001c00113b628f44d7800314c2281c3a386ab11b9000e03d807510f629844e58a0706aa1c8c35587671aba263a000c00b00021c4c05380030e4e595cb2f8bab050603bc19f8a528007029c04f800b000201d403c80c101fe02b40858ea3000611644568f5c8007000403a800300f21244a7d8ea1032a3a2c2c7855d1ace046c49c410b86820a0c0c694fb08b103fe000800b014e0304077845b08b2032448140ef86be) (q (ReplayFast.packedGroup 6 0x5246fe83851c7203cc6f787d3028e2dd417f9217049903ce09481651a86050c6fb80f325ed05263ac87510eae052c0a482ff228e37ba0b8c05301f60bf417d960b0ea21c4c527833715fe04a40ed83971bfa4c5c0a48dee82531d6438a87510e261c5c3ab812b0341049e38a87130ce22924563405381f60bf400e805301a61c5437f87030e261b2c8958bdd0d6a049c38a86ff0e2619142b18a48824f23641a7834480a703ecb05805301a60bec17e8129024e1de438a8db882531bf43a884c8824f1c4c6e3405381f61c54389822f024e1a94704837f1b8e03ec06993111dfa1b3402941278e2a1c5c03987790f46326c09395d081f71c4c38b812901f607ec0398ca8825304a43ab91e10e260ccc06987150dfe1bf438082d7263e498c1268bdd02e23d7c2b191670037006c0a141fb82521d5c389833301a61d4471c80fb0a2a4724931824d000e0c8c2848dee81f704a453780d30e064e5438987590e2a1bfc3a8875701f633749078bdc833b097c0034129a3c21c4c19987150e2e08bc70486a512e604a403988ad024e0d5471c41718e261c543388a49040d034e38a87130cd21c543899571041639141c58e0306fe392c0ce871302e236f437f87510eae083417d82110192575c0fd85b700121e4c72d825b000a38ac6f0861101a6394c1d8821b0d7e371a10dc2d10192037445584550a5e16044838e588423082c0b8820d1c8a0dfcb0586fd0e061d4452781ad272a07ea106c7150e2620e2105c7150e2655c4103c33b1c8907ee38986db0f8a396a0b8c17120e207ec6e6871700e6084c47389ed1a9507ee0b887151b5905c638a87132ae205c437f871700e607ec3ab8d930012096c71587151932090438a8bbe82e31bfc38b807303f61d5c6c98009040e1c5ca8988e70c8e18c40b88c16840f191c38e88170c8e1c5c03982390c8e1d5c37f871700e6364c004820702e30a7c709822102e1081e3238631181107ee38b807316961b6c72d81fb0e2a2f4c6d641fb8e2e01cc38a81fb0d6e0ab20fdc71517a636c20d0c1a105fd07ce3898715045e1c5c19b8e09000e1a94094806304be1de44d68ba083cf181c1744199872600aa060c24101521d0c78140978d5a174439991e70cde025a039c733018206cc039812b067607b45919128832f0c547f1407383a206cc0cb873300b2591400b91251a7601cc2ab815d21b612f401a40738366065c3998059002e08540e8872f03324524322875f050a01cc33741998d5a174438a8a571d9a05fc6ad8b1f1a76474484285470da653d20cbc1d10ce605940d98733051a1abc1c982831232057c7ae82b928aa19a4aba817b866640647598d0f000d057e03e8091012605ec0ac8155032d04fe60b8c231ad9030609f80c102be1e142ad81d1026a06cc48c87dd0e660ce456b415f8f0a156c0e889190fba1ccc0f940c1827e057c0cc804d03a2079c0604199809a1d7c05581d10ca6079c6c4415fa6220d3c0e8815f027e06cca6c81fb199e31f46b9830d0a42066488b8ad90656440a0fdc73329b207440af874b03ce447c0f991690e6d07ce290809483cf1c543568922827f04fc0ecc01503af08540eb413f827e1ccc0e8891903b255c439981a112f1076609f8587193104fe09f81d903a2246421f91e683b30744b22864502e504fe0e8891923ce085409f883d11e2327c3998e6b02ed075e50291a928c507460d984b0839f156c09a41cd81c23a3a0d7d2b301c31e1c1b396590e5e24b43ea800f8a4a1c9cb1985a3001e42bc28f87270c6e1d0cb1980530a0a0d5c0d7407b80ae4604009d5e7204d003e3c3800f0e5a1b347924011933a01ec1228ea4801f003c008801301c255c41b381b30f0e0e54722810d0e5e04d400c892c821b08bc08640e18022003c3344013866e0046007872706ce596431b8b9d125a1d0c013822f057d003eb22800f0ba21ab406d8b3706ce1d0c766817f23a20382007c1cd002612fc2e886ad03661e1c6de8af90cde3b342fe826518d6003c3698011009614b2008c5d10d5a05fc76687151ab646540b3400f801e0042009c0db06ce1744356871500261994a0f87271ab63f0458f4013802603ac19b86348027591400941cdac8a079c00941b38e6627ba039c40d01561d2c03941ad8efa128c3bd41a9968e13646b641a38ef21ccc46b8b4704962bc20c1cb4b1529003e007860b0c12402a0bac31b1b7a075c1208c4d039e2c6a0b9c6b10ba2592414192e317e24f6a082d36d1ed2123c1aa830d10aa20f43d4837706f255b486f80df033e04120b1c7ff005d025e0bf91d080a71e1c39786791ac20d9c29d8087131a16240b195ab00a5011e38a809680770d5c01d870d008d00ee148803a8003000496c41418002084209cc001258504960008fb88233000409c41098002564a082c0011305037600087ce805f0004929402980021e5a00dc51d020e04240a08131020a03f401880290a4a148400d849d29c6115c6d18eab0eb2379c0d08f4b2c8d006e08481070a1a04c4018801b2cce00042068109020e03cc00d802f0bd218640038e3d1c8238fc9b38e0901ba2e0a085c753058e0e5c8ff80eb246103fe1e882210d4e0bb437b86f90bde4ca422040ef9dea0bc2074c25504b6082c1a540e193520d1206bcc3b19a502ae6cb80ab04563652044c089252502ae055877901a3) (ReplayFast.packedGroup 6 0xd5438d956d28fe089467b87a51562440a079c08f00da005403981330ca6161c258873b11ce23a407c8d312be21a9c4d880f3183503e641a8c4918e2312c56840f380d602aa075c0731902278c5ea40d780da003406b84e90b0d035e099806d0ca60054055808f00e6333c55a889311de46b44ff8c4e811f01b4038c51b001901b664c808f002a01c4036802d1865023e00a808e814f57444cb87a480db005403980eb11ca20fc4738835005e029c14680d700da31dc84a8cce81af03ac478885511ca20fc84488e7106a2a748608aa91ed255b4b3986ed058209740a040a780e600bc38d874701d6239c41a88f110aa029c54e90c1151a2aa4ab68377052e4e32053c07301d623c442a88e5107e239c41a806d199e31dc67b94b3028a51fa036c07301d6029c473402f80e6035a00ac06d002a1de40d9802f01af326c57a89ad1ae100be3a3871b005e45a49c6402f83661de407588e7014e04fa00ac51b0e66235c0998779002a02ac06b8d9b03661de407588e511de22cc84488e7113223a44d88db90ac240c4aa28f1927aa57a41ad83590b2212cc084802f10ea1fa493e93b70a7219d4269844881af06cc3bc80eb211e3bfc0558779191e58b42b086f906162f5a00ac77900da06cc00a908f1cf2035a00ac55500da044408785b1002903ae9d892ee802b135c2aa8015104a149a071cd6d12862d1a06bc7470e66508c46b406d80da068a068c15d015501b60368733005a14b2036c03700da30bc5a5873301a246b4473883501c6044406b88d681c700dc2ad81e50f1a4d7c969801c81af31ec9d340d18ef206cc6dc406d80da1de40d98ee71696005410a95d1192e2b7c09b406d806e1e343bc81b302661abc32481351f1a01b4055821501a21c6c06b8b351b0a2cba06bc0370f1a04d403682150c921de4399946518ee2924ae840d1969235c40b68d488187196402b40ab80ae02ac0978ae0815714946ca80d1015612c202ac2151006071402a40ab81c603446ca8cd303ee322406180d703be02ac32c84ca81870e4c06140e381a236540fb8d8904d6592a068cd950ef203446ca40df8cc207a206ec5d10d5a4b8c19083ab089e007c0b3856e80c3178403040c381ba030c6ca85871b11030e06e80c31b29037657080d38a4a019e099806700ad01c62c3807119c503168d985d72c5d01c603880c50f4612c406295750c8a01cc2ed80d30eb61abc00a820109aa08d2069c0c50c8a12c44689574818b07d4ae8407181a612c42c38071018a1cccab88f5916d1034e1aa8f0e818b1bb442888e9210501c6038835509621c7c39a88d92af223c442a8377058a123c33994b3033e037c362884d01b901c6069858706aa181c38f87332ae203145a3873511b255e412088e50d7e440c41f819f039204644fb83270fb601c2069c6070e3e1cccab88dc280e30c4c07c405589620a0c357834906be039400a4053874a4dac4ef403d9602046c6be40378e2605dc01b8071007a034c071805500a61c5455c86070e261c5c5d9826f04c6389471580071c2e19c407582df067637940a581471bf637b421a842f070214247108e231c3e38a423f862703563d82075c60701d63884b0a87ad10c2189c2028e2281d71c5438b8eee80ab014c0938e2e806f00f406980530e2a1c4c075822f0406474c1469367006e01540a480f31c6a38646eb8e3104ce4d24235841d1c6e2034099842f1c6503ce0a480eb04064d9c02a80370e2a08bc14691d3007a034c389826f04c638946e98e211c564d242358671101a10bc71140eb8e2600f40bb80e381c609a41318e0481c7014c703825f1c3101c601e80530e2a1c4c33495711c6e38ac1318176807b014c38a87130eae00f4334957104b638dc03880e31c260ad41348b6281c7014c38a8757040203aa038c715051a08bc0298e371c260a3c716406380ae2c1c238403d81e601c407d806302e2034c071803c81f7034c38a8713081a19c4b1a40e38e2a08bc30380e30c46395c7298e1304d233b2071c1330dfe1bf421a8638807b1c4c38a807100c601641b9822f02e203cc06980e30c4600f40f940e3ac6a10e4099403d807a014c0698bb30c0e1c5437f86fd0e2618e4338840d01c639547288e150c4e490c09440e3858a120c02b82691c1e372470686271f9204944349183106222a444182f50d922eec07186ab0ace071ca47407182e203cc314805704d203ec709406382e2018c02b826901f6383a031c0d3034207cc23f805301a62ecc0b886070eb21c543a8875700ae09a40938e091c760bcc0318fc91bb20bfc08b807083e71c4c19b8e408343014c3ab81a1222105c607980d300a61d5c71b8e350c5238cc0b8911100a6034c0798e370c5238cc71a81711c0e1c543898059003a1a920b8c0530e2a1c4c0d087cb05e608bc71880371bae0a3417c40f380a61c543ab80f300a605c43898e0704da05da0d0c0550f9505c613781498e2605da094c2692689034e06981278e260cda07dc0530e2a1d5c079c20119ba03ae791822e81a71c5438980d321b23912069c0531c5e09bc02b403fa7b22dca01ec03f007a3832031c0510f95014e38a8053045e48b48ff80fb0e260cdc704806303e60b5452d814901d637f2029c17108f603240698127080a103402980fb0c0e1d6437f86fd0ea21c4c3ab833715fe38f41fe88630fca)))) (q (q (ReplayFast.packedGroup 6 0x1c843a3802308861334466853724be44ea0ebc3cb026506f601c81bd0285074e1338eec838b04ac0e28f0a821f043c17140a98afe02aa038c21d015201c20e8c4ad026505ceb228172822f0c5c56140dda5120372001c003022d06d60018db6807f000c01f4175800605d2086c003021900e600180388367000c57f41ab80060c120d4c0031b7906960018b648317000c6a0418980062be20c1c003089905f600183be82d7000c5144161800635a20aec003126d056e0018b1c829f000c873413b80061f12093c003209104160018a5e81ef000c67440ed800634ba071c00318dd03760018cc881b3000c6aa40d780062d3a053c00318fd025e0018da6811f000c6e3408180063562039c0031afd01c60018be080db000c6bd406ba2460332022c00320a500be0018dc08053000c654401d800630fa00bc081075900560ad80aa801b135c0554003811e000c28e8072800701b40178045002e000c356855b01f20e4c05380dd051216d43d54003801a000c055400d805e011400b806d0726029a001c01d00da00bc022839322da239c446800328f220d400a8017042a147400e805702d6193c8e3400380060074017804522da239c446806b0d5a005400b85d104ca10343398057001a00a4487843b00924b8c6ef856d0f26474c5ca847b2a0a119422f80e28007044404b806d005e065c3a580450726591400a801700e234ec2ae8a0b2362000a04bc09703861ccc036802f008a0e4c3568015002e00742e8826500ae05f407c878f071e001cb31873911ce23bc41a88b30a3a359c0b593d50482320204bc09700da05643a5852f005e005402280170726037414482310f5619142ae91b12035025e0178045002e01b41c98197012d00a6088852f00da00bc0228393002e059400e890f077a463410988e711324e04992814d034a03dc0a787e70fd200a406e80d723a6063206bc393224a2bb4a7d91968053011400e83bd231a084c472801d2cc61efc022802f077a295c02484cd0e9601ac3568015002e1744132806d072605943998337000e07f40388437085e00a40c48e9307860e7caa94097a2ca0632035c02f008a005c0368393245a174435680a7003a04ec3c94045808a01ac47f830080d7007403587330cd2011402b822f066e0982035ccdd04ae0964b3a4045805e0a0c357806d02ca007402b87332ae219a4020806b042623b440a80971576035c052804481af0854141828d0ce60b9c17d82ab04e22cac1bf8d132031025e399801d2ae2003410988e5211223c4334802f0d5e03bc02b833301b23f9464c408d8ac2359a00ac01500da007401787330d5a17441c980ed012e19bc5a0935b02fe0b94532406d811e1474036802f03b21abc00e8073005501b6006806d0a3a322a00ec105005e0a0c2eb82091f1e1abc06b800d00da1cc428e840501e63fcc31f83170366191400e808d15720c2451d910f03510076017801d00c103ce0798f8f041234041048283024d041606b873311fe0162076d125002d038e74d82631d51035e0478017151e080427b402f805e2d2c00b821501ae574427c40d7969658f2017c0d701c6003401740e3801a147403640d781ae00340368b4b235a239c64c800d106a147407140d78962035c01288fe81af00340e88ee7030600346d8800d169604148d688ed118a12c40e880570e66035c055855703de235c3098dad02ba1bec0b080ed143905860ae80af1d8e058418183490e1a2abc8af8bdc81af00346cd800d00da2d2c08291ad0962464c1a78303003a351406b823325fa1c3c1f18d6c820b07440068db881af23a400685612aba2fdc0168d6b0886349a053c55702ba01c625e92ba80c31abc15a818b057100360388779020a035c0308bd3001a1de40398ac518da355c6638355014d035e2c3806117a601cc35780410d4e01ac055874b03561b648da80d683571a9c1e886d90dcd05de0bb80aa82af152405540618ef20182082c65503ed036664a8cdf020a36ba012c55b01b2148401241179af637041f98d54804b148c0ab83370ab60094157811682af00b4291855b03ca1e340d5801d07d2064457f8a490ce20efc6a18b8c827b1d1c2b08ecb108a1bac09e40b382b20a0c0ab82090d3202942eb949880d705742ab828300d60d240da80b31439073e0af835e839304cc1e48d56838f40fc81d85331f0907160f88a66809b01340554037806e073a0d9c03703a504d601b8134835700dc4a041a3806e09e20d0c03710c9023601b808c80bf00dc02f4177806e54ba0b8c037129105be01b90f682db00dc68d4167806e45320a4c0371939051601b85a4828300dc491413f806e4b3a09bc037183d04a601b927e824f00dc2a34125806e57b208cc03718a1045e01b9382821f00dc8904109806e4a1a07dc037219503e601b875c81e700dc38840c3826617f460790410ba6173c996408f8266005404780c301e61cec473883502dd023e0eb808e81e70744047821516961cec4738835140a41fc65384f90e6d03ae01b946d045a19bc1028b2881af01cc8d6891d0e69023e00b801480ab584c02b401580da003409986530b0e03cc8d688e7111a005455a84e901550056099806d0ca603cc38d8015011e01cc06b84b101f203ac4dd8c6100aa309a07cc13300da194c07991ad11ca20fc473883501ae00342c6858702ca) (q (ReplayFast.packedGroup 6 0x1b8c0be83e9012a199c4a582230e0d01e626f803f0e1e4f0c00f802511ea01e4002834b04fe156c03e809305520dac07c85b5211901f62ad80250326136c081852102fa0cec0e34079876e087a01fc01f0ab600fc035c1f3015500fe00f802511ea156c035819100f2078c01f40798ab60d241a3827d0e1e26cc10580aa80d7007c01288f50ab6024c0488079041601f4103806a80fb007c2ad802511ea024c03c8091007d01e600a80ab03f60daa01fc01f004a00140ae855b1be2082c1948085011d007e03c81f501a200fc03e807903ea03443c780f9014a0d241a382a90e1e0c5c0c982130156342c00f802d0259029600281b500fa05ac03c81f501a2023c04282a9067a2eb40c84085869e00bc0fa80d106961c3c384870d042602ac21d950b00fe3d7c89d82e10c8606a203ec07903ea03441418615026a0d240418211019e1e3a03cc08f0e8e001403c807d05064f0c1a4870d069e4ad404b815d0d6a07e203ec02f00f2023c04b802901b2110c2b08005036a16fc391807d0df20c2ca5b8347113e0d3c486903080f3025c00281b5011e053403c802f0b7e00b42b08747005201b4391830d099a43bcb46407d81b2110c3e684cd005a01b203cc08f029a1d1c002815d00fa4b2c35a807880fb00140ae808f029a0d3c09e40799882211201fc0af0df600ee0f9807d0155005e052894a800b0e4c0228005002e23d403c80850706023c017803b035204ec01f80d880770364017806d0886037c0c4803b0ac2025a042c079000a005c47a8393005e1d2402281650b1a033407080d90e9e23f442a887d01ce1af435d80f70a36037c0368085041e1d842b482b704ee0de4099813881cf001404740e18d6203642218749136223f442290e9113e232433e86810dea1bdc13990910632053410a83492396341a066c079000a0e4c0178045035204ec06680238e924e7401140cd8b8a1d240408721221a09cc28d80ed011a13341a795af21310236040872111ed01fe36e834880f3001400b88f5072600bc02280d103ea086c3ee855f0f1e081c10585a90986064404880cd04fa045c1a5834906d61c3c384861d05c2084c21d8079035257240474017800a009400b80d103ea086c05786fb00fb07f410089888077083c992939304ed005e0168025000a0e4c022801700762f2c01781a9027601f201dc731035204ec36d808c802f03845ad802501c2062403f81a9000a0e4c017803b077a005a01dc189097e00bc06c806d0886083c831803b2176088a070c07f179606a2046c4bf0312181c337822d20f501fe1c980050c0e04ec012802f008a01f606c808f007f110c0ec808d2b9100ee221901d20c6088c24e8078802f0364221827710ee43c40478097237e01b2002c6b1000a03ec0fa872f007658ca002c33300fa080c01d803f0d620e4c01780050172032453782b5057609cc13f8093002e06a471380d880eb12fc03a40178d621cb473186d71cd257eca6583a9002e4b32002c07d0d6201fc00282ba80ff1ac4101803b00fa01fc1c98223007e05040498091098a03340aa836f141e05a41ee807583120176121904c800b1ac403e8203007601fc683827f072600fc017804505ce001402e80e7069e0d1c07081590e0a1cb403a40e78e92427c07b40e18d621df43c082951832173c7318e6902d90176002805d04fe01f4101803b007e1c3418b833d068601d47e5851480ff050405b93e106da0ad416482d90e121e0203ec393005e011410a874927b200a201fc6b100fe02c405e8ae721ae0c1a01dc6b1028200fc01d9653007e01f42af8393005e0364042d40d00d901f601d86b102820e4c99d83e707be1dc41818a1e80771ac40a083930f0e0d9c0e680e10e5e596418181ad09d6293c0f48151007500fe1c9803f0f0e0d9c0e680e10e5e59640d69353149e30640a88e62807f00fc05f80cb017231d201fc393005e036422180e70d6205043a48045007e021403e8093012208140c48f28840b050463a93e106da26ac2008a64807f03641c980e70d620504017804506761d2422185d50d621a1c25f8fdb2892525c12a9035204a001c10a8263007d080e1c9802f008a03440fa87dd0436080c10287710eda1dacb2c8349068e09cc13e870f06161c340668213012210eca859661032657ec12381110352085418e85c529b5086e0fa80d10372005405580830e160edc358836b1852302c30141b981a207d410d4003829a000c068415186ca06e40a88bfd0691093606480b9017e1282125cc2900e9077e0ef8a8a849308d478642458a360914291814e848b04447ba852303ca156c3c683370041039e24d822280430e6c07c80e7055e0082121d04f0a663e1a110c221036908b61168056847b08cc828415783e6055a11cc1f3015202aa099c4af026508d620981328467105c099406580ca04ca118c419026508b632881328457195c0994229883e04ca113c3c102650896297858a844714bc22c421f8a5e116a055c54b0155086e2a680aa8427153c055421188a202aa106c4530155082e2b980aa840f15dc05542058b0a02aa101c583015508062be80aa83fb160405541fb89c602aa0fbc4e5015507d62ab80aa83e7137405541998d5a0662074c2e101d107c639290fa80df076c037405f9382017a0f7c12b15b507a66cf829a83bf17844ad41d98b8a) (ReplayFast.packedGroup 6 0x8a016c0210a3e0572010c51f066e147c0d9802d0a3a008428d8189097e414413d823100ed00b628f83370a3e008401681b309aa13fc2f9851d0a36062425f8f1104f605240a581071d7900b628f851d0042146c0c484bf005a17ec0d9833704f61434018402d8eb6147c28e93ff0be6147c28e81050cde1cc42de4021805a00dc27e851b0042191452b80868043147c28e851b031212fc26a8037024600b40108051007203ac828403780420614016c51f0042147426a86b1005a4a0419b8131035219bc11684fd0185008628d8021006e147428f84bf03120ce40f6815b1f55008628d851d006e147c27d84d5097e062401c8fdd09fa15bc0208131035200fc025872f0f0e043c04e8071034a0082020c51f0a3a00e427e856f008a12fc0c48e4302220c2c87e4037806e13f42b7403f8276589201cc51f066d00de0168a92806340f411a9044804719c47f44021831212fc758400d801a1ab4008401f8ba203cc6c08974803705840228283008a05840ae801f0096006a00fc5d100c1006e3ad815d008a174400d872f008e03dc0b08755042a03ccb248c6706160ccc1a78837038606f200dc75b0023015c0018161002a1d2c0198237005100360068337035e023c00180112ae219a40864011835e06cc01b8003010e00443ad875503ea157400f80c50a5a1b443678f1500460bac112801b080a15740fa8731036a00e4772916b0a3206040b785611fe6062c0e34011800600dc04381af03660044018801f02aa350c0628eab03c208bc03180428023000c01b80870bae1d4c03780112cb20e541cb922d03c2042c1a940118ea601bc3988003006e021c2eb81b306c600840f08385002259340118eab045e018c2048ef1024a140c0a38f3e8023000c01b80870bae00cc0bc912f032e457c87a8bdd0d120042010c75300de1cc40d781b3006e000c04381b5073600849168191032a034419f8d43044a3eec0b78ee52aae15840c540378006003412281e5045e018c0d9833704a21484778851b25460fa40be9556806b00d414490850d3612744f940338006007200ac0d1002900c60018031017252ec00180f9006603240438389068e253c38787090e1a093491d86948067032405c80030932126ca5d8389068e253cac34031800a000c0438031032e005400f8023098600cc4f985dd076200dc1a3834b027e1a440b38149035203a40d987b1000e1844a948f54806f000c002801f010e00c40118191098600cc04c801513e60ec405a8225031e451cac340338006001400f80870062008c2618191002a00cc11280b5013100ce0028003010e00c400f8023031e130c0cb8033027e127c0028003010e00c4767833d0986063c0cb8015003e00dc07e81b300ea059c0d492bf0f2603a43d88705000e459c3058f5a806f05c449987310f2500ce0018005003e021c01880230322063c2618033016a065c1a3870d062e451c02f87928067000c04c401f91ea04dc0208086802b00140fa8015010602c405d80bd017e23d40dc8137131100560fa80f9002a00cc01b8197003e00fc38781f7068e0d2c01a82dd167d00fe0fa85a1015500de0fa803703e6084a01bc015026e07d407c8005000600dc05585a90322130c40f807f016e026201bc015006607ec22b403383ea082c035401583ea03e40028003010e00c400a82110372084c25191a680634f841a583490e1a58da00ac1f50006021c00f81970062063c2618a19006a0d2c00a81f704261a4c283811880631e3c011c1db108100160028022803f07ec1068212800b000c0b0874b000a01b460281b2801b000c02c4005800600740018161005205040018087043200144d890e900a90016b29855d01a20034109819715fa083450f4003805a000c0028017003e008e06881f50471007e0da87490d4223f44498183121e01b200bc003000a0a340b2802f0d5e24640e7828302be55c4077866928d2009c0bd4003803e0094011815502b2000c1a08031005e00dc35788f5115a492c00b40318046007c068814d0a3603644b3806c8007007c28d8031272a00140da8003004500c601180d1006213340364031803e008c068814d004a00c444d890b006600bc35780b3259610ec35a938100e6333c9b680a68067226c84880d88063001401180d1029a06d4018802f0b7e2554040867f01c500c6874801f0616008c0128eeb0d5e23d4072835e8047007c2ad8005036a00fc0118349068e09cc141830b062e00bc2df8033119a43a4018851b00f24f140c740798ab604b40c982a90b6a03e2018c55b01264f5a011c01f006201e400281b50ab600946f8802f0b7e049c01f8023022e09cc01988c90e96211203cc55b0b46130a011c01f000a156c01280311be2049c0df861d069e00fc47a836b1b8a0dc4384870d05c237cc01781a90276008c0464031803e146c1a7803f0e96007c012800502ba01f40e1803100f24a246674079803e00140ae803f0e9600940da83d101b900c600f802500fa078c0188079007e23d40028dc522de0ce4384870d062e0cf40e0908b0286088c0e390bd07d101f6018801f004a23d42ad84c3031e4fe4601403383aa0362018c03f003e009447a855b000a031c06481dd037606dc261803113e60dac091833921a6071c290817c8063007c2ad84c3007e009447a8005006600c428d805f0a42))) (q (ReplayFast.packedGroup 6 0xc0079051002214148b8872b0e8a1d541148157207a028402e400f800a0044007903d00ae00842e58017002a032c05c834d060e004a00bc0030056197c0ef4015881600849fc4011a08a00dc3b1800fa1021664001873d0be60462004c00503623b62002c0030a4a005c0018009003a1d0c00786b10032008400282db0256015c00a80ef0022085482b820f18da352c11680c0803b006400e830d20ca083c54c8d44803b008400282db003a015a00cc057000a04bc539400f800a015c007801700322c5c58c821d00b629ca00cc05720ca415c186821d17bd005e010802500ad003e0108057004a015c107812f1599001600185230006005c0158ae9000a00b457840058056003c419883b1126008c00180091542008456c87430f161f7435881f5002a00643a584cd15ee0ef40029598801f000c0158aa100422b6400b80570f16584c54887dd0d6207d400a8af7001e222c292801e801f1c9402b8241099a1d2c358830d107e003cacc81f1065a045408f85c70b92069c000402d8a4a000c02b80090e86008425f81d7045607441f490688057034c0014023800600243a1873f0f16021cb2286ad14ae174476681771ab604240bf8d3b0069005e001802100ae1e2c6968c6d159a046c00b802b28f24d740fa80230d3e14943178d450fba08dc604402b98da2b340108d2d023643e200bc6f30de251d200ac0030042028c0458002801f000c0048743274e562cacc40098006003c00b8009004204ac0d7878b0e56148c29287451ace00b4097898716162ea40e58ee121923ab40178009004204ac00a802a805f000c00480210256072c77081af03de50e4089869f0a8605144c8879a805b000c3c580170042005402b8ad503ce2a5a00bc0030a4a015c0048017023a34ca00bc0030f161cac3a28523001200840958015025e005c08982d3000e097c1318a691e0a415c6da8248802f000c0048021025600543c5872b0e8a035400b8f0b0a024c746e880cb1de206840ce402b81aa005c98e81c4802b000c02b94a50c8a335c3f68021001e0054012c12f15b1005600a812f15e1005654c81fe801f008416d80098006002400780030a4a000c010802b1afa31f439180090f1607946968d67002a074401285611016413c1a78509072a4574b4a8252804b07840f280250066421a015c00903ca002c0f081c3005a00bc019802b00ce2ba2019c1f501a202bc01d402f800600240f2878b0042002c76480151b52072401e8d5703a2044c363903c805b07940f081c3210e0094016802b19563924580402d8042324469f8ae9061a083c04f95a080574f545a288af0236223400f8acc804b07d4068803b06c60a1c1a4401d98da03fc64c40158006149400481e5097d0026001878b0736002c0048309003a12fc00180090f160e6c1848015003b00842ce401580ae000c3c5839b00120c24005839705ae05940108373002a3eac09780651d92393c543898b03ea1d8c0ef85050a1a054ca7e8cd7209e3d5c343904d000e2b240cf8487188e08fc0b140158016009a004c00300161e2c1cb80210012009425f8ec9002a0fa4b4190dd0bee1b1c1489015000e015c799918123463c7200ac003001200943c5800b1d920e6c25f839705ae1d8c00e8015069a015c00384bf1e66009e0979180803b000c25f87630a1a1e2c7648f1d004e460402b82910d62525460a40098006002c004878b07363394001802107d21d8c2918505003a00a628b812f03bd0026001878b072e0e6c005913905ae335c01486c726be06540c68ec90eb60d040d780870be60022014c0030052335c3c5839b0016339491683972272008401586030eb606549fc81868057000c3c5839b245a002c672870d03461d8a014c0030c02528a013c4bf004e3c742868762804f12fc010918103be40f2011c0030f1605da00ec22f1fb23e9481e8acb207d006e29180028033000c010878b09e2243c0bb82da802f08cc78640158042172a008cb2704da074a006c02105b5002e2928003804200341468003011e1d1c019802d02c21a7c06c806d00520044107830d20ca002a008c011008a0574082801507ca008a00ac04502ba006c34f94970331004603684cd01b20574022867300361a7c00b81730056035c0148661041e0e32005c01101ad00162dd949e800700740028021005e006c00187490059001600a874b0042006c357800500321d3c42a80d701ee002c036401f841e243a00ac04d0d5e007c00a8919050603bcab8866900320ccc00381751f5e23ec5ac40198d5e009c00c80fa803f59142e8801e803704140ae804502c2174400d801f815a082448c9649062a0834125401b82c2000c00f883b11261fd4010806d099a03640b0804502ba1a7c0a784ef08de036c0d5801b0251007e3978161008a007c0ae40238ba202b40118208806f08c411e402d8052053c3c84023841a286200ec021001b01b400e81b3023600340178749008a300200ec021029e01b400e80d70052008c07b947f10761fd4016809701120362016c0f7004201b4016808f255606ca016c23b0099008e0148021029e51fc87481610f2226c43a3808f015219e2010c51f00421474524851f0a3614740118215004206d401c802d097e062472185ea8047146c28f80230a3a0622011c09b0a3e0084011822100ad008e010851d0a3e) (q (ReplayFast.packedGroup 3 0x9bc1339027237a001a006c003000a0084000874100220fa454385f7167a07ac5da82ba80030004007800d1e21000600180010042003c00980f11d92015c00883e9150e5a0c32f8f331676001a009c0010042013c00992cd0621004e0018021150e00441f496830cbe17dc02b9015182900460158008800305940108fab001e3c440158e43207a012401882290a1a14148288f57209e03d40cd83a50fb2430c43887d10f660484034820f044e014c00080171d620c3c10b91711fba527482691d3090e405c33b8448801f0084001800f002200ac00987290e8a1d4c2808015207a3c9c0ef4015a102166408081308027) (ReplayFast.packedGroup 2 0x30036002c02b84bf004e0002001c005066100060018525000a000c00080070a4607b2003c003000a00040158007001a003c32f801b00123a745da85d504aa01ea007c007207a0084014400da07a08a48284007800a000402b800d20a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39477 : (runProg 6 (evenMask 217) (s39477,get4 s39477 0) p39477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h46 h56 h64 h76 h84 h90 h91 h93 h94 h102 h107 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,(R Z7595 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4532 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),(R Z5258 u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3690,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R Z5472 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2743,Z6912,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5683,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z2952 121),Z7104,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z685,(R (R Z4148 u84 84) u102 102),Z685,Z685⟩,⟨Z1638,(R Z5128 u84 84),Z1638,Z1638⟩,⟨(R u107 Z2440 107),Z5819,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R Z3263 u125 125),Z7338,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7689 u28 28),(R u65 Z24 65)⟩,⟨(R u26 Z879 26),Z4587,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1837 4),(R (R Z5289 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z6418,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z3741,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5502 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),Z6977,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z462,(R (R Z3980 u76 76) u84 84),Z462,Z462⟩,⟨Z1355,Z4987,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5707,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4215,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5151 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),(R (R Z5847 u56 56) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3328,Z7437,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7746 u28 28),(R u1 Z40 1)⟩,⟨Z926,Z4667,Z926,Z926⟩,⟨Z1876,(R (R Z5311 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2664,(R Z6550 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3782,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z4848 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u102 102),(R Z5601 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2843,Z7022,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z532 107),(R Z4036 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u93 Z1487 93),(R (R Z5039 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2332,(R Z5736 u102 102),Z2332,Z2332⟩,⟨(R u108 Z3114 108),Z7208,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z754,(R Z4342 u91 91),Z754,Z754⟩,⟨Z1714,(R Z5181 u84 84),Z1714,Z1714⟩,⟨(R u57 Z2515 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3378,Z7481,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7801,(R u4 Z158 4)⟩,⟨Z974,(R (R Z4727 u56 56) u120 120),Z974,Z974⟩,⟨Z1927,(R (R Z5454 u91 91) u102 102),Z1927,Z1927⟩,⟨Z2695,Z6886,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5639,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2875 u120 120),(R Z7072 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u93 Z644 93),Z4091,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1579 u29 29),(R Z5069 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,Z5766,Z2404,Z2404⟩,⟨Z3231,Z7265,Z3231,Z3231⟩⟩,⟨⟨Z798,(R Z4472 u102 102),Z798,Z798⟩,⟨Z1752,(R Z5220 u91 91),Z1752,Z1752⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3430,Z7532,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7607,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z267,Z3696,Z267,Z267⟩,⟨(R u93 Z1067 93),(R Z4776 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1993 7),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2749,Z6926,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4909 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5690 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 Z2957 121),(R Z7128 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z693,(R Z4160 u84 84),Z693,Z693⟩,⟨Z1642,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1642,Z1642⟩,⟨(R u107 Z2446 107),(R (R Z5825 u56 56) u120 120),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R u126 Z3302 126),Z7365,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7695 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R (R Z4638 u56 56) u120 120),Z897,Z897⟩,⟨Z1847,Z5294,Z1847,Z1847⟩,⟨Z2649,Z6438,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z314 7),Z3756,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R Z4832 u76 76),Z1112,Z1112⟩,⟨Z2031,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2031,Z2031⟩,⟨(R u62 Z2790 62),Z6987,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4006 u76 76) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1363 u28 28),Z4998,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2280 108),(R Z5712 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u121 Z3046 121),Z7153,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4232,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5156 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,(R (R Z5851 u56 56) u120 120),Z2490,Z2490⟩,⟨Z3339,(R Z7447 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,(R Z7752 u28 28),(R u1 Z44 1)⟩,⟨(R Z940 u3 3),(R (R Z4684 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1894,(R Z5437 u91 91),Z1894,Z1894⟩,⟨Z2669,Z6583,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z3801,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z4854 u76 76) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5606 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z2850 u56 56),Z7040,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4042 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5046,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5742 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7222,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z770,(R (R (R Z4358 u56 56) u91 91) u120 120),Z770,Z770⟩,⟨Z1723,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z5899,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3385,Z7496,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3649,Z7810,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u4 Z982 4),(R (R Z4736 u76 76) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1936,(R (R Z5459 u91 91) u102 102),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),Z6890,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z3860,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1183,Z1183⟩,⟨Z2145,(R (R Z5650 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z2939 57),Z7080,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4099,Z654,Z654⟩,⟨Z1588,(R (R Z5089 u84 84) u91 91),Z1588,Z1588⟩,⟨Z2417,Z5772,Z2417,Z2417⟩,⟨(R Z3235 u64 64),Z7275,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z805 u76 76),Z4490,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1759 u102 102),Z5237,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2581 u58 58),(R Z6131 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3446,Z7559,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7626,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4559,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z5271,Z1821,Z1821⟩,⟨Z2632,Z6379,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3712,Z287,Z287⟩,⟨Z1079,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,Z6940,Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z3903 u84 84),Z440,Z440⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2226 107),(R (R Z5695 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1652,(R (R Z5140 u84 84) u102 102),Z1652,Z1652⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5833,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z7713,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z4643,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1855 108),Z5299,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2656,Z6502,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3760,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R (R Z4838 u76 76) u102 102),Z1121,Z1121⟩,⟨Z2045,Z5588,Z2045,Z2045⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4012 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5009 u56 56) u102 102) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2308,(R Z5716 u102 102),Z2308,Z2308⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7165,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4322 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5171 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2497 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3353,(R Z7452 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z7761 u28 28),(R u65 Z69 65)⟩,⟨Z956,(R (R Z4699 u56 56) u120 120),Z956,Z956⟩,⟨Z1911,(R (R Z5443 u91 91) u102 102),Z1911,Z1911⟩,⟨Z2676,Z6626,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3818,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4858 u76 76) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5628,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2864,Z7051,Z2864,Z2864⟩⟩,⟨⟨Z621,(R Z4063 u91 91),Z621,Z621⟩,⟨Z1558,(R (R Z5058 u84 84) u91 91),Z1558,Z1558⟩,⟨(R Z2347 u125 125),(R (R (R Z5747 u56 56) u102 102) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3200 126),(R Z7248 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z777,Z4422,Z777,Z777⟩,⟨Z1729,(R Z5210 u91 91),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6031,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3413,Z7509,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3663,Z7824,(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z992 u28 28),(R Z4747 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1945 u46 46),(R (R Z5463 u91 91) u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6894,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z386 u68 68),Z3864,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1203,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1203,Z1203⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5659 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2943 57),(R Z7085 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4119,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u107 Z2428 107),Z5778,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3247,Z7295,Z3247,Z3247⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4504 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1763 u102 102),(R Z5247 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2586 u58 58),Z6202,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3452,Z7583,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7650 u28 28),(R u65 Z20 65)⟩,⟨(R u26 Z869 26),(R (R Z4578 u56 56) u120 120),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u4 Z1828 4),Z5275,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2640,Z6406,Z2640,Z2640⟩⟩,⟨⟨(R Z296 u102 102),Z3735,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1097 u30 30),(R (R Z4805 u76 76) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2016 71),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2769 u125 125),Z6965,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z453,(R Z3974 u76 76),Z453,Z453⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z4963 u56 56) u91 91) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z5703,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),(R Z4195 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),(R (R Z5146 u84 84) u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u108 Z2481 108),Z5837,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,(R Z7741 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z4659,Z917,Z917⟩,⟨(R Z1867 u68 68),(R (R Z5307 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2660,(R Z6534 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z4843 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2054 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2838,Z7011,Z2838,Z2838⟩⟩,⟨⟨(R Z514 u3 3),(R Z4023 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5018 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2318 u46 46),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7195,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4331 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5176 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,(R (R Z5861 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,Z7771,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4719,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1921 u102 102),(R Z5450 u91 91),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2686,Z6702,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3825,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2869,Z7067,Z2869,Z2869⟩⟩,⟨⟨(R u93 Z631 93),(R Z4079 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1571,(R Z5063 u84 84),Z1571,Z1571⟩,⟨(R u126 Z2386 126),(R Z5752 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3205 126),(R Z7254 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z783,(R (R Z4458 u56 56) u120 120),Z783,Z783⟩,⟨Z1735,(R Z5215 u91 91),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6062 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3424,(R Z7523 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3672,Z7834,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z4756 u76 76) u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1950 u46 46),(R Z5468 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2731,Z6899,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z395 1),Z3874,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1208 u56 56),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u108 Z2173 108),Z5668,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2947 57),Z7096,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,(R Z4142 u84 84),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5121 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z5785,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R Z3258 u125 125),Z7314,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4515 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u3 3),Z5254,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2599,Z6271,Z2599,Z2599⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4540 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z5260 u102 102),Z1797,Z1797⟩,⟨Z2611,Z6342,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3691,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),(R Z4771 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),(R Z5481 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z6920,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4903 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5684 u56 56) u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 Z2953 121),Z7105,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z687,(R Z4150 u84 84),Z687,Z687⟩,⟨Z1639,(R Z5130 u84 84),Z1639,Z1639⟩,⟨Z2441,(R (R Z5820 u56 56) u120 120),Z2441,Z2441⟩,⟨(R u126 Z3291 126),Z7347,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7690 u28 28),(R u65 Z25 65)⟩,⟨(R u26 Z882 26),Z4623,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1839 u44 44),Z5290,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2646,Z6422,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z3750,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,(R (R Z4811 u76 76) u91 91),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z6979,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z473,(R Z3984 u76 76),Z473,Z473⟩,⟨Z1358,(R (R Z4988 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5709 u102 102),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4223,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5152 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2487 108),Z5848,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3331,(R Z7444 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7747 u28 28),(R u1 Z41 1)⟩,⟨Z930,Z4671,Z930,Z930⟩,⟨Z1879,(R Z5431 u91 91),Z1879,Z1879⟩,⟨Z2665,(R Z6551 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3783,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z4849 u76 76) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5602 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2847 u56 56),Z7024,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u93 Z1490 93),Z5041,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2334,(R Z5739 u102 102),Z2334,Z2334⟩,⟨(R u108 Z3117 108),Z7210,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z758,(R Z4343 u91 91),Z758,Z758⟩,⟨Z1717,(R Z5182 u84 84),Z1717,Z1717⟩,⟨(R u57 Z2516 57),(R (R Z5870 u56 56) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3644,Z7803,(R u4 Z159 4)⟩,⟨(R u4 Z976 4),(R (R Z4728 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R (R Z5456 u91 91) u102 102),Z1928,Z1928⟩,⟨Z2700,Z6887,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z4881 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z5640 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2876 u120 120),Z7073,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,⟨(R u93 Z1581 93),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2405,Z5767,Z2405,Z2405⟩,⟨(R Z3232 u64 64),Z7267,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z799,Z4474,Z799,Z799⟩,⟨Z1753,(R Z5221 u91 91),Z1753,Z1753⟩,⟨Z2566,Z6111,Z2566,Z2566⟩,⟨Z3441,Z7539,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7613,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4546 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5266 u102 102),Z1814,Z1814⟩,⟨Z2620,(R Z6363 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3707,Z268,Z268⟩,⟨Z1072,(R Z4777 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z5486 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2755,Z6934,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z4911 u84 84),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5691,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 Z2961 121),(R Z7129 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z696,(R Z4162 u84 84),Z696,Z696⟩,⟨Z1649,(R Z5136 u84 84),Z1649,Z1649⟩,⟨Z2451,Z5826,Z2451,Z2451⟩,⟨(R u126 Z3303 126),Z7370,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,Z7698,(R u65 Z29 65)⟩,⟨Z909,(R (R Z4639 u56 56) u120 120),Z909,Z909⟩,⟨(R u108 Z1849 108),(R (R Z5295 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,Z6442,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3757,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z4834 u76 76),Z1114,Z1114⟩,⟨Z2032,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2032,Z2032⟩,⟨(R u62 Z2792 62),(R Z6993 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4007 u76 76) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z4999 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2282 108),(R Z5713 u102 102),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7155,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5165 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),Z5852,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3341,(R Z7448 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨(R Z941 u3 3),Z4686,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1897,(R Z5439 u91 91),Z1897,Z1897⟩,⟨Z2670,Z6594,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),Z3803,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z4855 u76 76) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5607 u102 102),Z2083,Z2083⟩,⟨Z2851,(R Z7043 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u4 Z557 4),(R Z4046 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5048 u56 56) u120 120),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7224,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z771,(R (R (R Z4359 u56 56) u91 91) u120 120),Z771,Z771⟩,⟨Z1724,(R Z5188 u84 84),Z1724,Z1724⟩,⟨(R u57 Z2524 57),(R Z5915 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3386,Z7499,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3651,Z7815,(R u4 (R Z163 u3 3) 4)⟩,⟨Z983,(R Z4739 u76 76),Z983,Z983⟩,⟨Z1937,(R (R Z5460 u91 91) u102 102),Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6891 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z4887 u76 76),Z1184,Z1184⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5653 u102 102),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z7081,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,(R (R Z4111 u56 56) u120 120),Z657,Z657⟩,⟨Z1589,(R (R Z5092 u84 84) u91 91),Z1589,Z1589⟩,⟨(R Z2423 u43 43),Z5775,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3243,Z7276,Z3243,Z3243⟩⟩,⟨⟨(R Z806 u76 76),Z4494,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u102 102),Z5239,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2582 u58 58),Z6142,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R Z7633 u28 28),(R u1 Z17 1)⟩,⟨Z859,Z4563,Z859,Z859⟩,⟨(R u4 Z1822 4),Z5272,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨Z290,Z3713,Z290,Z290⟩,⟨Z1082,(R Z4782 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5492 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2764,(R Z6949 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u26 Z446 26),(R Z3915 u91 91),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1251 57),(R Z4919 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2232 107),Z5696,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R (R Z5142 u84 84) u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5834,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3318,(R Z7401 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,Z7716,(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4646,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1856,(R (R Z5300 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2657,Z6506,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R Z4839 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2048,Z5590,Z2048,Z2048⟩,⟨(R (R Z2821 u102 102) u120 120),(R Z6999 u28 28),(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨Z493,(R Z4018 u76 76),Z493,Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5010 u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,(R Z5726 u102 102),Z2310,Z2310⟩,⟨Z3071,Z7170,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z740 71),(R Z4323 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5172 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),Z5858,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3355,Z7454,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7762 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4702,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1914,(R Z5446 u91 91),Z1914,Z1914⟩,⟨Z2680,Z6646,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z336 7),Z3821,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z4862 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R (R Z5629 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2865,Z7056,Z2865,Z2865⟩⟩,⟨⟨(R Z625 u29 29),Z4071,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1559,(R Z5060 u84 84),Z1559,Z1559⟩,⟨(R u126 Z2377 126),(R Z5748 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3201 126),(R Z7249 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z778,Z4431,Z778,Z778⟩,⟨Z1730,(R (R Z5211 u91 91) u102 102),Z1730,Z1730⟩,⟨(R u121 Z2541 121),Z6050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z7825,Z194⟩,⟨Z1023,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨(R Z1946 u46 46),(R Z5465 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R Z1205 u56 56),(R Z4892 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2164 108),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2944 57),Z7088,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4124 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5100 u84 84) u91 91),Z1606,Z1606⟩,⟨Z2429,(R (R Z5780 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3254,(R Z7297 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z810 u76 76),Z4506,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u102 102),Z5250,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2589,Z6206,Z2589,Z2589⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7660,(R u65 Z21 65)⟩,⟨(R u26 Z873 26),(R (R Z4579 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1830,Z5276,Z1830,Z1830⟩,⟨Z2642,(R Z6410 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R Z297 u102 102),Z3737,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1098 u30 30),(R (R Z4806 u76 76) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5498 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2770 u125 125),Z6966,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u26 Z456 26),(R Z3975 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4964 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5704,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u57 Z3019 57),Z7142,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4207,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),(R (R Z5147 u84 84) u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2482,(R (R Z5840 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3323,Z7418,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3569,(R Z7742 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z919,(R (R Z4662 u56 56) u120 120),Z919,Z919⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨Z2661,(R Z6538 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3776,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R Z4845 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u56 56),Z5596,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2839,Z7016,Z2839,Z2839⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4026 u76 76),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5020,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u46 46),(R Z5730 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7197,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4332 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5178 u84 84),Z1706,Z1706⟩,⟨Z2507,Z5862,Z2507,Z2507⟩,⟨Z3373,Z7466,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,Z7777,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z4722 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1922 u102 102),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2689 u56 56),Z6710,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3830,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1167 71),(R Z4867 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R Z5635 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2872 u120 120),Z7069,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z632,Z4082,Z632,Z632⟩,⟨Z1572,(R Z5065 u84 84),Z1572,Z1572⟩,⟨(R u126 Z2390 126),Z5762,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3207 126),(R Z7255 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z787,(R (R Z4459 u56 56) u120 120),Z787,Z787⟩,⟨Z1738,(R Z5216 u91 91),Z1738,Z1738⟩,⟨(R u121 Z2548 121),(R Z6063 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3675,Z7848,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z4758 u76 76) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,(R Z5469 u91 91),Z1977,Z1977⟩,⟨Z2735,Z6900,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z4899 u76 76),Z1210,Z1210⟩,⟨(R u108 Z2175 108),(R (R Z5669 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7097 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z680,(R Z4144 u84 84),Z680,Z680⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2435,(R (R Z5786 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3259 u125 125),(R Z7322 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4523 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5255 u56 56) u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2602,Z6298,Z2602,Z2602⟩,⟨Z3470,(R Z7591 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7598,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R Z5262 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2612,Z6350,Z2612,Z2612⟩⟩,⟨⟨Z247,Z3692,Z247,Z247⟩,⟨Z1062,(R Z4772 u76 76),Z1062,Z1062⟩,⟨(R u7 Z1990 7),(R Z5482 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2746,(R Z6922 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R (R Z4906 u84 84) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5685,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z2955 121),(R Z7118 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z689,(R Z4151 u84 84),Z689,Z689⟩,⟨Z1640,(R Z5132 u84 84),Z1640,Z1640⟩,⟨Z2443,Z5821,Z2443,Z2443⟩,⟨(R u126 Z3293 126),(R Z7354 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7691 u28 28),(R u65 Z26 65)⟩,⟨(R u26 Z884 26),Z4627,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1845,Z5291,Z1845,Z1845⟩,⟨Z2647,Z6430,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3753,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z4830 u76 76),Z1108,Z1108⟩,⟨Z2024,(R Z5504 u91 91),Z2024,Z2024⟩,⟨(R u62 Z2781 62),(R Z6982 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z484,(R (R Z3990 u76 76) u91 91),Z484,Z484⟩,⟨Z1361,Z4990,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5710 u102 102),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u57 Z3033 57),Z7150,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4227,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5153 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2488,Z5849,Z2488,Z2488⟩,⟨Z3333,(R Z7445 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R Z7749 u28 28),(R u1 Z42 1)⟩,⟨Z935,Z4679,Z935,Z935⟩,⟨Z1885,(R (R Z5432 u91 91) u102 102),Z1885,Z1885⟩,⟨Z2666,(R Z6562 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3789,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z4851 u76 76) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5603 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2848 u56 56),Z7026,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z547,(R (R (R Z4039 u56 56) u76 76) u120 120),Z547,Z547⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5043,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2336,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2336,Z2336⟩,⟨Z3119,(R Z7217 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z761,(R Z4347 u91 91),Z761,Z761⟩,⟨Z1718,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1718,Z1718⟩,⟨(R u57 Z2518 57),Z5871,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3645,Z7806,(R u4 Z160 4)⟩,⟨Z977,Z4730,Z977,Z977⟩,⟨Z1931,(R (R Z5457 u91 91) u102 102),Z1931,Z1931⟩,⟨Z2706,Z6888,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z4883 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z5647 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2877,Z7075,Z2877,Z2877⟩⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,⟨(R u93 Z1582 93),(R Z5071 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2409,Z5770,Z2409,Z2409⟩,⟨(R Z3233 u64 64),Z7270,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z800,Z4483,Z800,Z800⟩,⟨Z1754,Z5235,Z1754,Z1754⟩,⟨Z2567,Z6118,Z2567,Z2567⟩,⟨Z3443,Z7547,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7616,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4551 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5267 u102 102),Z1818,Z1818⟩,⟨Z2623,Z6370,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3708,Z269,Z269⟩,⟨Z1076,(R Z4778 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5487 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,(R Z6936 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4913 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5693,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z2962 121),(R Z7130 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4172 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1650,(R Z5137 u84 84),Z1650,Z1650⟩,⟨Z2454,(R (R Z5829 u56 56) u120 120),Z2454,Z2454⟩,⟨(R u126 Z3306 126),Z7375,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7705,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4640 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨Z2652,Z6486,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3758,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1115,Z1115⟩,⟨Z2041,(R Z5508 u91 91),Z2041,Z2041⟩,⟨(R u126 Z2803 126),(R Z6994 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4010 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),Z5000,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u121 Z3055 121),Z7156,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4240,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5168 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3351,(R Z7450 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R Z942 u3 3),Z4691,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1908,(R Z5441 u91 91),Z1908,Z1908⟩,⟨Z2674,Z6602,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z333 71),Z3805,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5611,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2862,Z7046,Z2862,Z2862⟩⟩,⟨⟨Z599,(R Z4047 u76 76),Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5051 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5745 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u62 Z3181 62),Z7241,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z772,(R (R (R Z4360 u56 56) u91 91) u120 120),Z772,Z772⟩,⟨Z1725,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1725,Z1725⟩,⟨(R u57 Z2525 57),Z5947,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3656,Z7818,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z986 4),(R Z4745 u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1940,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1940,Z1940⟩,⟨(R Z2716 u84 84),Z6892,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z369 71),Z3862,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1187,(R Z4888 u76 76),Z1187,Z1187⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5655 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z7082,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,(R (R Z4112 u56 56) u120 120),Z663,Z663⟩,⟨(R u93 Z1594 93),(R (R Z5096 u84 84) u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2426 u43 43),(R (R Z5776 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3245,Z7285,Z3245,Z3245⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4502 u56 56) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1761 u102 102),Z5241,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2584 u58 58),Z6182,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3512,Z7636,(R (R u1 Z18 1) u3 3)⟩,⟨Z864,Z4567,Z864,Z864⟩,⟨Z1824,Z5273,Z1824,Z1824⟩,⟨Z2637,Z6398,Z2637,Z2637⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨Z1088,(R (R (R Z4802 u76 76) u91 91) u102 102),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5494 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2766 u125 125),(R Z6961 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u26 Z450 26),Z3927,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4930,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2233 107),(R (R Z5699 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7135 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1654 u94 94),(R (R Z5144 u84 84) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5835 u56 56) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3319,Z7404,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7734 u28 28),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z4647,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1858 108),Z5301,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2658,Z6514,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R Z4841 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,Z5592,Z2052,Z2052⟩,⟨Z2825,Z7003,Z2825,Z2825⟩⟩,⟨⟨Z496,(R Z4019 u76 76),Z496,Z496⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5015,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2313,(R Z5727 u102 102),Z2313,Z2313⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7181,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4327 u91 91) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5174 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2499 108),Z5859,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7768 u28 28),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z4711 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5447 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2681,Z6650,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z4863 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5630,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2866,(R Z7058 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u93 Z628 93),Z4072,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1560,(R Z5061 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3202 126),(R Z7250 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z779,Z4439,Z779,Z779⟩,⟨Z1732,(R Z5212 u91 91),Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z6055,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,Z7826,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4750 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1948 u46 46),(R Z5466 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2722,Z6896,Z2722,Z2722⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R Z4893 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2166 108),(R Z5661 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2945 57),Z7090,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4130 u84 84) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5101 u84 84) u91 91),Z1614,Z1614⟩,⟨Z2430,(R (R Z5783 u56 56) u120 120),Z2430,Z2430⟩,⟨Z3255,Z7300,Z3255,Z3255⟩⟩,⟨⟨Z811,Z4507,Z811,Z811⟩,⟨Z1765,Z5251,Z1765,Z1765⟩,⟨Z2596,Z6215,Z2596,Z2596⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7668,(R u65 Z22 65)⟩,⟨(R u26 Z875 26),Z4582,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u4 Z1831 4),Z5286,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2643,(R Z6411 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R Z298 u102 102),Z3738,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1101 u30 30),(R (R Z4807 u76 76) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5499 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),(R Z6972 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u26 Z459 26),(R Z3976 u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4979,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5705 u56 56) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u57 Z3020 57),Z7143,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5149 u84 84),Z1659,Z1659⟩,⟨Z2484,(R (R Z5844 u56 56) u120 120),Z2484,Z2484⟩,⟨Z3325,Z7427,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,(R Z7743 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R (R Z4663 u56 56) u120 120),Z922,Z922⟩,⟨Z1873,Z5309,Z1873,Z1873⟩,⟨Z2662,(R Z6542 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3778,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨Z2074,(R Z5598 u102 102),Z2074,Z2074⟩,⟨Z2840,Z7017,Z2840,Z2840⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4030 u76 76),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u93 Z1484 93),Z5036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2320 u46 46),(R Z5734 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u108 Z3105 108),Z7200,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4338 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5179 u84 84),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3375,Z7469,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,Z7780,(R u4 Z155 4)⟩,⟨Z971,(R (R Z4723 u56 56) u120 120),Z971,Z971⟩,⟨Z1923,(R Z5452 u91 91),Z1923,Z1923⟩,⟨(R Z2691 u56 56),Z6884,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3833,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1169 71),(R Z4877 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5637,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2873 u120 120),Z7070,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u93 Z635 93),Z4083,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),(R Z5066 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2393 126),Z5764,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7256 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z788,Z4467,Z788,Z788⟩,⟨Z1741,(R Z5218 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2550 121),Z6074,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3427,(R Z7526 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3677,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z4762 u76 76) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2740,Z6910,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z4900 u76 76),Z1222,Z1222⟩,⟨(R u108 Z2177 108),Z5670,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2949 121),Z7100,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z682,(R (R Z4146 u84 84) u102 102),Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5125 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R (R Z5787 u56 56) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3260 u125 125),Z7326,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4527 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5256,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2607,(R Z6310 u28 28),Z2607,Z2607⟩,⟨Z3471,(R Z7592 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7605,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z5264 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,Z6358,Z2613,Z2613⟩⟩,⟨⟨Z263,Z3694,Z263,Z263⟩,⟨(R u93 Z1064 93),(R (R Z4773 u76 76) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1992 7),(R Z5484 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2748,Z6925,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4908 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5689,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 Z2956 121),Z7121,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z691,(R Z4152 u84 84),Z691,Z691⟩,⟨Z1641,(R Z5134 u84 84),Z1641,Z1641⟩,⟨(R u107 Z2444 107),Z5824,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R u126 Z3294 126),(R Z7357 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z887,Z4635,Z887,Z887⟩,⟨(R u108 Z1846 108),Z5292,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2648,Z6431,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z309 7),Z3754,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,(R Z4831 u76 76),Z1109,Z1109⟩,⟨Z2030,(R Z5505 u91 91),Z2030,Z2030⟩,⟨(R u62 Z2789 62),Z6985,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4002 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1362 u28 28),Z4995,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2279 108),(R Z5711 u102 102),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u121 Z3045 121),Z7152,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4231,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,(R (R Z5850 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3337,(R Z7446 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,(R Z7751 u28 28),(R u1 Z43 1)⟩,⟨(R Z938 u3 3),(R (R Z4683 u56 56) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1893,(R Z5435 u91 91),Z1893,Z1893⟩,⟨Z2668,(R Z6563 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3799,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z4853 u76 76) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2849 u56 56),Z7038,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5044 u56 56) u120 120),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2339,(R Z5741 u102 102),Z2339,Z2339⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7220,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z765,(R Z4350 u91 91),Z765,Z765⟩,⟨Z1720,(R Z5186 u84 84),Z1720,Z1720⟩,⟨(R u57 Z2521 57),(R (R Z5872 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3647,Z7809,(R u4 Z161 4)⟩,⟨(R u4 Z980 4),(R (R Z4733 u76 76) u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1934,(R (R Z5458 u91 91) u102 102),Z1934,Z1934⟩,⟨(R Z2713 u120 120),Z6889,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z4885 u76 76),Z1182,Z1182⟩,⟨Z2136,Z5648,Z2136,Z2136⟩,⟨(R u57 Z2938 57),Z7079,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z653,Z4096,Z653,Z653⟩,⟨(R u93 Z1583 93),(R Z5072 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2411,(R (R Z5771 u56 56) u120 120),Z2411,Z2411⟩,⟨(R Z3234 u64 64),Z7273,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z804,Z4486,Z804,Z804⟩,⟨Z1758,(R Z5236 u102 102),Z1758,Z1758⟩,⟨Z2576,(R Z6130 u28 28),Z2576,Z2576⟩,⟨Z3445,Z7550,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7625,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4558,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5269,Z1819,Z1819⟩,⟨Z2629,Z6374,Z2629,Z2629⟩⟩,⟨⟨Z270,Z3710,Z270,Z270⟩,⟨Z1077,(R Z4780 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5488 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z6939,Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z3895 u76 76),Z436,Z436⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4915 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5694,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z2963 121),(R Z7131 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4176 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1651,(R (R Z5138 u84 84) u102 102),Z1651,Z1651⟩,⟨Z2463,(R (R Z5832 u56 56) u120 120),Z2463,Z2463⟩,⟨(R Z3315 u120 120),Z7378,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7707,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4642,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1852 108),Z5297,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2655,(R Z6494 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3759,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1118,(R Z4837 u76 76),Z1118,Z1118⟩,⟨Z2043,(R Z5587 u102 102),Z2043,Z2043⟩,⟨(R u126 Z2807 126),(R Z6995 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4011 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1366 u28 28),(R Z5006 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,(R Z5715 u102 102),Z2295,Z2295⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7158,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4243 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,Z5856,Z2495,Z2495⟩,⟨Z3352,(R Z7451 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7760 u28 28),(R u65 Z68 65)⟩,⟨(R Z943 u3 3),(R (R Z4698 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1909,(R Z5442 u91 91),Z1909,Z1909⟩,⟨Z2675,Z6610,Z2675,Z2675⟩⟩,⟨⟨Z334,Z3806,Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z4857 u76 76) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R (R Z5614 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2863,Z7048,Z2863,Z2863⟩⟩,⟨⟨(R Z620 u29 29),(R Z4052 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1553,(R (R Z5054 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z5746 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7243,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z774,(R Z4362 u91 91),Z774,Z774⟩,⟨Z1726,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6030,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3661,Z7820,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u4 Z989 4),(R Z4746 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1943,(R (R Z5462 u91 91) u102 102),Z1943,Z1943⟩,⟨(R (R Z2717 u84 84) u120 120),Z6893,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z3863,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1193,(R Z4890 u76 76),Z1193,Z1193⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5657 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2942 57),Z7084,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4114,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1595 93),(R (R Z5098 u84 84) u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2427 u43 43),Z5777,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3246,Z7290,Z3246,Z3246⟩⟩,⟨⟨Z808,(R (R Z4503 u56 56) u120 120),Z808,Z808⟩,⟨Z1762,Z5243,Z1762,Z1762⟩,⟨(R Z2585 u58 58),(R Z6194 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3451,Z7581,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7647 u28 28),(R u65 Z19 65)⟩,⟨(R u26 Z866 26),Z4575,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u4 Z1825 4),(R (R Z5274 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6402,Z2639,Z2639⟩⟩,⟨⟨(R Z295 u102 102),Z3733,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1089,(R (R Z4803 u76 76) u91 91),Z1089,Z1089⟩,⟨(R u71 Z2013 71),(R Z5495 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2767 u125 125),Z6964,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u26 Z452 26),(R Z3931 u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4934 u56 56) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2234 107),(R (R Z5702 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z705,(R Z4188 u84 84),Z705,Z705⟩,⟨(R Z1655 u94 94),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5836 u56 56) u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3321,(R Z7413 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7736 u28 28),Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z4651,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1861 108),Z5302,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2659,Z6526,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z4842 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u56 56),Z5594,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2836,Z7009,Z2836,Z2836⟩⟩,⟨⟨Z499,(R Z4022 u76 76),Z499,Z499⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5017,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2316 u46 46),(R Z5728 u102 102),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7192 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4330 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R (R Z5860 u56 56) u120 120),Z2500,Z2500⟩,⟨Z3359,Z7463,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4712 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),(R Z5448 u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2682,Z6682,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z4864 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2868,Z7061,Z2868,Z2868⟩⟩,⟨⟨Z629,Z4075,Z629,Z629⟩,⟨Z1563,(R (R Z5062 u84 84) u102 102),Z1563,Z1563⟩,⟨(R u126 Z2384 126),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3204 126),(R Z7252 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z780,Z4442,Z780,Z780⟩,⟨Z1734,(R Z5214 u91 91),Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z6058,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3671,Z7830,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z4751 u76 76) u84 84),Z1046,Z1046⟩,⟨(R Z1949 u46 46),(R Z5467 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2729,Z6898,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,Z5664,Z2171,Z2171⟩,⟨(R u57 Z2946 57),Z7093,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4131 u84 84) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5117 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5784,Z2431,Z2431⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z814 1),Z4510,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5252,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2598,(R Z6254 u28 28),Z2598,Z2598⟩,⟨Z3458,(R Z7589 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7675,(R u65 Z23 65)⟩,⟨Z877,Z4586,Z877,Z877⟩,⟨(R u4 Z1834 4),Z5288,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2644,Z6414,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z302 7),Z3739,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R (R Z4809 u76 76) u91 91),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2772,Z6976,Z2772,Z2772⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z3978 u76 76) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4985,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5706 u56 56) u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u57 Z3022 57),Z7145,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4211 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5150 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),Z5845,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3326,(R Z7434 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3572,(R Z7745 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,Z4666,Z924,Z924⟩,⟨Z1874,(R (R Z5310 u56 56) u120 120),Z1874,Z1874⟩,⟨Z2663,(R Z6546 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3780,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z4847 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5600 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2842,Z7020,Z2842,Z2842⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4035 u76 76),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u93 Z1485 93),Z5038,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2325,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2325,Z2325⟩,⟨(R u108 Z3107 108),(R Z7205 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4339 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1713,Z1713⟩,⟨(R u57 Z2512 57),(R (R Z5867 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3376,Z7472,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7798,(R u4 Z157 4)⟩,⟨(R u4 Z973 4),(R (R Z4724 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,(R Z5453 u91 91),Z1925,Z1925⟩,⟨Z2694,Z6885,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z342 7),Z3835,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z4879 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5638,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2874 u120 120),Z7071,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u93 Z641 93),Z4084,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1578,(R Z5067 u84 84),Z1578,Z1578⟩,⟨Z2401,(R (R Z5765 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3211,Z7258,Z3211,Z3211⟩⟩,⟨⟨Z794,(R Z4470 u102 102),Z794,Z794⟩,⟨Z1746,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6079,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3689,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z4764 u76 76) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R Z5471 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2741,Z6911,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z5681,Z2187,Z2187⟩,⟨(R u121 Z2951 121),Z7102,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z683,(R (R Z4147 u84 84) u102 102),Z683,Z683⟩,⟨Z1637,(R (R Z5127 u84 84) u102 102),Z1637,Z1637⟩,⟨(R u107 Z2439 107),Z5788,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3261 u125 125),Z7337,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4530 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5257,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2608,(R Z6311 u28 28),Z2608,Z2608⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39477 ok39477)
