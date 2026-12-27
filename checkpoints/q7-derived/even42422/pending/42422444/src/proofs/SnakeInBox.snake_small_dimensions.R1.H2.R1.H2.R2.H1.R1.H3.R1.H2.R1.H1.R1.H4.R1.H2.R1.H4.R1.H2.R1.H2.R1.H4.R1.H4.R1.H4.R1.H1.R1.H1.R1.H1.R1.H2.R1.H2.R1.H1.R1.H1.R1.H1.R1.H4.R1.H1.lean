import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 1044931881713664038) (lf 57349)) (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 954863182198259764) (lf 15638077641) (lf 15638077641)) (node (lf 135805726957799) (lf 1103512762401538096) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 112163608428616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 981884782781349942) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 127555697967112) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 85770363502620) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 9150593979034708475980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583256) (lf 1044939576550342668) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 846763051944411276) (lf 864791188308672523) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 136347898544168) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 1103466580496564236) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 127555698114586) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3260741) (lf 828759099868315690) (lf 1597573)) (node (lf 1035927981531652258) (lf 14227767336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1117002666804314164) (lf 1663051) (lf 1663051)) (node (lf 16644907208) (lf 1103503968992739416) (lf 16644907208) (lf 16644907208))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317522141232) (lf 6051198665889813790732) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 116553870114856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 1035944469373681748) (lf 1826967) (lf 1826967)) (node (lf 1007725) (lf 127553281196052) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 105561572507659) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8043600165833586163756) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 936830094205911060) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 127554489204768) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 882809992917844030) (lf 4630683653)) (node (lf 11611234467) (lf 11543543852) (lf 11611234467) (lf 11611234467)) (node (lf 8634058123378647646346) (lf 119855223881780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 6051225685288554807304) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 1032292) (lf 35737416605713) (lf 35737416605713)) (node (lf 8265082710607389065360) (lf 105561572802624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 136347495235595) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222497946) (lf 105561572507688) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101272265) (lf 1053962168028708954) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 936849887495585812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2886000675) (lf 1008922871206674443) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 900814491930394668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961617) (lf 16443572256) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3440987) (lf 127558248497246) (lf 1122313)) (node (lf 90673421184014633310388236) (lf 1032244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 8265042165009354391606) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 1044925282630533128) (lf 893005) (lf 893005))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 900805692213329948) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 981894678385999944) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7453232280287582666764) (lf 2040053) (lf 2040053))) (node (node (lf 8043492070650799079562) (lf 94566456066059) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 116556688949288) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350171) (lf 9150639029324633423974) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 128649974808587) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695945) (lf 981879285223211052) (lf 1695945) (lf 1695945)) (node (lf 15504007331) (lf 101166210834470) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 1044939578160955428) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548869) (lf 3309887) (lf 936849888703545382) (lf 548869)) (node (lf 56628540153895) (lf 123155772080156) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012041) (lf 1053942375476805684) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 134705745215550) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 128656283091016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 9150593966940080570422) (lf 7449862223) (lf 7449862223)) (node (lf 131407344877774) (lf 7674728314962298044424) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 819211) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 864785690750451752) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 8634112166567665778764) (lf 1777875) (lf 1777875)) (node (lf 136905775456441) (lf 7969903243938975268876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414155484147122316) (lf 100062269456395) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197695665) (lf 918828887084269612) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 909804098797781004) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 792723697592205344) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3195211) (lf 999900283755282474) (lf 1335443)) (node (lf 26940786647049) (lf 15435874344) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 1117004865827602484) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173323) (lf 134706148212846) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 14630551642) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 8634031095177303195712) (lf 6510223437) (lf 6510223437)) (node (lf 958547) (lf 828743704692031500) (lf 958547) (lf 958547))) (node (node (lf 10182981059645083369476) (lf 85770362912779) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 126450682724392) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 8634112170965712289876) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 828752501322055700) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 1008916274136809479) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 9150404810258172526636) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 1103503964429336596) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 104465953177632) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 936856486981271620) (lf 11074084997)) (node (lf 15772016811) (lf 11543756844) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 123153758814260) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 738665108095631368) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 136355146301546) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229187940496) (lf 1053947874377547840) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 765688905285763084) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 94567328546860) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 1008916274136809512) (lf 1548461) (lf 1548461)) (node (lf 136904298930389) (lf 1117015860944076896) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 7674755343157132083220) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013838499) (lf 116556688949259) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9150503889449974857772) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942040) (lf 134702523777060) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300038) (lf 3162463) (lf 7969930296323065118788) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 12214632502) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 7822338321638029361206) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1044926382142177288) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 85771235328007) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7527091322972686172188) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8634112164368642523208) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 7674611223571009454092) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 112155286732807) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 123152013983784) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 16443572347) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7231862351899992031258) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 8456536075) (lf 55528894308389) (lf 55528894308389)) (node (lf 126457663258818) (lf 1008900882987483180) (lf 126457663258818) (lf 126457663258818)) (node (lf 59930162274341) (lf 936839990213214246) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 7969903257133114802212) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1071957877524906022) (lf 548875)) (node (lf 88859811120685952419553286) (lf 136349911810076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107668906181) (lf 954868679756480564) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 972885279906660420) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 123158993305676) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1116992771199893558) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 1044949471886704648) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 15704612970) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1008900880973791272) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054487) (lf 1053954471447314508) (lf 14967054487) (lf 14967054487)) (node (lf 136904835801273) (lf 1044953870201716748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846487) (lf 1116992772475125814) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231151792) (lf 94564711301164) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69825498701903) (lf 1103472078591655956) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 909817289648668704) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3375437) (lf 972878686393663536) (lf 1089541)) (node (lf 1400875) (lf 11543150636) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 116554944118836) (lf 129206375243971) (lf 129206375243971)) (node (lf 58830516477995) (lf 7231754255613330292744) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139275) (lf 3539313) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 14630764634) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 8634058116775067467840) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 116558702747794) (lf 112155286634507) (lf 116558702747794) (lf 116558702747794)) (node (lf 12685041819) (lf 1008906378532012072) (lf 12685041819) (lf 12685041819)) (node (lf 66526963769417) (lf 1117009264277127252) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 1044925283435839508) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293661) (lf 954875276826345483) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 8265006130714777223212) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 134705744887830) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 118759604551712) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 936859785516154954) (lf 13221601413)) (node (lf 26941055131685) (lf 13690830900) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8456536116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 936823494652723208) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 85765396955164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 9150503904843137646664) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 936825693675978764) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 954857684640038923) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12684992669) (lf 112156897542184) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1053965466563592288) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 6272586621870053474326) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1117012562409111563) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8486457131592242069548) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7674638258362913259556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13422895236) (lf 3342687) (lf 1044957172494745668) (lf 13422895236)) (node (lf 130303739125901) (lf 116561118134336) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 8265096208204882935862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833036972) (lf 828759097586614280) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11879456909) (lf 327691) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 918820092602056732) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 1117002667207360584) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 7674638245168773726220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 123151745187851) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 126450683117608) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 1103478674856214536) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 128651317035019) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 94566456524844) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076771388835266596) (lf 909820591472197674) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 1044953871812329508) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7969930279830390702118) (lf 77978150488493595035746308)) (node (lf 100067236438178) (lf 12214255656) (lf 100067236438178) (lf 100067236438178)) (node (lf 119311039013001) (lf 1116998268757737524) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080093896) (lf 1103500669920936016) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 13691240524) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 1053942376819408950) (lf 1827023) (lf 1827023)) (node (lf 7449747505) (lf 1071984263790706696) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 774704900767711243) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1116987273641295912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 9150566961834990714964) (lf 1827027) (lf 1827027)) (node (lf 9187586568371679461560) (lf 792714901499150356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228112411) (lf 981890277923356683) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 94566456131628) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 134702523645972) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 101166210138144) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7674728336952530599984) (lf 4630585349)) (node (lf 10994736874783114616842) (lf 112161729380396) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129207314768067) (lf 116556688949300) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288167125515646877738) (lf 6051198663690790535176) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (node (lf 35737416622121) (lf 15033417824) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724066449) (lf 8634085138372831739968) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 6711214091) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819194011) (lf 981890277923356712) (lf 12819194011) (lf 12819194011)) (node (lf 12691900407449987481672) (lf 1117012562409193562) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1153055660864929980) (lf 7674593213570546450452) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10625756967207516225552) (lf 1053954470104891403) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 8043681230626878980140) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 12348989472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293473) (lf 127557308121120) (lf 3293473) (lf 3293473)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 127557308973136) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 819252) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 128651317035060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742821) (lf 828752500516749320) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 85770363011100) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794259) (lf 9150539933640156676168) (lf 1794259) (lf 1794259)) (node (lf 991349) (lf 7674584201973245181964) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 94564711235595) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672799) (lf 1008922871206674472) (lf 69823216672799) (lf 69823216672799)) (node (lf 12765696389844703002650) (lf 126452293746788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3449251) (lf 1044925283570057238) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1053965465221333003) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 8265123224305089069100) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778806307) (lf 1103475378334548006) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 936849888569327652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3490145) (lf 1071984268622544976) (lf 106507)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 954863185017077814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 882806691161735176) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 1138740) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 954848891365916700) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 981896875664425036) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 936849886958714892) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 128652189450292) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1053968763756265512) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 1103512759717183496) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 7674611231267590848538) (lf 3162383) (lf 3162383))) (node (node (lf 94569074278532) (lf 94568469331996) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 1053936879261270060) (lf 14564270277) (lf 14564270277)) (node (lf 13208400242012121219110) (lf 1103496269726875696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90117) (lf 3211583) (lf 855785095410728998) (lf 90117)) (node (lf 56627600613411) (lf 112160655638556) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399305) (lf 981884780365135924) (lf 14027399305) (lf 14027399305)) (node (lf 16040927463) (lf 118759604838488) (lf 16040927463) (lf 16040927463))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 116561655005256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 1008906378800791606) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 1071957875511640072) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 8634112140179386712092) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1053954470105088076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161204) (lf 7674728317161321299980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 918834384642424843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744825) (lf 819749693805723692) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304989) (lf 1103473177566429196) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 1044942876024799258) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3342661) (lf 909828291207708714) (lf 1204363)) (node (lf 26940786663461) (lf 14630469672) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 109959619084340) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 134705745428568) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 918839883811356736) (lf 6510223439) (lf 6510223439)) (node (lf 202317387923504) (lf 6124985642184786214924) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 46732801122309) (lf 85768618082315) (lf 46732801122309) (lf 46732801122309)) (node (lf 136902151184567) (lf 119852807651368) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577716375) (lf 1053958868151599188) (lf 16577716375) (lf 16577716375)) (node (lf 208915397509228) (lf 1071938082556870676) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671579287) (lf 918844280247222279) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 8264961094718503436332) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1103496267847827476) (lf 15101321375) (lf 15101321375)) (node (lf 3326235) (lf 101166478606368) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 972881985465417790) (lf 4630814725)) (node (lf 129204227498147) (lf 126455380754476) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 123152013983796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 7231817306008113594376) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 128658296356966) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 9150620994035402981440) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 12282159251) (lf 8456044555) (lf 12282159251) (lf 12282159251)) (node (lf 103366039781530) (lf 918844280247222312) (lf 103366039781530) (lf 103366039781530)) (node (lf 16711950553) (lf 1117012562812010586) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902398014) (lf 127555698065428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422904355) (lf 116554944118795) (lf 3422904355) (lf 3422904355)) (node (lf 97926681115943860034904068) (lf 8265060173910305767468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345441489) (lf 1103473179177041956) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3473755) (lf 130857454469230) (lf 9740061023700435124228)) (node (lf 11068532859376786292748) (lf 116560447045686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 8633977046484216512566) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 8781388844198808289288) (lf 892973) (lf 892973))) (node (node (lf 2214731785) (lf 3473791) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 918820090991247388) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 9150593976835685220424) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 1044926382410612748) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 100059182432267) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 119853479051304) (lf 12953575599) (lf 12953575599)) (node (lf 121510733439131) (lf 1053968765098475622) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 738675003700281370) (lf 3211529) (lf 3211529))) (node (node (lf 24741763391493) (lf 128652189450340) (lf 24741763391493) (lf 24741763391493)) (node (lf 1892553) (lf 1008900881242652716) (lf 1892553) (lf 1892553)) (node (lf 15772442819) (lf 1103489671985922086) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 7674728330355460833316) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 972878685722574886) (lf 155655)) (node (lf 56628540203047) (lf 10469802012) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 1116992771199516724) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911075) (lf 127556100513854) (lf 16040911075) (lf 16040911075))) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1008906380545622070) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877742) (lf 1044942874816839688) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 1138788) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 900814488306286632) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352151) (lf 9150621000632472748108) (lf 14564352151) (lf 14564352151)) (node (lf 141303956185305) (lf 8191264172823892541452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990895282651824268) (lf 100064887078966) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 954857684640104492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8265136760400524181660) (lf 1103496267310956556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277077) (lf 101166075904032) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3244363) (lf 127555698245674) (lf 1597587)) (node (lf 1333091880732508196) (lf 15704342568) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416455883) (lf 112158642372660) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801099) (lf 5460866824533992112136) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 1007735) (lf 7010429357724455305228) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 94560953106443) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 128649974415400) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 1035944470984310868) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 7231862348601457147924) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 1008916274136809483) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 819749698637578284) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 134705744871444) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 107764488110112) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 972885284000301124) (lf 13221568645)) (node (lf 15771984035) (lf 12214255668) (lf 15771984035) (lf 15771984035)) (node (lf 42336231399437) (lf 126450683117620) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690250) (lf 747672307484590088) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302667) (lf 3219847) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 15704506474) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1116998269160849472) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 101164465258508) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 819749693805658123) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548445) (lf 109957874253864) (lf 1548445) (lf 1548445)) (node (lf 136903762026697) (lf 123153758847072) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248821441) (lf 7969930269934786052116) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235063971) (lf 1008926169741606923) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 918828890439909420) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1103486373316771876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408169) (lf 7969759141945038684196) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9664798852) (lf 3211615) (lf 8191291225207982391364) (lf 9664798852)) (node (lf 97318390292621) (lf 126456051843126) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 918834386253217846) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726093) (lf 828755799051681800) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 819740900799725596) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 1035937873914544200) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 7969759128750899150860) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 112155286732811) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 1035951066443415592) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 666607519896076296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 55528088969221) (lf 9329164388) (lf 55528088969221) (lf 55528088969221)) (node (lf 1646665) (lf 1035922479141126188) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 134705745018918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211569) (lf 7969930278730879074340) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 1044939578295173158) (lf 286739)) (node (lf 88859811120685952352403462) (lf 10470015004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 981890277923356724) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 134705745264708) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 3359083) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 13691027532) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 100064014663734) (lf 1695947) (lf 1695947)) (node (lf 1076488969238724782) (lf 8781587002582412951560) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 94564711235624) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 1117004866230616140) (lf 2023641) (lf 2023641)) (node (lf 9445854497302812360920) (lf 6051207677487115059220) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128799) (lf 100064014286859) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 1035922479140732972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69825498701855) (lf 1103475377126588436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 936838887815544864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3391821) (lf 127555698294832) (lf 872488965)) (node (lf 25841543503907) (lf 100067101294636) (lf 25841543503907) (lf 25841543503907)) (node (lf 129207314784459) (lf 1035944469373550644) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609034) (lf 7453115184498247565320) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 15033204832) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 9150566950839874437184) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007715) (lf 7969660049559096819724) (lf 1007715) (lf 1007715))) (node (node (lf 116558232961156) (lf 116553870016523) (lf 116558232961156) (lf 116558232961156)) (node (lf 12684976283) (lf 100062269456424) (lf 12684976283) (lf 12684976283)) (node (lf 1549291054346960968) (lf 1008926170010091610) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1941725) (lf 8781388850795878055956) (lf 1941725) (lf 1941725))) (node (node (lf 10625612834976808796176) (lf 981896874993221643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 864785693166534700) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 765696607303057434) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 122058139484192) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 972888582535184458) (lf 11074183301)) (node (lf 26941055131661) (lf 14227767348) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 1117019159478976564) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1071985919098699946) (lf 972852292208558088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 954848888546983964) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698586323) (lf 918844283602698312) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 6272631652368769122316) (lf 1728691) (lf 1728691))) (node (node (lf 10671595675) (lf 981879282806915079) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 1117004865827602472) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1117015861346893920) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 101165136347158) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 119855223881739) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965122) (lf 8634031084182186917932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6913040483) (lf 1103503965503078436) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13422952585) (lf 3375457) (lf 1044949476315889738) (lf 13422952585)) (node (lf 103915728511141) (lf 119859653066816) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 954863183272247350) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1138728) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 8486421093999130017820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486509076) (lf 954875277900152908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 1044931879968833548) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 6711312395) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 128649974808616) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 1103489669972656136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 7231871359099246788634) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 136347898544139) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 8634112148975479734316) (lf 48933703852041) (lf 48933703852041)) (node (lf 13134604257418382180388) (lf 134705745051690) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424565) (lf 8781623046772594769956) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8191291208715307974694) (lf 1138821)) (node (lf 126455515504802) (lf 12885426216) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107132035209) (lf 105561572507700) (lf 128107132035209) (lf 128107132035209)) (node (lf 16644907238) (lf 1103503968455868496) (lf 16644907238) (lf 16644907238))) (node (node (lf 112710479126669) (lf 3506539) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 1116992771602710582) (lf 1958095) (lf 1958095)) (node (lf 202317522370640) (lf 5534689831825006821388) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 29139004465171) (lf 918820090991050763) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 94566456066088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005335) (lf 1008922871475208276) (lf 14967005335) (lf 14967005335)) (node (lf 1040507) (lf 101165002129428) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 7379517379178834346028) (lf 1614019) (lf 1614019)) (node (lf 15101321435) (lf 1103486372243030036) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 882796790993436704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 7969876242132420296752) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 116559775957036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043708269824413548682) (lf 119853479051316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245347) (lf 6124985639985762959368) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (node (lf 4362477615) (lf 15435874404) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 1035933474257403968) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 1252017190627065862) (lf 126453166161960) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12013887643) (lf 1008911876090232872) (lf 12013887643) (lf 12013887643)) (node (lf 15101272277) (lf 119855223963738) (lf 15101272277) (lf 15101272277)) (node (lf 69826975096895) (lf 7674611227969055965204) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1335331) (lf 1117004865827602443) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 8265042159511796252716) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401054597152) (lf 134704133701664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326241) (lf 127557845057568) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3342681) (lf 1071971072872398928) (lf 73735)) (node (lf 59926403915789) (lf 15435874356) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531337228) (lf 136347898544180) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742797) (lf 7231862342004387381256) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 774704901304713244) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 954873080621727816) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 7969732107153134878732) (lf 958565) (lf 958565))) (node (node (lf 14698127515) (lf 1053936877918584839) (lf 14698127515) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 116554944118824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765696389844702937114) (lf 1117021358502264932) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 55528088969251) (lf 1053965467436007520) (lf 55528088969251) (lf 55528088969251)) (node (lf 954875284410613892) (lf 981879283478380588) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 1103478676869480486) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 972878685588357156) (lf 3326251) (lf 3326251)))) (node (node (node (lf 221195) (lf 3514795) (lf 1044957173836922968) (lf 221195)) (node (lf 103915460010125) (lf 128655746220096) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 981884781036519478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 909828288926007304) (lf 7449927759) (lf 7449927759))) (node (node (lf 936845489248239752) (lf 12885426183) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578662) (lf 1008892085149630492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 8634058123372137234508) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 972878683977744396) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 136347495333899) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 1117019159478976552) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853197) (lf 666609718516678668) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 8191120065332397817882) (lf 3211535) (lf 3211535))) (node (node (lf 11074289796) (lf 10469408796) (lf 11074289796) (lf 11074289796)) (node (lf 15638012101) (lf 1116987274044571692) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777123) (lf 1103500667773452336) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 7453250308979743342630) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 882806693175001126) (lf 155653)) (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 1008906378532012084) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 16443572408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 123158724870216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1044939576281907208) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 15033171975) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1035913684658733084) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 1117004865827799116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988264583256) (lf 7969876222341210996748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990895282651873428) (lf 981884780365135883) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744817) (lf 864785690750517292) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832804045) (lf 1103475376589717516) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 1044949473094664218) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3490121) (lf 936849888971980842) (lf 1335435)) (node (lf 22542605918217) (lf 15033172008) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 954875276826345524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 1103512765085892696) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 918839885556187200) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 6272559594774731063308) (lf 974965) (lf 974965))) (node (node (lf 10182836931262867980292) (lf 1053928081825431563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886417590) (lf 123151745187880) (lf 12886417590) (lf 12886417590)) (node (lf 2023575) (lf 1117009263874310228) (lf 2023575) (lf 2023575)) (node (lf 2105589) (lf 6125057704176870785044) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 954873077803057159) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 819749696892747820) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 936830094608564244) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 101166881308704) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 127556101013566) (lf 9463472261)) (node (lf 15772000427) (lf 128654404042796) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1053965465221333044) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 7453178234893030866952) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (node (lf 4362477609) (lf 136354877866086) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322190992) (lf 1035933475868033088) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 738667307118886924) (lf 2007251) (lf 2007251))) (node (node (lf 12282224791) (lf 94561490010119) (lf 12282224791) (lf 12282224791)) (node (lf 104465551409306) (lf 954873077803057192) (lf 104465551409306) (lf 104465551409306)) (node (lf 16711885001) (lf 1035951066443448416) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 1071957876316946452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 1053958868151468043) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 918828888695078956) (lf 112713432342723) (lf 112713432342723)) (node (lf 9445746397716005191888) (lf 1103478676735262756) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 1044926384021225508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 1044953873557159998) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 119858981978166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 9150485880549023481910) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 828753600028393480) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 954848888547082268) (lf 1499315) (lf 1499315)) (node (lf 48933972369429) (lf 1117002666804543560) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 105557411659787) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1117012562409111592) (lf 12953575583) (lf 12953575583)) (node (lf 121510733373595) (lf 1117019159881777254) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 765696601867157530) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 136347495727115) (lf 55528357437477) (lf 55528357437477)) (node (lf 1892547) (lf 8634085127377715462188) (lf 1892547) (lf 1892547)) (node (lf 15772442787) (lf 936839989810561062) (lf 15772442787) (lf 15772442787)) (node (lf 3506477) (lf 7969876235535350530084) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 999900283486847014) (lf 155659)) (node (lf 88858040197222780681601030) (lf 126454307012636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 100064014286900) (lf 128107132035269) (lf 128107132035269)) (node (lf 15504007335) (lf 1103496271069052996) (lf 15504007335) (lf 15504007335))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 13422805064) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 1035927976699265078) (lf 1712335) (lf 1712335)) (node (lf 1076488969238724782) (lf 7674755336560062316552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 15435874315) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 954857684640038952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 1035940072937799756) (lf 1827033) (lf 1827033)) (node (lf 141303956185273) (lf 8781559983183671934988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 1053942375476805643) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 981879282806980652) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1826911) (lf 134705744805900) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 855774093314916384) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3293515) (lf 909828291610361904) (lf 1597603)) (node (lf 1333091880732508168) (lf 16643981352) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206509478091) (lf 981901273039798324) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801067) (lf 630578716770140168) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 954868682575216704) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 3489988619) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 136347495333928) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 9150639019429028773972) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 7674584206371291693076) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 109957874253835) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 127553281941524) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 111063023042592) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 999906881764573252) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 12885426228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 128649974808628) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458690218) (lf 792708304429383688) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433739) (lf 3375485) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 16644030584) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 7822338331533634011208) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 882782497342226444) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 864785690750451723) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 954875276826345512) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930377) (lf 9150621011627589025888) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303889002688) (lf 1044949472692011028) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 11476983971) (lf 119853479051275) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 8043735273822407524396) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909264) (lf 1103489671851704356) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109960827576452) (lf 3277151) (lf 1044949475913236548) (lf 109960827576452)) (node (lf 130304007577771) (lf 128655075131446) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 9150503894947532996662) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 7453250292487068925960) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 819740902544556060) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623764) (lf 9150639012831959007304) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 8191120057635816423436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279039888305635348) (lf 116553870114827) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819292319) (lf 1053965465221333032) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 1103472077786349576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7674584209669826576410) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 1117021358502264843) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 1053936877919043628) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426148) (lf 1103512761730449446) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 8191291207615796346916) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 7674728331454972461094) (lf 548883)) (node (lf 100617059360931) (lf 11543085096) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595131529) (lf 105559827677236) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 1103512763743715396) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 86321394720901) (lf 3391851) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1035927978309894198) (lf 14966972619) (lf 14966972619)) (node (lf 7449976913) (lf 1044953869933281288) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161240211) (lf 1032203) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1035922479140667432) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 981901273710936148) (lf 1777815) (lf 1777815)) (node (lf 9445854497302812360888) (lf 828747003763834900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612447) (lf 918839882200645643) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620096901296) (lf 1053936877918650412) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12913153249393756454942) (lf 1103478675661520916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 127554354970656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1071957878195994672) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 105564659515436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129206509461699) (lf 1053958868151468084) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609002) (lf 7674476113383164837896) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 981890280339488832) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007699) (lf 8191020978444014092300) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 119852807553035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259563) (lf 100064014286888) (lf 12819259563) (lf 12819259563)) (node (lf 1549304248486494280) (lf 8634085152666482901082) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1941693) (lf 6494001592850987663380) (lf 1941693) (lf 1941693))) (node (node (lf 10625756950164884652048) (lf 1008918473160097803) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 9150449846254446313516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 909811795379175450) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 15570763808) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 127556906319946) (lf 13221666949)) (node (lf 59926672416811) (lf 14630469684) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 126452293746740) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 127552475889672) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 1008892084880736284) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 954873078876897352) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 7231862344203410636812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194837147) (lf 981879282806915083) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 112158642372648) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 1053968763756265572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 127553415413782) (lf 3260675) (lf 3260675))) (node (node (lf 15235113123) (lf 123152013983755) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 134705745002532) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 1044931881579446308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109960827576452) (lf 3408225) (lf 1044953874765119568) (lf 109960827576452)) (node (lf 97318390243469) (lf 123158187999296) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 8634031089679745056822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 7674638242969750470664) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456905) (lf 11543085067) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 954848889621086236) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 882806691430170636) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 128649974415367) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 136347495727144) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 1103496267042521096) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7453232287984164061210) (lf 3293453) (lf 3293453))) (node (node (lf 94569074278532) (lf 136348771008632) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039078920) (lf 9150620983040286703660) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892455) (lf 101166881923120) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 8781650068370359042084) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1044949473899970598) (lf 1204357)) (node (lf 126456052375714) (lf 13422362664) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906121) (lf 981894675969933364) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638249672) (lf 134705745363024) (lf 15638249672) (lf 15638249672))) (node (node (lf 112711552868493) (lf 3539307) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 8043681241621995257920) (lf 16040845519) (lf 16040845519)) (node (lf 202317522370608) (lf 5682263784414951669772) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 46732801122323) (lf 981870486713761803) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 100059182432296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 9150593983432754987092) (lf 1728663) (lf 1728663)) (node (lf 1007723) (lf 936830091722489876) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 105559827677195) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 7527091331768779194412) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 1103489670777962516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 909818389160312864) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 1044949474571059248) (lf 2483134469)) (node (lf 11745468587) (lf 119858310889516) (lf 11745468587) (lf 11745468587)) (node (lf 8634004080183119200394) (lf 1053962166686400564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900334283) (lf 6493920521460625080328) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 15704342628) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 1053947873035321408) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 6125012663782550487052) (lf 679987) (lf 679987))) (node (node (lf 1252030384766599174) (lf 128649974317067) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 104466222563498) (lf 105559827677224) (lf 104466222563498) (lf 104466222563498)) (node (lf 14564368585) (lf 9150621008329054142554) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 7674638249566820237332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2617548835) (lf 112158642372619) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 8633977040986658373676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 134704670638112) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 127558247759904) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3359067) (lf 127557845844056) (lf 188423)) (node (lf 11068262641749675245580) (lf 15704342580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 864791190724673590) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 7453223270889304653832) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 774704904525938716) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 8634058121173113978952) (lf 1728659) (lf 1728659)) (node (lf 958549) (lf 1044925282898968588) (lf 958549) (lf 958549))) (node (node (lf 14698143899) (lf 1053936877918584843) (lf 14698143899) (lf 14698143899)) (node (lf 96114251527134608588390430) (lf 1053958868151468072) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765696388194831515674) (lf 128651317035108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 972878684648833046) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 1117015860944044043) (lf 29140078338083) (lf 29140078338083)) (node (lf 954875284611965060) (lf 8634058105779951190060) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15772475619) (lf 101166210785318) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 127555698196516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 352267) (lf 3539297) (lf 1071984269159415896) (lf 352267)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 8634058111277509328950) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 936849886690279432) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1008892086894460956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 9150566957436944203852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 127555697999884) (lf 2023607) (lf 2023607))) (node (node (lf 103914386137229) (lf 136348770959412) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 1117021358502264872) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 7453277323980437848090) (lf 3244303) (lf 3244303))) (node (node (lf 94569074278532) (lf 100066027552796) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 900819985864507444) (lf 13490495625) (lf 13490495625)) (node (lf 15638257891) (lf 134705745100848) (lf 15638257891) (lf 15638257891)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 909828290939273254) (lf 286725)) (node (lf 56628003282983) (lf 119857237147676) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270217) (lf 100062269456436) (lf 14564270217) (lf 14564270217)) (node (lf 16577798375) (lf 15570763899) (lf 16577798375) (lf 16577798375))) (node (node (lf 1663115) (lf 3506533) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 13422592072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 8634085132875273601078) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7453367386077380771848) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 15033171979) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 819749693805658152) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054547) (lf 112158642569292) (lf 14967054547) (lf 14967054547)) (node (lf 206716307144792) (lf 7674755338759085572108) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 990895282651873420) (lf 1008906378532012043) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557171377) (lf 900814488306352172) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 1103478675124649996) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 747687700647411744) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3162443) (lf 972878685991010346) (lf 1597579)) (node (lf 26940786663433) (lf 819240) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 112156897542196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 134705745477726) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 14228111444) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 954868680830386240) (lf 5436448841) (lf 5436448841)) (node (lf 958563) (lf 6493920523659648335884) (lf 958563) (lf 958563))) (node (node (lf 10182981046450943836164) (lf 1116978477548142603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 6711312424) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060246) (lf 116556689080404) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105581) (lf 6493992585651732906004) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 954873077803057163) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 8633895976193365557292) (lf 1859779) (lf 1859779)) (node (lf 14967070879) (lf 1103500665894404116) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 127555160375328) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 909834889216999492) (lf 10000343173)) (node (lf 11745452195) (lf 136350985551916) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1117015860944044084) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 1044919785072312328) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (node (lf 3288670225) (lf 15436071014) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322158224) (lf 9150639008433912496192) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 747674506507845644) (lf 2007219) (lf 2007219))) (node (node (lf 100066162565266) (lf 94561490010123) (lf 100066162565266) (lf 100066162565266)) (node (lf 1581245) (lf 981894675969933352) (lf 1581245) (lf 1581245)) (node (lf 123709622493385) (lf 1053965465221365856) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081))) (node (node (lf 11476967587) (lf 1117009263874179083) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 8633995055385167888428) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714764496) (lf 792723702625468452) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 828755800930730020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 1044946177378304068) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 123157516910646) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323589) (lf 900819989488533558) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 7674593206973476683784) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 85768618278940) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 109959619313736) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 109955995041803) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 119855223881768) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066955) (lf 1117021358905032810) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 101165404782618) (lf 3260681) (lf 3260681))) (node (node (lf 29139809902597) (lf 136348770959460) (lf 29139809902597) (lf 29139809902597)) (node (lf 1892559) (lf 9150593961442522431532) (lf 1892559) (lf 1892559)) (node (lf 1053968771877191842) (lf 1103496269055787046) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522861) (lf 1044942876695887908) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 127555698212902) (lf 286731)) (node (lf 88859811084653856798556166) (lf 128653330300956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 900825483422728244) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1103500669115629636) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1053942375477182518) (lf 14966989007) (lf 14966989007)) (node (lf 131407344681134) (lf 1044946173351772168) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12013723795) (lf 15704342539) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 981879282806915112) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716441) (lf 9150639015030982262860) (lf 16577716441) (lf 16577716441)) (node (lf 141303956054201) (lf 1044949472155140108) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214846491) (lf 1116992771199516683) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231151800) (lf 1008900880973856812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825498701915) (lf 1103512759985618956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 882795691481792544) (lf 3162391) (lf 3162391)))) (node (node (node (lf 873787397950750852) (lf 3342667) (lf 936849889374634032) (lf 873787397950750852)) (node (lf 1333091880732491784) (lf 1032232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 1008922871206674484) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 3506545) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 981890278594658368) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 100059182333963) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 8456142888) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1053958869493825620) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 7969732111551181389844) (lf 2007261) (lf 2007261))) (node (node (lf 35736342749213) (lf 1053952271081603083) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505150531) (lf 8043645201829859950636) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 1103512760522489876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 114361557975072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 127556503666756) (lf 11074117765)) (node (lf 1417261) (lf 13422362676) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 136347495727156) (lf 59928820162629) (lf 59928820162629)) (node (lf 1071986469458493610) (lf 101164196823048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695883) (lf 3391869) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 774704900767809564) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 8265060189303468556360) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 909804095509102604) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 918828887084204043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 1008918473160097832) (lf 12953559197) (lf 12953559197)) (node (lf 1117015867454554312) (lf 9150639026026098540640) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1053962166686400523) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 954857685714108460) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430691536) (lf 1103496268921569316) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522857) (lf 7453277329477995986980) (lf 3522857) (lf 3522857)))) (node (node (node (lf 109960827576452) (lf 3318163) (lf 1044953873959813188) (lf 109960827576452)) (node (lf 95119232770189) (lf 12214845494) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8043735279319965663286) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7674611221371986198536) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 327687) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 7822320292945868685340) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974708232082422267924) (lf 1053952272424058952) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 7453277316283856453644) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635340) (lf 119852807651339) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 123153758814248) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 1103473177297993736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 1044925283838492698) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275589) (lf 1117021359777448042) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 1116987273641754668) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604253569890156580) (lf 1103478677137915946) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309873) (lf 1044949473765752868) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 7969876236634862157862) (lf 548899)) (node (lf 127005875298467) (lf 426024) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668971721) (lf 1053947873035026484) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 134705745313866) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787525) (lf 3441003) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 136353133035596) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9150639002936354357302) (lf 16040714443) (lf 16040714443)) (node (lf 7449976881) (lf 1044957168468213768) (lf 7449976881) (lf 7449976881))) (node (node (lf 7748434236364146507923) (lf 85764591550475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1053936877918584872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667223) (lf 8634058127770183745620) (lf 16577667223) (lf 16577667223)) (node (lf 9445854497302812229816) (lf 738671705165398036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2080595991) (lf 954868679756480523) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1116987273641361452) (lf 1597507) (lf 1597507)) (node (lf 12913288357932668928030) (lf 792714906532446228) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 792724797103849504) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 1044939578966261808) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 1117009263874179124) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261412394) (lf 1044912088490803208) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385035) (lf 3424627) (lf 385035) (lf 385035)) (node (lf 35737416622125) (lf 136354475212896) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 1008911876358930496) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007667) (lf 1044916486805815308) (lf 1007667) (lf 1007667))) (node (node (lf 116558702747780) (lf 123151745089547) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819259547) (lf 954868679756480552) (lf 12819259547) (lf 12819259547)) (node (lf 1549304248956297288) (lf 1053962166686482522) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1810621) (lf 828753600833699860) (lf 1810621) (lf 1810621))) (node (node (lf 87046201075363972919820304) (lf 112156897542155) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 864785694911365164) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 134705744920602) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 936856480001851424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 972891881070067792) (lf 13221798021)) (node (lf 24741897609229) (lf 15033172020) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 1117021358502264884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893035) (lf 6493992579054663139336) (lf 893035) (lf 893035))) (node (node (lf 927837191354318986) (lf 3506557) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105564995960976) (lf 85768618180636) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 8634031099575349706824) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7453223273088327909388) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 1008900880973791243) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672815) (lf 981901273039798312) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765696389844703002698) (lf 1117019159478976612) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 123154631262304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 954857687458938924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778806339) (lf 1103512761596231716) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 882806693040783396) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3440993) (lf 1044957173300052048) (lf 1138699)) (node (lf 130304007577765) (lf 12885721152) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 9150539923744552026166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 1044931879700398088) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940553) (lf 11543863340) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 954875279644983372) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 909828289194442764) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 128649974415371) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 8456536104) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 134705744773128) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7231889373497756303386) (lf 3326221) (lf 3326221))) (node (node (lf 11544076450) (lf 10469310492) (lf 11544076450) (lf 11544076450)) (node (lf 14027399365) (lf 9150638997438796218412) (lf 14027399365) (lf 14027399365)) (node (lf 1612353545167495266) (lf 1103489672657010736) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3506485) (lf 1071984265669754916) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1071984265803972646) (lf 1335429)) (node (lf 126456052433063) (lf 13690830888) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443753096) (lf 1053952271081603124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093896) (lf 127557308473424) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 14227898452) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 666609712812425228) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 29139004465157) (lf 1008892084880637959) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 105557411659816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 1008922873220038740) (lf 2023647) (lf 2023647)) (node (lf 1007707) (lf 972858889278324756) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 1053947873035026443) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 7822239236948668891180) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 1103492969312894996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 936839987327189024) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 1044953872617635888) (lf 4630618117)) (node (lf 129204361732267) (lf 123156845821996) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 1117012562409111604) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900334251) (lf 7674512142180183867400) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (node (lf 3288703017) (lf 16643981412) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322191048) (lf 1116998268758032448) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 6272586616372495335436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252030385236402182) (lf 128652189450280) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 104466222563482) (lf 1116998268757737512) (lf 104466222563482) (lf 104466222563482)) (node (lf 16711885013) (lf 9150639022727563657306) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 882806691967041556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 9150485875051465343020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 134705073340448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 130857453862944) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3391835) (lf 1071975470918910040) (lf 319495)) (node (lf 11068532859376786292772) (lf 16643981364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323595) (lf 864791192469504054) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 7674584199774221926408) (lf 893029) (lf 893029))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 774704906270769180) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 9150566955237920948296) (lf 14698569923) (lf 14698569923)) (node (lf 958517) (lf 828753600296828940) (lf 958517) (lf 958517))) (node (node (lf 14698111123) (lf 1116987273641295883) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719070564040734) (lf 1117009263874179112) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 104576584825607806998102042) (lf 136347898544228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 127555698081814) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275619) (lf 123153758814219) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646787) (lf 9150566939844758159404) (lf 1646787) (lf 1646787)) (node (lf 15504007363) (lf 134702523793446) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 7674701308757696561188) (lf 3391789) (lf 3391789)))) (node (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 12885934144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 9150566945342316298294) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 972878683709308936) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 13690830859) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1053928081826021404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 1008918473428697164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 7453340366678639755276) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 8456142859) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 128651317035048) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305045) (lf 666609718919331852) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687))) (node (node (lf 11544076420) (lf 105563585773596) (lf 11544076420) (lf 11544076420)) (node (lf 14564335817) (lf 918834384642424884) (lf 14564335817) (lf 14564335817)) (node (lf 128108608643239) (lf 127555160989744) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522871) (lf 7674638259462424887334) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe15180d6a3fb0fbc25751fb80d247e68cc81b8a3ef032406a82d48f930be43e451f58c56427a8f9c087091603e406b51f1806602428f7c0c905ad1f563b287d48efb1df406051ed89361a4a8f5c2b30d1d47a6156868e8efb1df43b280668f071e0c06045998e7a16628f3c24f05a904ee02d813aa3cb031406882d4a3c71d9442051e18c12086a8efc77901814776202852683ff07fc10748b591a222d435f51db80b6089401b8062a3b31d943f6518181c6089c14787c8a2bf0dc416b47c980b6460443787c9041a004c003915ea303016c3b4879723011d4e3a98210a3af016c09f48079142201a8b4c0c122d206e28eac0c501a20b5a8e9c7930f3d45be00c80c122de1d3a3ecc86f0fb1207e45c881ea3a3071c14251cf87220cba8c4d18901814736027826f2397071c0fa477b8ef603028e4c0f105a1471e0b181b2a38b016c06d808d00ca470e3b28770846b01f411a51ad8db246b28e0c7930f6946fe02981faa2eb014c8ba51bd908a202c3bb47758fb221bc3ba5191810203c413a9190a37722fc40851b9809601c2507ca5d1546048450751b7854608628dac70323671c8c45e88d1119d46c63fa87cd915a1f328d7c2a3229146b63738702a35700a400e81faa353237c42fc8d110bd469e20084c2a34b0b141ba48bf918222fa3c0c781018121264688848a34703d48be51a189221a3a46dc8dd11b644b23c3c78711961d8a8cfc49101ad467624e85a8a2a306a48a8468180be1dfc3e380c10d02084a3e8c8c90fa143de02490f6a337011489f47c591721f128ccc7b50ecb22e43b2519780ba04ea0a0c05d02811dbe465876ea13f1afc391909f11651d0e3af8742a32b1b643af912ca327422c43f5191809e029a8c1c07d00be07048c182370f86463e46587d28ea71d4c3e2518d80be460a8c5c18f02ce030404791898ef223243b651878cee2c128c2c77d0181460e0e0820ea303018c0028138a2ff012486347eb91961faa8bec04700d51fbe043848b01ad1d5e3ab80c08f2722e43c9478f8cee28ba3abc7930ea722e43be414181821df43a98793028107ae3ab87ee83cf23243c741e383c607ac0f38b90a2cf01748b3517b80ba00dc071915b80c6452e060914b0ec11e8645087a08f83456c3e05179832e04e28bbc2af063945d60e281faa2e723243e0479d91961e728b8c0c10f3a45be465877aa2db1ec40da516b81d206cc0609169a2961ec28b3c10322cb03043be87530f2604ea8b1c0ef00d5458608281468f2b1e5445087c6a2bf04e4031915d8f1e456e4648760a2b31ecc8abc8cb0f0d435604390d4a2ab1d5c3e4515391be22564688894a2a30c1c0a3514f81e20b520ffc7c901821d5c3c041f783ee007c0ff4413882601c28a6c1c104191fa616580c10fd2452e4648778a293071410c5147855e45160e2821a91571a743adc75b1155450e3738741211b42343805141804200b40fa50b3809642ca89fc0ef00dd1d7e46d875f119b2334391513d81ea0b52847c6e7211d44ee1f484990a4d44e629884ab09911ffe37183cb0b0a13f23aec75d0ffd44de371853f0e2d44d60e781d10da944ce1a79108a2631b842a586170e2544be04d847aa25b1b9c88c512b917a1fc646887f08eb322fc3ac881106e944a615a8374a23b1c8c2dc911d119d449e37b86e10e920c8c38b5125902a0dda891d0d7005d448637787428ff723743fd511f8b6a212488ec8d110e9446e0d88376a2331c6c3a150d985e21fce39190d90fe522de45b86be90972304425485d90ba23743d241f980a607e288bc847222b237442e5113867e0d04175824ca223443436a510f91821fca886c0290056179a884c5892211442e0ea82ad0499442604d8186a14b1b0c8525107869e1ce2882c2a90499440e335857b086611c2880c71b0e7e21de34d88db11ba2292264c7010b6a22fc4608876897f12fc06484c8a0771bbc1aa82fa9e0b3c1412c903aa1ff07240e38342a1fb0cfc1a18085038e0aac12650fb8a42146408b50f981ea01aa87bc41d00e116fe1d185bea1eb021c24983a3088543ce097802903f543c63a38620a1df0d241a150ed818a03242d450eb8dea1c62400c8c9100143a61a68738a1cf1be41f450e591421e52871c3e90c0f17f430386d4a1c3033c01750df8cbe437636d85f321b71c8c44190d99182234a86bc1c903961b5286ac4950885434e37a8712a1a3127406b50cf8b0211da866c6c90d9e149a865c6f30e3121a64648868a193160423d50c7883601ba862c48f098d430e310861d0de61b52860c0f500dd42fe15386908b7f021c249843a8b7b16fc2de8738a17b123c26380c50b5142ee29386f9217142c6043839d216142e624683f7216f0e6c1f450af891a42ba85ac48d08060fa2859c0f7081e01b2858c45d091610ea857c403098d42b63918375119e234440750ab8cde1b14854c58906a21ce2853c6c5214b0d3c851c5890e714286391885d213f2374466509d8db21c0c2f6909b917a22064688880a1331c7c334909784be425639187e3115a2352849c66f0b021ce2848c611044112d625a84bd01ad423e3818741211b22ec845c8dd11b5422608a81608e0b1b64375870489af135426b802ea10f198c16186a2844307341548220a10b198422950838586198c12f5081841208aa380c6d90e0141fe25384ab1a01) (ReplayFast.packedGroup 6 0x4b1e152838125714b1624683e8a58704cc2c38186a583134427e52bf837a476c95ec7c104194aee203806ea57303e416b52b787f60fa295ac48110f54ace0d480d6a56300a409752af870e1ce2956c03307de114403292aba386023a954c27503ed4a9e0d58146a54b19ac328516d83ce45b294cc36f06964a62168c2a705a14a8e15382d4a5430a648c2529f8aa2054294ec5850e714a6e1b7929985ca0d0a94bc381054a0b5a94ac36501ad4a4e15281ad24014a460d690d0a51f1a44347928d8bba1942945c53d09a21ffa944c66d050d48e60d49238a50f06d404792858ede1eca941c49d24b1434615990d0a5031e243b8527fa3c612ba93ed199036949ee01980db232949e60198062a4ef1144047524f86e2493a863c0f7218d49d620a8070a4e7161427f51fb80aa47ea938c4f907b149be0f38282a4db00b40fd526b85de1fc44078374a4d316cc0da446ba1ae07ea13ec48d098109ee13e827b0e7105fe079817f08d602a2933c383065d49961c18738a4c70e6c1ea5261805a0f5a92fc3f300d147062d781b52382465a92ec87b22d9496e2748126a4b30acc3485257a32e474c0a7525589f20f72929c06724a31f048a650b7893642da927c2f7064949363368280a2c306a48b04283832e040c8cb427f85061cd413f524b8cbe2262924c39b07f60f62923c83d095d49168729196a48719ac39c5241a1b617c291fc08d24761dc291ec76500d148ee3b28062a3fb03cc23480aaa3f713e48f8c39b07b1477e01481fca38b19b41425195811a1dd411b518b8f26465a3eac7d500cd4626391881706ed0e7e1d0839f0da911be027827d08de02aa8c1c06322ba45e28c0c2b306dd45ee3af873ea287234c43c85b4a24320e446950f38f8e439409c50eb8dfa0c82403c6fd06310c7e3c98138862f0c5c366831e8faf1f5c403835aa1a7016c8fd508f80f246220ffc05f03fd1d4e02f87528e871c6c3a14681853a1a02842c0dd231523760c8917a91b3039c8fe45998912166246bc71b2329235603c91c491a31c6c84748cf8dc243aa465c05321e504ee0c8813a919306448c048c180f247c245cc295230522de38d9142915b1c6c890406780b6019a031c05b00c5019602d806480d3016c03446378e3a18da31cc71d0c7118d638e86348c671c74319455f8e3e157a2adc71f0ab5155e38f85568bdf1b6c2f745f18db617c20a6c07b0299083602f820c812301e4048423780fa08da0a7c07b029d054603d8150811b01e4046442780fe109a109c05f0425083e02f820e8423017c108413d80ba04f209fc05d027d04e602e8138884b01fc212408f80f2023a049c0790125228e254908485e71b7c17942f18dbe0bc217ac6df05e913be36e84ee89e71b7427944f18dba13c2276c6dd09d90bbe36f82ee847701f411d47038db21c0a39fc71b0e7d157638f855c8ab31c7c2ac47078db21c1a275c6dd09d51d0638d87408e8b1c6c3a2423980fa08e22f9c6db0be517ae36d85ea8bdb1b6c2f648a18dc2434a44fc8c1116d223e460888e8ffb23043fe48839182220a44cc8d1119d20ce46888328fbf23443ef47a791a21e9a3a8c8b90ea1215e45c88568f1322e43c4487b9192477a413c8c9113d20664648826902f206440b47f990321fe23f3c8190fcd1f3e40c87ce8f5f20643d7487990f621e2432c87b10c9213e43d884e907321ec41c482590f620923d6c87b0f59224e4568898912322b44484837915a20da442c8ad11091afe46e86be91172374449487191ba222a405c80b10e1216e405885a908b202c42248239016208a437c86f11451efe43787be90db22844364859914221623dbc8a10f6d1d3e465874e903b232c40e47bd91961ef2391c8d90e45234e46b8722919f233c39148b391aa1c8a3aac8d30e451afe45986be80331d5400c47518ea200623a7c74f0031453602f914ca2f3040c02e9178a46b063c91a51318de644c289bc6f5226d442e042910aa20b021488250cb8dc2432a857c0f7215d10ee043843a815f020405740ab810202aa21ec087087911060438440849b021412647138dc21c4a27fc6e309fd02a604080a8814f020405340ad810202b2282c6e30a091406371850089fb1b8c27e45038dc6140a38ac6e10e291c6637087188e2f1b8438b5089810642220b0c08302c1430602490c0a2ff03dc8bf52398566467a91bd0d703f948d603d810102ca05328fdc5b307e647ea919c5e3005d48c63a687388fc71fd40c1c8ad0fc506060c18737030148be3378280a1a7151486947eb852203a41b982ca8fa71fac3e950938e960d34849522d818e1a42915c5a9101313642ba439390de20221c5c3930e560e2a417c80b105d1e6e464879aa45301e406f8259007a0232913c287244b03c416b522383d242723bfc02d07b50306060877f114221b42ca50f9809243e2910c6ef213d487e1568692a43b0124037521b880601ba90cc77f018101b62a0806ca42f1024037521581f2484e24680d6a40303e49005211803e01aa8c4d189012101d60258074a2c701148b1520f854e0b5a3c5c8a10f1548361b981b2a41722c440c881706f5482622284c2a40f47040dc47538ea603028a6c2952299481607c92029053232c4145203810a0a8406b443f810e10fa3bcc05b01821de4464876100ce001c0ff5201891e035a221c0870885)) (q (ReplayFast.packedGroup 6 0xbcc3fa87f7110a213c2f686b909d9139e35c84e70be1529e45386a2a94b10cc23c54a39072221aa50c8b3106e116a9b8d10f11064dc4178549f8b1e155aa4ed1211145526e1a8866f014a0a12a4cc66703ca0af4133528d810e02149465497856a1a72a4acff9200e18bc8085493910622a2a48c209201d523e379948d8e921c52a45c7552913443c177548783ca17caa42c087010a193c06780cd010e02149475483894e1a6aa40c545286151fe04380830afa15caa3ec543286151ee25b85cea8f3422c3a0546f810e0204013801b0cd651baa3bc84f09d551d60998188a8e7162423b54718d22194a78acf1b1e2a059c754546f88f211dc25b83d8a8db0f2c263546b85e21fe44638700a8d30204042944504fd519e2a384fca8cb22143fa546385ba0bc2a2cc34f0102020ca2c5461823206229b5c57f26d5517e36c91b4a8bb17542f6545b8a76173aa2cc583030d515e26684eca8ab021c04185792899514e276945185e2513e3fc8850a5870204011801b01064b0c0c0544d89a615d2a25c2d704fd17ee2fd86d4a89322cc3ad869a915722ac4595447916622142f55445803600940fd5443a64a18d234fc8b30eb61a7a4f1c65f0cae278aa20c66111a5509e3fc9426a87f131c23b543d8b1e1562a1dc08701062022a1cc03300ca470c46054378102020ca1ac7330e6a061aa19c0230196051aa18c6f50e2d50be3ad88b2a6874d0c3aa542da70213aaa15c71f113150a644088990d6617b2a13c8c70e05509615481cd0435508e8ae8138a8430a8c8a24b4596b62d341da8b4483a7074c0ea86d4a83f1b540ea8342a83b01f41468780a83703e426252b787364adaa0cc43d088615ec998541780fe121443d45978b5a165aa0ac0f104d602aaa09c6ed0e81504615082d4a81f1234261540d8cbe4eaa46dc8db1175502e1db90dca81313342ac54078be6501684d8702a807136c28f83a70da950062ea85f0a7ff4f7c06b808306854ff622484471d594fee8d98704a7f30b0c85653f78d3a4fd63ad88c2a7e7194c335843aa7e314dc9f7c85b0ed54fb63a386f50a860c9438b53eb8066112404753e98aaa10923bac2530ee94f9e02981328eeb02343ba8234a7cb18bc21353e3a38602329f0c87911a5496e020925aa7bf021415580d6a7bb43d42df93db8cd619329ecc4e90a651e1e1f884e90f0e01929ebc0ff02063a729eac2a506dd1e1e3c38126a2cb01748b253d380ae07ea9e8c0ff02d24f3e0cb918b0f3e05329e6c057005d4f2e0df825704694f262ef86fb0da94f1e06480c70d1d4f16167834d0cde027414247d3851a0b2c3e98234a7870a340df8251046d4f0606a80c90436007c037539189264e423abc1910eae04fa9dfc635277b0d4c118833ca77721944728863112619dc31993b98d5a1cfa9dbc53b0a820f5216cc0f101550b4e16c80c705a520468878810a76b0d84172833ca7671624052818aa75b4eb41ca53b1893a42fa9d7c6790d394eb694985cea757174c2f653a98bf221c6438887ea74f1d2439c41378afe13f2098c137003a04c29d2c6770e814e8e1d68458a743197c466539f89a61ffa9cec2ab06dd4e6e2ce843ca733134c27e53978a7e4dda9cac6dd11654e4e07984c4a7230e8c1f4538f8c3a1c4a9c4c3b527114e364418896a7170bcc35d85f0a713129c98b934d08a90f7636f88b287a70f4c01083dca70f22cc3ad86a2a70b03cc055538385ba1fe41775381909e234a9bfc74726fb166c2e4537b906e11629bcc58f0b6d4dde2bc84d309fd4dd645e9340a6e7196498b53718d7617aa9b7c849110217ac35c84eaa6db0ee422c536b89a214ec27f53538cae4d4a9b4c4d30a054d9e03c807d26554d963308754a6c71984988536182b6062231bc65d119a222c31b535f8dfa0c6a9aec4d10a010bf616e835505f94d6e45988930c714d6626884fea6af10cc96d5355848a43ba9a9c6770c6d4d461a9833ea69f15ec219856ea69715f49a5534d911620c29a5c15b0ae14d262c7855aa68f01ec03f9307099a4d164309343909613b29a0c6e70e014cfe45e8700a67b12a499dc66108ad4ce61d685eaa66f04b4281533589a615ba999c15b266313642b8532f86921ce28ddd1bb06ed4cb629d85c8a6570b0c1315329824205c2993c83b0fce0992992c89311654c8e122864ca6431c8c3558700a63f4454983531d848a0cf298dc83710c54c660e3824ca62301fc03c9310a62f01fc03e9308a62b22fc44b5313a3661c02988c4a908ad4c3e03d8079261b06c40b7530b90c222fc38053098baa18e2983c4cd0ab94c1641b87aaa60701fc243887aa60302040c352ff8e6a1cdc23852fd8af615d2942c1b3250a023297dc05101514be621f8443073a4322778c0e701b6039477852f783ce1db297ac16b01194bce148837306b54bc62ee864aa5df0a441b9878107260d6a976c0df089600fc04852eb81be112c01f908ea5d3160c0c552e7808a02a2972c5a509b215ba971c66f08f115a62b490888b9b032406392590bba1a3a2e3c5cd0e52171a970c2a505a94b7e0d18146a5bb067417c8138a5b713642bb859b0add465614a81c123294b66070803f08a2024296bc2d501aa130a96ac41900e54b4e07c82d4a5a300dc03352338bca48ca307c60b0c1e1b52967c5e70da94b362c38738a5970e9c964c3a50da9) (q (ReplayFast.packedGroup 6 0x22c624f88b10e661c9caed55dd928e0afc49655db8b3615042e248b192e625bc32a871f0db6234caed896b2bba25c4399865500fe01e441c886511621162aedd5dd12e225bcaed896d0a8e1ccc393865500f601fc33587ff096e25cc4bb84cb0b8a4c5c2c6889b10ca157aaedc65500f601fc98388631126576c03d807f260e218c41b865500f211641dc8972abbb25bc03d807f2bba218c9a4897eabbb195441b88932622576e4b5866b12e64c5c4bb48af907222ba458c07b00fe0eb41dc896d0a8e578c27e42618e4e1954496826112f6576c4bb866d0cd622c44a3897312d61f840f28883275617ccaf0890cabb725fc33b95db2bba251aaf1c4cb09a615744b755e1876a0ee44b3913112d90986130892c9163195403c807d2bc90986af0865500f601fc03c807d2bc625fc9a989770cda19ac4a3897312d6079413087e10fba1f9c45f8883222a22c438094870bda1a8c29483ad07721ae4254855d12da25c44b795e789a604daaf2c66d128e25cc0f28260abc71b9c4bf55e1912e22fc8d6897eabbf22743f38262abbb195403f807900fa098c3ee888b26a625faaedc6550cda25cc4bb9317112a229c34e55d983ca199c9d555d78546087aaeac4e90251574e0148345067a44d41a584d902c15746082801d0056573e1ec953f07ad5736180821cab97071410e55c98cbe17aa9f9d3f30c99571e8ae8064ab8b03cc05655c384a21faaae0c497055a191c34655bf893a56f60d685a8a9bf0704a6f55bb80a604d2adcd05520c618bc81555b787725002677c6570cc2197c6814ceb81f2171a674cce919d619d46774ce98cf219dc6744b4387720edc5a14adb80662b6aadac65f0be656cea49869ca1a303bc86855b18f2a04fa89fc045083644faad7c1bd05360832973c0ef25cd56b613491caab57134c2b855a981c2120c84755a78daa0e7caa3c5e1005d4236373908d0e7d48fe1cc84470849441630194f895cf191ca0c4add839a441256dc0db247d2b5e24a954695a304348a84acf8cd6178c218864a8d171a2c5678adb03d22b72567c1e103ca2b9a345cacf15ae07b456846898d12035434555a5848a0a0217dc6790e8223843fe888f05f61aec2fc53a98ba6503433c93a8ab471b2436186cf226a0a8c10d51d3a3a605428b7c07b0206065c8b7551381ea544aad0c6650bd5567e37485d329961c0aacec589031556260b59588ab3716142815599899a13aaacbc65f0d3555660de9558ab2b04649b553e1a7c216ea2e1c56b02c117062e085c2ab270644ac945c38b861ce2a0ec2350fb25072942c0dd25093b8603c807f1dc1564e07491648d971b2c3698320ab230644ac7c0ff232d56360cf9196ab174ddc1ea558984b20232ac3c2c306f5561632f8722ab0715ec23b518b81fe462aac0c16b01ba023aabfc58726b155f63c4879ea50300ec06e9280aaf716142688502aaf34fd434d557785ee04faabac2f9119149f693e8062aae70964048557191861c1aab7c59510161e62957c389255d55b64058594aad706f410645f78cf217daab4c67906aa504aab3c34b02c155963fc82f4aac71c0c895d12b05e1558643d91650ec20014031555f838207faaaec66703da0bd4aadd4650be5463614a918ca57f089495f48db91b646b2aacc2232a19555e2688136aaab06440dc5553a84e518a746ce8d089638d2aa8c15b05ca0cfaaa7c5852581553635882f0aa9722f43f89462aa93175432c85ec9cef39dc73455478ad616a2842c07b210955162e985eaaa870a6c3e455418fe20bd2a9fc58526b14a060b59280aa7b079c09c553b8dce1cfaa9cc4330c9554de33780a508f5459e0cb9166aa6b22f4a99c7f105dd54c60f686670be54a060479281024d54761a5951ca90f199ca43548d8dee0c8ca46526b85ba49aaa97c2c506f554b63b388590a6954aea069529a8ca0bbaa93c81d077954963a49430a1e743cc10948738dda16d4439908b2a4719e439f552186aa22b4a8fc375102e239a73bc2231ced4ece1a893b2aa3b15f40ad8184aa371fc4178551981fe4592a8bc57d0e71545611382251f99544e20e8072aa2301ac00f8218a5e7064c979550fa2ba04faa86c28f03fd542e089810903095426172950786920cfaa82c57d0315540e0de829d041d5406099812f29ff161c27e44138096104aa7ec47f088e10941de881f105553ee87083e8a9f3126c1f454f78c124512a7ac0c9018e1a4aa79c46329e30e7421d54ef8526037c8c254eda26a0862851c34b214553ae2aa81508eeb0a343ba54e980ba067c3c054e789b60eac36a54e5803e04baa71c0c3073a015401754e18ad616faa6fc295042553760ce8138a9b715ec21592e4a9b312ec2e554d7892e190c1d5843ca9ab22cc4498632a9a7224c43153b5868e4ed2a68ca591416533e0908a9ea99b086c01280d6a99722f444085eaa9930d1c39c54c78dd21c02a62c4d129871bf436a54b38cca52ca874c74b21d153060238070a97f1bdc9c7538b8a961ffa277c3b7271613bc35c86bd0be25194178538b909a214444287f9271552f635d82f2a9770edca5cc5d50bd552de35786b128a552d62c185caa9670ed42f554b1a96222142f686ad0d761c0c89582f2a9631fd446182f3295f1ac438154ab8cae163ca5586b90d5e18cca56d1530e7d52ae2c786572776527aa54c65f03d2) (ReplayFast.packedGroup 6 0x1aa66c486a70d5218e4a69855c9b1323349ad91151b1158be616963918694c2e373852d261658bab07d60f11c1593e0d1810d02c159361aa8c08abd71c0445e87f1109257aab25c6bd09d959262949452ac0b1c6cb025639ac7230e2aa6c8990eaa22f4887954d0e05591ea738442ac8b1ae49ad56438ba6197ca235117a22e13c2b20d38109e158fe32b935aac7b229c34d563b89561a6aa91c6ed2a4558e6a558c2eac6f503434e82230bf134a633c8d28ac6b443c17a56338242284ab18d541117958be266949eac5b00bc176962b89ba1b52b14c4cd260e445c2755627a6de22f24ffc12113fd58960a184dd022d588e8459216ac4300840fd561f859e0a22b0ed20307214e9e37093a6ac3719d4695508d8cee4232b0cc677116d585e02b847aac2b12e4b09c3cd08f5552eaa58704a2570b74090912b0e0958469a986771126238c3a0560f917e46b2b06c71b264936a688782f09b3736a46cd873d1b5d582e36c86dd186d582633c9412ac0f076417a5605913222f48d6475780ba1d5a504c12114114d6e38e935aac07197cb00c71b2bff1b9ca2f5325a6a6195c99255fd858a4e1aafdc3b7280d57e637a86d4a62b4c549a955f78db6579aafac1b102d957ce0838134abdf122484755ad9b82389c2d88e1c9b7f56b42d685b31b7d579e38e86592bcd57ae27695e98d7a0bc2af3c5d526b5579638d95e38dce4c4aaedd1b30e0d575637386eb181957369a095b78e0a3032ad6cdbd0b623882ad2c71b0e3a316293ec0e324f947060ca91c0a1a7039c86955a380825752573c49715cd562607495888bef1bb42fb54fd873253f23bac0df0ee953be03c94eea963197ca58558181c606d22cbc4810b2d18de32f8636aae71964adb50d181024342a9bc66d2b4953ae01e9572a95719dca5554c5833653aaa5dc659297552962bd94a4a8fb1b8ca6253bb8cae4eea93bc0e124ed51be07c940ea79f040c9e752f580764bd2956c0e12559519e14b82348b3306842cc48d580662352468c6d911a150062bf9466938315f44e049ad8af226b29c4c1cf2b994d9e02b95aca47f11fc91f4ad7834e2b5a999c1a70b854c9e01d9580a62f1624a9b53118b0251ba96fc6592801485e1aa88aca21706b48c04fcf8afa4cca739c10d25bd397607a92169183036c46045ff8bfe568a6f8c74728f915a60d3856882ff01340bf4db58c8a442a6d9c43f087a134c1ce85029b131ae42ae49c182b615ca4d3c15b0ae21b4c1a149318a7a4b02484c7330e4e4c5a41dc49d055a035a130c2611cba089c7e742618446089473940ad84c202b4af54457895216d2056c2611262195403f807900fa19b422b871f015a25544e6890903da0ee4132883b08b102b613095db08ae36cc3368db51262111439a872700fe01e403e856b02b637c46c480ad01e2259e19c8390921319b432a807900fa25544e689bf03da4c9c9b3483b8fce20ea22bc2610dbe1954890866d04c2576c2c6896712621b7c39987270caa01fc03c931108b2115c4e0849f094e4d9c2e785291212269c4a889c7271242344e4536780fe01e432a893108ae127c4b3931113821ccc393945a9b6b1b7c32a95ef2bd619b46da87230fce4d9c47a4db58caa24c46da95eb0cda1ccc03d807f00f21c6c6d981a70ad257a422c83ad2bca1f943d6892913d205c41dc81190a0627226dacdb50cda57aa6dad5ef12ce1b7c32a8db512ba4d9c3f387230e3627c26dad5ef12ce163449886df0caa01ec03f80791b6a4d9caf195f31166233441b9115262211642ad89c1075a0ee44aa89510a76579aaf9c71f1b66056c4aa4db58b1a1b7c32a807b00fe1f743f391150e46156c38d8db302b6274a6d9c07b00fe01f46da86411b6557be4b386df0caa267c33695ef03062684af8c71b116557be03c807d129a57b6af0899cabd320ec41b87e72bd157ae4b3890eabbb1c6c38f89d292130ee448455db84c2259c49886552bba2704988883710761f9c41a88832bb557a636f88b32bcb1c6caf255db8dbe1954459871b0d66576caf2c07900fa2584af089e8abb7259c32a866d2bb618dc49e55dd84c21ccc39395dd0b9157860f68264abbb259c29d95dd2bc22422af1d5db12b1578629489310dbe195403f80790772116441a8837109613ac35a88b2abbb24c439987270caa01fc03c807d138a19b44a889c303da09943f2883908ae127c2e555db8cda27824e0c9310e66195403f807900fa2764336895713aa07b413287e10fba1f948879115107211641d683b91382576c281811905e9576e03d807f0996134c2ae89caa62f151c2e249ad82b656aa4b3c65500fe01f44d6931712cd26b632a871d0dbe4c924d3c54d0a9226b41dc89a6a71301fc03c807d212a098c34c88b3106e115a498c9310dbe19544db866b13c21c74992807f00fa259e9a989e8926319549c489670cda19bc4dc93170baa225c441863712614e2632a807d00f207b413289718fc2443c3f386df05de1adc39149678caa253c335895d262e175444b88830c6e24aa458c2e5063118de0f485ec84c30984aee863712ce195403f80790cda19bc4b98977271225aa31bc2610c6e25ac33795dc8c6f18dc4b982610caa01fc03c84571062222c98b89770cda577231bc9730c6e25ac25488b112e118de13086990db601fc03e866f0cd6251c4bb871d0c6d)))) (q (q (ReplayFast.packedGroup 6 0x2a2c2958aa4af1b032cbc657dd85864e1aa1fc081010e030c067943eafb7020cbde57d9a0ea3eec2d8907aafaf5ed419e57d583ae091c06b57d38106032c066836f2f795f4604180252e81325637386eb0dd23252be7c531149d5f3662c858f18795f2e36c8898af931c7c38e8c3caf8f19dcbe2c6ef22015f0e254869aad0f1b64b4357c1869606128a7c33d07220a848a757bf8db2576aa63d341298d5ef619f8341010a5ed2bddc083010a0d02bdcc34b2f6a00bcbdbc1572e815ed617582ed005d436636f90d8af671c7c38e8d3ea643231c9905669acd211e2bd8c2a104995ebe11883409b6b0cf46da86d4af5b049c8ac81b4a8d75dd4a3557ab873a10f2bd4c6e728d55e9e33b953aaf4b108ca4f57a3a1c2032c2d457a1884652aaabcc1191b51504eabc93408bb7176c33f93bf28255e7e32b866317b95e7635783530c6a1564b6ac2312da95e6e32b8bc6af331d7ca9d57978dfa22c2bcac5290a09594e26586bd2ca55e4e16d82eeaf230784177560d8e36108cb0688b3119a08c4449908b067a0d4cbc353f7a7ee46b2bc7c5872eaf1344bab56078232581abc6c0d1035a444aa4fc71d119a445445988930b1e4d24a4f81490d721abc31c87432e7308c4b9c5653aca6140abc5c1490ab95e26b1a87e0af0f19dc31986ad0e815e160f48b16af071c6c38f8d40a8c31b7c3aa88b3221e060c179826501125182bc0c1e12d515a063759680adc71c7cb71577f805e0bacad34a898a622a22bbed77717ca351c6a8977b83da5de63739770aeef198c32f8becaeeb1b9c3758c98aee7140c27e81190a5236a2935c2c303da49aa6d4cda90d561adca355771a35a5dbe84e88bd0d7654cabb6c1ed0cc6501ca98976b8d6254a2bb4c04d014d58c6b188706aecf163c3a1538383da4e0a2dbc1b10b6d5d9608c9358aec72fe43338d5caec31b7c3d487af221e1c8c35b82f0aebf08c4afb575d83da5cc2badc1ed03d22c42bacc1ed2e3d5d5e29f84fcaeab2f7cb558c7ea97b443ca5e575398fe32cc1aa8d42aea3163c90b574f83da5c2aba3c6ef2e8d5d3637d85e10da95d2e0f681e916315d162c29744ae931b6461d8c51182a310c603858f0dce5d1e1aa8742ae8b0284ba1c3d108f55d061a1833f055609326d4c6d91b515cfe36c93fb1925129625285b4ae7b07b458757178d7a5c5aa8dc1192a355cee36c9312ae730d4c1a057378a524b02b9ac6d106795cce172947cae631d54b8bd10f11060bccb8b85f0a80b13f41d69404ae5f0794597572da4462c1ab95cbab0dd6488c58d57298af2134c27e93772e4f0e74b92c05507ad36a6b4087550d6236a2b91c3ad02325c7ab90c1e116d15c7eb5f92deae3b1be4ad3571b83ca2c92b8cc25917e15c5e1d681190a0544963d69124ae2b0b94b89c36b06795c4637d95a6ae1f15e4269970d80ae014c2815351a25a05249a8570b8dbe4e0ab84c35521595c1e36f8d272da62f5ab82c6e105ca1bdc36a5703a21e5aa2b80c34701ae09341b2833cadff197444c56fd8dbe22623acc7590e05501632c940529715bee15e926aadf3199c44c56f783da2e9ab7ad4b928ef51dc44356f38e6e160c0b08342961307b40f48b08a25f162489756f1a1b652e2b77c7f92dad5bb6b658c28add7015c1ec56e983d213bab73c65d11a55b9616d93bcadc71334a1656e185ba22d499f56df87724dbab6ec1e521395b6e273909eadb314b4b5e56d78d620bbab6ac14906815b4e0f69678a537058494d8340ada308c49845451a8a213cab46c1212d1a4b7ab67c2e5276a0d8437b832315ba0c62b66c1e916355b2e38e95e6ad930db49ef56c78dee0c8c18c56c58cb219745c8512986a644a2b61c1e916195b060f28b20ad7f519417a56bd8e365aee3739680ad73547c9ad56b78df60c72a16c6dd285954d6a9a8704a8eb026ca3a56b583c20bd2b59cc5b0cfe314ab58c1b114ad5abea9485f0ad5b1ba438156ab83da5aa616e82eead4f13a496f55e78772196c36e88d30eaa579c41c888308b2095cab949a78afa0d2c4d35565aaca1c8ab4fc8b311265a7ab52c347274d5a8eb4c8d4aad4307b417a569b8cb25a6ab4fc5db0cfe18ca9c1d3830e455a761a382e506c20cfa5e3d69d0cce19945e3569d97da19a4681569b8cba196c5e256998a5a5a5e09094b6ad2b013c054569383624622b48c35523115a3ea3282f2ad1b221c44487f9109e5a2c17955eb8a5a52dea5b95ea86f31ebc40b81b1069243bc19e814906a64c341bc8089056a0a12b45c6bd09e15a2607980a8ad0f1c746158c0d0cb64feaaa9c6e92aa55a16270815f0ae15a0e3fb87f9109e1c8c35a84f0abd357a427856818dbe4c4a9c0d38109e559fe17293c8ac9b593462c567d8746124c21e529b82c24a6a46bc35511ad59ee172836d067959e638e85d50cb259de86d85ecaa6b0b74a9a567581460a12a6ac71d0baa1964a6a56738df21b52b38c48b098d59be0d88ab2acdb58c4380566b810e135c27e84ff073a04ac01756698886122c23d5667956659962988a86acc7034c1b75661a6e21d5299bc58507a24cdab2fc34d274d597644b88832971596e36c86db189d596607b806eacaf197caed56558056008409954c7a98e3152b29c11905e1594625c80d6ac731b843a38738a9a7136c01753098cb24c229adc6ef06aa1d026c4c84f110d) (ReplayFast.packedGroup 6 0x428cb4d56cb83d25cf25e3c65521462f1ab17c1ed2e0531360a48184964f2e446268c070cee604c471875b304e2c9aa1bc5890dc2428c37a928b09a214fcbab93370e264d641e4861d025650dcbbf4cbd83d232f2af3c6791fe532be59186ef03ca32baab9d4650c6d4ee629f9358a3bf185c4505099989a301c9a99153302534de02991de997b1bbc657c6770e7e464ca2e4bafad9a2e625b9d86d22a61d12539c34b30d25e0c539979b175e32bc65e8ac10b1e34dcbd08c4d17da1b7c44c88cd11be445490b8c8f05ca33241188b7303c20af484c4d378b1e340c61386df1132233446f91151116485c63582e51a233324118867719f34ee431a4cbdaf365e0c69d8bdb1a6e33e461d86df301932be1a58cbd1982328c65797a50dbe305267dc1ed057a097a658c2db067d329621195e6975f29ccbcd98692f060d2c5d78ca5196231f452286db0e4623343f387f9222a29740f6908304625e4c664c58f067a0d0c1a981490e8632d6357855899631b6cbcd978319622f2c5fc8423293a0eb41dc978f17ad32c636d979b2f060b0c65898431a2132c636d97832f3622cc44285d5196207b431b92df075a2d54ab9978f2e0d32c636d97831856108ca4e96cb075a5e3cb174ca5b0d229cc5d7979b2f06329436d987f0db60b0cc3c984319f53296c348ab0975f5e6cbc18ca5175e0d2c63e8a7a975f32c45d78c12994b1b6cbc18ca5176e32d46648423293a5b2c1d6978f1959605e25493e0a77f19dcb6a4a7394e60d2c2c4977730d24b0cc3a8aa915824efc62686df31014efec34834b0b125ddc53992c330ea2904bc1834b0b125ddc5548ac10cee163c37a86e12daa2a7c94584d10a7e5d5c9ac812b025a0f24bda977f277e605ac3ac6f52f061b841a58cbd198232bc60a858f0cee1b7c44c96d511be329cc09952309a214fcbab9359025604b462e8cbb2cfe5dfab6ac58f0dba2264b6a88df277131f636d8899119a237c88a888b2f3929cec3a8c7d14e61b6c1a5977730d25e0c44c88cd11be4454445979d3103163cc34978306961624bbb889911be548c90b88cd222a4b0cc408aa3287a0524b2882e514d9620637a85890dc2134429f975726b204ac09683c92efe2b0abcec58f0baa19dc3a2979d0e7d31f636d977730d25e0c63e987f971a2f742ea88b3110a18dc5874c7d94e661d436d834b2eee61a4bc1872330f21f9c61e81ed2e16420c63e987d84620b9419e987b86a64fe2c3cc6db1132229c16186770d39303e162869c94e728d453d98692f060d2cbbb9875258629cc2c78c0f0db6175433b96d4b0ef151438c56d58b1e226446688df222a222c3a2943d0c6a0d4cb6a4c0f8b125ddc6078c17195207b4bab83ad21b9303e36d8589069619dcc20928b0a7e5d5c9ac812d07925ed49df963b2da6303ac2bc42105861b6c39187e704ce022484188b3110a4b7c31783ad30ae1a7ab83cc392e0e34bac3ad8692eee1b6cbc188b3110a2b2c53085d50c6e28bac39c899101e561abbbc6572eed61c6440986f875a17c2a30c1ed28c15f8ebf1986d8baa18d2bf1c8971126443c47197e305e15e260f6978904c961ae33b867518a961a6370834b02b615f4c3486f51f9e13642d28575283e10f41768021073a0614bab8132b0d315f40ad86e106961bd4a1d84d925fa10bca0f97b50142061aa0fd41f2e815bc638e96f0b0cf079450b5865a66e0f24bda5863a8ca5172c30c71f0e3a2f72c2fc2dd30bb07b4a94d52928b9482e90586a2b0b7524c35158598e3e1c7469b5857893e11cac2ac3b7099a5bd25d7c6df175e5b4c657585380a25ee2bf2c2090bf159461a597e52e8112c625896509b1313c46c494b8b0a307b4a45584f875a5d5ab57cbdd03da5abac26ca452d5629b2a26c58702b65132c25cc63177a4e0c60f5849876e5b8ac23c1ed09dd5b4621183b92b3258a4426814911265b441a1584583d20b74a95584389524e1ac20cca718222eb4c1fc6db2da560f6192948096732ebc0f28b38b0771b6cb3c5839877256646c485f2a1b71c7436e90db2ae560de2939835893216a2229c4a708a560ce0c281873063013409956e78e3a5b9ac17c0d3098160b616182bf166d5fb633186792fd960ae36c95e4b053125421f5827857e1a72c12c67727ed608e16188aa8d3f0b0c34f5821a22a1562c0fc01f005204cac0ecbd72f8e2e7ac0dc6bd2f2160660288188a73b0d0c9ce833eb02f0b0c843869d095633a2c0ac2c30d395f9600f80292fc90b0616082b724312cee16182bf16754efe45388a5112a422c39f87450d5a4efac09c6770dde1cfa8bdc6ef0cee45eac08c36f2225603e38d871d1acd603616184a90cee1a7ac05c4950879602638e8898b00f230c44885f8b00b579462057998b1e19dcbcc580385ba4362c00cbf705ca0cfc1a991190d620bbc0f08b7cafff071cbd857fd8dbe5a04af28c8aaff74fec60157f985420e42b22c71d2d01155e211845308b216b412b96450aad05360a687a1003150268509408ac5f30946168c35084658babcbc3612f2d5fde33b869a9a6b1c7c38e8d34af071c74bc157f5a6421fe417786b70d624c4aa1ec4cd28795fce35b82eeafe30b0c3ac57ef8a5a14bc54257ed857e4fdabf5c2bf04bd5fa62c7910085f71bbc17d57e78cee2342bf2c1332f815f8e3588740afc30af41ba57df956e)) (q (ReplayFast.packedGroup 6 0x322631a825f301e357c6a48d251ab62fbc32e834b2ca24efc69c463584be603cb50863517ce311c65881ed05ca5c2c6444cb184be18d45f38c4703da353c6a996a1237a1b6cc07834b1132233445988df111622142ed92df1a9a0edc1f18ce28c6b18d412f8a4692fb0b74377889e912f056c1a190fd2e822b741a5815b06860754016833f06ca15f47e784d90b4a15d4bea9133087918d665891bd0c6a0b9416d86d304be5a8436d980f213e614412f96a10db6603c1a58c5718161754377897d187e133444f8861112e2384bce497d84be315c2ea96a10696056c2be934b0aea1634bc685a508425bb44be834b2266035c1b197af22a5427e16d86db301e614462d4635996246f412f96a10db6603c1a59651159a18d469f858f1132233446f9115287a0524b4e833f192e0d4c456463584be5a84566980f213e4ed41188634a13f175412f96a1159a1b6cc07834b213e07b439188cd11661fe488a88850c6a08c46648c7f05ba1bbcb6d82f28c6b1b6c466888b0baa19dc31a509f84be5a841a58c0b187e163c84f8149287a21944729812a13f163c2ea83430462454a658c25f148e5c1c12f91bd2d421b6cc0787230ff232c416d82e519f65a6cab886db119a4454a1e8149099a1c8c3fc834b0baa522484f8589293e5b54377862f28c2302a67dcc5b2d56326a658c25f2d421b6cc0791bd119a445439187f91132237cb83834b1962359c62b8d3f2d56163ca1e8c9702926002658c6db04be5a848de9707069633ecb8d8cb12da630a2658c25f237a5a84b838cfb0db6603c466911519620524a1e8aae9963097c8de970719f62cac1a597d12d42603c1a190fd2e822b74658571b8db65e94b88d0db03da30faa44d571194a5222658c5d50db62334445834b068608c431a889911be0cfc1a981d5003e176c2c4947519620db4bea97110b1e1d0c358946107ce5acab88c3e71a7932c61a5834304621b6c39187e72ae213342c7818719620224af08c0a99f75a8436d980f119a445439187e70696316c6658d4303da3294689858919f60524c2b930699f75a841a1823119f62e02b83d6512dc315f40ad834b05da60cab28c15b0afa5942b53c67728395a86333865917ed454e33b981322a618d28dec25f186e2f54c1f8d2c928b1b6c33381ed2d425a9cbfa43b1a37a12ba171c52d0db6576a170d8610a5a1b6c5c68b95128e25145c184cd0baa1bac38288bd109222d4acc84ed05c20b8c1d883bb00321e2c09256cd8cce1b6cb6696cf83da5fd2b66d7c92ff55ae631b8b18ad37315cb558c96aae3199c36d8c3f0fe65d52a45cc57198e49ac64b548998525aac636547990321db2a1bc8852ae1507633386db11322334b3c88a711161a74128986ca7075974c364bc7978e1c1a840c28d283934d637596e09a674b7c669c4e905e932e6333865917a5321e3808bc7a13651725b4c3b719a5275e1dc83b7199d25e644487cf2101097e4bc825f1a8e2f8c38e865d13ae5b3c6418c430dbe0b743aa910f2f222da24ebc97904be351c5f1865d0696275c67f8bc705ca61a46a58d3318861b7cb064bc784be25e45f18d470cba1c746418bc71a36161c62182dd21b204649dc4bc784be25e45f18c871a8d275e4bc825f196e351c5f1865d13ae1b841a5858905862f1c64182e51a962cac33b8cb91a361344b999757266e0e84b8897b91a8a0754376833d0d3a0d4c452d479114932e64bc825f1a8e2f8c32e871d06961b744598183188661ec1728be3067a08c45b481e121052f1e12f8979196e2f8c1618bc71a8d321e32e871d0dba1d548878c432e425aa25e3cd4b13b70d5433b96b884bf25e436d8bc717ca199c62281ed19725b3c64382dd04be276c69a948a93b7056c2be8fcf0b4a169cb3e922a84bf25e45e38c4519725b3c6438be503da199c12f8d3505ba1b6ca45425f99725b3c4bc8bc7188a2f940ad91330696321c16e81ed0cce276c7e794db0b4e035c17783630fea0d040c1823104be0afc5b64cb9b0d225e45e38cb917ca31141a58d3503da199c36d88b32e16060c643987d2105444e33b94d4994b1c746524bc792f2444c5c785d50cb21c7436d8bc6a22725e4c1d81ed2e352f1e4598885178d426632c82c52b6651725e3c63716212cae1a580292f6d2c9e050959c94cb021c06b497992f2299455e4a7382324362532c97914e65b3c3a486e12d3629945e38b2716562b025e3c7490dc2161ca6494370ce12cae38e86df1132237c1a58aa90b1e4efcc098c72964f314461d858f164d29963708a730e925a6c38e89790dea5b3c1a5815b0afa50ec7e784d9283e53242c685a50b4e15d416d84212cfa44cc23280d703120d8c08c83410462436484c8c5092f329ccb6787490dc25b34bc1938312f229945e386db2d9e1d54887984c94cb196436d834b0eaa31f4b65948905ba29924bcd3832d9a5e0c36d8a732d9e1d24370834b2e0e30f4be68979172a30245e386ef11661d0c4428353222630d42c39757075a521c5955113919a4454a1e814906825fe488957078cb24e0cb669783069631f4b834cb19132237c37788ad213e0d4c6585707971a60ec0f28b22a7075b34bc186db14e65b3c53097072ec62fe49c18c98ae0f196436d875514de0b74a44970383da2ebab66ca730e921b841a5815b0afa1364a6485752cfa11940c3569b8caa) (q (ReplayFast.packedGroup 6 0x1c746a68c38983330646164945928a5b82a1bc6db30a13fd62c385d50cb21c7436d975c9b6718d42ab82db0da6097c6d9974b0b0e175432c871d0db65cc26d9c25f14bd25161a592c30b0e0b9417682eb0da626b40ad85750b4e5f04c08812d018e00bc21780ab030d19fe2c385030312118c6d9455784be155c33f89451aa35df46a749458aae28fc4a284d10cb21c7433f858719912fa6bb585ec97cb1be436a85df8bbe551a4a2c67f0aae25145f281ed0cce18d4bbc8d50928b3fd42ea86590c6a19fc2ab89450dce488c5f48b111a67196438e86db03da1d5488788831a652fa69118b58928b196438e86db1a3e2fa43aa910f110625127fac5570cfe18d432c8ff50cb25af27fac6db2d9e2fa268bd33716e759fcba6802e8dcb1b8c1a584d302b6507c37e8b728cff155c6228557171e19fc37286e7188f31f45924bc79fea2dca3a1c3c90a051b962ab8c488cff155c12f8c468aaf0d2c33f86e50aae2f1c68b858f148a1b9c38f86db0cce1d0a68bcacb178f19fc68b852d0a52155c372834b0cb22f1c2c7943728c151d6b0797a6a8c32cac1a597d114761b8c2c384d126b213f409683ad2b3e5c7452154378dce196438f86db0e8707b43a1875511a60d4c8878865067e0bbc0a486bd0ab12f1e68b85570dca1c7c5e385871492196429486db03da1d54887888305ea4b7c5c0c11917014ffeb408ba6a7f74d4438053c998fa2c829a8c8bd1176217c84593510ab146f6118889530d9321e32c81e5190d35062c7908c98fb175432c96dc8aaf28c452e85d50cb219fc68b85310a521b9438f86db18fa161c2688a4f09fa5b9c94583ad107221943aa8a511106155c2f84c7d8cb21b9438f834b18fa2f1a68bc6e50e3e19fc5abc6db2cad28f69fd8c0c8dcb1b9444b8b570b0e134468b8d410a5243f427e8a3d155a04641d697589a83345c3729777112e19fc8de8bdd2ef635028decd170dca5ddc44b867f0baa5b2ca1b85ec9a2f1b9444b8a5496af1b9444b867f178e1b9c68b91bd0a5a32e45ab51bd8cfe1b945e388970db646f45ee86672bc946f633f8bc70db61964af2515381da1fa268bc897187a17545c686670dce5b7459146e58cfe0d2c37286fd1a2e1b8c2c384d1283e056c8a991bd147a13440f693c90a5243f427e972315594f26373866728fa17440f684d12cda1c0408c88bd30e2140a8dec34b1a2e134437286fd0dc6507c0ad978322a6161cbcf8cc917c1454e1a584d10dfa1b8ca0f815b14a9345e372867f178e3fd48de91530dce199c9df852d16af2d5c68b53bf8cce1b6caf24b578baa488c5ab51bd8db62e3461686670a5a60127facb2b0696056c26c8fcf0afa0cfcba085750b4e16941b5801f005a10f4a3a93fe98174f24ba697b88dcb19fc3728ff516e631bc2c38a3d09a2199c6054c6f98de454e5ee8bcd0cb25b62637c71b0cce5b34ba7852d18dd3fd65b98a54983314b4b664b738696056c9df8fce8dcb19fc5e38b730dca5e7c51e86e509a2161c605ccc92ee61acc35b871d075a5aba5b9cbc714aa1b961a594608cff097c1a596a10c6a1b8c2c3867f0aa21c7c2688c190dca0d849da969d0dfa07dc0a981d31b6a093406a85a916e6163c6058cc917ee2c640f486771fe9332636d8cc898171c7c62b96a7172d2dce38f86350b0e097cab846e586961b8c268871f0b0e5a8436d95b70b1e2dcc3728149181607b43aa88d310ca46f42ac4c0b8b1e5a841a58bf7175217543778c0b04620cf41a9911911be238c42f875b2692108c3178bc9251658ec5df4c0b8b1e454a372d6a10db60cfca0f83530dca1d0a5b9c71f06961b8c26895b70b1e5a8462b8c0b0dde2dcc0a4948904620cf41a9911911be238c42f875b2692108c3178c29251658ec61054898b1e52225b9cc572d420cfc1a1941f06a608c437c96b316e556de26885872ae133260f6949f0ea9306631a84d10cfe1c7c2c386e304be5a841a597d10db6306437e941f029255c42c78a5f0eaa234c8878865199215640e986bd2ca60bc41cf811930a6062aab8ca5f2d4255c260cc63509a219fc38f858704be5a8436d95b70b1e30643aa8899293e237c0f68bb5242e2ea260ccc192e8e302aadbc6350cfe1c7c2c3825f2d42297c26895718db61d54a4f81ed17f5527e441910f05ea0bbc08c86bb30de140aa44cc57181617548a951bd8d725c5a5c0c3ad0a0919fe12f86db0cfe225c61f8bdf2da634fa33fc6350dc6097c1a5867f09a21bf48de941e8cff2e0438d825f0cfe056cab88bde8cff18d426885870dc6097cb50834b067e0d0c9ce97c1283e0d4c118978d02321be44d68d3d187e34fc33f97e2a3eb13f41d6971e97032e0431a86e304be0d2c26886fd283e056c6a14b818c6a097c1a58b8123ea51864d6815b277f169c9ce51f5ad9630fa5c0c25f069646f419f835317f6332c64d8c5b2df62e028dec15b155d43f62949358a13f14f49ac4add95ba0c82644c057246d2f1e31a8c89213e2b2c29690fd175e2f1a87ec52d0db25b4cb978bc6912f0d2cbe88896a13f1964bb14c89991218d26a6c6d90cb222cc44287230ff2226445e95b72d0225145d54c898db22f5c69796d3187118d612f834b301e18d46af8d4917de34946ad865d0dba322436982db05ca3244377889911be32c469c84cd293e47d4b6a4cb19922356c9a5858d3025) (ReplayFast.packedGroup 6 0x1c4a31ac7470a9a51ea318c3550ebe5822315c8df0e8118a61a597d1029a056c88480d7085616744e045d98ebe4d6a2c8c3b719a10eee6638cc30cea5072179c4bb0966035a12fc6d330c907562c384fe829b0534559814d157a0754369825f029a0bcc2c383bb0a5259949ac84fd121604b41e397b487770754bbb82e504be053436c95e50b210bce0ea977705ca0b6c12f86d90e3a053431a83bb05e614b4bcc8d1485e71c742ec867f0b1e133417943bbadc20752179c6e70db21c74380930b117a22ec44a88b5211618c43158cf883ab18a41dd85872eee225c1a597d104be053417993b509a251f40ea865d0a52599427e83c7079e5ee232ec71d0cba350436c8c5117e22ddc391931303c25bba32ec6d92bca34ea179c6290b0e5ddc12f871d029a134453482f314b118a61dd825f029a225c314969d0292155c36c8ac10dce1c0445e87f110be19742c7943d0ab22f3c618981b16b5197638e96ff17b518a61dd889704be1b6438e814d069618d4314852d0a622f3c66a865d113222cc46f88930bb60f8c69046298db21c742ec86e50cba5b145e7862917491b962c786e70e3a0d2c33f84cd27f519fe618968118e5176638e8bdb0cba176231acd270a5a16422eccc7b2d0230ea2c8c71d17e21974b9f43bb84be05342c886d305ca25141dd85870bb10eee36c871d07761974b628bcf174a2fc45ed852d0c53133498586291a69164612f814d0696164437286350db21c7433f966515522b0494597a5152519fe36c95e31581176638e85d90c6b197452045d9ae920bcc534459184be05341a58bc70b2219745e78bf117b614b426686e70b1e4fea2c8c71d0aae1b64af186d918a22fc4bfa81e116ed0eee36c974911320eec46f852d18e6349c65397511a29155e2968a9e87771b64b4095e519250bce16e8a732d01097e0a6825f17de313c36f865d0e3a357c17986d305b60b9464883bb1a72163c8bd43bb829a097c6af86350b0e0d2c0ad934b196215d42d288df2a3619fa179c2f3029a097c6af8bef189e1b7c32e871d0696225c69c858f113222cc46688df1126445468842f3829a097c6af8bef189e1b7c32e8cbf05e60b9464886ef06aa2514bb38d3885e7053412f8cbf1abe2fbc62786df0cba18d437189e70e3a0d2c59586e51a72163cbd288991166341446f88930bb6485c2688d571a2e3242170d3bd06e905360a682e1188a097c6a842e1829a155c16d86d305c2161c179852909fe13f408c83ad07762e8451f43bb829a295a179c95318590b8617982e1029a155c17283bb029a28fa1ddc6590e3a34ccba78c7085e718d40a6855705ca2e3c60286eb188d0b8631a814d0aae0b9417086590e3a5ff2170ca3d0c6905362ab86d304be0b840a6858705e614a427f84fd025a2b2454483c712225ed2179c55705c2053417983bb0b220b9416d97770db64c843fc82ef03da61849ff45918b0e0b9416d86d30696056c9a58575092a19fc08c946a87770bcc0a6858705c2155c369825f2d422fdcc078cc885e70b8436d825f18ae2e5433382e398b25694af1414d85c2155c1728635029a14b461a8cb918ea34bc5e9871b2e9d05362ab82e50c6a0b84bba86db02c60b8c9e4978305e62f745fc895d12b62f4c5d384cd0b1e34d438085d70bb222f445d884910be422cacc84ed287a44b41dd811d02990bcebc186672e9e4efc64c42e38aae0b9431a82e12eea0b6c36d816312ee25d462c8b95186a569433393c9187a5f3426695cd117a22ec424885f116a4dbc84584ed287a175c2ec83bb225a04040a6c19902990b862ab82e505da0bac16d86d31b660b8417182f31832161c2c885290a6213fc27e8119025a0eb45d088f711ae28da5d0c1ed2d1e4b7a2c8cff5190e16446a08ba08b2319642ea86e724460dc41a58590990f175432c972a98330bcc6d985d50cb2155c1728c190a5a321c5eb86e724462c32643c65918df1c74bbd8c6e98fb07b4bb84c6fae9e31e260cc2f312a736cc2ab82e505b630646378d4c8b231b9c38088bd112a4dcc45d908b11861d6c42f86590cee4234bce961927ee1a6c2c8859312a60d5c8a94c198cb26172179cdb30aae0bb417586d305e630b447c8c18985b36cc51ec55705ca28f2179cdb305e614b46168b8a85e70b8c6d9855705ca0b6c1798b8d1a822e62179c5d50e3a1b6c17986e7190e2c8c59084cd116a4dd2179cc0d0dd631f459742e39b66155c17582db0da60d2c0ad857d1f9e15d42d293c90cfe0464096943705c614a4b3542e382b615f42ba84211f9e16341a582f305c62922179c65903da618c17954378da63f3c2be858d28760bb41758c19211a29829e4d6e10aad35362ea865917561b9cb9642e38dce0b8c3804c2d98721b9c9e442e3917a22ec44a908b26125ce489642e19b66155c1a582e125860b8c6164c6f8cb25912171c5870cb21c7416d86d305c629ce2948a7309fd30b617682eb0da630641714a3d8cb21c7436d95e3147930662c385290a6213fc27e8a4f025a235e1e3802e85c71c745ab42e18aae25146d986590e3a0b941708c19185a0b8c2c796bb0a5a2eb446b8b9e85c70b8c5eb4c2d98de2f8260cc2e10aae196438e82db286d0b862ab89451b660b940b18c1905c22e2a60cc557128a36cc32c82e5183230b42968c39182230042c788d6985b196438e86db2bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac9b584d1112e1bf4a3e812d09fa507c1cf977f0bce054c0b992370d12074c19e836b168e11046098bf718ae359c6b081ed2bcd304e36d8c1318b630140f68bdf2c1a2fea5a3c2f3168d26b60a6834b09a6056cba0802d188916760a6834b02b626b419f8343221224442ce93de928b31c462383bb029a160c1a58c2118ee4dac2688897023204b427e832918f60bac87a81fd20a63f6c6028423128a30fa63dc3ad18425ddc36d8c5b128a5c7c60281ed0846444c5fd4c5b987e30a4b068c5a98ef3084c0786e3029a160c1a58c772fa22cac9b584d1023204b427e8329185a0eb4b8e971f0d1207b482f867717f531de1a586d309fa4cdc1e497d32f6931c60a6834b0b0658e43388747188e0eecbab84670b9d311e1dd853b029931162c189ad273615d2610cc97198e359c1aa8c20987b108431c4c3b818e03141b74bf597ea07b46294c0b86965f446054c2d972e5a9c62d4c21a9162fda60ec32f0639304e7e58fe90c5e3fca602cc1917911dd601f8774980717543194bbf85ca2cac0a6874b06964ed41b08391054209348a78ba7803e04cc9744b878b1a52d21ddcb8707765e0c5ab4b87912e0532556c6fb0c29167e38d871d1a5d16461aa837489df19dc45b934106a622f48de833c89db0ee42c843bb877613bcb5082e50d8e0b6c36d814d0b060d2c27686710e721d2cc07850f0dca167c4a284cd2dc60ee46878c6d1a261754910459f9852315c5cb8ca5187d143e0a6874b05ca1b4c2c1834b02b64d2c2ba859f0b3a021c21e81873022008406380aa89db5a8417282db029a160c44b84ed0e961b9445a8aad0a1e34fa556d6a1029a225c2c1874b116a30145e348b58a8251ea372d7b32d421b6c6968c771a3234c42ea92210cee1b6c44c94d511be154cc0944ed829a225cbd996a105ca1b1c36d858306961b9445a8945099a5b8c46983ad076e213c43284ed02320614ace81490ab24c1c2c68421155a1c9c23884b719e22efcb538ba6955b160c39c846d296925166598bdf18fe5d4c93548b5af665a8436d8c57172e1c8cb5387f919f51b96bd996a117aa30dcba78c7689df05342c1834b2c7219c40a6834b0b0658e43a382ed112e150c27788b50b9e17240a4846d0b1a4ba408c8aa3128a2ab2277c14d05ca1d1c2a188970696160cb1c865505da0b6c45a86350b9e17240a4849f08da163497481190dca2a24c2e84ee95136174c0e46e592a62b742668a890dc92b766208b8d195e300a4a9cc012f8e30e2423c1ed2d851b963728b8687771b6c0a683bb108e225c56e97b312a6343c69f83b92b32212cbcd875492a70eec4238add029a225cbd9979b0696254c0a688972f360d2c60996d1309233424a9c6db12a6304cb688899119a237c44585db07c6342a60cc1e516a5304e5ef971119f92b761dd8847029a5e6c6968cf5112e346436d834b2c1a34c244bc59b1f9d211e0a68583069619c4b1c43bb908e0eec564450fb09233b21ddc3bb112e5a840a685d512b6143c25b8add180b13343728bddb01e33c4b538bbe95bb350c5e38cdf276a0edc33b82312705143e0a6874b112e603c5958583069652d42e7858d0a1e1504288983315ba052455786db099a1564430884b2b320edc6788c6512fa30824add80f12b52b769da836115b92f1e6a18c7f0cee2f1c24f84b719be52ec5edc8812c792f1e3a58583296a173c2c685413026337c46f88812975256e5ea96a71a610eeec0796a10db605342c18bc712b60eec69f84cd0eaa2334b71884b222a0edc2768ced0232150425b97c11773133446bc1490ab216342e343bb8baa603cb5086db07762e5c45988852d710eee5e3895b301e5a841dd8b8b099a5a9c46b4b8b92b62f1cc0796a1029a350c61f81ed058619dcb858c7f0dfa2ee466f84b717152ee61db95b497170b0c61f81ed2d4205342a08b8b0112099c3f08883281a0f8c69e4b8b829a160c5a3c5c70b9e168439387252c8e433a1ddcb4707c60eea5a3ccb330aa327a51ed80f2d4e332a4adcd3119562f54696867712b62d7a423cb2b06965f440a685832c721d1c2a18847116a17242e781530b4212ec236959d0266007cb80836312eb587419e4847829a0d2c2c197772c722f1cbc18a3d108e25d424f84b708da567408c8b47177a2e54b748b16968f1b6cbee8a7a92eb05343a38543161d211e0a681f70696160c16987470a865ddcb1c8bdb096e11b423385c9030e56742c68149023225d4277c4ef099a211a277cb8d17725b2c277497595122e2c5a383b712e92d1e7828fe492eb33844ba8b46951313345444bdb829a2c3e2c185ce92ef2e345f08b0f2d9625da5d3c6db285a0edcc254ba1a7da0532423d6f509da0edc423982117712e2e609984719392a26b7a84ed076e21344238885222a51742ac81ed183929ce33b8bc0947b05342a189e719522f4c16182d303ee2d740f28fd293cf61044f38bd717162c3433b81e92131279e36d96792da65b024bbc677213125d633b895b83ca42624a9cd432da2344a4a2c4cd268a1562488c34b02a65e3246bcbfb1996603cb5086db029a160c16188d71a865b9c427886509da0464be081490aba615c0f68c5a91af05342c1834b02b60cfc1a18231055618a42cf89c1030e108404495df261119fe379867e916b05341a5858330651b961db96f48cff1d1c2a6865d8c2e) (ReplayFast.packedGroup 6 0x1448fe4bf786061b525dcc50b0da92b765dc8adc97bb41f4832873d20f52f4e174802e978f123c2604bc18562086a5dfca830a5a2a125ded00b1fb6089473f4bb98452088c7324baf9d0240cc5d4c227201d2e8637e84dd05d21b525cdcfb51d023d7c82290332aea403a5cac58709ae00bc09584fe97170294a394adb9cfe2b6c77d4b47a08640c41b98fb095bb3ff4a8a8e70954701540994a898b0658e2539c10902161b52522c58925c528f62be856e946f0b14a9049e7820e061a4d6c711209125de253894492eb1984391495b8132061a4a9c4e10ae12526aa088a6928b19849c34911858a22aa47bc6dd260e198485048d7ac1e54ea44fc7d10f611a7e195838a8c530d8c94a450f82a60d02277c66d0b0643a21d0c35101320b3c14242e384be14a41d082e3177e05342c1825f0a520e843a585cf2eee12dc17184ef112e5e0c28797750c5214bc61a8d2f18fa2f4a314cbbd18c65d3c60f450f829a160c294874b0b9224442c685cf096612ec24f82e328b20d2c287852f12a60bcc1b1897505b62a22287c14d0b0614a43a585c9112e24442c685cf096e12cc25d849f05c651641a5869f12ea0b6c36390a308da061c97481490232143cc2e86288fff480c19e46e58cee440234fc36305e513be0a6858304be14a41d0874b0b9e5ddc25b82e3112e13bcbc1869f1a5a2fdc62b88f719d91a7e0a685830a521d2c2e48897122216342e784b705c6516436d834b2c7211b40c392e902920464179836307220ad434f8a5d148a07b462287f5110a1f34a9883b707e208bc5ae469faf06335ca048cdc89df05342c1825f0a520e843a585c9112e173cbbb89110b1a12dc25984bb05c60d2c34f84ef05b61b1c37290a3178e11b4266818725d22f740a48119076e1ac688b855889df053444b834b09de256c0a48bc7099a2f742ac8861110652ea34fc14d0b0614a43a585c9112e24442c685cf096e12cc25d849f05c651641a5963908da061c974814902320bcc1b1839124060cf416d850f30ba28cc5248cbd142918a65cd8bc114e65f12287c5d50e3a1b6c56e8953099a15646c48861076e227c5fe86ef18450e8612f85290a1e1a7c371862906960b94be8814d0b064dac26886fd28fa04b41d0469f8d3e291412f869f2eee1ac43ff86db11ae581462c48d783da5db427494b08fff34bc3738c7d18691ac60a6825f0a52143c31497832eee1bf434f8aa30d620d2c17297d10db6160c16188d718ae07b445981832106099c11880892cf61ffa46bd77704be14a436d814d0b061d1c4a246b18db6305c0f6875521ba443c669469faeee097c34f86b114921b6cb0246b18d622cac4a446b18baa2cac61c81ed213a1ac4a94469f8a1e5ddc12f85290c525e0c0a6869f13ce0b9451a85290db60d2c4bb88d70cee22cc46988930eb62194c36869b0462127c5dc834291af1b6c5d796788d3f279c12f850f2eee14a4314978305ca05342c189ad146e28f431497830db61c8c40b88d310ca22cc44284cd05ca05341a582c32976235c24f84b70d3e19dc6784a37971632ca4d6c5290db61d1cb6989ad128b22cc3ad8944935b5a9c60d4945a10e127c2e7462985ca05341a5815b0c5244241a1833f09665b2246bc37506a6235c19f46298696056c1a19741128a091c3144429a19e4be421490d48a1f097c0a6850f135a28dc5248b95148928de12f850f2eee26b451b814d168e2e5637385830a521344a024b47829a14a42c18a6103da4dac268811923e926b628797770db626b45a3960517f12d1e5248a33146a0d54bf349ad8a1e097cbbb89ac96571c74b5349ad829a225cbc18a37135a31bc5294a37aeea297463e8aca935b5a9c4a4cd3314c1176651d852f146d143ebbb86db1742603c610850f17f62ed42ec8ba88a1f3084c078c2d2d4e143a2ecc6770bb125160a6834b2f1a171a47bc1ed281513be19f93df06850eee37c861484bf05342c1834b07761b8c12f874b0e7213bc338459daab60bba277c14d077613bc12f450f97f6617c64d44ef8a760b8e0a685830dc60d2c3a587390b9e119c960425f87762514171814d0b061b4c62384fd09fe13bc37f82e506520bac09681fd1fb607b412f979b2af1097e47b825e89df0eec4a282e3029a160c3698c4709fa1bfc17284ff06520bac09681fd1fb6167412f979b075a1b8c36d834b0ce21ce42878707117a22042f586ad09dd167604280811292409c12b8efa89df5f2498942e3928a0eec36d977705c626b4bc195da85c725141dd8c4705c65ddc0a6858309de14141d68707117a2204a5c85f32a625e12277c3bb025a0534623859d09de0d2cbe886e30b06134437e947d074313f4605941f0742179c0a9817303a61ffeb898b4689df05341dd8945188e0b8cbbb85830e0e13bc45e87f12eca3112277c707117a2204a5c83ad25810b8e6239777128a0eec36d84ef05c605342c193590baa0534595834b2fa21b8c2c1812d09a21bf427e83ad2b4e17ac84d94c689df25142778c09182e2e5437587010586231c40b964d06e913bebbb894506961ffc27796868fff311c4a286ff077605342ce87ff0652316e310905c8fff160c1e584b70ffe1354587872708e243542e34c4585e20bd416e96f6987b08c461e4c3f82b615d2609c25915b5251662383bb0dc605342c1834b2eee31c44a282e52fa2)) (q (ReplayFast.packedGroup 6 0x9149da56478d821b142d381450a4d591670980572c19380614e828f1c0158f60de963b851e083a70dc76f264d36ee2948dbf1b7616bc2d98e1aac6f11a497d562b87ee1004709561f8ba6511ab0ec0e71a61586632c96f0ac1f012c8f8560d8dc647c2b05ca5f03da2afab02c6fb0641579e1f18620abcb19b42ee864cabc7161497a55df8de25f92aedd1b1181136d619d85691b69410e15a9042aba71b8c1a892ccab9b07b43bf49ada0da26b4834536fa6de4cfaadbc24121dd498600f9260ab6b013405754c7a98e4d62ad5c1e90efd562638f875497fb2ff40175579b0b617ca4e0c433138131ee0d38c7a9f8b13641d44e778af615ba730cfc51cee39827e2cfc5044e08947ea4fc59f8a08a480052678e1e499aab8c2c5161906de2d881b6aab7016c072828d2431551e0168025003e0d2cbeb51d9a81608a48ec553b8dc615e439c5487876a521aa9bc58f2a7554c60b5803b01ba02343349326aa5303fc0c897ac8e6f1ccc39b8284a5c7161c9714cbf808a32faa90d36b0afe14eca63c05509f9522624e91ea9d831b7436f8a52875f531ca448ec0802f096400b80090f861dbc3de8d5103e6197c2eb83af288d547e083810b0ae1546e2c38502aa2b19e43769100a9d71cc43978184a98f05ac7604ebd82d6059475e54c385360842a5dc0db00cd1e0e0c980eb0f051d7e38e86572976224c31997870d4e1d7aa5dc8e311661a943a054b99fba40cc111900e996b163c8459115196a1cfa354c71d0d5152c62c28504a94b1b7444c549d8e8e1524389548b804201ba760cecb02ca3b02a44c1691ecd313e0f081e5189d419683286a297072e0c60381e117492e0e0f481e5170551ee3319386a81700dca05546f806e019213bc27703ed51ae1138d2c8617087c10d830b22695186019808ca8bb435c8df545b869e061aa1dc4950ad653c2a1bc1cd0c0a086aa14c55102c1507e129828d059547668ec82caa83b29cc097540b8452018a9ffd3ff0ecd501614d887aa7ff216429953fb806601929fbc0c501a6130a9fac48b2f554fb63a593c98afe516a9d4c01d27514f1e90193b506554efe03e807b1d7d4ef633593c6a75300ac1eb52078322481c09c53a7837a083a9cdc8230eed4b5607b92d4a7330d443368a88a72703dc20d84c7233612fc2458478a7071d1c2e7526981d649a29c0c1cd055208629bac04702654d16b0482c52a3d4cde53f8ab90362284a998c2a723de42fa991c489090616d217fc05d00be0bfa97ec43325f92fa61a385710aea12541ce86292f791dfe3bf86ad17d11dfebb7870283fb015c3bf81fc9a1f1d1c68753218dea61da1d5c6cf0ae215d41d5980aa63b125421d53138da61b34293530b947e14b451d53018b2a053c3ce886aa5f3198cbbd52f58cd64e9a977c4a7076a1a6ca4995a0a5c7135c27e52df9122238a3ebc4390add070e0e187d70469410e2ea88851126410c2f652c980ae311a960c46127254a563a3854d0e2549de124823d029949ae33782d2a4470e6402180188efb016c3be52218c124ada8fec03502020594071814f196601928fac19f2b1d46f6080818f029d46ee2d781952b0145ee08693328f0f00d43c3516789d20ef28a9c64723d1453e079848b08c202a4010843aa27715e4ad5512d81ca019a88bc76700c9444e2ee8fe8a2131984a4e50d185360d6a850c15b21370d2c19f50998842192a846c647087941f607181b32332019283dc587220d41969fa8702a0a71b44364831ca08b196444088952756410e78281d904620a027fac349263923862e9865f11be23844718881111e1d6cb1b4ff39fd20914b9a4fe98cda4c8a7f2c61117813f2e37693a89ebf00ecac44d0f8dea343a522c0a5148918d62c08634980719646014c3f8afa30fa782c65930d939c63a594b49cb31964a5c4db3835a43426c4c3492a6d354606f94ea9a9b19aca524d41880251ba69fc0dd25e9326e2bb8c9a82b315f40ac4d3d8af24e6269ac6df2cb534ce17595d288eb064c977447388ea1ccc2394d3187de00e40324d2d8f8e1d9c0318007041d346603d91669a2f1b6cb7c4d158dba4e02689c6db2851344616782cd01ad343e2a187129a17011c0374cfd858a42b267dd1bb0e0533e632b86611a1d22b62c788ac99c30264b0f4cdd81064c0266bc081010e11e266ac083010e15d2669c1432275332e0a1831c97fb2f4c5fe4cc98da64d7a663c6cd306d330e1a58083010a032c06692992fb532fe07780aa997b03340174cb98da21b2418d4cb38f3a1d8a655c57d195532c61a792e8995f062c0c3810727cd32aea1d8a3d005d32a601781572f792b6e73f8fdb15b608948054ca582ae045a64ec6fd2591326e2cd933099331344b8e4c97a1161a9488c4c918df258aa643c083010a0d0a63fc72b0315311e0438c4698fb16a456b8c7b835a0cfa63bc32f0631254e5e98c7082b305644a94c7189b2530a637d22b0ae5318e15082a70c993166062982e98af00fc93b4c47873a00ba622c62f046d0ea61d4843a986b39fc8188227201530b636f960a98470abc10d469385661a4a610c49907d10bf637782fc947b15f42708159147a307ec058574947b15f451e8571087a0564870415582aa15c260bc6fb17a61b52605c0ff0322459256ecadd1cb254547e04c0983c208aa5fec6fd2c552f4e1738bd297f3) (q (ReplayFast.packedGroup 6 0x5f2475082291d4e4a2475c829f0c12086ca128ea52e6201f475a84890ead4a2606980c501a2181495182d70d1a50941a69288af933adc06894f6af8b45e474e57c1a70201f475257b984d20b52bdbc0e70ef9555614c8eb9051a3a9c3089554a3ff0a4414f8ea71d7203e424891feaebb11fcad8c399084d47b615891ecaa1b067402e82f921e646140a087c50026084a879c00d001e43ca9f9c07d03825564a868ea1044e487471552379d72035406384830912121c7588eb51d5e0f941f192370bba4fcc2cd84c6a46f0f8c87a859b218922e674d819f1d6a065c74e85f5038256c475582a51d4e0acc75c86f901aa03346be83e5246e5d74757862f11723a8486b802f02265ece8718eb6ab630a2c0ce82f92b62084a9d3c06f1c5548de2fa82311afa188c34395e5117248dc7504b0b8bea3acc145804b00ae38ac75080e707e651bc3b0917316163a941548ea3044a4e9a585cea10bea08c4bd78ea305463a9c13f825104522c2abd7c1bf052a0894107555581ea38ac74f80f91d62036406397af1d465554bd9821aa3af45748eb555581b203d471580f91d623a7cbd78ea3018e086c06c80f51c5603e47588e9f2f5e3a8c0e781d1005a064402d80c91afa0fa4b9c83eb1d6651bc2d987610ece1d940f387b70f8204fcaaa8eab05ee0dc461d57b39afa1204b988eb4af5f01f40c88295044a4afc46e954305ee12042418ea91d563ad475c838122155eb60a38e9a8c030a3430057ab832a3a7aba0c50d1d655cfe2ee8c168f8f0a7407b8403091a1f1cbd585f5216a5d0475b47c78f861f1c8c790e5027e465c17c93d71d56020c90e81a527be3a8406b8ea5054a5cfc75357abaa06487475057a78026083abd2c40301ee01bc0248ea104465b9c753579f881218249e083e8af3b03d406b579b83260a4443d47c180fa0a5c8c242118f820842902c28f052a3a9c9028ea4af33089475483091d455e361cf93cca2bf457c0dc543785160a3414782931d4a3a8ca1b8eb8af0f120c75c578588123adabbec6091d6d5dee34c8eb0aef3106c039577581ce019abb9c1931d3d5dc61848ea8aedf4524750576d860a3aa2bb5c3fd00e9557e03e955eaecf3a9419c8e9caec7088c1138eb71d4238ac34c917f1d614fd622e93f49173088c12888b8aebb15ac87a575983225d62badce9f01f6064c9488eaaaeb3148474d47c98f923a6abaac34b2b395d4e1148ea0aea30dcc7555749ae923a7aba7c6991d715d260c78e731d395d1e20496e6ae830084863573f837e180612882348bf718042fd573d87f64412408d7e110225e425dfd7df177e5fbc7d1c53115393c562d88fa29797199c3328bca875f0ebc78a57398a26142436a57318a32147c89a572d8e0a324ab95c0e303655bd61a496f4a6174c2c5235633ac662a9ab91c5250da95c8623d80590b1204c29afcbd326bd5c7e0a28a3b8dfa149a4fcca3b13f2048451841558afa0552b8ec58908e15c6eb8d8f4908963ac2b8dc451088e3abab8bc5cb0a9d5c4e01083e8a873036ca1c4135809a04d2b88c83f1052109a6ccc6e1065e3662b83ca17144204844fb570189ca388ab7fc32f26bd5bee230967cadf31b841938e04ac1b0144b0656f79fba403c1128e80adeb43bc0d2833cac6758cc53056f183b23622b77ca25143606c44fb56ed81ee342a58fcb1f16122cf2b74c0f500e95b9e07a8072adc7007c01683d8ad170484b4590d8ace71344b3956e1895216eab6ec12121b15b6e04080830b0e516a4f1c655251a278a637c081010a4712065c0cf0196021c0418c6e99bb1ca43958cdcadb30d1c64354d58db65352854c66f21515b560ec827ea7f3198c9fc56d385ca321ab68c08501060b948775471819e0334043808528e15b3e0b381b4ad9b021404196c4ad930214041834906815b161a38340ad8702741a4866f050e0a2412080f92e8600bab60c34904d60a941a181a501ad281e1a88a06ad7b4e2c1e584d52cd15aee1a496bb04825f5ab5dc02f02be5ef24b3c34912ce0a12215c66f059a3444179842b219d5ae612283491b125ace14396af81e202a2b53d4250bfe1932b50c3b91cb15a6e32f869c986f470c4604c29985230dab22c3ef2c895a1e525968194c604844fe567f885a192a614c3b91851509ea9986bb0bdd1dfe332877e9887039c0728df8971f1baca1396a8964b2c9462181e5171d59e632f82c52af149b602b926d07b1501ebad972117c522be32f940688b722bc22d54a38cca116ca5185f2acdb1aec177566b8dc2186ab32c4010c414ffe9ff8064acb71b84310565782b65a72272c4e50dc2297c3718aa509d22afc51681e921bf197c2f988890ff25fcc86f44e589ca53ae530960314b11396371965b09ca28842e2c1e90b89281e68883908b8b197c3bf44e58a5e596c36b84e52cae2a32272c52d2cb61394b358ab889cb14a409084e509d21b1c39885c50b1a166ca758a13140e4d448d654eb8a5213a42e2859b0b1a1394b2d81192cda2ac439787310e4a22d42e7818b29d62a6424f80890292197cb32566dacb659ae36b9656accb116c98d8558acb714a408c872f0e621b8ca688a9f09d21394297852d150e2acc56091ad117a217c2e2858d0b362aa462685588b8b1cbc392962b0b89595e37391b58e36197c8da565388c203ccb28c48b0985573633395ccac9b) (ReplayFast.packedGroup 6 0x1374b168523022d481675182951d4a0a7475c86471d5e0a6c75583391d3a3a7c9028eb1017e02ec07e85b10aaa5314ab687a2a8333a8c14e849b1d71481614e8eb906ba12449024643892e190ca0c571183425d241838eaaa7bb4e4471585ad09024fdc75b83fb1d5a34c4bd587610ed621a4422859511b2154422285be99d3016c2d6848127ee21ec41e88d9233e11142df8551018107466be97311d6a073c0e897391d6616b475c81cd1d4a0a6403e848327ee00b400f8ce907d248841f584091d5a38ac02d93a727ba136489a85251d36067cbe253a78906127c757971b233e18bc1cc971099d33ae4064849307c2194c9d383f319d147ce24184871d6247cc7575741833a1d9402e93f70f823a943b0800d10f60a6c75186112849571e0ce95af23ae570e9fb8d7d00ca0fcc75b8eb30bfe5ce2ad7c19d00ba4fdc0018005006e04e475087932842184475c943789060a7c8c252dd80be3a9403e876110f649febb98eaaa25b089c896520790160fac2d993f7240e3ad42408195228b12bc22291450b7d481e75b974f07d616cc9fb849f09360ad42048603256e38ac07d8ead1a621d9c3b587b7108a467c043975b25225d440dc519fa7ee127c757971b08fe12ba72ec49b06ba0a9cbce801b1cba3ada8a2c5510b29431e153919e9a33088c750917f1d6d311674f89a381c601923e3c29918891d5e07b80728c5718ac0108eb7218e008472e8ea7286e3a7c07483a31d5e01fc1cd8ead1d6211ccb8d847f0a1a3acc2d983ed095e268c41e975910f518ae610862b0d035df4751462b8932148474d8519184217d46be862b1d621a049fb8eb70c06438c75c829d1a32543474e83371d551a063158eb109061a02315c5210c561a0675c91051d6d18ae74f8e9b03225e943e3435d86ba38ac31583eb0d010d7631583eb06ba3ac49fb87571d46034c1f983ef1d663ab475b92b70a1a17d430185151d6a3ae474d95af053a543468c8eab034a3a7242dcd311d5918ae1ae8eb10c56120475a97410eae3a8c1ae8eb10c56120475a81ad1d5606ac74d82f91d3e069c9eb93f70b66571c903462b86ba3ac49fb87571d4606346bf91451d3e4b74ae18eab035206940d68e9b27ae3ad42d8927f1d6645948cb829d0f32211442d880b095e14dc29985970cc25294373862aa4ff49fc71584070d01570e1ae8eb127ee451496e8e9f0eae3a8c02f818d053648643db95c31d3606ac75a85b10372571e06280d106e20dcc16b8ea6ab871d5c751835d1d624fdc14d950ca5bb0d7475893f70eae3a8c03d80b71d3a068c0d28e9b2a1a3aaa93fc35d1d624fdc3ab8ea324fe01ec001800d1d3a068c0d28e9b1d56571c96e527f9d6e3a7c1ae8eb127ee1d5c75180d32b863ae430192b71d5a5f4414d82951d563a940d695c11d6a34c4b8d85b124fd5f4606995c31d72180c95b8ead06ba3ac49fb87571d46017c0c697c5a30a1d9469855c386ba3ac49fb87571d46017c0c6829d230a1d9469880651d5a00c4002839b07f649241eb953f22ca5f129fbc0eb1d3d45162fa91451c565e1406980c529160fa28a2d3f70eae3a8c14d820b040e3aacbe89144a7ef17d406993f72a233ab495b8eb6a7ef0d7475887571d46017c0c680391a6254443b0820903ce21ec03d800d1d3a04e40d18e9a86bb0d74715840306ba1a0471550938836034c06280d105aa4ae4263909327ed1a06062807286bb0d7475581a9034a3a7c74d93d70d022b9e872813a8d033adc1ae8eab035a3ad40d48e9b034a4f5c74f80e30d0256bc74e807b0eae3a8c02f818d0ece476c7508ae7243156be24484851d72570c7574ae78eae3a8c0688295051e5f4a340c3eb081a3ab401c95c72b190d7675b87571d46063406980c501a20a6c1ae8e9b034606ac74e8eb51d3e01ec07186811d4e56bcbea87b115cd5f563ab8ea300be0634a0b887b1d5e122475c84012b870e8c88255af86e24ae2340c35d1d363a7c07181ab1d6a3adc3ab8ea3031a034c062822706e61a04573c1b90b5616bc26384171d651a061ae8e9b1d3e038c0d18e9d00f606ac75a87571d460a6c02f818d0f661ec48c7887b2b862b9c75c435d8eae3a8c17c818d027e1d5c75182f90536063406980d10f2e43941c991552b5e08941138ea11d4e4b4c95c826906e23a7c752835d01c601f40e094df0d0217d485f8eb8ab5f1d5c75182f9031a0344aa195af229a039475097d39d4a3a9c13492d2afa3457403457c58a2a3a6aa88c7571d46017c0c6915b00f63a740d181a52a215e6622e84c2ab8702d405f87571d4606342448eb5035606b4a88c7c91d554a7e94f844295cf02d405f87571d460634069858d090a3abc1d187c90346506457386231d4a070411d521181d23a7a8f3c0e5281545160d481a52f8a3a6a3abd1450eae38acbb892108eaf54448a28e9f01c606a47558757018a034403187610ed21f440f5979904324e040dd81c51d4a3a84ae1946723ce3a9abccd771228b4514be89798af935db475557999d361d5c0c680d11c563a7c071813f21ca1d9c03180371d6e53dc7505511806e5f247505211818a0344a8847578eae4516bbe80c501a2484410d475781a238acbbe9145043e3a84bcc8e9b1d520c143ab8e9eafa30bdc06897cdaefa087a3abceb701a21d5c17b92898c12087a3abceb71c56038c75580d11afa)))) (q (q (ReplayFast.packedGroup 6 0x105c38886030c3d095675b836f1d4e1664bbc8e2b1d3e4844248849f0ad201a43b481eb04aa12441ae811501ad09563398d7b1afe0acc1568eab1d4a1fac12a94488b3312441ae85991d46089c68c8e2a8b330ac430294cc8ad30fc47568603256d0e0e1cd973c86df3adc2488d7d01f20a9c20084c3063e3aa407c92b9255e19bc16a431f898616042634111854604420ccc195282d045e07c90c6816b04541ae80b5054e480208ac007004a006c0138eb70c061004a7d40b59d3e38ac75380b51d463a7c71581151afa1844b98821a816b045405a80bd017e2324aba8ea905ee3aac88583710706045c9eb8e9d033216ac0dc92830f6e17d4a354199817a56fc2a891d30275045e23e835d01ae35f419b81172b7e146428f85610c1e1b54a64863b29e9045e65892830ad2183a08ac2b105663a8caba8eaa82235db410c400782223a6c0cc81111d36001c2fd8ea31d520be475585991c560c7c08a85f505ee045c1ae862b0c863a9c1c0836e8c87044474d85991c5604542fa811701fa484411392451a5918ae15282ab1d4e3a9490882272abd17eebbe81148b3304541f1801d00e10c7e2cc831f1d55166608a800705ee044474d802905f23a8c3089381246e086218fc31f1c5611f408a802306ba166406b93df056648da2ccd78501ee18ac75884811d690c7e18f8115000e044474d8eb70c12180c7518eb905f2089c2418eab1d4e190c758431f816a02f408a85f502223a6c08b80fd232e43946968680827b3aac9ef8ea4822b00ac08a83e9027a165c758413d82223a6c0cc813c82a31a649418eb8827b00ac08881511c564fdc74d80fd232e04f487284830ece3ae46988ead2e7a3ada0a8c02b022a1de209ec02b022a0fa41f581111d36045c07e919722ca43940019116822b044474d811701fa11f424c8493091a3ad47578eb1033e01fc9fb9164800f044474d811701fa001c23e84990926123475a8eaf1d62067c03f93f70281001e00e8599000e3ac408a96591c55045608a8ea7242200ac2cc83e90bea045c09e90e528d61a0208ac0071d6200ac2cc83e900460d7408a80f9242a431c9019236800f00ac2cc83e90bea045c9fb85fb1d6a1434759862b1c560c7c09e83f31d4e1e5c872815122aa1d9c7518065000e084a18fc5fb1d6a14347598117027a1e5c872915507e61d9c309831f1d4517ee9fb802b0b320fa42fa84dd02223a6c08b80fd1afa067c240814100f643cc74e8ea3022618322ccc13d21ca1d9c2fd8e2b0b323a8c0a88ea70b2e3ac4309d2111a623ab49108eb682a300a41ae8115054605422ccc5fb1c5604f487287670f2e45541f58117063e166475380b5022917ee09e8799108a0fac20183fd080e3a7c7588ead1d6616cc8cf92071d4e045472e97868b333adc20083fb10b63ac218fc227225a001c106419983223a7a09ec1111d3603f409e411582223a6c02e811701fa00ac08a82a3054a0a847518eab1d4a067403e831f230a4fdc75881990b2f100475b419987d217d4a6e879529bd04560888e9b022e03f4015802306ba35f406b979d01b238ac74f819102720504872807b00061d9c74e8065022604542fd4151a3e6481475c4111822e03f40158d7d021a043c0888e9d00f605440cc85991d720a9c1588ea71d46484402f85211d6a165c75794c5090a45c22ccc1510b323a9c08682a50542043c1a245998222043c0148d7d0b323a8c306814304391666bb192110332054406a810d1d3a01ec01585211d6a12242cc8e2b0c2617d43bcd78507d1184e90880c72ab23a84bc2921c8b3306640868e9d00f6045c0a880d50222043c0158d7d0b3217ee1f597b28b331de43be85f5007254420ccc10d258e3a720a8ce9f0bf63ae4a0c810d1d3a063c0cc956d1d5e17ec75c802306ba166406b80d90c263a8c02f807b022e03f401592190f021e8443781510d06188c94f41998b32043474e807b021e045c01585f507d23adc28a90fb07d64adc20084091d663ad47568eb119d238aa0a8c10d1d3a063c2fd8eb90cf2184c751805f021a3a7403d811700460d742cc80d701b248643d0956d1d5e0664088810f01fa00ac6be955f1d4a05442a884430c925c8aab6c5fb1d72121c011835d0b32035c06c86131d46017c0868e9d00f6043c08b80fd21f63ad40cd917129894b1e0c78e9e8333008c1ae859901ae066475586131d4617ec75c97631d4e3aa41838381187517ee2cc8eb70222043c6be85fb0d2121b61838ea88b3316649fb824c8c874b1c754459983323aac2cc8ea9060e5d222ccc493021a3a7403d811708fa184c751805f24321e8407e8eaf298a126475a41998332126c0cc8111021e35f43078691033115c6221843d0af615c22cbc6432e450666011835d033203649fb80d7049b123475841999d72043474e81990c263a8c02f807b022e0934a0c921910da043474e81990056008c1ae85210a2a3ad4759873d0b32165c2a885551d623abc96284b10b7d093637c810d06a6044408780291afa1b542ee824d06895066087810d091243ec75a424daa0e0932309d7712831183630686130da950660148218822f045c14580290432045ca0c8eb9053e5f22a0cc117051600a4902c6110435045e1458ea3053a3ae4a0c868f1d460a54752829b1d560ce40158023003a5ed414e8eb9005235f432292051d6a) (q (ReplayFast.packedGroup 6 0x38ac0ff81d11d46089c09e8eb106ba0c0c75593df1d4a04542fa918d22e61d8411d8ead07c6095474d8197033e3a7475a80830a32143406b8b0b117104561818eab04aa04f475881ff022a3a6c0cf81511d69045609e8eb1022a074475181ff24221a0471585150a423acc75a83f30b5a4f742cc8eaf108212bc2b493fc86075dcc12ac2551d4a021409e8eb103fe0d7418180d7055a5d3a181c1ff027a3ac424d974e84ab04f4758811503fe0744751828f0d0238ac113921100b601f4aaf91850bea1d9411d8ead07360954a7c974e84ab1a0471581ff03a23a8c1f58598847700e41f79774827b09543408e2b03fe07447518227242208ec2fa90b91d5a00e409e923b105504f62cb848d047617d41f4839706063abc75c835d027a49fc9ef8ea50c5e0454904842684770c0c7578eb9091a0d7409e927f27be3a9431781d11d4607040ff828f0d0238ac113918d0f86463c11d413d86063abc03f848d022a07fc0e88ea3051e1a04715822724220d7422f955f063e04f222fc1ff03a23a8c147921106063abc03f86811c56016c08a82270bea42e4756803922b50c7e08a81ff03a23a8c14786811c56089c908800706ba1d4c17b8780860711f42fa83e31d6e0c7c755811503fe48440e88ea3051e543474d851d074612346be90e3000e0d740a383031d510c7e24681150d0238ac0ff81d11d46089c908835d27be3a9475b8401272217d4622918d27e63ab48b980390ec244b41f88eb30a2a143474d819f1d69045618f8eb1022a117c75c84871d5e11f62cb9390863f0c7c75a81ff03a23a8c14792110d0238ac11382a90a2e3aac241847f1d723abc043929088bf0d7408a8eb9090e3abc3f7847d03fe0744751828f24221a0471582270552145c75593df246d045618f8eb503fe0744751828f24221a0471582270552145c755811525210c7e0ff81d11d460a3c90886811c56089c15485171d560d742408489090a3ac475c8eaf05661fba154c5211d6a12042448eb104aa3ae205ac0b51d6909362b0816083a307fc0e882b11d725dec2cb8eb703a20aa475282b11d7207fc6be8609258a4e441d38eaf0ca618bc12695cb193a4e24754424d9d4a0ad43408e2b1d4209fc114824c84e707149e9424d84a22c5a0e8c1d11d620d7424680d7004e3adc30484012589074675b860903a218241ae849b299907fe3408e2b1d4e3adc1398eb103fe3a8c15186090c5507fe1398eb11d4e0d7418f81ff090611fc75c8eaf054e29920ffc31f1d523a9c1ae81ff1d720a9c90780d707025b320ffcea7049a07fc752829504e63ac49fb86811c56016c22f807d230a1f14a6f82f7063e001c1ae87791d5e021c06b82a51d561e0617c97ac8ef307fc752829504e63ac49fb86811c56016c22f807d0f021f640e0862f0475117e7548ea7252e49fa18fc1ff1d4a070414a86811c563aa41398eb127ee3a9c02d80d508fa1264249849b1d6a3abc75c831f2e22067c74d431f80fa1e043ec877883ff1a0471581ff044a1f220ffc2731d624fdc753824d06ba3aa422f9203063e11f424c849309363a8475a8eaf1d7206f403f9503053a45543df81fe88bf3aa41398eb127ee3a9c1268eb70d0238ac02d835d1d4a01f414a918d0f8a45543ca845f01ae11f424c87811d6a1efeb8894e91d35117e75280871276117c75747959d4a01f49fb86811c56016c15382a51d723aac93f943688bf17f430186531d7218bc49f431f8f2a3a9a139cea706ba3adc24687bf1d46117c9018ea503821004263831f1a82093416b82d324d60a941278eab04e61f0c8c7946684e70b4c3408e2b2f5e537c75082f704e63aa4b1c83268f7f0a8c30494cc88bf3adc246840104aa3ae41ae92031d4a0a6418f8d41088a07043df845f08ce3abc75684870c5e0e64213882d0fb208ea622c40d2f312fde9c091af050d1efe6be92af1d51093675b85f50c3a0fac1268ea31d6e1efc9078eb9053a100420283fb1d623ab4622835d24063a943408e2b00723ac49fb8eb3049a3a8c2418ce9010e035c1528bf699d33ac49d385b31d3d311624c84931d6a3abc03f8ce88f7f093475185f51d6e1a0471587bf25460b5475c80d505160a9415092b71d5a00e430e8eb70d0238ac1f584011d624fdc2418bf7a5ba31123dfc24d1d463adc3408e2b00b60d741668bf71d624fdc3df83fb1d5a00e46bd8ea500fa0a540e08ce91d6a126406b8083010e3a74757852108fe0e648b78e9a99d30fec75684051d660fac3408e2b2f5633a26bdc35d07c2480a3dfc5f50c3a3ada0f9c225037a00dcbba81f30f7e1da268cc67516fd2fde2fa8eb706ba123490a8401004e0fa2126c5f506ba0a8ca6682a30d0238ac315824c90df44d410d46818d023ada42dc06f27825c4a3e4cea71d421e5615097b88ef30b5412787c68d031a0475c8409220a00840384681ae8e3a9cbbd841b0ead190e02592748c5718ac24d8eb703a307448f0462b8c1e0d74a66461386ba126430982a30c1e5332309c4991afa3a9c29097311d36184c3b081e7043a086c17b82af027e0674755460fabae03e475885fb9d520bdc184830506023a6cae38eaa8b33089c908923c8ad30e6c75b86992e7a3ae228bce9b033a1f22285c3f11d5a123495b436f828e142c28b8bf684ab09543018eb684ab0954248922c84ab3adc75482551d66) (ReplayFast.packedGroup 6 0x50220ffc66f171507d67218f73044a3da20e8c481034221ea0e7c34f0721054602392ba8283120407084490aaa053c3d187a1105e1dcc2128009011d04f63948c7e827706940c0413981d64ad208ac39927c904460288c46817f1a2434884970ca1003e040834b001d02d6078826b2821003e0508ca8800f19ac9784005800a0bdc05a81411d45001600280071d4d001605a8ea3000a04f474d8115017e3aac0078ea52aaa3a840e28110801f02fc75580b51d46003c09e8e9b0d0238ac08a80d9039a0ce474e9183006200dc750826903e902fe08a80f91d6202d4751800f027a3a6c3408e2b000a02fc05d80d9053e56bc75c80630ec25d04a9e40b59d520454002828f1d4e0a6c7558381187604f474d86811c56045406c80b51d42476c3b081e7000a02ecabb40b5800a0a6c755828f1d4e0e0414a820b1d49003e00286811c56003c751828f05360a541128ea71d563a947508ea90702082a007c005017e045406186811c560d740e88eab052247fc7538eb10bf6073a003c00505223aac1468ea505263ae41478ea32eda4242002c005040a3a9c3408e2b044e003c7514005800e1a04102811501f602d47578e9f027a3a6c71581391d4600143b081e722e6165c9c885f52f4e04ea05ac13d1d361a0424384850169001674f81391d4604f474d86811c56081408a80fb1d4e03640318151000a3ab485c85f515ce51aa09cc1ff022a031cbb786811c560814753811501b2502c3b087d1040e04e4752420783fe5df4110400f840a3a9c3408e2b001e5d4a102c007022a0324063835d23e63ae475b8603217d07fe00380bd027a3a6c08a80d90d0238ac17b81ff1d460814241847f1d723abc1d18eb72e7a3ab48eb8d30840b04f474d81150d0238ac75880f91d3e232475341ff85ee02f409e8e9b022a03643408e2b001e3a840ff8eb101f23a9ca87940a83ff1a04715848109063ad475c86110c2502d605a8eb8801f045406394f71d6d001e00780071d460746bb68141822a031cbe64139837e1802003c007001e04e409e8e9b022a3a7c0c880d90d0238ac02d9560800f003c09e8e9b022a03643408e2b00b6089c1128ea71d6e3a8475480f907023ac474f8191027221ec3b08007000a459209cc07d00f65d9a003c11501b2032406186811c56001c6be8d3100ca3ab41f980571d66492438892b707360cb45e98c98801f04f474d811501b203243408e2b00b63aac0ce800f1d4e03e475881391d460be495f8eb702823a8209cc00f1d4e04e475581cf8d0238ac8d78ea1006e045409e8e9b01f23ac40ce80d900b646dc9c081cf1d4a1f043b295c2801f04e43408e2b001e08a411381ff1d420714751400f822a03643408e2b00b604f474d8eab033a003c8c287c50f26074475182f9040a004ca6e41d182721a0471581d1006e3a840e28115018e08620e8c13d1d363aac0ce86811c56016c08a80d9001e456a0a8c6811c5600e40e8400f82723aac09e8e9b022a031c03e8003001e3a940a88ea1038e07fc0e8876122e608148a48ea2840b0be410641ff822a031c3408e2b044e086475141d1822a036434080631c55054609c813d1d363aac3408e2b0452054475182f9125d0546be08139827a3a6c755819d022a03643408e2b000e0bdc0a88ea303fe01f403f800d1d4a3abc0e682051d5a4b2475081d11d6203e4753813922ba502a102c1ff001a000c17b813d1d36067408a80d90d0238ac1028ea701f23ac41f7942300c908160ff800d05ee04f474d819d1d3e04e43cb839325e507fe17b81d1022a03643408e2b00b63ac407c8e9f08ea3a9a0e8c681022a127c07d86810bf638aa0a8c2f7027a3a6c755819d022a036406486811c56016caa192bf044e3a8475b8ea701f23ac40a0c15110f646140a087610f8a004c69882131d5a17d495b4151822a03e4758813d1d3603643408e2b00fa0034752813926ce439475687671a6104f609e8ea3040a0aa40ff81151d3e03643408e2b00b63aa41838eab03260a6c43d807d1d4a05441b8820682a304f475186811c5607441128ea102a2082e13482d283a304f4751820505ee07fc8b9811502a23a7c07c8eb101b21a04715805b03a223c48a687651d4a21b4755819329860a6ca1b85f510f63ae4a7a847f0c8e3aba103c13d1d46081417b81ff10023a7c1b08eab03264342102c151022a1a0471582051d46183c37c8254840b04540a88e9f0a423ad40ca80f91d62120428a8eb30b661a0471583f319d607fc06c805b040e082c1f18b4918c226ac102420b96d632144868205840a21ea103c11502a23a7c07c8eb10a2a3acc2d9852119d63ad40ff80d90d0238ac02d85f527ba3abc0cc820704162cc212ac115018e35f428e94ec83ff214c3b0811502a23a7c07c8eb101b21a047158eb70a2a3acc1f985b3134634c429980311d5a138c92441d1822a054407c8eb101b21a0418f8e2a82a314547598ea7027a3a8c14786811c56089c08a80d903a20fcc7588eb702a2142c3db85f51a5907463408e2b1d4e04f475185990f6a05462908eb50a2a3acc753811501b23a7c0ca85af03723aa41b883731d560c1c61d413d800e0d74bb88146822b095408a84992f563ad208ac13d1d621a0471581ff03a23a8c113921106ba0c0c75593df1d4a04542fa918d22e61d840a8831f8a2a497c75941518d02))) (q (ReplayFast.packedGroup 6 0x88c805529981c24a62966c1e72b214b1e24b843aa58316842e452bb8b465c7a95ac6610cbe341a951c21b284a0a8c13f529f8cbe33a28bbc0cd17a645da576caed024231e2924c057249145de37e917726bd49e606d9278a533112423f908ea52f0fac03350bb89a242ec09b416d82425d840b6528f9b5260ac530527f954a28440908a5ea4fb14ec9be52758da20c6a938c6dd0dbe2c8292fc65f16a1495633092548e2b187438a49ff93fe29c292bc65f0cae2af292ac65f1525491614d82971ff148f669396a3160145260c79148a477198cc0a52378cca5b7a80fcd31203d1e561748794a3fb063c8fe4b6f80722dba916c6e32ce5488606f941ea43b197ca8a521183225caa905c07d2ab528f60148a3c99c30d3c670497d8e3625f2903c4472eb913fe2bf84fea40b03e408d4ea58e963a928f6c61123d90b4607c82d08e8716143a151ff81b64fea8f9c0332975478624592c0a2a7125c8a951bd82ca46f2661c027198545662c09158a3b715e499a51d780f24efa8e9c4d12a4146de0799636a35f1c6cb48519f8e365c2a63ec49518f932a61a58ca8a1b7199486d4d338dba5a0a0e6c1cd1a6528f600e8a3ca3271994c1c497d8dbe25f28c1c6672bc145c63339788a2df15dcb794cc38036330a45ac58111694576173974ca2b31d2ca6c4097812e58528aad56f2b1d45361fb827ca247014c891514981ba5b3a88cc12f0262015469e511784a65182885c051073a118c1eb50fb89165e62879c1a527bd09360d3810702ee09321bfc37f070a1ce286ac56b21a90ab6156864726314346096812b0bbd087e157821ea18f0ee4296936ea15b1b643aa973b11061ab4a59509dac4e1c1a848c53f1afd407e854814c9f8b19e4a244f978cde0cecb3a97b49ee7161c4984f698306099a75cc09901f53adeb9d87010d66532a75ac69906f53ace30b948e9d63152c9cf4eaf8cc25f0a0ebc21703ad3ab633c88e12a4513fe2a484fe9d571d2c2c1834f275a145a626c4cd28ae156408c8c4c9d5332bc1444ea78cc65802752c5830b913a8e34b83749acf19bc9974d618ba6577a3dec6630ea91d3e33197ea82db04840b642df8cee19e46b041f19aca19d46b3411b8922131a00bc223037a017c12c803d00f21f0c00b876f0f7a1d3c9148d5103e20b7c330811b21b1169e2d381548fc70afc3f14ea18dc21bd47e286d49d3f174ca9192df0bed2f6e32f867717b6396274ec6510c963a6e1568690914b229434d44758cf211d274cc58509f93a1e02a92709cbb14ec2cd92db27ea171a2fcc6792c124b7c2fc4e5b8496075a726c05524a9392e0f496bf0c6d0c6e18d831d055e21ba724c2c52065390e33098169c571b749a14d7f89a24d6427e8d7b80aa0e6c1eb4d318cd6428a696c6eb28bd2516254894499d706c49054ce983d221da66dc4d9269d18c638d863096d300fc1de939b011d21de36f88b30e4622143fc88769563199c0f688810fe221deb3685ec8df3239c88c46b18cee52b22e6c5cd0dc61cb415981ad19d634b46bd834f0316041c04186b10df22b5c55184788df31c94371872d05e622d463f847a8d6317346758d7b069e062c0d68d2d0d62056c8ce46b18dc61cb4159849d0b360ce4698928e8b9b33a46758d2d1af60d3c0c5811902920d4c24e86730b1a056c19b95bf0e964a0c5f386f90caa4ef42e686d52ce6132c2838fc50b9e127c25e948905f22ac443b8ce71a4e341c3588d3a9563046443b8ab10ab22184441884b16d2336c67b8b61290e2f5a5b4c4f107722da243bc8770e891ac61d986b09af735ec9414d7dae4210ea6bdcce922161bf41728d7b0e5a173428c86d49af70acc0d68ceb1a5a056cadf910b093a0d2c0c5833902ae0b9404194890bba51f43288d3105e62a8c23d4d41832206d2698d655087534b61a5818699d715f42c195be99d306b4159849d25224f7c041929928b651642be919c993318042f3910d29c904562438114990b3a242248e8696872d0c5a28b5098ff0154b2a83d898c300cc01e803f1cb52d2e0c8927c968b2d145a183b316952d0e5a18b44988b2834550812114b53026c0991931cb12f9e3a594c8978319dc7824bb9891610ea5c5c4850b5e16525b7c3f1237646644d14b6ba4d2456492d4b4982021e1a598c48527d12c2e0c3804d03092b9e02d8227051e456a532c7550d6617aa4d5c10b29a524fe083816092770134b44492f809a02a2464c66b2a7122e632f95fa8bdf07a42f782f490db21b445c8e4d044a3e5a45cc2290446392a436cf891c92089c7c3482d809201c23f1c6630cf256ccaec47d98cda09143e4c349050d1efe33096008f471b7c8564797a03e3fdc1128e988f2b5a749da8361021a5094190478187a2566a3bcc6b321391a06394847a8c572d9c0f4957305dd17bea3285ee8c270afc604460faace0cf2300c02b004204ba2ffcbe709522f222fdc48b08c210fa2ccc4b72191165e1a3838e8ad32f0432645178e960d3c1c7450b8bba18621c6c6e10dee1d24a4691272d8e0c6c1c685ff177111f633784c288eb197c2e9869b292617aa22fc25d0fc60bba1aec7f32f01040e0819256863f19b4af282810ce6525a181c1e916dd0be633682450ca10aa66a683c904ab00bc2f2824b043310cc952420d8cd619bc0a6420b81e6029a103c34b0dc64b32102c71f0dba) (q (ReplayFast.packedGroup 6 0x4c0604096c0968b1614b5e419b83364c023bcc44516891c863908778971706545c556c981d25e6a09cc195027105060cd81408553515415456b98cda5ae2977c66525dd476607291d8836f06540db522380fe488a0e1c29703855aeeb6496baaea35eecbeb4c3da0ce30f4522574f8042028c02a9668ae9b0e7cba4c05507b52a3e1db83b5151d5d1e2978aa68d0f0eb434357418e4e1cac14042d984ea0b62586cb0d05862cda884c423221149f6533852d14c5351e3a5927c96ff1c6c5bf4aff9a46351cb4c8afeae7b19dc6ac57358dd61ba46464c7b82ba5cd42b986d318f55cd60ae8574ae630fe4293572b991614b463c572980a600baad0c3472b415c8e1a8815703095a0eb418280ae3f0b74b6e57138cde4a72b88d5952a955c0e1958516a08f1b8c82356f38dce1d02b6fd54b19255b562978a9ead9f177c30a56c781e224bab4fd4252d3d5afe02780530315441e2c1874b220d176e17285daad47042c5514b7f8e3a2dfab4fc21b05460a02b4ac2a325a5499606380d509890df61be926499a7334c09745bbadde16ec5124569a84a15a2b48c1430641334e37e8cd2ad1328340d88ab4ad075a54142567585460c2ab39c65b08465a7a057c0af01f559b68868ba08aaf155c5595659878e2e52b21c665113159062bb87389993332443745a789b2169aa82c34f2a0958deb658b22ac4f134429e8500ac331b8c26986d4982f1b8c26b8c1686db15bc39786d486d70dac1b680d686330c6418e836b2565585622083cd014659a29fec28127fa0a12aabd1d32aad57ee2978a4e89931b9c2c784c8abc3474c29d955787ae555aaefc1ad01ad576625a85ce8b2f0d842cb55c78cc256220e8c29103a1570e38d871d1ab90da61b480d69fe70d247f94be589b62f9297ac5830e961b9c97a85cf06a6127cab982b520c956fe1c08d88ab670cac82e55af8cee3abaad0c6292fad49f62bf927cab3714ecaab532d8afe4cb2abbc5810b9d55d61a880a50b12061a72ed3571cb955ce3a581ce915f0764457556f8242558a673cce72c062a1a673cce519ce319ca76c65f1a59410e33b90429d5751647558ea4a5eb53b446d46878b124bd2342c6850d0e035a5a5c037169555b6342849325e1559eb278320aac31b6ca23497992f2576283dc6e320f5557e29483ad02324d72aadc3ad02325e52828c87f11163c12457c3ad115d411e2688be49def1744ae44ef582a63442746d0511c6738cc22484471de938ce82384511ded32166428e8d088e114471950519df241442259048a89b5ca4a2651959dfa00cc06d9194a0cf0d448335227a44e0a02aaad0d727a555467398184940328040908a4eaa9b0ee454055438eaa443ca31953d82324ecaa9cd2331fd1390e0d88e42aa43359c69882e2a18f19bcb2f46af8772431c35686af28ee568299fd237267d4bd61a880a5148a0624210978aa0e30d3c2c492f4a0cf19bc0528286a0871d6c32f90430d393e0e83890670aaa3e0a8c0c34923015456122973505f15066026878085530aa41e88d4c8433086419c92fca507127491542198cd610cc10c864f0bba4a0a66cd34f0d9e3362672c71b151933662bd843304320ce42b944ed99b213b467247d7a8321f5c017536186964d8212ac3d725fa057c12a5511a4661b52a86c2ed025d53ee2bd9242a9ef19b439c534b934e4d2c1209418a9eb0f2474c4e318cda4fd412282f90c9e1b44b7a8116955b085c5564c85990a38c2a76c58d1d4935be1118d6e9e6b19bc21e42fb84120bea71ecf351c7a089479354e98a9a449a9b4c57926d139567ca8e55044a3e82a72c34b2aa1537e8b98761225953762a8843aa9b315440a754d391021fc4b368636a6bf0b749af54cd8e3e33a2a65c351014a19bc14450c78cca431aa64c66528bd53160ca81b4a98713e455154bb8ba6601aa56c8c90d9e4d3aa4bc24b0685523602a9818a30309149aa83410da20b940d691811fd1522636d96429a6734cc17886b70d7a5902a43c5870a0918ce319869aa9071984a41546b8dc629cc27a9122a80f11244604b25a80e2c92816c62f20592eb6ab88baca8cf3ef42d99076a8c30d241444ec380f201fc76145678ace12541d4544f85ca0d123afc6770ebd50de1a4833ca847111421e4c9d8afe14125fecc9d17f9507e36a941989c2137c0174b3f8cde166258ccb1905862cfaa0bc10b2b754dfe2bb937ea81712fc7f5540985f2125c7f453fd809e07ea14ac1c1052a08da659d1bd1966018a9fdc66d0bca090c32653f780ce47cc01a8004a7eb0d2412291c48c1f1b7c0909564868b183c1a2508d892e423242dc4092f3e1824016885b018e086a41dc08510754fce06280d3098d18ce22784470c654a76371929ca7d30d1c19e50cd984243327aac195033e3d529f2d3e51f7216b4bec53e58b5e5f629eed703165e07940f48b98a7af012c1ed53c189b2149a9dfd7b52739033e06784370ae615d494886cf0ca5018e01a80e300c54ef6169902e85bf03e426341f185be07c28d8d1b1045d4eb6052866f2cd14e9e9d38d050cd22fba9d3c6670cca2f229cfc433000d4e6ea279456a727293c52b852b14a54df636d9618a6df197c3aa536798c64ae29afc6eb2ac54d0e25486a2a66b0224b6a532f8db2553298cc52d28ad4b7e29e8130a5bb42cc9c950ad8cca42b296dcfdb2062) (ReplayFast.packedGroup 6 0x1b44bf39354adfb0be4a04843aa86b1994b7e426d867250d2103c74b040e0d8413693b48f7f1efc530571d8dc65c723dfd6030f7d608e12294432d8a3fcc24b8ef4984f19dc31947bf8f7e309ab8ec66d2f311c86390971d28bd608638195cd2ba9607658d8b772b9a2cba252c5310949606e10f96f6b033381cbdf5817ad2e3142c0ad4d113f2604e68b88bcb02337546f582251aed603e04180870ae55a7e52e81e916f1559e1a795168637050c18d5099aace5a7a229d48308a619cc84c57fb8e3e2f8225ad459096a5fea93ac6cf24e9513e2c3812d0315141e2c3834f0702062c095944e85cf172c28385ce83af0b9c0eb4cd389a24d64a63860119a5104602c802e842b085405f440d88221032be7d7cf14ad5c8e2c38b95005e13e4b91580d89561322ae9c74d2ba539ee3758e7ab01719849a1580981ea0a22c03c71f2f7d3da67b487f4978719843318bc2b00b3f6c73f822920612bb6b008aed265d5dce3759772986f30dc93c5801ad7201443ec57ff8a5a2ae2ab3d425042a489aa83d5672a0d5ff63308cfcaff715045875747ae8e2a32accc74b2c814556bd8838106793dd62979598976b067c8aa4b19976a2c62637c0c3019a0b5c637426184c23dd2a25c0850102030c066944aaff3009401385e6afeb105423d54f9a2c643e4142464fa72253e432757efa112593c293426d84da55cabf5c4a9143d2ed61628bb4885b10b406b5051a0a25522bf3d6f502c14b3e86b92ce85b3013c16c57e58cc233fa5dac2bf17695f8e330865f1945497e330925eafc3198c32f8b12afbf0fec3104ceb858a33aabeed1f72f39347668e83b91a014eb62c493acafb7198cc1156c385e6433a67ac4a72d8513b667a84eca4831b6c92057d79276173abead261073e179abe9c64d0c9e178c21d49ab805e26ac0828526af5f5ae402687d8af3f107c1f084c495032a4454053398ba24ce264fd455193d5c763569676ac3f198c32f8bb29a871c6c38f8d42a3b71b6cb0f4cf1a722476ca018c20993f48ccb0c4c65993e33c48d78c6499bf33b4668842319bd069619e81a506855ace9c890b70c955a265648677159959c638d85ea841701341054a7d94fa2842b31c58524855536541954d150d103620685ce8c77179431d561b8cc6197c52055f9af5e172275bc6ab1d6d41fe23d8d2face211e231dd2330c760214bbc4ac5958a19e456643c5878a19ac21884b72e3910e60ad857d09be10e42ba4d2981aa598a26dc4db2bf1345669786771a51139e4598d15285a22142734645818e0324348463b8d1248cc322863b019a4382697d61b1a5d320638d871f19013496b59828099eb33d469283b3076e341267ac3b5076e33d255bd07f2f3d29f655b81b114f959de36d9676a05b40b47274a79ad1229e2870c5e32ef2438434857d188624a92be6ccbf030d5cf633a973ca5cb10dc97257c98cc6198432f8bc4af8b1b3436991dc992b325438157c38cd602fabe0c6212f81555e29d959b0736555a735ce6b29295f062a78bbf20b95ee67398186af67173c2e480f92f5f123c26157ad8a1a59f48ed4141820205025bec22520312d965b28b7cae7317f4b9c57ab8736439a747c5551d1d2f966488be5005d3a562ee922c9c7738e41118e3a9d173a5474583f107da3a42745ce8b07e641b2bd3d39108e15e9601583d8969f12ac2538b4eaf375e6c515506f891a131a74ad06f20ea0fbc74a579f99a212a46714a81950212a45424a918956129c548579b944a287c51197a1145d5e662bf90e8817f02fc3265795aef242fc05f85e321c15de6326864f010e48ca8b4c05507b140d606d80e31d9540b6bbc8faea04303748b442579f823b7c12b8ff89cd740841138e6aa04340848169034af1719dc560578984d25ffabc3c48d05bd5e1601a803300095df607181b8a5af03e496b577ba0b23a041f7904e914b19dc4524b6596a6108c5b251878cea461abbcc3ef1f555dc6611831cadc31f2c11745eb8dba22cc44283b70bd61ae4a16516b8afe343c1fd97569e13134c536839d0ae93abe22384511e11299638188bd117e220453244f18d7213c222bc4a90cc23abcb7084570d464c8c149819522d555be0428081050d3a0e8cd8e649cbb3974acd4e7b85ba55ba735ce7b1d0618bc7354c1f8cee520a53dc34905d609041a196f5127d29b62698c1f22751646bb88a6d2ee21bac53d87031176231c845881715964d6c2c886972c015dc6bb886572c0229babbad377155134b638e86591a595dce16e95952ac55dc638e86571a595dbe529852d14ad472e02991caaedb07a4b5457678cae6022bb1cab509522a52bb0ca3d02b660cabaed19b2982062abadd7771a595d661138fa4970b4c5c62381fe96132c2458f81e517095d4e2558bc2ad8712ac67f56c1ab9a2e7ab5ec09901ad5ac60759528a8ff5ac44fd4eb1941659bc53b4b459d622d129a5d47f26951abe29686aeaa431624a90495b869a256a9bfc54326fd42ee29d90ba9d5b1bb4756511781b6445a390c6ab0e4159161f59644836f03ac0db4b0f8e962c3ab51c4f52d452ab62f08aacaa2b197caa253618afa4d82a21c3492a2928f60158a3c9d8701ec761474389aa1d0a6dac3391b69456e38e9442871b0c8c1c64a658db629927cbc05b22b5335606196c297d333545f4433186623e5a573c0e515cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c19a866f2f321efc1058219066a0ac445e8881069e5b6c9d98c67023204ac21683ad07960f2472c802f086248cc12193fb20ce4a9424b90e728d510c652e954103b20904833442d841608643df8335276604ac1a78c672db60ac445e8a45262e122c2168431005e090c9fd949b217e0f8c902442da62e2914245842127660464052858928b65b6c44a81531a22526ca65823103b24c24aa08a5c866b0cd43a5821904161b8ca9087be866b082c1a787bf0432319cb6d858925161344216866b19020f24bda8bab1d2a2b641b196b30d9248cc19a8ca4990319ac94585892af604ac919841919023a54670c3e52f693206bd386450235319e0968b26866b1b8c095812d24665f0c125833509ae544261fc10715452b668b09550856346b438387030dd62b6210cc20b0f7e0ac49d980a50b12516c083866f04322b6e0ad8ada973731248914aedb0464fd256dd655154659a220bd49b2996071c8df421984161efc15886ff04324ecc08c841724fa4d7cbb74417a76602942c4945b020e19bc127834f06e2058c6578aa302664dd419597c120ce3384522931700624e0411f87ef031a2bb420b8ada95db3ed49428efc85630ac410c842d829a082a158c1f70f7e19ac10c820b0b121bfc15886cf0d8617744b3870106fa186c1a98363227a3f74c0e8b2511b6163cb1b42b18f7e19ac158928d28e1106656793db049600ba158c6ff04321efc335820b0b120d3c19584b32f821064158861b0856026c89980972b3a055c099442b8d0a10b2158c1f71fba41741588b24883347941b2838a85633ed41a782ab0cd610ac83085b120b212e42588419085a0d8c63182b115da2e6a4b3c34f0da2321c2f285e3001e32a44b380552b39259e2f285e30da219ac2c493e9001e192423c4701886630fa259c6ff26165734bb7442d8cd64f6c3259277085910ae33585a9233a59fa155c589086623244e0815b18f64a0a12fc5b11649086610594590e961efc2c486ff04320294337945b1cf6097c0d382ab0852259c16682f285571624052945b034e19bca2c842b0ad6526cab982ab2d85097e3a58e71096e188438090a884331efc10582190a522c3c25b8ce70a5e097cae68bd70cbe4bd212fc5290cbe4bd461c42198416097c2598707117a2ac442f884904161d2c3df8589069e1bfc33590a718ce163410c970298cf1d2c1a78589248639c425b8c4d8c421c061958e048967082c12f95d50e02230c3ad88bd10be212432f820b0e961efc2c4834f0dfe19ac25990a70b1a5c0c1a98c6684330d4c10c88db17ae31345f04c6791b6086461c8c4d188112ce105874b0f7e19ac8528589069e39c48ac849f096e12cc832869b056a19ccab993db0c9643ccb298186989300b4b104c1b874218a2606c58709a23dcc29e94c7078e2eae6248ca895db39cc0a382ed21352b7e13d8cae95b3322cb9585312516319a0b7c08902dd09563a184d326d21e0412a420b841616443df8aed15b257345d58b8f03b22e646a68ade97572bb438d94ec97330d241228d890fb253d404080a32f6a5d44694930095b31bac38188bf0db6580c60d865f15b22e64c24958918812b6638188c30eb622f4440866b24762b6484386730af610cc24f88c91dee11c2576c20b0b221efc60695cd2c062eac32f98491902557c57650e985ea0b6c0ec9128981b1b6caea91b518193bde1d68ef69a5b1b6c9b74d178fb244a405197b49893092cba84ad98e0622f4ae68d170e3e3102105c20b2c0634b4537420bac062b2c56c820b0f7e1614b018c493092197cad5983f2ab531263df86db2baa1c0c32f88bd309250ac6204ad99892580c32f8ad89893082c52e90e92c061efc61c8c490cbe61242969807188143a63df8e7b8cde160498890e90d8e1b0c9e2420b9cf6082c6a6c65f2ff5082e73d960314ba1efc36d8b993042198c45e889914ca1c7c1d68c411a9a440c10593689cf7580c73d96031732199cb9787209cf7573456fcbab17ae39ec56f52479032491ac25c6732225612621982f928861b3c10c53c5848a3fd4a0493c50c51611e45e924b8db6492ac20c67304624f6a7bac3b71ee960fe38d871f16cd396e1758e5ab0730b9489455e980425bf299cd59b267251f2aadd7bf14ca556c9974b35966a30aa894cff5225236222f4c12105ea17a4af4426583ca0992bfdca65075a4cbc08c93692b9a5804bfd955f94ca5efcaaf932ea88f19e46b04a658db2299435686ab288d476607495289d6f14c475b467d8cfa4762856c71b0ea93ade33290ad076a3adac07c66d08a55f460f6808b1da957eeafd8a52ace72a4c54f83b3150d5536547954cacc7199c3328b88a65f4cbc35586b72ac5136e37084da9cb7179472d4f098af23c22536c57914d9075e2f081d6ac2b1b8cb3154f58bc65f4226ac4d529e936d638e967286670ccc6da4cd98042585266ac58519a91f5ec0787d68433086466c40cf8192033a9f2c58d27c90cc60418330a60303c4980582f93f2199ca68581bacea0c8289ec21f0c36606c89e94b8b037186cc0d57af8a5e5a5ab46c3b92d191efec1797af0f7e197cad58a2e966b56ac5aa4ad9ab562cd456c8e7b16c160bebd78ac0aec315f4bb0582b8cda36243ec8ce10102027cc11862928121b44919815726a95ebe92a9600ad730914b5c98012f5e007401093692dfa) (ReplayFast.packedGroup 6 0xe34b2b961902be0db42199153266615b436a81f70f7e49fc09885619b22366c9ee8b7486db1364b4e815d0df60b942ee96192cae0ac49da82492db259341b08347071a15bc36a872d0e4a07dc0988391016a480423b87bf24fe36446cf8da3000a2dd42248c0485635a7417287970ac2158c2b282b10df617741b642b18e5e59343cb96570af215dc1a3872929f60e3430d81f702621efc93f8f311b5a0ac45ba47978e520d841a3956507224ed4124964d05aa1ccc39791071a6241ec1c6824b0f7e2fd41f181f70e520d841a3839101ea0b941c691330c3619145628797145955961a383612d3a5934394955b0e5e0b94b6c816121120074015973f2abf1bf43ca555ba3ca0e425bacb75189e2fba5b2c7bf16c955463319826a9db5eccab954e38b0e4242a5ec8490fe217a4a525493857e0824aed978091073124b7e474f83d21d3c3f0910f11065e448dac6bb0c6d2ece32b9824967b46d459e82bf17655236acd9746a8ef0c9437b832e99731b24368981b197151c619a8acca8d71b5486b81132591516e0718068a89f0a3c111956a8d031c9c3404b1f837a005c111963a93cf279c0c54b0996122c7c60a81e117650a1e395872705a647549018286a58b08642c850e38a32438a819d2c51d1531ee32c86db26fa60ec45983ad03b2224c61e46cf8d9e0aaa4e0d0333082425a380d3550da20be2367c34b0afa19ac2198701138231ec36286cf0b7a1f5aa16c3b52906524c2f953db82b6545c36390eea78b0ee4b4553ab8dbe55929ceca210a5a2892291c51b0a46435a28fc51f0a32435a9b7d26127a515a613481f6842b509410a8568a6cf29cc9f3531188fe111c46c4a35857e0b1451a51ef81aa47ba97ac01d2f494bbea73843aa5c7458cc048072a51b28d45268a7725f229fa942d19b13cf279c9ba5283894e5d4a93ec4910d2144461749110a487582c523523bac6619e46224715a9021c528dac2c505862c4a7dfcfb91f7e1a647d35177942a0b0c50d513d892a16a2754c3511d5144cea128c2306790c6e37e8bd3063600ba88fc143199645dc10d51018b1e447ca2b50c78af6431a867c58d2201332e37e8ccaa14f19d4a2445f98dda17e259ccb39262d42961749624a067198ca1798269fab1c6c38f8d3a96032c047ea8c509fb719e46ae4fd58242349a7e2cc632f293d7630d8fd49def1b6cb214b5f82422d7a5a3c667168d39c638d86b89a9b175433b92ee9a5f19dc82846b9a85a1ae4ab044e78db6139a664ca5d03d2332268ecd2f097d332652e81ed162d0c5e37b86e119920c5a614ca1f077228825fdcb4b142a07a45184bf5977e153c27683d3156e17fe25f906885631b6c32f875511060ac45fa95151a3a30a42ff81ed18322fea665c2e919950ac632f82b0871b0b941b083470719335ea738440994b1c9c39a8394880b14f464084049943161c096948d2a35320609683cf2a3531be1db8c248a0b13545ca83d1025a141262dd27307ae14022f5c65f0bd530fe1728ff498331c6c7e245f18bc64332273c4e70d661ad4a3b85f08bff17fc2548c18975b074c69242b18db622cc44293ab0562314a5a3c71b168d2d2e0f69866968f07b4158c6db05612cfe07b847a96470904aa345d98cbe1a8a2ccc09f289d0f3605183cd167d009e1db83b51941006e00d802707b2335a218d83b14b9105e1b088b0880b596497143c587b245a4593432984321644335820b0b120ca41a880a518de12cc1e293b3030e5afc083923326ce105a1e2c4b30cd615040fd824327f607241e2949b1d2a4cc21e2c0a506a21624657432984160f14194834b16450ca61e28329086214a4abb872b08090f1610c82d308620ca437f832d078a12dc67386210bb214bcc1690328a8316240509616878b0ca421885292aee1cac2e3820b0432164433585990a8e0f141f18540967302941a88589276630fc0c34b2386521b8c10c85910cd6082c2c485bd2b3642ec5fc97b8880b10c410c852906521644105866b2e8a13542e392c30b42168c2028ad9af6a3a522ccc5d92b9a57ea2a3c5890142584a2a0c3290b46168410c8591262210141054431865208642c8866b0416162437f843106a202942598541065a2b642cc83cb195d150610582190b2210c425983290cd602941a88589195e1b8c2a385c1164510c619484310a761502218c4310a812b6637f8c5a8a831bfc10c832d05a60ca42d585910cd6082c2c4905d0c4212dcabb872b0a82458cbfa454183ee3f6c7d881631cfe601458f8b4b168e2b647ae44318dfe086419683290b221504673862126ae1c1c45e884905a640cc0fb8fdd08623dd4c168bac9647162423d91fb25d11016bda840502ae4e722a0c54106511f5e33590cf0c964a9404d883a880b48cc20c925917550ca610c85910cd6082c37f8329080a1f5cae997c08faf12cc052858925160d4465744b3814a0d44335858920ce532c9d98187047e090c95c810705ae51cca71847a880b086437f84b30cbe0ca420286213031101694584048967101410585890a524a2ca9f8ce72e6e046429883ad2f9e557451f44058cbe086437f84b30e0e22f419486db080a22642a78e02880b1c1c45e86db1132380c2028e0688630b4cb658b391c922c8a155c34b0e021b3c155442d8afa05643eb4335affe2a9a158c755297a59da10cc7bf0432)) (q (ReplayFast.packedGroup 6 0x3cdc225816302ce0b2c8038f71035e041ca77933309124032291c10d01864a9c37e830f0a465e3237dc0791cca00cc56e8f968b374c9c79b451f81f23ff414980f71cca03cc76f803300f23e6406c80c90186377c1fb839b21ce147c28685150a1240347ad8489032a3e5cac98add01fa435c9e6451f87ee03241cd90e701f23ff414980f71cca03cc76f803300f23e646ef86fb0a423d6c28f8487200e1174858859b097d147e0c8839b01b2030c7cb959315ba03f428f93cc8df703dc7328f99201603e47fe829300b603cc76f807901b2031480685af0912065492e80c102c6059c2a897ef1ee11b96732900907de4adc80246bb953a06c4502468b8db64e8231fc7b101ca16cc16281b88c2736ac39c4605857e07944bc451b82b6091428d456394022a0a2b0c78f0a8f195c8ad43939aca1c6c6ab839318a5146e8c089a689e31b7c3d18723056a1fe49d99607299513b636e8d3286630d347fa82451fe6510ca7a8341092e42fc19844d7869a19b41228ff32886125c32290bf2d0512c633784b10a8e2e12226c66d1fea091436880be8857195c377858f0dc9105e25881fe8777198c15f978103c23da21d4c84f09e10e4e94f8b7a86df186c831436d8dbe1c748ad86bb21b10d6e38d970885cf038c92e42c194d22af4be38ac085632b7c0fb429b953212a455c42338ad64c720eec773089a121403f80dd1a7e48640d981dd04660b0484b425b8732112c5989479011d092624795de8427296423a8a6083c71ba4a5d96ac8337007c958409780fa4a8200bc5550335001e04b8347276a092c172800722660ac4b26969d06c20e3417b861b03ee1efc33580171baa3f747f092af1eba3e5407492f307261ee437e832103c6593c26c8521269d078e7f08f9503260dc48e34017800e0d1c9da824b05ca44cc1b090eb0dfa5a7415880972c9a07dc3df866b071a001c30d824917ce0d1c22293b504960b9489996d906c20dc417b8417255e005c80990011f424bcc40288030eca1dbc6a88ee322c6479c73440178db20bdc0f18e0b206e513c00b91731e021d848b191e71d09078e08682f70536078c1ad81a103263ef47d3851b0a22088ca8894c7273a3eea0f1c1bd03ee0bdc40288030f8a1dbcab58213289e39840f186e91bfe3e9c8b18ef301ba024412d945e84930d1c9da824b05ca001c89982492db259341b082f70e4a38246f5955b05360b9c40287c52ad6513cc0897dd1bf90b9e1b08e0906e20bdc1ad81931b81025e003964d071a025c30d82d583ee490c6ea4097868e4ed412582e5000e44ccbcb82312c9a5a741b0838d0dfa1e541908145012e593c16a866b0c7e1b54a3e836f0a363a941d442d5868e4ed412582e5000e44cc1588be706c21bf4190809705aa147436a42d5ad3a0d841a393b504960b9400391330dfa0c84b2782b104625b64b26838d12ce0ea460685151afd025e1b08347276a092c172800722661bf4190879505625b64b26838d2cae31c426c92330c92186c0fb856f0a22531c88c927f24863cc2003c2b1276a0b94b6c964d06c20d1c04b82d5000e1cb439292f12ab61a143df8391016a03e423b40078bba0b5404b836d05624ed412587bf0cd6001c37d82e50daa5b64b4e8361068e2f943df86fb07762c9c05096a308f10b561c6836d012e177437d82b1276a092c11882e52db25934b4e82d50e4e1c943a586d505ce5a8c215817308f20ea425ac12d09ad10aea3e813085cf5a7417286fb05aa025c39392f106da0d8417383bbac9e184419042e7ad3a0b942ee8725012e1c9c97882b1276a092cb6c834702a61a140c5809517f90b561a383612d3a5934aad809706da177437d93b504960b94b6c838d05aa593c0b0893f21120c8400e802b0daa305c396927f25e218146d542d5868e0d84b4e964d2ab6025c2ee86fb05624ed412482e5071a055c1dd9573016a0b5407c92e927da172c55187d7096a0b9c27686211c261b521ddc34706c25934aad80970bba0b94b6c83bb0cd6001c21581cf0136045ca3943bb871a0db42ee93b504620b94b26947d0751025e9da82492c9a0d841a3809705aa0e44210836d0bba1becb4e814905ca59341b0838d0e4a1d2c36a84cb0776593c36582010ac2158c45e88c310be1f342ae868b0c263a9c5ec468b8aba184cb00922d0cc660bc5c695eb1799184e5f08b670c2631022b1d1ad0e0e48b4a3845618bba48b493f8aaf0aba21848878a4714be5ad451643bbad3a0b949da96d90492025c32081532ada035a1d4cd43274e30b42b08a2d26160ea41dd45619a864e9c6168a2d07520eec5f78bd51792464c5ef43bb857e425a1d4cb75189e5d2c5cb4097a76a454c320836d0bba1bec158824904960b94b6c964d2d3a0d841a3838d018a03242b087250e961b54a738ad7075242240078bab012e56746338055177e153cb5f847b0c420eecb4a8bdd1e223fc481f93dd2e31158606480c5276a454c17296d92d3a0d841a3838d0e721b8c0fb856302c2158401585a908760f8c17992f5072202d48644563819203141a38157039e02d4bce80f9031659540998aa31af915860fb86e3019203140b0893f005610ec8ac85611bae374c6e58d910e7a58ca2b0c5610dc61a2c2b1871b235a60546cd4563a7ba51c4c0b8d268ac307dc371927f0ac10db62ee86fb276a0b94b26969d06c2) (q (ReplayFast.packedGroup 6 0xc3e187810f254d0efe7cc90030c7e399407a838b077e104c80543bf8c7e399407a8ffd06e60a440c983bf1dbe06bc80485b300f223ec810463f83260efc76f807901760ab40d7900901b2016c019850d201616cc4d187610ece21ec3db924522920cec7b843bf855a06bc80480d901de03c47328ffd1f320dcc0c9850d2016434c25e8003077d12f62d991f913450efe02d81932d9218fa05dc0bb10090bce23f900681773e6425e8e6500660bcc80580bb055a06bc80485b313461d8c3b3876b0ede1edc42291491ee219148028647088a11241df4647855a06bc80480d9018a4c9c04784af1e6e11fc3724645897a3994179900b00660ab44d1876b108a1d8c3b781af201216cc05d80c508a2315c9889327100512f6179900b01760ab40d7900901b203140778edf1f3216cc322900508a2191c0b1816b02ce3cdc7b884bd127e401c2a8847f248e48fa323c0ef1dbe06bc8048645200a1144179900b1f3216cc15680d918ae1dcc3bb87b7108a12bc05e92688c8b02ec0648ddf07360ff4871900e8c1724fc7b8459b9ee20efea1d900685e7143405dc1af2012403405d82bd8b623e62060c2ad0eca47fa05dc80501761dc43b286451ffa03d41798e648177403406082bd200e0e8c06180bb1cca03d47fe8f9905260a348088ff9211a191c22290f51aa24c9c2bd8fc11e6e547c0e3972881770af480380bb035e402424082ad01b20bcc3b0876b10d221148a242f3855a47fa15ec1af201212041568905108220fc3b2881f10521dbc15e8ffd01e203d41798ede857b0ab40d790091bbe0a44149828d200640447fc83bf1dbe11246a88fc1038e0af4802838300ae259c732860b0b363e6215ed23f0aaa0af2305c0c901860e6c1fe802f07d2439c3058a7292cf2ea48f943bf81de39948079011055a06bc8048383200a00e4223823b0732481c1df822920a1241615681af201203642578449088e3b7c80280f11ffa0a4c2e140c18182201676f80f10c8a3ff2346c515201519160d790090d32404480786030c8903060d79009201a120415680d900f21a347ad805d033e0302346c68d1f31170e2e190108d1b40340ca8079035e402424082ad01b22014060c87b018220f42a884af088a11243464805855a06bc02d8e65100a101c2e38904900b26a428a85c6855b06bc80482ad20160fcc1f68e65200a403c07a83831ffa1a6480848039e6e1b9625e9006855b0ab4807468d8b7e401a156c3eb035e4024064868d0706180c80285150a1a1b949c88f5b201a03d407790071c663b8402e8ffd1dbe3e64156876d103204e4903828d0c46487c7fc468d835e402406c80c91bbe4044286900d0d1a401495b839b2e7214547ad819f10063ff40788edf1f3216c44158f3700aa2012415c16b22da5642402c0c32f69200e80881af0d324022346c1af20120fbc73280f50a471a647fe44b9a3724012156cd5121ee3f020d7c1af202203e47fe80f71cca03cc76f82ad24f22ea401980d900ca1ee461a8f990a460fac8f38fc10192031c6ef88030706180c882900d200a145428993910d1a187c1cb83a71eb6401c311853f089612149b384271e6e462c41542ad835e404407b8e651f3203cc76f80f91ffa127c06c80c9018e1d8440c84b907d6148c3dc900b055a3cdc402900d23f640148078603220a4e443468397200e188c2258485084d201673288038f721f5e286900a8f730fc480285c38706403a291c1950322403428fc5211eb512e63b1876f0ec21f440d7901101ee39940798edf00663e6407c8ffd01b2377c25c80bb032a064c0c78191201a400c7b88f5b0b9a0ce48bd8ff90f72401c9e5844b1f82148c80244b98ece1edc3b1876f0ec21e6c07b8e651f3203cc76f80f91ffa036425c8f3702d606cc88b83731ff2400c19c92351ee112e625c851e897b058c0b38f71020e170a25cc1af20220e8c25c9105201d12e61d1876903d61d8c3b781af202203dc7328f9901e63b7c07c8ffd080212f425c8baf211a3fe488b922102c60dc4b77451f8ec61dbc0798edf01f23ff4803851f07ee401422592ed1aa2093c1298fc123963fe228fd0070ec61dbc0d7901101ee39940798edf01f23ff450e8ba90706147c80242bd86723dc2156c7670f6e1d8c3b7876100b637746f0816b1ebe34fca9881b50366445c7e0824f056e3fe415691430332401a0d7c1af20160af437dc50d2019147e15f92ec857b03e47fe829301ee399402d80f31dbe00cc03c8f9901b212240ca877b10f61dbc3d88f970a3e3cdc0b58d3f057a06ca28fcf99032a03cc76f807901ee399424480d901f23ff414981af2016147c802805b0df6030c6ef80530a2a3d6c28485132b26435c07e802f0746401c975824f22810bce8ff8e64835f147c80280f91ffa0a4c07b8e6500b603cc76f803300f23e6406c83f113461d840d7900d0912065443d41af81b203e407b80f31dbe3e6428f90051cca00cc1f889a3035e1d8c3b78ffd05e63dc40b39117011a2d247fc824f23963cda179c7630ede1d8428f900501f23ff414980f71cca016c0798edf006601e47cc80d905e65b2443d900303223d6c3dc844b200e45ec0b191170f2d1ee604882530f2f0ce47fc42f3818a031c0618487200e53842b582f321d906be3b481eb0ec61dbc3b28ffd0526399402d8add1f823d7c6a8922904b2) (ReplayFast.packedGroup 6 0x3dc40c7817f0b56058c80480eb036a1eec42287b50eca05f42c1800100c202f4a2d946f1f8211bcb1c81af05b25f7c5d741af888a118c17984ae817b0e6c80483eb07e63a1c805403382fe058c2d580bd200a06bc7328f990c8e3dc40838033201205d41f994c3201505d606d91ff0b361d9c80687b7298900ce3238f7102ea3e640d78e65017a40140bf8ddf0066402c27c840b0b82119c1e9403382c6000401986cd87ee503a019c03301b6377c2228467011e16f43b9900d0f6e46ea323cf99035e399401980db017a4014044817f0b06058c2d58001029245240c387b50f661cac3b2876f23fe023c1f584450c8e3934afc46478b06173c28694b4889f402473283f30d1906be05e900502a3000402a81ae817b191c0bf8001017a402c2278f5b02a200fc0b185ab0002399495690091f3235043d9876f011e403c222848d234d113e34680bd800202f42278f7102fe16ac1f891ff0ece1edc081d1491f3102f67cc81031eb600fc0b1817f0b5602f4222808f0ee61edc0da8195094502f67cc8083007e058c0bf85ab00021b34047876d0ee620643db81b5017a06540c9900d20061264a7090f32522401ca4a95b08d9b114422590090dca401a081c03f02c61b343b98c57011e4024222844b200e16fc2a886e51ee2065c08146e5891a058c00094e1201a3e645b7859509851b360b1817f0b561edc6a08f988c8f03747cc4645a3fe036c955430f8516035a0bfc17f061e18fe200900e8b3703ac01991ff0ec61d9c3b787b7011e4fac8a484450b35128e290900c82ff05fc802830f077f0fec807417f82fe402c8048001077e40342d684811f3245f4732961d16de1dac0b18845094623621dfc3bf1f31182e97b8282877f147c18783bf1cca164e204900e877f0644804817f201616cc075830f07d6000401c961d097a1d9c3b583710f6e21146a08163094623645128483058a40449078ffc82ff4024000844f077e05fa251c001088a11444978ede877f0efc802961d0ece1edc7cc80eb02c64ab476f81731ee2063c0da85b10df50efe1fc830f9f320c3c0bfc17f02610c3e00085931a163994187900502c6182c80483bf255a3b7a1dfc3bf02c6000402681731ee201ec0c7806f01d60004732805b0072587483e87610ece0dc43db81b5094621ec14582bb05ae3ff2305c00120dd170e310900e8b2705fc2c98bbf2015164e2e186ff20160c3c8028001218a40241f6860b1cca58743b388590b2614da2e1c6ff0002170c6858e648b874034805830f200a00e41f88f990b5e4fc44d143b195024022187c30f02fe4bd2187caa302ff05fc80483b120160c3c2e18a8502fe40241d885932015182e0008d0a8b8700041f683f3200a399402a806e861f403c1d8817f25160fac80484e3000210241fd8e65200a34f47b980392c3a16fc4978763200e3a3440e830e8b2716cc7cc43b18a7a0ec2227d17d1cc90ec60bf9009089e14fc1d8444f82fe402427c9005077e138c0008a851a16399401c961d0ec21d8c0f3881d077a00542868a8d0a2a40342c991971eb50efe00083ef02a239921d8c4f9200a14a408c8451089e3b7c8cd8e6507de293c6d48a8a856f587422383992a4e1d8a0bfc2b7097e0ec41df900707d640141cc84e3126205fc76f803f08960ef4411876b23fe16562018e64877f0adc000848b09890ec615b800122990ade00082b7091a51b4aa7433384b230da187c39907790ade00083ff20dd0ab629d813084a70004bb541b79cca06be1fe806e818751145cd406b800201aa060c45116d1011e0398001900a030c8068f99035e40242d88481055a036403c80c1095e20fc41e88430ede1edc02381b7011e000401e803302723f0473290f91ffa0adc049404784a63cdc7cc8047018a058c0b3860a818306bc804845101824012129c1af2012030c8068f990b62120415680d9007605ac187900501820ec404740c1808e06bc80480c9088a1124a7890068177470c96c40478aa20ccc0238f7101763b7c0b38f988177030c05d8551008e44ec7b8833302c63e640b28f37021204d2023c1af2012030c806848101760cdc801833b03423fe40238edf01de03c47328ffd1f32482c2d883730f6e5df2023c0bb066e400c19d8ff9018640340d081af2012120406c80471ffa03d4732805b01821f02023c0bb0666058c19d8ff900fa0cdc8019245018640340d082b504a60efc7328f9902d63cdc023950c877f06bc80480c3201a120405d86d10d9a1b4c15680d91bbe018402d80332f6e4a648478add200e1144a35900486673e640d790090186403424080d90b6206542ca880b0f7606d2187c4510762315a061c0bb035e40240619005061e3994b0e87610ece1dac0f387b7108a1434290900b1eb618fc14190031ee206740898f990b66560498881632666401a187c0c3200a0ab40d7900901b203d40778ffd1dbe3e64286852120163d6c2d9819110561a6479b9011008e0c3c3b887730f26215c3db82830a6635047b884e302c657ca187c0bb0d9a06bc8048ddf18ae4b640b18167049e094c7b883331ff1030e0d790090186120c2e140c38fae0c3c05d80c300960e6cbda430f877e02ec7328645061e3d6a322c1af20123e642d98353055a03646ee8de1032218fc3cc879321ca21143da8767095e06e4bfe945a8c7f02ec14183371ee1)))) (q (q (ReplayFast.packedGroup 6 0x40240818edf201610840048f370b5a01d40aa8f99032a0e8c07581b50f6a1e4c8fa8f5b0346043409c900508c6124c043800101ae05fc21e413981d616b40ca81b50f6a1e243d880870842002479b800124b6002c0068169061e04e20aac1031dbe1084055900900ea011480585ad0902021c0048f370002058c973844508c6401402084e907da055425788410f26207c42b91f5077a0f0c29c8f5b072e082c249852517a60c620aac0ab201203ac7cc40759cca039c03a40ab82063b7c21080011bbe1184055900d02aa058c9738e6500ea038c7cc415582f215b46ef800102063b7c055900d08c2402c0db815525ce46dc7cc8e6516de40120dbc1790aca00249bb8ddf0002040c76f80ab201a1184245900b08423cdc3f781b725ce02a4ae291b71cca01d401090050f7e039421e84e915ee3ff41a4866d2c72506a0dbc1791bbe00040818edf01564034230848b010e10840ac8f99032a0e8c21e817f1cca038c03a417f8c460a2c0228cbf005e093c11f81bb27f63fe411b889f02fd05e60818edf08c216fa055c4610ad6069c11985fb229e00842f18179015619b47f485bd2339040e80580091e6e0004044803b1f3203740b581fd002a40340818f710ad6069c85887ef200a13a40db8f5b2a5216ac56b41b78ad645ec0db834b25d24992081cf9900123cdc0b58015201604040c781970f12496c08190050f6642c43ce94d883fb10840fe80091e6e00ec805800101ba06540b585af250e005422284032ca107f673280db00e9030631f965280eb402c80380091e6e399401a807520120fcc2d680650ece21640b480c127b240120b4c493200d03068058075201216b473283f30902002479b803500ca1dac42284af088a53c49bb83bf07a501d68058e650002122c03a84c500123cdc01a844508c2117476f900507e219140b58f9880eb3994000807507ee43ea03ac5ab2016002479b8035200a0fc427493fe802b094c0048f3700ea03fc7ad844f04a6399400a80091e6e01d40808f71201200ec32284450892401c1ce823302d101d60048f3700760054060807504a639948ff876322ae049c27188d5049e191422281fd049e0224000826f2822095a129c25300290ab61ce958b0b7d0306060801500123cdc01d90092016401c22482ad04a63992156c3f30c89030680480e101823994156900727d61dc43c982bd8a1a03f480642ad82ea0052060c413002b402480292ad1cca00541f680c0802b402480292ad1cca002479b801501830ab4805401598ae1dc43c480e109d2496c00a80c0855b03840048f370076101c2868515201a3d6c07e80ff0f221dbc8ab8c57011e049c802844509c6012c93140fd80123cdc28a80fc84df39947e08ffd15ba304a0eec1dd08c6000497d80092afe118c1ce805107b507762318051073a4edc0ee9653076107760288463073a14f41ed417580123cdc03a850d0a2a40347ad819f2b1e43943b391ff082639920b4d00d1f32002479b816b0b6205d203ac3eb000201d40ee82ac80eb0fac000900d04de01d40b4426f87d60e74000826f0b7e15442b282bd21f6402215ec0091e6e127c24083d51eb60af45da43d587d6002428a844f26b2012c1ea426f87d60004222845d08c63b7c1378f5b00ea113a137c0091e6e067cac787910ede4c9c7cc41699cca07741f580091e6e00d47b8826f088a11742319009089e3b7c0708f5b02d2182c047426f8b7e44ec1e941dd87d60004286900b07e64024858845d0ad6326c5e341b7aeaa593a092cf5b003306440048f3701fe01740b580dd007601fc0008ddd1bc2564441587910f2643942d5876f22ae1ed49938127024a111422584e3200a012c20783d5178e0e5c80681dd0031053eac88f5a8207002479b81650202402c0a7925b020639920d7c0091e6e111423093271dbd065e0048f370f3e48d20bfc2a705663ff40a89002829f063c9349009029e46ec251414f831e002479b81011eb605fc73280e323162d243cf9005029e1544858417f80123d6c79b81012166401492d926f0f090546074920c820740141ce90b108ba4ddc9eb40fda3ea3d6a05ec0091e6e06ac0d38f5b1f323dc40b28d40806758748f1931080130024019817f2b3604c2035c0391345002602a8001001206da034c167279d00260bf800920120fdc6f885c28013002476f80bd00aa01a42228449200e311c80783fb24c101a6035900b07e647fc3b588450ece1edc06d803302fe16ac257848108fe4034803933302063dc2004c06b201600cc0009769125e46dc23184452012401c23f81511cca039c1f981af108220fc3b2882928de01940348fc1001246441378427175e0e0c73540bd800203f408281071eb63dc40cb80bd1dbe0efc8cb8799108a06bc156c0751cc906be01991b720120004497806b201605fc2d580e707e606ba05ec1051eb6041c7b8819701fa05fc2d591970f261ed4081406b82fe0ab4019c17f0b56058c0198edf009a05cc7cc8f71031e02f4802846f201203ac0da87b50eca58740358e6488df02f480280331dbe3e640b98f71031e05f40bf81630b5600046ef846f1cca00e407181b50f6a1d9403283eb07e2402c24684c308da1702237c0331dbe0134000921a817b00cc76f8001017a0bce23486cc85b342cc73240bd800202f4bb58e64817b00cc76f8f9902e6) (q (ReplayFast.packedGroup 6 0x2479b8f5b0096399401a80e300ca4b343b0404b80ea402c2058047200e000402581251dbe11a403684be8153002c023900700123cdc2aa91fd05b101d6009800b032a002479b85af05b200d44d191992b01004e0048f3702c605ac8db8ede8017011c80380091e6e403437d800b090e404400980751cca00d44d1876103ce14840a74075a01a1bec0239007001611fc804840321664014290804580123cdc80584e9008e401c7ad80ff233602ac76f4013a01600041f587b91cca403ca45910480171bec805800b2022004c3dc8e65008a00540818ede808b002c80886fb2016004c3dc8e65201a011c80381031dbe148409240138016404403a900303261bec805900d008e401c03f80091e6e00040098e65006a038c4d181150ec61d9c14892450ede1edc7fe883b018202f40d38edf0b663dc4135900902ca2d245fc90048027002c8088075200640340008ddf0152049c0228291248a3ff441d80132126403a09cc8230f19004e0048f37201a002c808800100ea400c0548127008a491441d81a71ee2059408081930df6402c804801516d6004c76f4127a01a017428f4045a01a002c808849d00ea400c0c986fb2016011c803807f00123cdc000877b10f61dbc3d880c11dbe020402281651ee2069c06b82a71ffa0dcc0dc85ab0b6642bc80440458326011c803807f0ef61dbc43d87b101823b7c9348045201103060c980091e6e05ac00a8d3f02a206cc1278ffd06e20b42005c0752006064c023900700fe002479b829f001640140608edf0076037400a812705b2045602d8114824f002479b80c11dbe037403a9003053e064c8068047200e01fc0938e6500b646148c5851e824f0fac00584b88183002c80286fb2016030409c800107e60bcc80440c180ea400c14f8193008e401c03f80091e6e0304732805b006a038c08ad14b134503060058013a00a0ff48cd400b80ea400c14f81930df6402c023900700fe002479b83ad09d20234732801300ba002c7ad80ab1dbe040c0608445088e4b9c804948708062692060c047200e0e640048f3700820ef440d882110321e2c21281270aa2058c0b2964f1ee102ae22592808027011c803807f0df6402c03a900303260a7c0468e6500123cdc00981031dbe03742258e1b0ef5004e023900700fe1bec80580752006064c14f808d1cca004c054c0eb01ba402404bcedf008b44fc8074013808e401c03f8193053e0234732839900123cdc2748041230a1dec9818789103e463c3d883bd088a112c76f804525ce32fc0b1824f02a2496c7fe8013282a1f1c7fc408d80b60fc4071914b00d501d637d900b201a011c80380091e6e00040d68075091e4f7c7fc808d200a010427483990152399402d83f101c601ac3b18765103a0ef42258edf01024a448088097031e06447b88f5b021a0dac95340a980123cdc37d900b011a4014274900d008e401c00080a9202236cc9488edf0106112c94081011ee102a60048f37011a4014020900d035a000403a848f27be3fe40239007053202a4949808301023dc40c083af1dbe23a422590848153011c8038ff90c5e40140008ffd201e106c8bf8fc127861f6c41792090229023603a82d9201a06b40008075091e4f7c7fc86fb2016011c803807f00123cdc071808d0f724044290829918163d6a046c0e300123cdc01a900d035a000403a848f27be3fe44d187630ede02a476f816b011a445c1278ffd054a4b4a054c7610fa206b4000848f27be3fe4023808117f24a44124824f292a0a2c11c4075802a3b7c804900d000202049489011035a126406b82a50a4500560048f3702d60052023c0470df63e640ca80751dbe002479b816b002a122c06e804700020ffc28a80fd1eb61e44415876f0b5606bc2604075815611848048f99018240342d8848101d6111403a900501521d8441e961d095e04e6732810387d6466a060c50d008d02ae023850d1f32030480480eb00ea401480681950b6202ac0da816325ce3994b0e80a90ec102ae3d880a9808e079c15e4075808e07740ba8ede808f00240818edf00ea0114023900508c60ff4156404782aa040c76f8075008a011c80680ab1ee2402c0048f37000202a42308463201240141f685ad09d214cc0048f37020221548ab816924b501d6023900d02063b7c210807501824022023c0091e6e02ac7b8810102063b7c805813908c2118c8049005008e399407381690f0d011e09c81031dbe011c05280091e6e402c231900509d2118480483ed296202ac7b881790b262bba0bcc0091e6e05a60b28f98808f00240818edf0272118ca58900500023cdc0558f7102021114230900902d2029c0b1900b24b61e2c3b3961d1cca403c204804682d3002479b900b09d201041f68045009e39947e0961d0ec620748ab83c3108e568a09cc0091e6e04e4802849501563dc40818edf201605a40108045087639942a883f123fa3e620b4c139200a040c76f8001015205560b18f9900123cdc80580ab1ee2040492d8789032d04e608181dd1dbd02ae0818edf010e000409c900d092a069c06b80ab02c64ccc014801d0056044c05480a721aa3fd4232823d06920a949fe40ab8156402480581031dbe04e480684950ad653cc80280091e6e13a402081551eb63e642d996b082ab04e48068495010e000408692a705ca0dac40341398156) (ReplayFast.packedGroup 6 0x127c9c14235ac0629820fec65f0db650aa0eeca5d307607649be83ad2b4a1b6c32b8899114e1a2c44585d52892456ca6a86330d3a127c118842114a20ad497f922e837f16046b341b9a66a4c320dbc0070431055638d8a1714b219940db8a4d058a055452e8677037e1a720aac1b9149e285c52c81b7149a0b1433281dd26861a7452b86730cfe05520eec71b037f3bdc45341b9942e29640db8a4d058a19941da84a72af22f6c0ec804114ba1f646c4866d0bba318c91241b7888a06dc3a481b914c20d1c50b8a590cca0ed42538bdb14ba06fc0ec80410fb20914044845b063d06fe25383b50cca50b4abc8673057e444c51841b9a3be293a0dbc7bf14bd06d66b088712a89045e08b835514ba292c1a485da8367048427641af9dba3b8c1128e3683530b94a83401785ee4164740905d1dfa40ac00083f3002d068e123971483332e0c58e8b0703da2cca0cbd3dd16ee2fc40f08c5080832fec020418f8e721b1c19e417f8e621b1c1a14179862a21ba0bacc2d0a8d05be342911282d3061c585804b81e6012a0b2d19b13cd05568898044829f195c33b9412824f01340838173025d04961048000822f0d4c1aa8c3f1495045608b8a4b06aa04545264117886615ec00382e5149a136440486fd021a057c1549419193d04562bd866b000e5a9452f821914b104369ab810d102a0aacc24947f2b0e28c2086c7ad02064d5c26c934f0b1a4bf40a4810d14ae0aacc2489fb305e57d2086cec114ae10cc33582ab28fe27ec88e88d3093e1eb40b7958282071c6c5304101858a285a054c0a90cbe2962054d2572c36197c92a810115825b542ab8e7b14ee02a41e68a8681530914a7a83492ea20d4c0544101a4ae586c32f9255153e52dc560811929a261249a08aa9117a1334424885f0d0e13aa07ec0e5278600dc3ea40eb813e0a12060c5812c7102f66178097812e346a05cc71b253d025e5ac8097253d02ce41692e28157195c45540a991a246b446388171d45029e36f835c812f1c6c68f40758cbe07a467486b72a55018e0f482c50cbe344cb70404580c60114019865f0e4101b632f8a6480c70114019865f2c024f72023c3ad14c9011659e81f705a60cbc7e68041948229640f08a2680670b4c0fb8b1924860cbc7e6401990ee10c200bd25123e5005639a8727194a4b841c74013a7ca519cbec400b8cf219dc5bc4009942a4fe450d40019f32004c00a8edf002e000402d8e828003002c00990090b6203ac0239007090a065403f80091e6e00cc3bd925d231e058c0b28f7100260064802900901d6011c803800b090a065403f80091e6e0e6c00095191eb500060008013002a3b7c00c900500a2029c1278081021a593c01796bb067206ec11a8ff88067004c00a8edf003240140288017001200cc7ad839b0a2a573a019c28b0026002c80485b101d6065400080331ffa01043c987b522bd010600495911e6d00ce0048f3701fe002c00990090b6203ac0ca82bb03721ed43c9958c8033005c00980151dbe002c80485b1008e401c0198e82802f002c00990090b6203ac0239007090a002479b83eb077e40140208399088e00cc2578e651082101c40f91672015004e00c83ff0032004c802800b008e401c0048f37002e3b7c22593270ee21e4c07e40178032005c0239007001612140ca807f0a2a03f47ad90e500ba011490c404b88da11f49c2404581c63a0a00cc017008e401c0099005001612140ca807f2016023473290af2016004c8028047200e002479b800b00323dc4031807f090a065400b808d1cca011402585512c9e403c1a5913f25d1018e023900700fe004c802800b090a065400b808d0b29012e00990050016402c0048f3709d216bc025885300c60fac2994063a016011c803800b00264014242839900022e2c4358829084a1234904404b808e401c00588691715006608081650aaa496cabe91bc802f02cc00980191eb6005c732804b0a2a3994802800b00123cdc80585af09d20fc45428c9d1505012e0048f3700264014020800b07d601943b3885907fe402c2d793d8802f100c00c8f5b00123cdc00b81011ee2068c05e401780323d6c0258ffd21823f0405c80b3002640140058195008e401c0048f370002005c7fc9245053206fc8019011244648e490287b7010602042d58ebd0369005e00c8f5b00963ff41458085002e404414f90030352485200bc047200e002c24280091e6e045c90281a30b563dc40b2801680970004148828d0526400c7fc9011010a48e200cc047200e002479b95910096399400c8096809743943b387930f6a02cc14580091e6e004c802804100160654000806500c60fac24684c70b5601d40dc4013801606540048f37002602a47ad95910f2643943da876700960a2c05981b306e242cc732806d00c5012e00580a91eb6002479b80ff00960fac0239007090a065403f91652b26038c7fe96e91cc902a600990b31cca02a47b88083034602ac34640bd8106000414580d70922404414f82990f2e400a055c05b008e401c0058485032a01fc00085af091a0c3c17340a99cca038c0048f3700b6004c0239007001612140ca807f0aaa32cc8de87a10f3648643d8828b036601d61b8806d85724ae47fe404b81523dc4041804b03460b6402390070016002479b800100b600d407180650ec2066414592128097))) (q (ReplayFast.packedGroup 6 0x129c4bb94830cfa0fd2236ca2f144e002450f8665144230a473842d182025aa4243411f80121efc516406d823e01b45138009143e199408086db1b5228b429f939726ba288c1d693712b11022e9dc8729226d01b65138009143e199408088f300da28b4045811f026e28a486882d1143a0ed4aae937d26e2285451588351152603a168ca270012287c09b83e31451047e5138009143e19940808a21185213b2045c13100da28b40048a1f144e022c2a4853d09f2287454084bf076a26b2045c06d145a289c0988009143e04dc514808b0c02040408f8a252fd60b448988a1d076a11b2168ca2513ee1d24b7782d088db5c942ff411f8cca1b6c33f8a1d2e4a0ed47089660811704c446589f7143e04045138a15008256d40458edb0a7a13e450e83b52fa101b65138009143e199494740098202289c0048a2d2b9a285408f80a500da11b408c8da92c6219640ec87d9145511b60048a2d144e0404ae68a152766047a036c009145a289c08f8589091e046487e8a2109d201b208fc46d143600245168a2702020ca4ae68a1505ca127438388c7102e047c6d496310cb207648948a2a823f11b450d8009145a289c38388c7102e231443c849508fa1ca44fb81012b9a2854337832f11e2046408f84a30a7a287403984b9144a5bbc2dd911b0b6e0dec72784ad094206841488f96897343c47038b5689471ca49ac449d892a11f439485292eca123e5138009145a123c0804495801228b451381012e0e123e32f932e88fb27dc2368009145a289c08095cd142a19bc1a4929d14425c1c09896971b3206fc9ce40098dc2002451285810e8e359c517871b0202289c50a804108eb199c43b400988da286c0808a27145e1c6c00489f708ea0aec50a447588da16ac00496ef13ee0b46517871b1436289c36d865f2d2646bc1a98a1905ca30fca1b8a2b046217542b04009944e197c517871b08da286c0808a270db61d5445988cd221e060c1a5800905a213c450c835329ca542461f8a23029228ac3c78cb48013286c0808a270db62854020800921065b94177446d945e1c6c23e8a2d0202289c36d846d142a199c39187f9071a5aac50c446d8e3611f45168749144e1b6c1a690c7144611b451586590baa1d5423a8487871a286223ac10112fa1334b898a2088db11f4516834d0e3611d44fb8a272bc628841c68a190cbe11b223eca272c0628ba23ac475144e41c40db8a2c88eb289c1718a271456175438e8c7a88df14bc84e446dae3e040209bc6650db614fc2688a2f0e3630648ed84a9075a04dc51241a38482068c16b974088cb4e6ca3140fd845203f20a8c19302a103ae1a880ea88b70d442cc44538bba17c2227c5870a09103e364840e887b1b8c67844318dc65e62035c3f100d510ae32b8c26884b177487044138e9657621c3c38722a9103e3619274880b198c99543d5ae6e2efa1e6c5dd0c75091e32b88a4840f0d849da8007040e55ccbd8824725a64fb21e1c6632f7d0efe3a485830a8653b21d8c5a71f9e16945034397adce073a1aec03729be513a198c6df0f7a0784b1a431fa356058218cc2dd26b6485c8cf903b09120654aac4315af5e02f2187c33109ad0bce330875b106e2214a5983b50ba2114a173c4d108090b6632f97e485a31b7caa142bd8dbe198c46942bb8576199c0f682c304ce1b7c3f982f502d661ca15dc1ed0cce25c215cc3a10e66256a156c2bf05862d02155ca3522ed002e0058d1885530dac3ff429fa3de475407c92b924065c52039d19b00e646e459f4299857e07848d897908517197c0f4968f0be509be72582578d664a7a129cf410e223d2a124c3b514c908fe3f8976c847361ac34e4235865e5dc2109c0db27c64fda0eec20b29a105561a694f6822f07a45164115959619d45634103971e0406109810114c2045452b874714b2040c24f93c8822b0404530811514a212a40818a58822b0404530928b149e296425581028203055452c823514be294c0808a51077219845308a17022a19fc52d86ed0cf254540da88e10fc621fc52587411462222ca7481171499045652c8a53020229441dc8a6114ae12a408a4155949e29645308a53020229441dc84a7022b11d40aa8a5a821b2c3c752849f219d040653082130202045452c810d142d04560ee8a5882032964109811527261d1c2c086e1020208e452e866b2d4908e65308b2b1ace28c208aca5314c21c6c52c81150bd6293a08aca590426298450b81dd021b18d452b8115149a043452a858f1d5a08e208ac54514c21d2489391df1496296c1048ead0ba617e42c7811514a907765308a5d0cee08fc0ee8a30847f2cac5304213a9d6297a081c10314ae566c12483ad0cfe084c52d4103847e29542c7921d14b6094c1f1810284a708fc52a858f243a296c32f86db0a7e1c6c1298a4d224e292c1a3815514a210acaf18a5c84a716aca3f911c8207161c08190908493134429f86f50dc223e42bf84ff1be2566c8e99091075a13541098bdb14b629742ee973f14e60c94838812e847f14fc9bb86e10dea34f41d6821314b608fc5ed8a5d0bba29cc88c8103289908fe69e83ad042608e61f18a5a8207134429f88f90b0a135474c94c7075a084c5ed8a5b15b22972080c23514be197c08085290a9a15245278a532ce22982080ca4d0b02040c080823514be197c36d8237a70e) (q (ReplayFast.packedGroup 6 0x5ed48b790d709b2162a02cd1272a4a06d43a488a103ee01641c0819080b354943a481f7224e06d41a388a10dea0fac37096cd0226016419f8e732ab604540c8c4090a4504560fb8371016a47dc15092032f3a036407c80411e5e3c4c71c8f2d1e2e0644bc284bc80b31b44175840907f60f7c291962d016a0162089d5250e9207dc89381b5068e22841a093e91ce6044c36897c52666102429193b10ca6010408a8f32836b08849c4821f27d1043e3a480951142012c8938119021e073c9ae8c452d0e5344104865f308a174c30289f9069258cc91d82fb1f96511c75681b506b2076c446888f112a22a434d869d09020ad41638d89141e4114782842b0cde25a484041cf812a1d241fd88a0821f04640ec810f02d30fec9ae410f988a5a1ca6882091f9658ca086c4d92111030e1a395bd0721012e080810d0096030c1a786e10e924b0c1f3901f0c5212ec58740c38e921bd4389804b20e215ac893834f2f760f942c486e1039e47dc061810f003e05a4bc781332b3a026c05a95a082d31bd41f291df0dc20f14268977e821f1bd41f291e50dc21c4c2c480c3028e477c22797b1005e60cc1e280a1021e181c26c8344821f5ddc989858d21aa5484239849f0581030e26e950b0c0d012e025801d005600a41a792c30dea1b843a487130bfa58b2025c04b0e92477c061810f029a1d248ef80c32a4a0d3c96194e302d202641f3862882d30e041a783b127ce09b2087d52507021d24a71834f0dc2160c7528b0f0b420ac4c1984c306725a94079827f0ce1030e061834f2586012c3a491df0dea1b840e783bf056a05a408785a72a2e4f042d28d110ce105a63a491df077e0e5ca7183d302d20d3c3a491df29c6012c1cb81cf077e08cc96181f707ce3bd2119c2b507a660cc2be810f02d24f9c2c94169897e0c645488232821f33bc0f498590aad030e3a495250dc2108c08780c3039d043e0879150818754948938e7308461d2437a804b19de477ca7181630dc20ad41c096e7077e043c0a392a70b4e5e0c28e855702d2030c2c9d2a90301155e36f81e9150e33d49c34169897e0f4c18c8a9102d23e4a211c7490dea17f438941559cc6397c34c8e56821f043c648404b8e92477c37a871329c6177402583d3069e155c0aa842323365d74a8287330ac9108e0fb842282ab1d2437a87130dc20554336857d0acb177430185bf0c95155e3a491df0dea538c37085dd14e660c49f394c100960f4c3ec8423897e0c6454880410467397c7f183f11fd505a672f8fed1fc62dbc7f5404b869e160c7528b0f0b4258e41df804b098605a4b2a80f304660ce42e68652821b043404a81010aca2aec8938a6b0e921bd4389855715420b740f4865f0b26046454a83b92a6617cc4538887111220e43fc97811486165455a97633016228ca5182b501124d849fa8aab08462b0a2cacea5273216345638c091585164e16e828b07722a522b6d16313cd15963a486e12a422aea086c10d0bea02563a486f5271d012e2d0834f0b062c3cb1c8cb10986025402541158cf20452086c101021a449c2b28a33308a29022b2d127292629a43f18a6e87630d3c1c0818b03020ce439b426d851209b413f410d821a1d2420488a0821b04042b2984515821bc43a4867905f60d4c2b5925512162a4c08683b115662aa425497e88ad71d2437090a88acb15948938a688acb15948938a6e8acb174c31b8881114e07a432f91270dda19e4756810d1f961a6c34e8a670b5a16c41138e528ac300a400e910d2c59155e1fd978e8aa346ac9f3454d9e563cbc1f68f2c88cf119c25f4549960a04846954539a9120e4a299d5ab14b914961628a768a4738f471d8229044e3c9228fce610011141659d8b1089ff54fc9b7935c89e313c407380e11c5913c672880db1da1111e7668ed1088e3b3a276c6bb14e1135e32194c126b9131638d8ce902011306571938b15c112e6aa48a5c894734d46828d391ab636d46af40df9de203b406f8e3489431bcc32e449d8e36125694f8008891f0d24b0a448786a253da23ec657214d11b636c84a930861aac83243f587660c621d4c12103d20bd42f783a90fed077e0ef8100814f198c053431980122a1c08082f399ca4a7a168c1e90201077e0f48008826f195caff411f910207a4a13411d951e5342036cadd0013289c0048a1f0cca01b45169601145d01b61688a27001201b4614937d1456288450f866502021b6c47888ef21ba55840f7804103be13b42eb9707024204743a893990ee22894bf5984324525282036ca270012287c08f81371452199436d8a2f0e3622cc03687330e5215fc2bc91312f360bcc50e406d944e00240368319008207641fa937d2d7228aa1fad84f023d01b60368529144e002450f86650202161c1fa8a2d265e2e0453243f5863201040ec8a270012287c33286db026e28a4517871b1132229c38d8a270cca1b6c1fa8a25308656bc15a8d8914550fd633f9399143a307c5154319944e002450f8665020221dc168c71b145d01b608f8a2f144e002450f86db0e360b4450d806d023211b49b593b9144a161c72189f685931c6c44c88df101e1d543fe835506b60ddc164831885a3047c5178a270db6002450f86650e361d5488782d1144e2d2c08f874906e2002450f86650db628bc38d8899114e234c412846d026e28a48988a1d076a) (ReplayFast.packedGroup 6 0xe7c30382c18bce4b3c00f8bac856f14fc17282570dfa5d5cbc7935d0e521c4ca3e85fd19310ac653e93e0854b0e6c017427b825e09ec84f42999a9e354c6808ce31a9a3522145c6212ef509ee39981fb2add09b61c5874c84af0b940a5424d8c9a4b1c3284235a33660240374233878e589a0edcab720b1052e336947d1d2a178c0a5853d048a193a0aac74d29ed052e003815526d651f42f185e51d2a19b41a484d103aa4d7493993590e52052c0a193d32ade1efc01783cf097e52fc53e850b03b5052e0aa84d126d607549ae947d0bc6179437e8a3b08a604741e7814a83eb1efcb738ab7097e3fbc748901d044a00220edcab71f71073e01792c3025d055637e947d0bc605520dac7bf065e29f40008fab1f16393c7d68ecb044a112c5a941ada0660c620c8c3e11a2105a61bf8cb882ab19b41a484d10dc6321c9aa8245020e049c89187c882971b8ca888c9f2f4504761fc811d07c6052c37081548297050c26e80690dfa0fec08e97310046007426e802b07c600a418d814b1a1e0cba0a5c14309ba42940d386fd02be60da08ec6fd07c61e52034c4dd02860ba401180290dfa01a408e83e307f6052c95d8d0f02d21d2c09883cb09f65f5c8d584130f7e0d9c1908fe52546490c5628ff682d301a41fd814b1a1e0f8c0aac14305d200a437e82352dfd052e0a5806902861bf426e83e32e621634aaf8eb1266e3a7c53c414b80d2050c37e83fb07ee0f8426e83e32e62041c09886e309f605545d081430dfa05a41748029221a103c0c8814b064106460d6837d0c7a48aa0b4c4dd028600ac00e802300522e8418d83811971055637181430dfa00a41f084dd07c60ba45d0911102aa06b411a88a10e5648ac324834282ab1b8c5d086fd028613741f1802905d20c8465c814b9fca3efa08ed2df00d346ac015916927523a1c00e80710dc6050c37e858519a600ac01180291356126426e810705d2181c3068321035a01a4152851e80d3050c37e82e90dc613742c28cd30c1a0c84303801d00e2047401180d70a3e03c490a8381065e4e0c004814b1caa06bc7ac80691edd052e080800903d23ac472a411d89ba0ba43068cca813b19bc14493fd013a4f7a087c2251fc503ee367815b2f99030e01f832a812b07240e397e721fd01669c095d70501012e2b68130807f0024080803f0096016436f80c30e921bcc38991270dc217f407d8095023a1d2453482dd28c6443c0878aa8823b29cc88c410f8dbe1c7cae390d91526586c2479256812b1d2437980950e2503ee54f8a0b224e1d24379871314d20b743018ac10e365b74b0d911324ad030e3a486f30e260464a688095aa7e4d749dc937726d60eb4399856530b22a4c5598aa922122af202cd127007e1bcc3a487130c2e012c3708059012a030c2b1968705ba0a644fc80fb023a0edc863865f299a2a6a07dc04b007e030c3a486f30e26185c89386e100b20254b4382dd03d2197c2ce40c380961b8401f86f30e921c4c30b8059012a04c40f480c3237220b43ab854d0631030e025803f0dc21bcc3a487130c2e016404a81311ad64a7a04ac1e909ae030c08c88cb2a82180c2fe87cb14e608bc09782b5012a474c25f81548187134432f83e52a7e4d749b58c5b075a12fc02b85f31cbe222430187cf1cc61a64117409589a254fc2c294c70bfa507202cc6f30e921c4c30b82f303d21d2437987130c2e1b8402c84d1012a181c08c88cb05b60424145812f075a0fc41f791d31d32502a04ac65f03d20f94a9f95e126ba13fc25f8a81075a18247e182272af10166893865f03d201642f988890ff20bd4b54968080b30edc531976d0fea221412b8636807f02540258749114201648b5928b021e0fec1f08d3d0186449c04a86f50e92228402c84d1021e0fecbab80fb007d044e0f481e1178903ee739824d23b9030e0cd86010dea1d24040804d2d5e030c4d5403f812a016494587491142449c025810f07f634f430083e10876066c10e84010812232c27183eb022600fc07d8f931f1e114422340fb829603ec0808a0d13fa6114505403faa4a012c04a83eb0e920164893928b021e228420483fb0802066c10e8d3d0c020f8421d811311961344271803f029603ec2608ae915e26114579414b9daa38bc76b8ed900720ada07dcc6102ce39047b681f5056e3daa01fcec31f0e13c47c98f631f1e21b47c88ec508fe00fc1c0839929fa3e341de8b69029603ec40d411389c61bfc0898115820207a45494113990a089401b8113022a54b44d141159f363b1c2258f9c8227405c7579018821f1d240b488a081f7017ca0240598096043c04a80590262044c1f083df0e92228420083fb08120d1c37a91270dc203ecb66830f072215846888115039d03ee8939525036a04c41c0836506c64964a34852301ae07648d580fb009e0274a9c8101141a2a8455d8a952d1a2b0a089c101158e2aec5a38a4280b3449ca9281b5068e012c098810f0e92025445086f50dc2016408996cd061e064420483fb07be0f8429185611a22073e0e78341286e39cc0d397c4839f090405a841083230c3c1a3874911421bd489383e107220456b6683471a225e24b7a83410da639cc0d391dc8227012c04a87491142043ca92813100b2449c0da86f50dc20e041b29469032246ac624840908020f8431480fb009e473413d809d03f6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c22d83d6812b29f41058eb080d30d24b89909100470f8c08e83cf0166008c84f812f0212041c9aa81688047008c059811d079e0f1c1a4857900d2049c04a802e80d3004c0a18069028a0864059928b2d720582093c029023a0f3c0fd4023816604741e78349004a008c13d40b3824e134429e81d5025604741e783c7251605a406680b3172905a60a1801300d2051410c816183e21a24195836e824f134429e81d50b0e01a40a1801328aa169c17381610322049a0b0c5a725ca4fec68892590d3d049e0348143023a0f3c1e3928b00260d247848cab024e05541958ca482ab4744144406982c205540a18013065a04740cd8069041605a41c94069869219b49b5811d079e0f1c945812b079a02cc173824327f601a43288497217e326c09391c4833716440f8868907f6418a0b4d36b023a0f3c09781071936004c1058d43075a52220b0c14325161efc55f41558286004c1a486e3028a058410585910b0e05520b0c145028604741d685390e362b320a2c1430a7a4a2c0098abf02022a4cb9a8661265e517c08c871f2ee9050e08e853d002600fc092c6f507f60c9438c411dac4e04747b988ca823b24c43948013028660f400983e312621ccc94596271ee60494b6387c90442566c0a1853d1a7a16fcb6387bf023a06d407c917c8287049494583e32c4e566c29e803f059e186c8be979e824b0d2449887331ee64a2c394801307c614f4140828904424b9c0368125007e0cac0364125b07a0cb208ec32707263a345a9812518d9033601680698cda179403440b38cda009404280cd28aa1094126409d8cda07ec0e5806984860932010c161002f00bcbda95b68027004c371825705ca005c01086fd09a25552010d6271ee651f41f18c98802f004c0d182e504ae1bf426886e328fa0084034803100ae014cb878049009e4d743c0951b19ae005c28a83610641005e19790530a22593c1d78621002e413a034c4d10dc61bf423580128043134437e825705ca1b8c04e947c802f3a0477e906120aa3e0481a825a80270b9412b86fd09a21b8c03480132ff21b52009c02102863dcc1e384d11902047409586fd0dc600bc89a84d10042050c6408f73078e0474095802f00d202cc29e928b03460b9412b86fd06921b8c0a283fb07c20fdc1fe967d03a60cbc63b96f70d26004c980801680270a0448480132b722db20a2c0b303460b9437e85211839050e010811d0a7a13440a184fd298e0ba20a1c021023a0b9412b857928fa29ec1f183a70bcd047629e928b05ca095c37e834909a21b8c84f82332c4e51f40ea8733079e0474ab79047058102ce010853d25160b9412b86fd06921344371806928fa02cc84f823303aa1ccc16040b384ae01a4172947d2ff2008437e84d10dc6326417381d3276901a61f1802183460b9412b84d10dc600849b58069056e050cabd850326d21ccc37e8cd70f7e0d24059860d097e2adc0fa90731cc22d920a1c06905ca1344371860d00d20adc0a185f503460d2417280211a6a4dac37e84d10dc60f940a285850cde1e04ab781691996569a0b4c3490cde55bc37e837d2d22569a0a2c7bf07ae014425f8ab703ea387c80e8fef207a2c7c7874143856e068c010936b09a2050c399866f0a06119c1978a8120b1050e15b802126d6068c0a185850b0e1efc53e832f1f69050e010834926d6068c371923080d3008417282570dfa0d2426886e300d2161433792730e8651f4b3685e703a60a04833947d09a21b8c21e83e90a2a03540698169253501a601082e504ae1bf41a484d10dc651f4bea951b0a061ccc96582c080431b8c26886fd04ae0b94010947d013a01a4138812721dd0276965809c80d3134437e825705ca068c01086550cde51f4aab87330dc64b2cb9283d509fa1454bd680690692414c19081430bc2074c0cd83e904fe035406480d30a0e0b5a0a1cd352f060d840e7812b0f7e2adc158829880d35e0c37192cb003e04b42f38d350f7e183455b829906420d84158402183460b9412b86fd09a21b8c0a18069003e0084b9985e70c1a414c1908361065d01a617282570dfa1344371947d028a01a404ed1350c1a179a034c14505ca51f40a18349046a01a437e9053064206a4172947d04ae179c1f384d10dc6181c1a4956f005e04ac083959b034602740ed8a8705e61efc6928a6d19da337cbaf42f389a2161474c84710a1a15c204ec4bf27e65e1c04e41dbab36068c1a486e31d1613dc39c837d0e9906a60a186fd05ca0c84a3e9053028a0d2437185e1219a13dc9338738828b0b9437e86e3259501a61a4956f05ca134427c8a3b0736308426886e328fa2dcc868806882870d24ab782e50dfa13443718143028a01541cf83d7005e074c83382e8828b0bcc15b959b0286068c0d48601025e051439485850b2e1efc53e8fb4828b566c0d181450f7e12fc0ed4145869201341448145028655bc17282572e9e536c66a82a88353050c37e830922a206a428a8d3c85e7134428a94fe858f074c3e442b78c42068e17284d10dc61bf415b853f058e531c9dc82e9073e00fca2e944b172a074c833972503461c9c1fd871283470d2416386e309a21bf49dc945d056e14fca6382e505d20e7c01f944b172a074c39c82810f9203c40d142e980d204ba163c2b70a7e0b9412b86fd0692134437187330e5216142c3871328fa) (ReplayFast.packedGroup 6 0x198c84a419b830610120bfc1e1126505160568a88826b051409a815f8a8600fa09ac9e5015a04d44f6814526e6226c0af895f039e10c44e3415fa6e622743f38659128201e403e8264826b25ec0568347026a257c0af819b124e05143a5807b00fe01e439c95990afe27444e3930710ba4ca20afc07900fa1b8c4bd89c713ca073c3f29182826b066c49381450e9601e403e834d2e3a19b44e38245035659040bf8d8512f6057c09a81211b2506ae493807b00fe01e44e8930710ce1ebc0d541cf8336249c03d80790f5a06ae994897a8337051403b819b0356073c4f684ef0d860746a04866d048a306a0e7c19b06a601fc03e836113e6263c3779610835706ac4a041b5a30658bc3f041ab92be279403e874f12f5066e4bd814500fa27cc0cd894113ca07a40d48d2f13d906a627786c71fe9066e0a29573056a1d2c03d807f00f201f44af894103c2097422f87dd0d7a0b6c88a93e921420a844e892d3170e157a0a2c145033627cc0a28907033625ec4e8807b00fe4d242c7886110ca443c47281a913da001c4c786ef115a1cfc1a986731fe6257cbc08940835301fc9dd419b807e240c0cd853f1201068e2a2803e8337040403f807b007e14a4b1493470e921b8409088ed203e066a0a2c1450e921b840d180ad2ace23b20d1c3470e9202b4b52953b0af60404480803f0a5201ec03c812126521ea442584f3033715141fa88fe832320e4a20416980fe01e403e933d269a4d4a0a2c97b13e61c6c36f816912be064439187e702890646331895e82d31b7c4f98169106e57c40c889bb0cca27920c8d8490cae27b20b4c6df13e6277438d807f00f201f499e89bb30924c944f6414580f201f48c189e48283078449b412f8dfe08641948141007605a433280b3043204bc194814517622e8c5dd86eb0e06230c3ad92830d460b142824145828a05a60598329147205040b0c3290432051e37f803a828304bc1948141017a275c0a38ccf05b211ba0a3c329028202f409789d70cca11bc6734141825e339c0a3852d076e05020a3c12f065205146668c690a621c1445e8c69184a08fc5a641459d6e04bc67341418cbe4272097c12f0cca0504b00814519161abc63c4145a58a040433280b3028a02f45eb846d171e0ad4b7841458cca0ee45324141825e199410580b300de3dcc1f183ad2b3e290a097c65f0652580459a411d8dfe0112059c6670166580412781968167199c39040959b46365434c8dae81230d9c1b4405d80763974337959b0a76008c02e910b08ba024421485c68123566c01d805d08ba14ec0378e5d26d6171c2d1893f23010176009806f007639749b5805d0122168c49f853b0692474c26a8081277d024601d959b08d214ec2e3405d807619bc1a4857f0dc611dc2de857f007619bc23b806f1cba474cacd853b0046004c85d95d12c9e50cc01d84d5002d00ee00983270076008c6bd805d00de004cacd8094810703340fd405d8076020c0378023002636e4059805d150e0244105866518c9017601197272b363b2c009824f097e0172059c0831d9600ec03780230026093c7d680b31f5e1124048805d9f5e038403c8d7b1f5640b496c83ed0eda3ec47da8d0b0a2a1434a898c3b1ea63ecc7d28fa900ba0742059c0232aae12fa048ca870416334201dc08300de004c9b580b3065a0254037936b0046004c268824f0dc61454289850d007659f42df93910bba4da489d946b300100ee7a98fb3033e3c6c07f8ecb00f23eb4242803b04fa036407c8c3b1f4a3ea4148916480773eb47a98fb3033e3c6c765803b1f5e0384224809123161dc2059c023002613449ae93770166050408e812e8283008c9ae93a900de4ddc268801301064dac0598141028d047669483ad07ce16fc3df8d430726510c67c811c8283034c62c94f1025e39cc04a832d075e3c6c7d78fb31d963d9c0a08fac825f5eac29340b3a6d6020c0378013016606ac0d3832d012a3c6c7658f6727a23d4a059d36b26ee60d2041c06f25ce008c0098083127602cc6bd959b012a40b418c40b380260cb2041c013065a4dac037802300264b9c041809501662a1c1058a8a816740b4079827c810702049d4926100a20a92037c0b309a201bca7f812b0692020c6508587002604bc4ad8be9028a5ef400b916106ca51646638c86828b13441cd94fe825f330c1cd801680df14ec095812709a20d240418ca10b0e1b8c097957500dd04be33694f7079a0be412294090e9a021cb6282b90c5101be29d812b024e13441a480831942008c009806f156e04bcbde801706a627bc4fa8145132104be09380230a7601bc55b84bf07ca1a2430f81f120f101be011853b097e004c01181270692161c04184d1194201bc27c8591043204bc54341458dde091a097c32b051503be0528d1d262d01be03780ef030d049ebc78587277213441cd812b0692020c650806919ba005a041c58709a21b8c04180b3025a04ac0b981270dea5e3c1cd8069005e448c39382c6824f049c04180b3025a04ac2ef922d010604b467041278166008ca60812f024e008c0a28318824f566c09380b302e6161c0118349097e050ca4d9713067209b20a2c023025e187c093977a828703e425f866f1a3904be059812d00464e441cd90b903fe0f5a093c013065502ce268951b07364ecc059411da3b6128a059c4d12a36)) (q (ReplayFast.packedGroup 6 0x244c33796390e3601f435286ad016219dc2a340b1813a24944ec930f0f5e02c205bc57b013a0d24489866f2c7201fc05b873b0ebe24944ec81b1224a4c3a05bc57b0ade5a14051890e81631c8c32f89e0814710bc489857b069219bcb1c807f00fa195c9a9961111160d4cb5d80a30e363b0446640a3814619bc2bd8b452e1e0f4466a907e8143612c486409d922604d40a280a10276027405889df12ae261c080835505ba204449b40b1813a04ec07d80a10162577405b40b192aa26144b780b105ba204449a40b780f201f406680b712c225fc36f81aa819b01ec03f8993129604b44b140b786aa01ec03f9349235222b2058c98506aa274a050c0b10b0e4ee404e814d0142092c05b81f924ee04ec03f8079019a3b0c19c8eff1d9e0dcc1698eee819b046403d807f02e647248b18f7d1c8a3dac1148158816f02740a680a1049601dc3249705096a02c604e80fb2bba586c760807d11ea01041559096814302740fb834b05ca0cf404e80fb019a0c141a181570dee053437080771cb60284919802f29ce02b432840a186960b9419e809d01f60334182807900fa02840208ed281430bdc05880b700fe01f48b180a10b7e3fec73692bf1f910336172834b0dee1b8403f807900fa408c77294e718fa40a40938fc7019a02845dc80d2819b01f47e3807f204601e477280cd01a7034c4ab81410201049e03e807f204601e4772804f019a034c48340fb82b602740a6834b0dc2054c37b82e529ca050c1a18305049654740fc80fb11e21b8403d807f00f2049c386951705a6190413041279cc2049c0d740fb8afa05341a580fa82b301e403e892b125a45c449c4153813a0534367813b00ee05640a980bd13be255c4c386dd17860b0c1ad415382a625844a3894f0e361b7c0c8415982b610e41a584d31942169c9df415380fe01e403e81530cc610143f28839267a26f44b586df2be1054e03c807d033504ee04e814d129a266c09d89990d9e265433489650dbe26840bd93628277266c04e813b1299050e172834b00ee01ec03f857d02b63dfc1a1824b0c922c2ca0f413b92ca1c7c03d807f134204b615e88652691049e15091c8822318e4353872281a73c5481240cd88c24e1204ec1870222027406680d3227a049a069c351019a1624106807b00f201f406280d302a63afc0c48245088659541ce8b4501dd049e04e9575013a1b8480f811102c602c4006807900fa049c19c8eed1dca2b443878ec91d76470477541279646055c0888187013a03342c4820d024e031c93b906729364b240fd82a701de3fcc66c412782ae04440c3809d0dc2407c0939317170a015409e412780ee055c25880cd0b1211740a193f507464eb2066c20d00ee01fc03c807d148a51cc7738ec3075a38c411e81530672468420b8eff1e1a42f4785873d13e227a432b965d26e50276066809d030e0444370807900fa049c096813b02b2475c776833702ee10fc97793f50dee4f520bbc11100f201f42458ee91d9216c4483415986720602096c111030e03340ff87d91fe6535c441412780f601e403e982915ae091475f40cd822201e404e818706a201ec03f807d1dce3b0c19c82451dfe03340c58ecf0b0e0564093890311fe2404487865b0409049e03d807f00f201f439e8f0d09223c1c2d889b5139608844ec40cd822201e403f8ec300fa3b9c19c8eff02a609140c38126813b061c088807f00f201f404e8ee71d860ce412281531dfe0334093c07900fe01f477391e90b523c34785873d024d03360888ec302ee01fc03c807d1dce0ce4120833b00ee0334654812d015a47bc75440cd874e136a04ec187022203340ff87d9086a014c04e40cd887e1f6406691be830f04441a8857d02b6061a0c8c19126c505ee41b95f082b3577403d807f13a626f44e486dd260e4454466866513d10446052817b0222049e03d807f13be274c4de9363024e20c498f89c882230d440ac817b2bba026404f80a500f601fc03e81f5136a272c3308111046a2762088c0a5136a026404f835102c602c4001807700f601f49aa866d0e02033412286d105ca0bb408889d52ef20d047bb9409130e04041dc82b325663d94c0195291ea107d603b807b00fa07d49aa866d0e02091417691e12ef23de41a092911eca16c47bd41f580fe08cc4d994ab137105ee0ac817b013e02942be80770a364d2c51e83ab0b1a005c26f970503ea26544cf8169134107d60fa89bd0cc227c44bf93630e3a1b7c89041f580fe01f40fa89b913061bbc1aa961083eb4d8c0b488312c4626320bdc57d02b2027c052807f00fa266c4ef817b0a364d2c1d589d90ace19dc9a997051126261c471935a82f701dc2ba84e109be005a0acc15b02b205ec393809f02ae07d41e682f883eb01ec03f807d03ea27644ef89cb046b4d4c44d8865260e049c05e41f5814a01ec03f807903ea049c11989d313924cf498d9306846708cc0b489ce846701ec03f934910c620dc9b142218cb61aa20acc0a5044208cc0bd8ad70e4e027c052823502b210b421b83cd03923a8211ac0a50b7d08ce0bd872700ee08cc04c809f014a146c0a98157048a36240b780cd079a3f12119c0a50443056c0ffc3a3088107d603f89bd137252ac0ad89b282f705ec1a886e1015a1ce20edc34b151105161a5814483ab01e403e8404839f01e403e81ab880a) (q (ReplayFast.packedGroup 6 0x3603c80770022000c034800d235a0b940a589c8801b01ec0ec807900061efc008800d06e22e6203dc0770fe2000c8d687032dae25fa034c07f00f6217c983807900ee000c0348111235a274a03cc7df001a01e403e809d014602c44a8817f12d902c605188330fbe034c05880cc814701dc3ef8011000603ecb568703121a1bac2ee97331295027620280770fe2000c4a394af05dd01de0808077001a000c1b8811c80ef003446388170fe2004403b8245013a53d468b80110692612412281d905ea0bbc08c82db26aa06949d9831e813b0274006800306e2051a04ec011013a034c05189b13092270c051809d1362034c4638817137e25b442f87f100f601fc09381d905de1af42ae40a3813a034c463881710be1fc43d3807b00fe01e4983812903b204b408880a326520bd4a9e891c825b01fc03d885f260e1e9c008800d06e201e44d9896b2652146c48d412980061efc03f807b10be4c1c08889cd024f0044001800d30720ca2088d849002103ee0ea800c81a71f7c006807901a603ec4a89499126503ee06987df001a01e403e80fb2306526449640fb929e251c03f807b10be4c1c4aa87a7002201e499486cf1231034e3ef80cd801a01e403e840512b1027622280698f7e000a008c069013a034c4dc80cd117a20cc00880b11389033606980cd00050046034809d01a626e4332807f00f220cc9d1885f01f620cc0088069013a034c4dc866500fe01e4a0089af076a129c22a40fb81a601ec03f84cb09a615744e7401180d2027406989b9000600341b88591016627644ae86af0021034e0698068813b01a404e80d380fe01f4afb40cda35a27c204ec9f1000600341b886ff00f601fc03c807d235a22f43d387df10be10144ae866f013a27643a69349261e273c492815b014a3604851409d80d2197c001800d06e216448d688bd0e3652944e2888105ca4ce2008c013138900360668003002206dc001809d235a25fc4a189f103d20032066c003013a46b44f440b180fe01e4332936c814701ec03f80a2813b004404e88bd0162033400182191176422c419807700fe01e44c489e113d21bac12280fb01a60d4c57681a9014a275499e89b681a71d04b0480d281f7248c45e885f0f4e000c03d807f00f225cc99489c32e3a1efc4ea984926922732069c6732bca2432066c71d0cae5f2c00140b1800608644ac86630006086445e87df00f201f413182bf127102b645e86d92855028e4b6930712dd027600888bd013a197c44a93730006001c52e95ab1279028609886e328390276003806993c202744f4401192ca00444a6866300f201f403488bd0fbe57b204ec00300fe01f498a91ac80230044001807f00fa01a445e88bb112a422c4d09353133e30fc1a988d12c120282034c003235a2682008c965130201a44a68011133901a64ce800313021bac2c8807b00fe082c38188bd10be146c4cc930700de265a008c07900fa06d2006d549271a4dca001c13511fa003400188f4801b23c4008800d020100460f08100801b1b7c161807900fa117c35b81ce8007000c04e807b00fe01e405189d3125200344e4930710ce1ebc008400d9226003405189df0e8e01a2051c00d120e02b400195dd014627341a480030cda244c3a386e129ee03042bf89b301a626fa051c0ad12261d1c05180032bba1b8403d807f016203341a494f70afe23dc4e140cd81a60d24a7b857f120102c606688670f5e0d24336891300f601e406080b1265225aa066c07b00fe4c1c1a480b18cda244c3a386e129ee03042bf89b0815b244c3a380032bba01ec03f807d015a226c43280b1019a195c35440cd800601fc03e95f7139902b64898747000601fc03e80ad26a602c603d807f139e4c1c2ad89c50b1a4cb2056c07f00fa44549a9868b13c101a62bf8068801b0274476891500f601fc006930f0f4a44549a487af0006577405b89cc801b04d447e4003800625fc0588003122604d44d0800d0e8e277c98781b10f5a2054a978942801b000c1a48135134202c403d800d13be4c3c0d880ad0f522724887884b02da17a44f4400d8692003448940b18006027449440ad815a54ea008d32912fd000e0019849019a04d4008871b132a4d8c33088370161034e03f80790cca0ee49bd9394819b0044051930f0f5620dc3d780030e3601fc03c933d016e61244db40b78db65612051c09d11d90046001866d0e36244c04e8349309200444da89d50cca248436d807b00fe01e44598723106e1ebc22c8171075a0ee408c9369017900462bb96388007244c04e8349014602dc066800313b200362bb80ad2c71000e38d809d00fe01f432b93530cee227444d8893112a1ebc41c88a711fe000c60789168007195c008800d000601ec03f807900fa11649ca933b07ba57dc0b884a7078204e409440cd8e36034c32b8169019a246a069c92513724c3c9829362819b01fc03e930f0f561ebc4498110816f028c09a899f132a04d4489816926fe266a051c71b026a01fc03e80a3133e195c9a9889301630f744b240a389b20d2405186ad0d4a244c2bd866f2c721c6c03f807d2c7e02c2051c0a30b1a244c2bd83490cde58e404e807f00fa034c35893528147244c2bd809d069219bcb1c96850ade02dc06680a301a724944ec81b1261e1e943d787ad211621f440a873f1d6a16e2066c57b0692) (ReplayFast.packedGroup 6 0x79c0f593e700fe0414083824f1b6236dc16591790206003209fc12908020ffcb804135a7fa07da094c13f2cb60c6400587310e5a12346bb8dfd00b6024c0728e2303ee312412783e90bea143428a8e271b62067c10886111bd6089c09484851c2e594c8a9828482530a3c09a924f025108460cf800b1bfa039402d872f0d861b0439887250e5a38a430a8293091245d409c861321ca563a0f8c6e307ee47c20c8c05700161cc4371872d03ee31240fd83db08d2055209fc6e12cca3812070c227051e0844896409387e2384a01ec039006e3732019c3b909cd002e019800b0dc2579a019c03300161cbc39286e10dc60f8c28a85210b922efc7114033812600f4019800b0d821b1c18e83812c09024e0058609007a080417b803306e20ad437086e31c0a0e041848e091b8236c40c980770202002409f80b30f26230c3da87cd045608b40f4977d24225a6454f403d8dc231341f1800a8067002c37083e30c420cbc702400b8dc2186c019800b00be38141c086c71fea00f202fc6e105a900ce370800b00661b0c9988fe9007b1b8434481f11c51002e005803d0276230c3ad88bd0d861cb463180bf00be02d46c681910b5650946f58d690c460ad432f969b0d4608d404980e117262ca40f2823881c300f4005805f03221b0c3968c63017e5094397872504d21efc59488b500e66042049c0e109060a7455894bd286a024c3b8876d0eee1f1441388450d0612bc37388b903d2540a11ac6e31a5630cc97c824517a1064609780b3117a35a4925405f807a1b8c09d88bd1a4235a405494a4807b00f4361800b0e5a318c05f820500be454c7148493284a37ac14e93910746064407c87ef2c560ffc85a818d1c4635dc6e0867b011906468a98e29053a064411a820c847315a46ea4235841219e45bb420d8cf2324a0c8ce1d07d61cbc39682f7016a363407085691baa06446bb979d080e0ff4b23847b0b7d06460de8225257a4b4202fc6c30e5a002c74e849b0c9500f6361800b0e5a318c01e8e2909361a4201ecd690dd21b0c371800b0e5a318c05f8205056a1cbc01e96ad117a2204a6486790cbe4194a8a8c3919ee127c1d68ab108f609ac5eb403d8e5a1b0c339864b0dd21cbc39887250dc600f4222933f077213947098613073a5d2201ec03d117a04ea01ec72d0d8619cc32586e918c602fc15a872f11020644127826b04d236346ea803d284a37ac02f829d092619e432f90652a2a127cad483ad031a11ecbce981116a906464408679032e5032005c6891c520644bc48dd5041a08cc33a8a5d03d2002a119c6751fb508363448e29041a0886b9e8d54841b5e246ea82310dc61a247148d15056a1cbc39692c5016622f444088952d3e3964b509309075a088421080b508f1064637186891c5234546b482b51be606441068a5d1aaa358c97c86e7235a197c8328bf3117a127ca1a94bd1a122c0c83388af262d0836b9e86270dc6345496280b3117a230c440875b2d420884119820d047108ce313862d258a02cc45e88810bda076472c83ad112a30f4171422197663432106d4bd230d064633a8fdb1ad20642102c6c70e62321a0ffd2431b2107d670e8d7703ea0c620fcc6e103ee0cac0208dc883eb42dc1f78e1283c34a7c08041d5aa5e205c05b409f83b6053204cc099013e30fc172836b26aa50240ab923283a347ec9d9419183224b120e7d56901d1000e36f8631000501a62c78068836f0b4c7e641b595fe29720d7d6990242320caa98d448357040418a8afa810f021404392a483530baca4b419b8a5e3e8a0c8c65f032106565a78a1c83231b648d980b283175b549b59666830f1bfcad94181aeb2393a09dc0b3192903a69ad921709120d5416e88170ff21d741ba83772d5240ec0748195027502b605680b282ff174c05988c3112217da0bdc1ed08e905de656871b194e2cdc94f8c1081f718dca3280fa82eb436435e8e2a82a3064c14881510f6e04e20b6c0b3117a1b6444c96010e3e028a059c16d002646b452480b3158105c62d9952e82db46b451780a9158256ac080416996c2056694f8c3882a71b8c86b8c8903f21402001c00305910236001808c8297000c22b4147800649720a2c00315cd050e00187828283000c3be413b8006556209cc003243104d60018752825b000c46e412980061fa2093c2ad176e0b1458d41178a3a5ada088ccbd043503ee94f81e92fe50166ae5805881a70ed463740cd857e51ea058d1370a7e00fc19240a39a7631045b3929f0d661adc315409d8cc606c4c39407f9a6e4f9a03ec40b097d01ee5af8b2c80ef2afc03b8acc80f309142ee816f03a2143a03bc71b00ed003655f800d155e1c7c03bc101253e28b2006cacd02021b7c38d8abf0cbe01dc50882bb148e0d2403c8ac9001a19bc82188b2801b01e40808371001901e6080871b157e01dc50882bb148e197c36f9849152e1d5442593c5154a15e4269949f03b25ae203bc89706962afc08083710e9a01dc5649689001a05342ea820d2e264f6c118817480ef0dc40ad834b0afa2afc32f871b0202146c921818502324eaa034cff5048a0d4c1bc86f880230afc4e0400d952e2afc5648011001a2a92008cabf0db62b2432c8a970e3a1c8c3fc85d50076490c17a924102320eb41da96271515003608b90da8007000c00688bd235a27a44a185c512fd)))) (q (q (ReplayFast.packedGroup 6 0x15b2022d163001900f6006803d080601ec01e8045001a1cbc39887250e5a015c20e86130dc656b4033c0bd1412040202bc07b007a011437186730016015c033807f1bf636f47108e1901da12046df80bd0202048448f8afd02a222da03fc6e309d236ec05e406780f6003439787310e4a1cb4204861280af015c03384e51b3901ee371813080cf0ff40064057801a383c20a8e22807b0114371800d0632066c01e806700ae583c70740678dc21b8c2a740578dc6066c70c8dbf017a0edc0d5403d807a0032022c00d0e5e1c942e592d50b9100f607b811a806b0034371960e80630fb418c40278d821b14293400d804e003400586e1007a17d402b807b008a35c46f78ddb188646348b9876100620fac3108dfc8063002c37192d100ce37140188035235604cc6ca40458dc201ec02b803d0bea009c006800b0e621cb402281f72356093c9fe801f0376024c62180851bce0a3cb1d87c522e61fb43b082cb06e201fc1f586211c3902160058c430e5a1cc40fb93fd0376007c12791ab0bea1cbc39286e3010a02ec1b880d700ce00d409986130c06025206bc7610ed245cc0f5963b05960a346ec40bb810a1b84396800b0e6207dc9fe81bb003e46ac2fa807f0ec245ccb1d832f0001021637083eb0c42591203fc6e300ce00d40998d9880f700f4013800d00f6021437082272bce37aa03dc00b007a1b84af38dfc80af0034005807f03ee071c8e6824f03f6015c03d8df91ae2361c05d8df680f701ec03f81c703f6015c0fb824f239a009c0068093044e379c6c18de3017711441f7943881270034042803c80f71cb403f91cd0e5e00340e381fb00ae11ec029803103ee093c01e80270016497c04980df010a1cb4397847b0bea1b8437186d70176379c6c58e0d1b460a3c5a183eb00ce0384109876905ee058c0b5807b03d6082c16591af160102ee34c80bb1c26180c70a40bb84761d8c3b792d91b1a180c6c74093801637e46b88d871bee02ec11d407f801601146fe800b008a37140138ddb037a35c40068c430dc201fc01e85f50c420fac968876122e6083c3018e00808b00f40068045010b35d434c8d770c0635e2022c03d004e00340228de70d3237ac3018dec808b00f4370802700fe011401b85f5001a58f43e191730ede1d8489683eb0c42387406b823b2c1a384a022c00d1b9e1a640228dd480ff01fc0428d6d044e370a042c2291add01fe0058d711b8a08946ed40458c06375a01ec027001a002c370861b1aee37f470e8deb18860a3c11386991c5207d41f5803d2b82385c0228dd506ba4b4417b87692df207ac1b882cb049e07e2022c1f7239a093c6c691f32386501a01ec6e10c3638740058dfd044e310c39787310e4a1b8c3968df3007a0704022807f05ee494c01a85510c2501fe0058dfd2df20dc43e94045807a002c6fe87310dc21cb46ea828103e6490c1ae804505ee0862013c00d00161cc4370872d0402009c30d94251aee37f470e803d00fe3754140822924862c54589869903c501fe00587310e5a071409a403d849e07dc0058dfd1baa09446f94027804e003430486111c3a1a647144027801618246fe401b8f7e01da006c01b07fe123400d800d0802388a006c09300fe006c1f58027001a002c20083f71bfa375401e822901ca019c3b0876303ce45cc3b7963d1bd602146f980fd0c4647b40818e290c5e385a042c2af1baa002c6fe808501e637046c683392452059c6db4085810a4acc8798db1050636da081c00b080237f4b3e96fb088a35446c6409380360fac00683f7007a01fc2008dd5001637f411480e500ce1d8c3b785f5004e1cbc39887250e5a0814272861301ae03cc02680931bd60d7417b86292df1035e6ea800b1bfa1cc4370872d0512363492187bf088a3542049c6c5184600a4a80407f8dc235dc30d83e300371b8400d86211aee01fc711401b804e0034005872f0dc21b8c396809300b618846fe8dd50452039401b81031c262d0c3bc81050036479c2fa848d001637f43b0876322e61dbcb1e8d511bd63634157861101e6594c71480d71c2e0a4c0c69302820b12340058dfd0a1a0fa49c885151c4e00b470b8f55184612140a28dea8207002c6fe82290dc60f4c234844506663632049c6e10c4235da013c02707fe596c702800b0e621c9437091ce804f009c04986e12cc9024e6bb8e2307c601fe39787310e4a1cb418c809303e20154021c4e50c25009e021807f2cd635dc7048e27004e12dc18c81031c4642e40494103896e002c6fe8d77001a375411482911b824e4428a8e171b62121409640278e4a59ac704800b1bfa1cc408183911b820dcc371817721720ffc70983190766009c651410380861c9403f872f0b9101fe021800d00fe12fc93283eb24fa59ac081407f888a1c94021800d0e5e1cc4370872d091a063c74d807f07d6186c081c00b1aee37f46ea8e091c4e38a40728229006e0a440d08489028101fe021800d00161b84263861901b203cc6bb8dfd1baa38247138d8d1c52016c01b829103420964af74043801659ac6fe8d77001a37541148e092172384c39887250dc237041c880430ed207ac3f5824f0089010e035850d1c4500f601e8d73008635b2006c19102520fac0ec800b0e5e1cc439286e10dc61cb4200962b1aee37f401c80e5027e184c8ba8deb044e0a3c89687610ed2) (q (ReplayFast.packedGroup 6 0xca40598a5d0e3a611a07bc5852e8502b605988bd015a61240fe8034815b047410c80b31176422c45e889511020bdc1b886d901ee02b438e85d52a921efc9ee86e70cee51d45e093a5180616340d081c308421afc26585531cee00d2056c65f01ee02b42998b16815b197c08e8219016622f4440816d0be60eb42f685d10f7e230c3ad80ad006a23248818673093e565a056c11d0432197c056416d823a08640038cc881ef03dc339811d043202cc45e8ab10cce220436c87bf02f212e42f685d1119205b20bcc11d04321efc33980b3117a2ac433386d903ca4f740bf8677165229749cf816da85600d207bc0f7023a086405988c30eb6554445e8ab1165d03de38d811d0432604c05940e9991a312c65d80e91ab100862ef80f70041006e0af80a9003505ae1a780cf2ec1059e38d83772312325c40640cf82b615f4122851b2d8a0ae4067862882cb02941a4866f02aa0a242a091ab170905861e8972282a34dfc01a414f8dbe244202bc71d00ad002e0058486828b002c0bc41438016438a0a0c00b29ed04fe005974c8273002c69841358016407a097c00b1acd04b6005860c8253002cb3a411b80165172082c00b0615040e00590a881fb002c63840f78016254a076c00b14e50386005915c81bf002c85140d780160732069c00b0b8102ee0059134816b002c0e940a38016500a04bc00b21ad01a600590c280bf002c39c405d80161b52023c57b0069003601d812f0632082c03491ad117a21240068f75112e00d2006c03b0652025c023805f00ba3004634877f03b2003202fc6ff063200ec03491ad11761fec45e87f1008e0ca41e98097065a017c09785ab0416058c1aa80a301a630948208d291876130c253904881470d5437396a928c607bc17e875923b233ea034c04700760ca41e98097025e082c2c886d9291a1c1c45e88bf00d230e467b95cd0cca56245eb851b006901a691b8a9880bb5b0460040478076082c023805d00de199419480b52cc5017601d8047235a22f4373832900be01a402e80a306aa02d4bf88b88816b46b445e8ab11471028e5ff8ab1173901a618c82490075011e01d8329025e082c037959b1796011a02fc03b025e017c44b820a80bf0c6401d8097006a017c0bb852f1eea213c46293410e0a317a02fc097251a01760b0803b812e0c6402f803b18ba3054013805d196e14c40378b092a69017604b803b182a017cbb98c5c807700ec04b811c8077025c02f80a3004e324c373898b15d6164433686ff048a00ec268805d0b0a2e64c2494f52e1a320c01a97b500d1028e037805f812e0c64b6a80b518a2025c18c96d5016a301c04b83192daa02d460a83192daa028c1aa805e816b2b0405188c71176422c53481cf14ed025e18c8097016a086456082192daa1c6c373961b2e7502d60808219063202d40c58a6902324d7a05ac0b502025c4410c8a68816b086405a8fd5012e599c05d83c3174902ee18c82190202025c05a80352cce02ec7ea80d707862f8a06bc2dd0dd6086405188bb0ff60bfc4628879211622f442f88bf0db2562406b83c317e1035e2c788ad2a6e13249bc84a506b20d5c99184ad028604e441787a1246a4d242ac8625099e109a05dc21901465b7caa580350432320cbd4858f068e1af416d9350816b08640808d472cce02d4aa58a68816b1efc08c821928aa025c12a8a692b865d6a051d3412e59025e3df80bb043202d408083192cce2b04559980d006a0864373809709a612ac89c814f0b1a4d3c55e40978432534491e8097268222f43f8884901464c6406b8034812f08646418afb2256025a06bc6e7033613642559139029e16349a781b4817702d410c86ff2cce18840c3806f0a9d02d63df80a98e960112051cc3128c631ca04ac65f012700f416294a6810b02643ec407f86c2053428b957306960b949da969d070e02d40ab8207174d01ee2538318806b028c38d8101006a0022039c3b70631017e38d86d9117a22ec46388992116205c75196f280af195c0ba404b869250dc1a082db029206e41774045801606fa021c0a902d900f60f494d2806b4a7c554402785ee082c53b82f704162b041aa82f70416164437586d90e06234446d88bd118e22fc40b83750b1a19cc1aa871b0d2e4d948d2942b16a252b45b1400d8b222e643df400b801a009c2048027001a100c01e800b0095009eb2d800d006a5bb4013872f0e621c943968042806b0c6401380352cb6384c1f68e1c804f1b840138621004e10240064027804e14547114027804e388cb2d803d004e38940058dfb001a011420d86991c31011671180278a1a003402292d5004d0116013872f0e4a1b8437180452e2d012e7148dfd0d323872022c407001900f6006872d0e6200f40fb804903f6071ca7c403d80ae00f4006800b0e621cb4022841d22c60a2402f4045808a139401e800d00161cc4370872d1ba2490c8b18288808b003439787310dc6012c396800b0e620114144803d0dc207fa02bc03d001a002c39787310dc21b8c396882d23360594144927f00f607fa01ec6e30ce600f42c6807311ae015cb19407380fe0034397872d00e61efa03fc03d0b1a1b8c339800d0e5e1cc4392872d00fe015c03d8da70c26235c20d85cf066901fe00686e3083a01fc02b813080ff1c94396872f0e62184a01ec03d00af1b8c006872f0e62) (ReplayFast.packedGroup 6 0x15e03994d08037002400d8101024a07a40af8101024a07a40078057153e009c08081e9071a3acc00d800f025e066464180a907a631ac09883f51e7d04be013810103d23acc01f85290e920b74232945107ea01dc592812f19fd01de6f8802680af009c1c6805710ea1fc44248027020200fc294800f28c60bc4b258c7280af009c0078eb302ae07641a38101007e14a43a485b5072a0e3c15a836500ee065c69389eb059e015c0b78d5c80ef009c08086df0e36163c9c3865513c65a940238cef2f92177403b412582020494137816a825f011c097416b804e0494a47801b001e04c479481f70c06444c7a2978b15790496007801b020205ac58081250d6603ea0b5c01b02021c6c94f815f801e5342092c00f0036040494f8b00803704940af800f07a605ac00d812502be05b20b5c027024a057c1a78749072a4b5c013800f07a600fc2a1850d001a05aa0b6c4bf001e2a04006904882bf009c3a4815f026905ae0fb8fd71f56412412f904c82bf057c0134153801e607a09dc0db252d04aeb528026824b068c013405582d63e0c0ae8054824728cc0f68a6881ef46d4a5440df804e076c06f84be81d704c478f401980120c9408086cb0dbe00641a98cfd14ed03a603d95fc819b1b7c0ab80cc81bb040456a929f15f5023e36f970b011d02c60a180730d71023e0c988b303064eac84b826702460a5c06e808f06be20043b6406f875a01ba02fc34f01fa017a050d3fd038a5d02045c495020101be023813b08e101567c290770aaa41ca007c00f004d004e7e881451cad003e0098055001e01bc6bd400f801e5d5c39480b080df14fc00786f500aa00fc2688585298e0c9403888cf023618742fe8609014201bc169806c80ab14fc01f800f01d21ca40928930802714fc01f800f064a022a007c01309a2015407b858501d65f24020871f0dfa003cb3b40eb80aa15fc013853f007e161c00984d10dfa054c75882d3167a01047c4405582da009cbab853f007e03ac66184d1002605b4013975701d60154095817f02da009cbab80eb0dfa1d1ca4e973321a2103430e400f8ba2003a0bfd705246605320b6d3b9004d055603d86a281870b94040c2c3102e1f9c0404091805200b42f2802e80231774008408185c2420a017c02f04965de4328849729b901fe04096bc806b047407e8034802b4a2c2c4866f287e01fc1a8801518ce07ea00ac1030e924a2c2c4866f287e01fc052835105d609040aa81cb2a8e06948f782df27aa4c5cb8284f527650036aa69672800f5654003815f0019001e08c8091003632c47528543000e0d3c2c1874b06560052048c119004e150c1a7874b01220e446588b0f0b060d3c0c281a70e964b040798eab007e4f1a048ccb1161e03cc3a585832582516404880c31d5500561ca805f01e209e400a416b9d2e3a3c72341618dfa003a032c3eb00c9010e1f5804280770fac01d415d87de0c620adc3f10631055e2558318828b0fcc18c41438a560c6201ac573006904ee2198034823b056c01a40fd8afa00d207bc579006902ce26c80348147028c0a1407fa51602ca003c00700fd03be32b97f681d7015417440cb85ca032a074c1a330790216b68808481a7197c60740998132087a067c0f72e41032e64382a8817f1bd438a40ad878a0f4a04cc2af0289021e0438418810716340694077869a19b41228d89281260ac06595e91a490036006927e8087003429a403b801a14da013c00d00ed008e1198220801f0b9402e400d801a008c02186ff004e00ec30d808301320b4c8fb90bf03ee008c1a580ef00121efc72d81390b124a2c5678389070a003c4f396f68133010c011802701061bfc30d803b001207dc19594b881074e0410e821f2a8d00ee07782450cda008c0b1804300121bfc30d9485019e04ec46187cd007660ac04c949b01d6020a04cc1d9048a093c31182b5059a09d4115822f089a0e048ca902a80771bfc02180ad027622ec84588c70c3603bc336802700460d2c02c8009064e03a4a48820d18ba418c9988e48804f03bc013866b0f7d009e07780430046009c1a596d305ca001c28d8245010a02649aa971527ea055c05f400d80460d2c02180ef001a001cb69803b0cda146c122808501325c548d593f5017f02fc99891ef25720f342a097d2807703bc0068027800e0472011c10101fa010c07780ad02ba5cd40b08023004e317401d88bd118e558c3f8881721d100ee02180ad2d5a3232011c0fd015a057401d802302c20404021935f265e2bac6398661035e02a46354161815a03f40ae803b004607720aec0ef01fa095c02180ad0dfe04c4a68861b1e86001c197413788a20012069c58f01a503f60218009015a03f409b8b912fda312a09bc0fd023a0104004804301de02b45c781372fda001c5d24137800e323207ec11d026e03f43df4137808604ec45e87f1015a3144580819705e903f6077928b000e0032065c349059e3444314815d0681010e02180ad07c600ea021c2e501de177407e922d008500ae26680350afa032c0b5401d80520074015911e81df03bc0568ac081df03bc0568abc81df02b4ae1813681a7336c01a40ad815a1efa059c585299619bc1a490670482113c059931701a603e407740b387920582056c329015a0ca40b680b3117a00f45bf924a82f316240ab8ada82db05b4056832882db))) (q (ReplayFast.packedGroup 6 0x505a024c545083d001601380491e9a185c038811f01b63cf40358f49000a04ac71f8c4903f6013c24983490012089c79c942527fa471479a400580923d34092811f038e3cec0e28f39005a007c0358f4901b63cf4038824f0092003c6d08da5044e049c7a383db088a118c00297851182470c09d406b81b63cf408f812b1c7e01ac0e28f39025f089c0044127844e039401c8127252d01ae0138f4d023e04ac71f842100e2093c12981fb27a6013c7a380052e3623043b8876500d63c72095c04908123d32093c1c10ec21f448b9829508fa58ea06dc11f01b643e471f40db823e01c413a800500925e1406d8065000e009c0248f4d023e312430b93311e9e508479c807104d23cec0e08275000a47bc12787610ec61f443b782950f8e230431194231e91047e796811f00123cf4013800700923d34038861702024cc40f48f4f004619b4b538f39044a04962048e3e823f002401382b51e5a01c40248f4d0c2e08a41118e3f1e7250948b1827e80e3001c1698f3d03ee3cb40048051800e0b145844049800e01247a691b91c7e014408f800f24923cb4004822923de3cf2028c00f000e3d343048f390bea01248dc8e3f07063d3c1cd8da11b4a0f64b7583d300a23cb42228005044a2c7ca818f3d0f860b4c3b7824f118101260138f4d04a63d1c0ad8e3f00e2009c0928f3d1e9a094c7a3815b1c7e216c79c80491e5a088c0044125804e3d1c7a6825302b65b9c71f411f804e094c0ad92b71e8d03be0038b3c8017002c69140e9800e05dc04986df0e3650bc00380e90d4603bc586800b16b903f60038324805703f4015411d80362bd2074c01b15a5030600d8a04817f0b9484d8149287a047205bc13f215607da056d01d015308941118e91234640f2053cd0f004d027600383250085015e00d8ae48087009c02b80431fb2416430b8101001207a40534043804e015c04e8027001e015c2a2905923560fec20490491cfa010c09990571e8213a40808009014e01d45504043804e00e402b854520ae013c0298ef91e82036c274806527de010a02cc00721320162053c00700122b042928abb205e19e4998905a813b185c9904057804e027402b800f014e39f48cd94310e521cac942813c814f009c02b800f013a415c0ad9049073650c439580ac813b001c7d7805720ae040403b800f026213b47a081431411015e0138df1000e3ebc00780a91e82027427680a700ae4122053c00f000e0024080926d1d6207a47ec409d814e003c054809d027a02da04ec0a9014e003c02892632766027205bc09d02060f4a053c027001e412482c870b014d02a682c80270e1647ec824800f0262029e04e81030019027600382ab2779022601697b5048250da041c007024e06da009c00703ee065c09382d3002601e203ec00703ee065c09382d31b8d01e600381f7032e049c1698fd280df003c05e81011a9601cc18190de80bf19840aa403f8cc203a200dc01b007e349c02f8c73186201bc1a982e500f230fca1b8d230462195c33b94d106d901e66188d270e362f3ca68833080df001c0138ec1186205dc1628d270e364694407880d102a205c845887900fa348c3d193f912ea19545e78cf30692030405e81b100de01e203ed7670d4a4e9203cc1670e8a1a542dc406f9a4e1c6c0418cf31d8225d202fc00702ee0b146938355146e276c8d28d2310261d6c037805f017901be003802702ee349c1aa91a5102e1c6c3a38c311d82029c4ba8bcf008a33ca02fc0071a4e05dc1628083301633ca025c131299e3c6a01fcb5b0037006c05e803f0e3e05a4023c49d020100fe0a8802680570d240a0401b8036001c32f817703622d840ea952f19d61c7c359859f101e127c254888119ee5724335806e8037001c0bb81b10db600ac00d865f235d00ae003871b02ee06c436d8d2d0d1602dc32f81d5013a443c44588170f5e46241bd8353056a55c4590800702ee30fc025823117822d7200dc0070e3605dc0d886db180234b434580b70cbe0aec887888b102e1ebc8c48b9f06f60d4c15a804b046209145e08c74800f001c0078a9f0012001c007810101722a9a003c02700360c8c08080070e361c7c015803f023200241a780fd023a017c0c4808914920eec537403f800e00ac38d800f2c6500ae01386b70d6a0404b24803e800f00ac01380a90202011c004800f000e048401f852906e2019c50188eb29a20ee408f8875114e052a015c0a924aa00ac0238007156602a454984a900fa046402f8079024a2af203cc02712160d3401f85290cda09141d08ac100f2163c4398aba80bf009c3a480bf00bd0496bd08ac0817f1ccc1a6811d030900ae013800f015200ac0d1954c8057009c0808047001e001c00481e900fa02a401f85290be6221c427802b09d501f601380a9003604040238009000e00fc38881f7008202fc0538a41147e28e425483b91fde01f47f340bf804e006c004832302024a7c53440a9808e009c004800f000e04043a48135253e5342023c02700360c8c05486630cbe02fc5d280270caa00fc080852908ca5f24023812a817f009c32f86610cae195401f81010a52597c05f8465008e2a4a05fc02700360c8c080803f0a5202fc023945710a21fe417882f505b6076464795bf1fe902fe013801b064631aa054c027007e14a40ba81008037009c00d8749017d) (q (ReplayFast.packedGroup 6 0x1bcbc380168047002401380e5024e01c402887270e520454037800f005a0b140ab804d01c6010c039814325ba008c825402d804e049c03880e500a20454007806f001240c46fa8143009d009e0138c55009200246ac82c50cbe37d4674402782d618740048027000210242008c35008601dc01485b30301009ea1281290e561c9c05080268053040403a8d4a804f07dc0cb8082804b01c40934023986a09ccc02402181ea43048cd8176803f1caca12807900b250840504019803200c40a28e788033412c0ae8e7e802f055c0214013802e004c30e4017802600b401181ac8027009c00980e5002e1c9c02880370c121b4c28e960501f9004e00b8727002604ec10b8027005a007c1eb8733004a0324bda80a3001e172425f8038802704ec0128029003e177c0728017005a009c33797b500ba07dc39380510e6a1ccc0eb8339001e0064c198012802f009c0128029003e177c072802d00762f4c00b806b00ba00bc00cc4bb01661c7c07980f9042e007c016802517a600a42ef80c500d2021c02a8053023604d40109777003100be059871f042e0094014801f0bbe031401684bf022a01dc18380df005e0084677801980820062035c03b042e007c016802517a6014cb024069819247ac72d93f503ed005e01d801f005a00945e9802701b2032400796e300d2014c00680a30b8e01ac5408163002e41ac7db90691ec203fc8e0406b818a00b40148025003e008403280ae80d30094014801f0bbe009c01d802d17a6085c00796e300aa44bc0094055822e01a2009c01300a7147407040138052007c10b802d004a009c88285df018a008404381610026586c020871b003100ee013860900a6019401d40538276009400f8088807703f40fb806c804f039408f87270e5600ec05d80b5012e031c01380650a3d00ee072811f0e560324063803b00a6015455681a90d1d015607e812680a70314086403b81ca00a400f811f022a1cac00780b3007612fc07981332b3900ee072811f022a1cac3938025003e00ec048809b225e5a8cace403b81ca032406280c70052009400f868f029a5b3c556807f17ee3ae201cc009001a2a040294035a4e200d201bc0e101f900d65a181951e0640e480a8b1f1fc5008e00796e2802f003c02180fd002e018401a80050a12008c2a8808480470c040964017801200140218017298205bc01a8023023e31fc2fe80ed0c12154401b800d0072397c73382231cea04f401d40358046010c00b816f006a187408f4035800a005c0078c7f0086001400b94c100c21434035850907d20354082800f272204c401a8055020e4f9c042cfef015a0022035c3a7074a058407e40539d12405401b822704ee40e2027c1591a4d00ee00494c10aa204ccc188037019e003201cc15b16fa042201bce89021e4052011c017000a003c021811b00765304748907502b631fc83640178012003c00280170262458c1a589e70e5201aa00bc039000a00dc0118e6700863a4473a82231cbe014c8df8c49235651140fb804f2b76005c0dd81c71d12058c0b98e6f0eea38d2011c039000a00dc02180a900e205b403290bf1d26154407e81311cbe021416880228153399c05485511cbd04260218fef00c23faa035c40900d500e6002803922fa031c0079375303e042c084812d043500e60028037001e00e40c680711d210636151981f0435001e00384ec8033001c00c4027800e489a00ac015004d027e04f80268317001c5864189800e14920c3c0070a09061625080268307001c14f417f800e0aaa0bec237004d05de003828682df001ca3b416d800e47ba0b5c8cf004d05a600391d482cf0c5c013415f800e12ca0aac00713fd054e0038eb082a3001cb77414b800e4cc20a4d399004d05069908026827f4a54013413d800e49aa09dc007187504be33f8026825752040134129a862009a093d0cb004d04962a28026823f1c4c013411b8e1a009a08ac747004d044637a802681cb1bcc01340e3800e05da06dc00714ed02de0038a74813b001c53f40718c2e009a032c00705a50186388802680a31c5c013404d800e3302024c007198900ee38780268073009c02191751cbe39d474887090c2e014401c80270c2e509413f804d303e59540884039a2ea509413f80ed221a49340be8130806f001403080370072002401d8007004e010ca3b85510236152cb51841e807702b47f74039804e00dc01c8061000a010c81e82a3007604a410d96a3303e152c20f403b806e001404e804300c2009c18080492d4604b201bc02700720014021861700e2027401b9175284a4e24182803b1fa250dc020403b8546054c10d4037804e010c388803720325a8c80a800f0a3204c480d8f9f02c62dba01bc027000e010c0048fff05a61c4480c8de51bd21c2408d8fc3006e3e7c07180650ece003c42c803b0262251459c811480e304040048225008600e400289490bb2009c003870d016e1a8cb0f80712fc502de01386a10ce6185c84386a305ea1fc440791a506a6008c05b8ff317d502de013870d0cf24ad45f88071a516040c0984039825e00e2035c8a1004d00e6007803900d6002411483fb1fdd00e603580710012009c072804304523fbc7e18fe30c2e308c01c821d1fbe0bdc1848f57033a543c0324071b03e0012035c5510009013e01387090e1a46fc08d81c9016e) (ReplayFast.packedGroup 6 0x1002a006400180090e36078455d4003803204040028d59000e000c016865f004d000e08080051ab2001c00180210cbe002403c81e9003e00cc68640059ab20014004810103d2001c00e805b058a197c01e80930f96203c45380e704564694a9780d3053a064c2d98483011a0ea40a34005800a04940004005803a0004004802f020200640318aba80030014080800900161c6c38f86b300fa000407d95c28017003404580170012002c00281630202007436f82c5007e003c0fb80650022065c5f88f890cc6023c9fc4011803a002416281010dbe004c549800902021b7cb0d8a410082004455e400f82324ecc549400d8116002400580050202007436f82c5007e0cc4006800f003e341a007c6df0026007c6818149000233fc0a181572201003636f8bf1178a004c0128bec80170014080801d0dbe0024006871b008e002c014803f019a008c00f801a8017011c38d80050b06003c32b86630016006a007c0030042160c00e810100120b1436f817c80030004015400b8002003c005402f80020612016c00f0a9100a600780bc804b000409c401f8002040a00dc00f179d00360078aa6800f003c6954005800a001c0044005800a040400e86df00122a4c0068ac0800b001400d8a0a800b003c00e801b00120b1408e801f0286003c08e81010242001200fc00f0202007400d811d00120484162801f036200160028ab2803f003c080811d0242000c01080ea80370004007801b0b02000c010801d02020024abb849f004a197c00f402583d201ccb3c401b8202007400481e90036003c05e81570129001e08080250172001a012c10103d2006e03990de8033006406d80190036282c080802500122b0433c871b0002053c08192548037003c00482c502c604c400d8101024200642fa800502a63c640a58f230cf22b02012c02500322b02012c0250cf21c6c00c81010dbe5f6c52040258032036a011c00f19e5000600080028033040403a8008802f1874001401580e2000a009c71b0cee02aa003c00f000d000e08080190006003c009866f002e02949d9855102be05e4aba4003801e005c76081012c360d2c01280031582005424a40038e36000c8568723221e00a40918022805301040614025948212745244013a4aa04040048013013a036c38d8ce88027003c00481110026495400b8ec10202029c0128ac10536024a012c00f0e360b143d188b3119a4a7c1a9875b222a2a4c54f805f017e04fc5594017801e00940808017024204c4004826f031200140a98f20802f002400b8100804f05d435a86b728a5009600780c080475e4c040400182360002010c0610001007e003805701d2047200bca0b0172284a00ac71b00f9004e07e8000801b1c6c01f4005803604c4006800102d205b403280fd0012040400a9255036609bc1a4818301962a4c00280f1026d003600d81311b2e004c080801524aa529430781b3114e077c0068ac1025e4ebc55d4015822a0112009c13103ee0104793400780362be2000c001024a005403b80070002005c032801303a24c5a00bc015008601dc003801702ca2a0200ac077000e12fcbc38589002e19bc05280151d51007608080198012027405c80da800f003c003401783ee01040bf8fcc80272a040214007800e0494000400780ee001c03394d12e0e055c32f810101260552003c001026214a478d815102a6001c03984f3109a221407b8100800300040b580130c121872009c017000204440128013043a087c06b4017800204a4395816b0c12509400b831306220cf200bc001025205ac30487270e56004c00e840f042a005c0b394252e29005ea128099061a451c05980590686027ca144013800204a4395816b00261824a12967a80270344000928902d500060b58013081200040048013004a005c38d80191576036c0808679029d00660048001098a005a000c01f00122b7400081290e5600643948077001e495401080a5195d008632f81530301006600780131d82009400f80170e3607dc56e97e11132223445380190cf21a7407785d30bed006638d8b2916e205ec58a4013803e00840118019002601dc00780170e363b040fb8add2fc24e1c0c3818b016203ba009c019008604a439587290e4e01dc0078017091a131c079801328c207ecb5f8001001230d40c093930172054a011c01f02521c9c8cd8021004620b4a30402383ee003c03b81290e4e05ac39492dd008601ec8cd86810202005c38d861d0bea00d496d811300623f5a010d1b9003e003c936806c803f01dc00f9787008604a40108019001e0f4c1d68065002e1c6c59c81570012037408080bd016e0ea4b37804a804305b4010401f803e003c76082b5002e1c6c33c88ab004a052c004801f002e19e482f82b502d6197c06d865f0002082403b8111268a0d4c01188b11905008e33c80232a4616b420080428047238c473875b102e05c4350401f8012007c0128aba803f040405c80178012005c012801f001e008c62a8d2b1ab207a413784e921bd008e56080750201007e00b801f008610040a0401f802e008c012814b20be380c032824f0012127c34a905d001e04ac03b8727003e000414e80270cea080c014840907f612a45de8e7f03b209a413a90271df61a0493d8cf70c1e30aa013cc55253e356200bc02300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38952 : (runProg 6 (evenMask 217) (s38952,get4 s38952 0) p38952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R Z7586 u52 52),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4739 u12 12) u76 76),Z917,Z917⟩,⟨(R u99 Z1850 99),(R Z5317 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2644,Z6530,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R Z4838 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u7 Z1986 7),(R Z5487 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R (R Z6846 u28 28) u52 52),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4011 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5046 u114 114) u127 127),Z1369,Z1369⟩,⟨Z2186,Z5736,Z2186,Z2186⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7007 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z699 u80 80),Z4319,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1637,(R (R Z5192 u84 84) u127 127),Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z6038,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,(R (R Z7360 u28 28) u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨(R Z969 u67 67),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z5361 u90 90),Z1871,Z1871⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6690,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z4863 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,Z5598,Z2035,Z2035⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6887,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,⟨Z1393,(R (R Z5078 u84 84) u90 90),Z1393,Z1393⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5774 u114 114),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u62 Z3181 62),(R (R Z7080 u52 52) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4467 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5214,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z6149,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,(R (R Z7421 u52 52) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7733 u28 28),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1922,(R (R Z5396 u90 90) u127 127),Z1922,Z1922⟩,⟨Z2755,Z6765,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),Z1196,Z1196⟩,⟨Z2078,(R (R Z5642 u114 114) u127 127),Z2078,Z2078⟩,⟨(R u121 Z2949 121),(R Z6922 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4183 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5126 u84 84) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u107 Z2273 107),(R Z5834 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3233 u64 64),(R Z7132 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4563,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,(R Z5257 u127 127),Z1736,Z1736⟩,⟨Z2491,(R (R Z6342 u52 52) u80 80),Z2491,Z2491⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R (R Z7766 u28 28) u52 52),Z141⟩,⟨Z1099,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z1099,Z1099⟩,⟨Z1954,Z5447,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6804 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z4940 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R Z5686 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6965,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z647,(R Z4251 u127 127),Z647,Z647⟩,⟨(R u93 Z1580 93),(R (R Z5156 u84 84) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2325,Z5864,Z2325,Z2325⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩,⟨⟨Z875,(R Z4679 u114 114),Z875,Z875⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5291 u127 127),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u121 Z2548 121),(R Z6411 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,(R Z7537 u52 52),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7592 u28 28),(R u1 Z7 1)⟩,⟨Z926,(R (R Z4744 u12 12) u76 76),Z926,Z926⟩,⟨(R u99 Z1854 99),(R Z5323 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2649 99),(R Z6594 u52 52),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨Z1128,(R (R Z4845 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6858,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z5060 u84 84),Z1375,Z1375⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5743,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3106,Z7023,Z3106,Z3106⟩⟩,⟨⟨Z703,(R Z4347 u114 114),Z703,Z703⟩,⟨Z1650,(R Z5197 u90 90),Z1650,Z1650⟩,⟨(R u126 Z2394 126),Z6079,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z7400 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7649 u28 28),(R u65 Z31 65)⟩,⟨Z982,(R (R (R Z4763 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨Z1898,(R Z5371 u90 90),Z1898,Z1898⟩,⟨Z2725,(R Z6710 u52 52),Z2725,Z2725⟩⟩,⟨⟨Z295,Z3828,Z295,Z295⟩,⟨(R u71 Z1167 71),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),Z5613,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2936 57),(R Z6891 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4119 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R Z7085 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4485,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z6158,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R (R Z7444 u28 28) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R Z7743 u28 28),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1928,(R (R Z5402 u90 90) u127 127),Z1928,Z1928⟩,⟨Z2764,(R Z6779 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),(R (R Z4899 u12 12) u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2082 u120 120),(R Z5649 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2955 121),(R Z6934 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4192 u90 90),Z599,Z599⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5131 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2280,(R Z5841 u114 114),Z2280,Z2280⟩,⟨(R u126 Z3303 126),Z7158,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4587 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5266,Z1743,Z1743⟩,⟨(R Z2503 u80 80),(R Z6362 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3750,Z7808,(R Z166 u12 12)⟩,⟨Z1103,(R (R (R Z4807 u12 12) u76 76) u114 114),Z1103,Z1103⟩,⟨Z1963,Z5454,Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z6816 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),Z3898,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z4955,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5698,Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6977,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R Z4269 u90 90),Z657,Z657⟩,⟨Z1585,(R (R Z5172 u84 84) u114 114),Z1585,Z1585⟩,⟨Z2334,(R Z5947 u52 52),Z2334,Z2334⟩,⟨Z3357,Z7312,Z3357,Z3357⟩⟩,⟨⟨Z879,(R (R Z4691 u114 114) u127 127),Z879,Z879⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5297 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2579,Z6431,Z2579,Z2579⟩,⟨Z3545,Z7553,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨Z942,(R (R Z4749 u12 12) u76 76),Z942,Z942⟩,⟨Z1858,(R Z5342 u90 90),Z1858,Z1858⟩,⟨(R u99 Z2658 99),Z6615,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z270,Z3789,Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R Z4852 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5497 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6876 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4036 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5066 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2222 107),(R Z5749 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3117,(R Z7032 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z710 7),Z4364,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u80 80),(R (R Z5202 u90 90) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2409,Z6114,Z2409,Z2409⟩,⟨Z3424,(R Z7405 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R Z7693 u28 28),Z35⟩,⟨Z1023,(R (R (R Z4768 u12 12) u76 76) u90 90),Z1023,Z1023⟩,⟨Z1903,(R (R Z5376 u90 90) u114 114),Z1903,Z1903⟩,⟨Z2738,Z6723,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z302 7),Z3832,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5628,Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4147 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1479 93),(R Z5095 u84 84),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2259,(R Z5788 u127 127),Z2259,Z2259⟩,⟨(R u126 Z3206 126),(R Z7093 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z774,Z4515,Z774,Z774⟩,⟨Z1720,Z5240,Z1720,Z1720⟩,⟨Z2463,(R Z6226 u52 52),Z2463,Z2463⟩,⟨Z3469,(R (R Z7449 u28 28) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1077,Z1077⟩,⟨Z1937,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1937,Z1937⟩,⟨(R Z2770 u125 125),(R Z6788 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z4905 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5661,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2962 121),(R Z6941 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4215,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1546 126),(R (R Z5142 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,(R Z5849 u127 127),Z2295,Z2295⟩,⟨Z3321,Z7176,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4643,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5272,Z1756,Z1756⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,⟨Z3517,Z7517,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3757,(R Z7815 u52 52),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1112,(R (R Z4828 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1971,Z5466,Z1971,Z1971⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6829 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5006 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R Z5707 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),Z6987,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4287 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5178 u84 84) u114 114),Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z5986,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z885,(R Z4719 u127 127),Z885,Z885⟩,⟨Z1833,(R (R Z5302 u114 114) u127 127),Z1833,Z1833⟩,⟨Z2585,Z6471,Z2585,Z2585⟩,⟨Z3564,(R Z7562 u52 52),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7623,(R u1 Z18 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1862,(R Z5350 u90 90),Z1862,Z1862⟩,⟨(R (R Z2713 u114 114) u120 120),Z6674,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5505 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u56 Z2888 56),(R Z6883 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,⟨Z1389,(R Z5071 u84 84),Z1389,Z1389⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5766,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3121,(R Z7071 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z719 7),Z4439,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5207 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u43 43),(R Z6130 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R (R Z7413 u28 28) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7707,(R u1 Z39 1)⟩,⟨(R Z1047 u29 29),(R (R Z4773 u12 12) u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1914,(R (R Z5381 u90 90) u127 127),Z1914,Z1914⟩,⟨Z2744,Z6734,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z312 7),Z3854,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1187,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1187,Z1187⟩,⟨Z2069,Z5634,Z2069,Z2069⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4167 u84 84) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5119 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2268 u12 12),(R Z5826 u114 114),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7102,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4539,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z5250,Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6309 u28 28) u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3473,(R (R Z7481 u52 52) u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R (R Z7761 u28 28) u52 52),Z87⟩,⟨Z1088,(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R (R Z5414 u90 90) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2777 62),(R Z6796 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4920 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5670,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6954,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,(R Z4231 u114 114),Z632,Z632⟩,⟨Z1572,(R Z5150 u84 84),Z1572,Z1572⟩,⟨(R Z2318 u46 46),(R (R Z5856 u114 114) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3333,(R Z7213 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z864,Z4659,Z864,Z864⟩,⟨(R Z1762 u114 114),Z5285,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2516 57),Z6402,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,(R Z7526 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R Z7848 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z4833 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1975,(R Z5472 u127 127),Z1975,Z1975⟩,⟨(R u56 Z2830 56),(R Z6840 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5020 u127 127),Z1358,Z1358⟩,⟨Z2177,(R Z5726 u114 114),Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6996 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z686,(R Z4300 u90 90),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5183 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6026,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7338,Z3382,Z3382⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4734 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u99 Z1846 99),(R Z5309 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2635 u52 52),Z6514,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,(R Z7588 u28 28),(R u1 Z4 1)⟩,⟨Z921,(R (R Z4740 u12 12) u76 76),Z921,Z921⟩,⟨(R u99 Z1851 99),(R Z5319 u90 90),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2645 99),(R Z6555 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z4839 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u7 Z1987 7),(R Z5488 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R Z6847 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4019 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5047,Z1370,Z1370⟩,⟨Z2187,(R Z5739 u114 114),Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7011,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z700 u80 80),Z4327,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1639,(R Z5193 u90 90),Z1639,Z1639⟩,⟨(R u126 Z2390 126),Z6050,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,(R Z7375 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7646 u28 28),(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z4760 u12 12) u76 76) u84 84),Z971,Z971⟩,⟨Z1879,(R (R Z5362 u90 90) u127 127),Z1879,Z1879⟩,⟨Z2719,(R Z6694 u52 52),Z2719,Z2719⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R Z4864 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2038 56),(R Z5602 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6888,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4099 u114 114),Z460,Z460⟩,⟨Z1427,(R (R Z5080 u84 84) u90 90),Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R Z5775 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7081 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4469,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5215,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u107 Z2434 107),Z6150,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3449,(R (R Z7424 u28 28) u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R Z7737 u28 28),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z4779 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1923,(R (R Z5397 u90 90) u114 114),Z1923,Z1923⟩,⟨Z2757,Z6771,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R (R Z4894 u12 12) u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2079 u120 120),Z5645,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4187 u84 84) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5127 u84 84),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u107 Z2274 107),(R Z5837 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3234 u64 64),(R (R Z7135 u28 28) u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4567 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1738,Z5261,Z1738,Z1738⟩,⟨Z2497,Z6350,Z2497,Z2497⟩,⟨Z3500,Z7496,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3738,(R (R Z7768 u28 28) u52 52),(R Z162 u12 12)⟩,⟨(R Z1100 u30 30),(R (R Z4803 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,Z5450,Z1957,Z1957⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6805,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z3884,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R Z4941 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6969 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,(R Z4255 u90 90),Z652,Z652⟩,⟨(R u93 Z1581 93),(R (R Z5166 u84 84) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2328,(R Z5865 u127 127),Z2328,Z2328⟩,⟨Z3352,(R Z7293 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z876,(R Z4680 u114 114),Z876,Z876⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5292 u114 114),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u121 Z2550 121),Z6418,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7541,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7593 u28 28),(R u1 Z9 1)⟩,⟨Z935,(R (R (R Z4745 u12 12) u76 76) u114 114),Z935,Z935⟩,⟨Z1855,(R Z5325 u90 90),Z1855,Z1855⟩,⟨(R u99 Z2651 99),(R Z6595 u52 52),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,⟨Z1129,(R (R Z4847 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5493 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6861 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R Z5061 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2219 107),Z5745,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3114,Z7024,Z3114,Z3114⟩⟩,⟨⟨(R Z704 u80 80),(R Z4348 u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1653 u80 80),(R Z5198 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2396,Z6082,Z2396,Z2396⟩,⟨Z3417,(R (R Z7401 u28 28) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R Z7650 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1899,(R (R Z5372 u90 90) u127 127),Z1899,Z1899⟩,⟨Z2731,Z6713,Z2731,Z2731⟩⟩,⟨⟨Z296,Z3829,Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z4878 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2047 56),Z5615,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2938 57),Z6892,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z473,(R Z4123 u84 84),Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z5782 u127 127),Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z7087,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4487,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5221 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6162 u52 52),Z2454,Z2454⟩,⟨Z3455,(R (R Z7445 u28 28) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z7744 u28 28),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1931,(R (R Z5403 u90 90) u114 114),Z1931,Z1931⟩,⟨(R Z2766 u125 125),(R Z6780 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1203,Z1203⟩,⟨Z2083,(R Z5652 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z603,Z4195,Z603,Z603⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5132 u84 84) u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2282,(R (R Z5842 u114 114) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3306 126),Z7163,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4623,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5267 u127 127),Z1749,Z1749⟩,⟨(R Z2504 u80 80),Z6366,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3752,Z7809,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1105,(R (R Z4808 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1965,(R Z5458 u114 114),Z1965,Z1965⟩,⟨(R u126 Z2806 126),(R Z6819 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3973 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4960 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2157 u46 46),(R Z5701 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3022 57),Z6978,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R Z4271 u90 90),Z663,Z663⟩,⟨(R u93 Z1590 93),(R Z5173 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2336,Z5959,Z2336,Z2336⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨Z880,(R (R Z4692 u114 114) u127 127),Z880,Z880⟩,⟨Z1818,(R Z5298 u114 114),Z1818,Z1818⟩,⟨(R Z2581 u52 52),(R Z6442 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3546,Z7557,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7603 u52 52),(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z4750 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨Z1859,(R Z5344 u90 90),Z1859,Z1859⟩,⟨(R u99 Z2659 99),(R Z6622 u52 52),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z271,Z3801,Z271,Z271⟩,⟨(R u7 Z1139 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5498 u114 114) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2877 u127 127),Z6877,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4043 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5067 u84 84) u114 114),Z1384,Z1384⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5752 u127 127),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3118,Z7039,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z713 7),(R Z4367 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u80 80),(R Z5203 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2411,Z6122,Z2411,Z2411⟩,⟨Z3425,(R Z7406 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z7695 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z1024,(R (R Z4769 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1905,(R Z5377 u90 90),Z1905,Z1905⟩,⟨Z2740,Z6725,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5630,Z2058,Z2058⟩,⟨(R u57 Z2942 57),Z6897,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4151 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1481 93),(R (R Z5096 u84 84) u114 114),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5817 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3207 126),Z7094,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4523,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,(R Z5241 u114 114),Z1723,Z1723⟩,⟨Z2472,Z6247,Z2472,Z2472⟩,⟨Z3470,(R (R Z7450 u28 28) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R Z7755 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z4789 u12 12) u76 76) u90 90),Z1079,Z1079⟩,⟨(R Z1945 u46 46),(R Z5410 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2771 u125 125),(R Z6789 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4911 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5662 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6947,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4221,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1553,(R Z5146 u84 84),Z1553,Z1553⟩,⟨Z2306,(R Z5852 u127 127),Z2306,Z2306⟩,⟨Z3322,(R (R Z7192 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),(R Z4647 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u114 114),Z5273,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2509 57),Z6390,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3758,(R Z7835 u52 52),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1113,(R (R Z4830 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1972,(R Z5467 u114 114),Z1972,Z1972⟩,⟨Z2825,Z6833,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),Z5007,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2162 u46 46),(R Z5711 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),(R Z6990 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R (R Z4291 u90 90) u114 114),Z683,Z683⟩,⟨Z1614,(R (R Z5179 u84 84) u114 114),Z1614,Z1614⟩,⟨(R Z2345 u125 125),Z5998,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,Z7324,Z3376,Z3376⟩⟩,⟨⟨Z887,(R Z4731 u127 127),Z887,Z887⟩,⟨Z1836,Z5303,Z1836,Z1836⟩,⟨(R Z2586 u52 52),(R Z6486 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3566,Z7563,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7624,(R u65 Z20 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1863,(R (R Z5351 u90 90) u127 127),Z1863,Z1863⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6678,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z288,Z3808,Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5508 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6884,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z446,Z4079,Z446,Z446⟩,⟨Z1390,(R (R Z5072 u84 84) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R Z5768 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5210,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u107 Z2428 107),Z6134,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,(R Z7415 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7708,(R u1 Z40 1)⟩,⟨(R Z1049 u29 29),(R (R Z4774 u12 12) u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1919,(R (R Z5391 u90 90) u114 114),Z1919,Z1919⟩,⟨Z2746,Z6735,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2071,(R Z5638 u114 114),Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4172 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u93 Z1490 93),(R Z5120 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2269 107),(R (R Z5827 u114 114) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3230,Z7113,Z3230,Z3230⟩⟩,⟨⟨Z811,Z4547,Z811,Z811⟩,⟨Z1732,Z5251,Z1732,Z1732⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6330 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3475,(R (R Z7484 u52 52) u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1095,Z1095⟩,⟨(R Z1950 u46 46),(R (R Z5417 u90 90) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2780 62),Z6798,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z4921 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5671 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6955,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4237,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),(R (R Z5151 u84 84) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2319 u46 46),(R Z5858 u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,(R Z7217 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z868,Z4660,Z868,Z868⟩,⟨(R Z1763 u114 114),(R Z5286 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2518 57),Z6406,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z7527 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R Z7849 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z4834 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1976,(R Z5482 u114 114),Z1976,Z1976⟩,⟨(R u56 Z2831 56),(R Z6842 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z3997 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1363 u28 28),(R Z5036 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z5728,Z2180,Z2180⟩,⟨(R u121 Z3059 121),(R Z6997 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,(R Z4307 u90 90),Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z6029,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7340,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4735 u12 12) u76 76) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1847 99),(R Z5312 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2640,Z6518,Z2640,Z2640⟩,⟨Z3572,Z7572,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4741 u12 12) u76 76),Z922,Z922⟩,⟨(R u99 Z1852 99),(R Z5320 u90 90),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2646,(R (R Z6562 u28 28) u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R (R Z4842 u12 12) u76 76),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z6854 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4021 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5050 u127 127),Z1372,Z1372⟩,⟨Z2188,(R Z5741 u114 114),Z2188,Z2188⟩,⟨(R (R Z3094 u28 28) u64 64),Z7012,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4339,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1641,(R Z5195 u90 90),Z1641,Z1641⟩,⟨(R u126 Z2391 126),Z6054,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,(R Z7390 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R Z7647 u28 28),(R u65 Z29 65)⟩,⟨Z973,(R (R (R Z4761 u12 12) u76 76) u84 84),Z973,Z973⟩,⟨Z1893,(R Z5363 u90 90),Z1893,Z1893⟩,⟨Z2722,Z6698,Z2722,Z2722⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R Z4866 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5607 u127 127),Z2041,Z2041⟩,⟨(R u57 Z2933 57),Z6889,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4107,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z5777 u114 114),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u126 Z3200 126),Z7082,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4473,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5216 u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u107 Z2438 107),Z6151,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,(R (R Z7434 u28 28) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R (R Z7739 u28 28) u52 52),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R (R Z4780 u12 12) u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1924,(R Z5399 u90 90),Z1924,Z1924⟩,⟨Z2758,Z6773,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1200 56),(R (R Z4896 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2080 u120 120),(R Z5646 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2952 121),(R Z6932 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4189 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5128 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2276 107),(R Z5838 u114 114),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3235 u64 64),(R Z7136 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,(R Z5262 u114 114),Z1739,Z1739⟩,⟨Z2501,Z6358,Z2501,Z2501⟩,⟨Z3501,(R Z7499 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,(R Z7792 u52 52),(R Z163 u12 12)⟩,⟨(R Z1101 u30 30),(R (R Z4805 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1960,Z5452,Z1960,Z1960⟩,⟨(R u62 Z2789 62),(R Z6808 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),Z3885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4942 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2140,(R Z5696 u114 114),Z2140,Z2140⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z653,(R Z4263 u90 90),Z653,Z653⟩,⟨(R u93 Z1582 93),(R Z5170 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2330,(R Z5868 u127 127),Z2330,Z2330⟩,⟨Z3353,(R Z7295 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z877,(R Z4687 u114 114),Z877,Z877⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5294,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u121 Z2551 121),Z6429,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3533,Z7542,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨Z938,(R (R Z4746 u12 12) u76 76),Z938,Z938⟩,⟨Z1856,(R (R Z5326 u90 90) u127 127),Z1856,Z1856⟩,⟨(R u99 Z2655 99),Z6610,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z268,Z3786,Z268,Z268⟩,⟨(R u7 Z1132 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5494 u114 114),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2874 u120 120),Z6869,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4031 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5063 u84 84),Z1378,Z1378⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5746 u127 127),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3115,Z7026,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4355,Z705,Z705⟩,⟨Z1654,(R Z5200 u90 90),Z1654,Z1654⟩,⟨Z2401,(R Z6094 u52 52),Z2401,Z2401⟩,⟨Z3420,(R Z7402 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1900,(R Z5374 u90 90),Z1900,Z1900⟩,⟨Z2732,(R Z6716 u80 80),Z2732,Z2732⟩⟩,⟨⟨Z297,Z3830,Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z4879 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R Z5616 u127 127),Z2048,Z2048⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R (R Z4127 u84 84) u90 90),Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5086 u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,Z5784,Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z7090,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4491 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨Z2459,(R Z6163 u52 52),Z2459,Z2459⟩,⟨Z3456,(R (R Z7447 u28 28) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨Z1072,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1072,Z1072⟩,⟨Z1934,(R (R Z5404 u90 90) u114 114),Z1934,Z1934⟩,⟨(R Z2767 u125 125),(R Z6782 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3873,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z5653,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z6938 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4203,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1541 126),(R Z5138 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2285,Z5845,Z2285,Z2285⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7165 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4627 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5269,Z1751,Z1751⟩,⟨(R Z2505 u80 80),Z6370,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3754,(R Z7810 u52 52),(R (R Z189 u67 67) u76 76)⟩,⟨Z1106,(R (R Z4809 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨(R u126 Z2807 126),Z6823,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3975 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4965 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2159 u46 46),Z5703,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3029 57),Z6979,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4275 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),(R Z5174 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2339,Z5974,Z2339,Z2339⟩,⟨Z3372,Z7315,Z3372,Z3372⟩⟩,⟨⟨Z882,Z4715,Z882,Z882⟩,⟨Z1829,(R Z5299 u114 114),Z1829,Z1829⟩,⟨(R Z2582 u52 52),Z6446,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3547,Z7558,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z7607,(R u1 Z16 1)⟩,⟨Z954,(R (R (R Z4751 u12 12) u76 76) u84 84),Z954,Z954⟩,⟨Z1860,(R (R Z5346 u90 90) u114 114),Z1860,Z1860⟩,⟨Z2661,Z6626,Z2661,Z2661⟩⟩,⟨⟨Z284,Z3803,Z284,Z284⟩,⟨(R u7 Z1141 7),(R (R Z4854 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5502 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2881 56),(R Z6879 u52 52),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5068 u84 84),Z1385,Z1385⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5762 u114 114),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3119,(R Z7058 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z714 7),Z4427,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u80 80),(R Z5204 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2423 u43 43),Z6126,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R (R Z7409 u52 52) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R (R Z4771 u12 12) u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1909,(R Z5378 u90 90),Z1909,Z1909⟩,⟨Z2741,Z6726,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z4884 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2061,(R Z5631 u127 127),Z2061,Z2061⟩,⟨(R u57 Z2943 57),Z6898,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4159 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1484 93),(R (R Z5101 u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5819,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3208 126),Z7096,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4527,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,Z5245,Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z6271,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R (R Z7757 u28 28) u52 52),(R u65 Z70 65)⟩,⟨Z1080,(R (R (R Z4791 u12 12) u76 76) u90 90),Z1080,Z1080⟩,⟨Z1947,(R (R Z5411 u90 90) u127 127),Z1947,Z1947⟩,⟨Z2772,(R (R Z6791 u52 52) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4914 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5666 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6951,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z629,Z4223,Z629,Z629⟩,⟨Z1560,(R (R Z5147 u84 84) u127 127),Z1560,Z1560⟩,⟨Z2310,(R Z5853 u114 114),Z2310,Z2310⟩,⟨Z3323,(R (R Z7200 u52 52) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z856 65),(R Z4651 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5275,Z1760,Z1760⟩,⟨(R u57 Z2512 57),(R Z6394 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7520 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3759,(R Z7844 u52 52),(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4831 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1973,Z5469,Z1973,Z1973⟩,⟨(R u56 Z2826 56),Z6834,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3983 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5015 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z684,(R Z4297 u90 90),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5181 u84 84) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),Z6010,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7326,Z3378,Z3378⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4732 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),Z5305,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2613,(R Z6495 u28 28),Z2613,Z2613⟩,⟨Z3568,Z7565,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7625 u52 52),(R u65 Z21 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1864,(R Z5355 u90 90),Z1864,Z1864⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6682 u52 52),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z289,Z3809,Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5590,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6885,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z450,Z4091,Z450,Z450⟩,⟨Z1391,(R (R Z5073 u84 84) u90 90),Z1391,Z1391⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5772,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7077 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4447 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5211,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,⟨Z3443,(R Z7417 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7725 u52 52),(R u1 Z41 1)⟩,⟨(R u93 Z1051 93),(R (R Z4776 u12 12) u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1920,(R Z5393 u90 90),Z1920,Z1920⟩,⟨Z2751,Z6737,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R (R Z4890 u12 12) u76 76) u114 114),Z1193,Z1193⟩,⟨Z2074,(R Z5639 u114 114),Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z6919,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4175 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5121 u84 84) u114 114),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u107 Z2270 107),Z5830,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3231,Z7123,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z814 1),(R Z4551 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5254,Z1734,Z1734⟩,⟨Z2482,(R Z6334 u80 80),Z2482,Z2482⟩,⟨Z3489,(R (R Z7486 u52 52) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R (R Z7764 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,(R Z5437 u114 114),Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z6800,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z4931 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5683,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4239,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1578,(R Z5153 u84 84),Z1578,Z1578⟩,⟨(R Z2320 u46 46),(R (R Z5859 u114 114) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,(R Z7253 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z869,Z4667,Z869,Z869⟩,⟨(R Z1764 u114 114),Z5288,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 Z2544 121),(R Z6409 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,(R (R Z7529 u28 28) u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3764,(R Z7851 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z4836 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u56 Z2834 56),(R Z6843 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z387,(R (R Z3999 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5041 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2183,Z5730,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6999 u28 28) u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z695,(R Z4308 u90 90),Z695,Z695⟩,⟨Z1633,(R Z5188 u84 84),Z1633,Z1633⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z7347,Z3385,Z3385⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4736 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u99 Z1848 99),(R Z5315 u90 90),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2642 99),(R Z6526 u52 52),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7591 u28 28),(R u1 Z6 1)⟩,⟨Z924,(R (R Z4743 u12 12) u76 76),Z924,Z924⟩,⟨(R u99 Z1853 99),(R (R Z5321 u90 90) u114 114),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2647 99),(R (R Z6563 u28 28) u52 52),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R (R (R Z4843 u12 12) u76 76) u114 114),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z5490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6857,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4023 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z5058 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2216 107),(R (R Z5742 u114 114) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7022,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u80 80),Z4343,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1643,(R Z5196 u90 90),Z1643,Z1643⟩,⟨(R u126 Z2393 126),Z6058,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z7398 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7648 u28 28),(R u65 Z30 65)⟩,⟨Z976,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z976,Z976⟩,⟨Z1894,(R (R Z5367 u90 90) u114 114),Z1894,Z1894⟩,⟨Z2723,(R Z6702 u52 52),Z2723,Z2723⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2042 56),(R Z5611 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2935 57),Z6890,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4115,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z5778 u114 114) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3201 126),Z7084,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4475,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5218,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u107 Z2440 107),Z6154,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3452,(R (R Z7442 u52 52) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R (R Z4782 u12 12) u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1925,(R Z5401 u90 90),Z1925,Z1925⟩,⟨Z2761,(R Z6777 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1201 56),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2081 u120 120),Z5648,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2953 121),(R Z6933 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4191 u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5130 u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2279,(R Z5839 u114 114),Z2279,Z2279⟩,⟨(R u126 Z3302 126),Z7147,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4583,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5264,Z1740,Z1740⟩,⟨(R Z2502 u80 80),Z6359,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3503,(R Z7502 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3741,(R Z7806 u52 52),Z164⟩,⟨(R Z1102 u30 30),(R (R Z4806 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1962,(R Z5453 u127 127),Z1962,Z1962⟩,⟨(R u62 Z2790 62),Z6813,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z4946 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R (R Z5697 u114 114) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z654,(R Z4267 u90 90),Z654,Z654⟩,⟨Z1584,(R (R Z5171 u84 84) u127 127),Z1584,Z1584⟩,⟨Z2332,(R Z5871 u127 127),Z2332,Z2332⟩,⟨Z3355,(R (R Z7297 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z878,(R Z4688 u114 114),Z878,Z878⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5296,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R Z2556 u114 114),Z6430,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3534,(R Z7544 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R (R Z7595 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z940,(R (R Z4747 u12 12) u76 76),Z940,Z940⟩,⟨Z1857,(R Z5340 u90 90),Z1857,Z1857⟩,⟨(R u99 Z2656 99),Z6614,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z269,Z3787,Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R Z4849 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5495 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6872 u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4035 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5065 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2221 107),Z5748,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3116,(R Z7029 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z707 7),Z4363,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u80 80),(R Z5201 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2404,Z6098,Z2404,Z2404⟩,⟨Z3422,(R Z7403 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3670,(R Z7692 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,(R Z5375 u90 90),Z1902,Z1902⟩,⟨Z2735,Z6717,Z2735,Z2735⟩⟩,⟨⟨Z298,Z3831,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z4881 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5626 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4131 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R Z5785 u127 127),Z2256,Z2256⟩,⟨(R u126 Z3205 126),Z7091,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z761,Z4499,Z761,Z761⟩,⟨Z1718,Z5239,Z1718,Z1718⟩,⟨Z2461,Z6166,Z2461,Z2461⟩,⟨Z3458,(R (R Z7448 u28 28) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7746 u28 28) u52 52),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z4787 u12 12) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1936,(R (R Z5406 u90 90) u114 114),Z1936,Z1936⟩,⟨(R Z2769 u125 125),(R (R Z6783 u28 28) u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z4904 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z5656,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),(R Z6940 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4211,Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z5141 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2294 u76 76),Z5848,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,Z7166,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4635,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,(R Z5271 u114 114),Z1753,Z1753⟩,⟨(R Z2506 u80 80),Z6382,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3515,Z7516,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3756,(R Z7813 u52 52),(R (R Z190 u67 67) u84 84)⟩,⟨Z1108,(R (R (R Z4812 u12 12) u76 76) u127 127),Z1108,Z1108⟩,⟨Z1969,Z5465,Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6824,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4992,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2160,(R Z5704 u127 127),Z2160,Z2160⟩,⟨(R u57 Z3031 57),Z6986,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4283 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R (R Z5177 u84 84) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u125 125),Z5978,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7318 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z884,Z4716,Z884,Z884⟩,⟨Z1831,(R Z5301 u114 114),Z1831,Z1831⟩,⟨(R Z2584 u52 52),Z6450,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3550,(R Z7559 u52 52),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,Z7608,(R u1 Z17 1)⟩,⟨Z958,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z958,Z958⟩,⟨Z1861,(R Z5348 u90 90),Z1861,Z1861⟩,⟨Z2700,(R Z6666 u52 52),Z2700,Z2700⟩⟩,⟨⟨Z286,Z3805,Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5504,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2882 56),(R Z6881 u52 52),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z436,(R Z4051 u84 84),Z436,Z436⟩,⟨Z1388,(R Z5069 u84 84),Z1388,Z1388⟩,⟨(R u107 Z2225 107),Z5764,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3120,(R Z7068 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z716 7),Z4431,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5206 u90 90),Z1659,Z1659⟩,⟨(R Z2426 u43 43),Z6127,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R Z7412 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7703 u52 52),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z4772 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1911,(R Z5380 u90 90),Z1911,Z1911⟩,⟨Z2743,(R Z6729 u52 52),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z309 7),Z3837,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1184,(R (R Z4887 u12 12) u76 76),Z1184,Z1184⟩,⟨Z2067,(R Z5632 u114 114),Z2067,Z2067⟩,⟨(R u57 Z2944 57),(R Z6899 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4163 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5117 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5824 u114 114),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3209 126),(R Z7097 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z782,(R Z4531 u114 114),Z782,Z782⟩,⟨Z1726,(R Z5246 u127 127),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6286 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,(R Z7463 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z7759 u28 28),(R u65 Z71 65)⟩,⟨Z1082,(R (R (R Z4792 u12 12) u76 76) u90 90),Z1082,Z1082⟩,⟨(R Z1948 u46 46),(R Z5413 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6795,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3878,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4915 u84 84) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5668,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2965,Z6953,Z2965,Z2965⟩⟩,⟨⟨(R u93 Z631 93),Z4227,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1571,(R Z5149 u84 84),Z1571,Z1571⟩,⟨(R Z2316 u46 46),(R Z5855 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨Z859,(R Z4652 u114 114),Z859,Z859⟩,⟨(R Z1761 u114 114),(R Z5276 u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2515 57),Z6398,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R Z7523 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3760,(R Z7846 u52 52),Z194⟩,⟨Z1115,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1115,Z1115⟩,⟨Z1974,Z5471,Z1974,Z1974⟩,⟨(R u56 Z2827 56),(R Z6837 u52 52),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3984 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨Z2175,(R Z5716 u127 127),Z2175,Z2175⟩,⟨(R u121 Z3048 121),(R Z6995 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z685,(R Z4299 u90 90),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5182 u84 84) u114 114) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z6022 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7335,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1845 99),Z5308,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6502,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3569,(R Z7566 u52 52),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7632 u52 52),(R u65 Z22 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1870,(R Z5359 u90 90),Z1870,Z1870⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6683 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6886 u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z457,Z4093,Z457,Z457⟩,⟨Z1392,(R (R Z5075 u84 84) u90 90),Z1392,Z1392⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5773 u127 127),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4455,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6146,Z2431,Z2431⟩,⟨Z3445,(R Z7418 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7728 u52 52),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z4777 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1921,(R Z5395 u90 90),Z1921,Z1921⟩,⟨Z2752,Z6743,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1195 56),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2077 u120 120),(R Z5641 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2948 57),Z6920,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4176 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5125 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u107 Z2271 107),Z5833,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),(R Z7129 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z5256,Z1735,Z1735⟩,⟨Z2488,(R Z6338 u80 80),Z2488,Z2488⟩,⟨Z3495,(R (R Z7488 u52 52) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R Z7765 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1953,(R Z5442 u127 127),Z1953,Z1953⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6801,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z4936 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5685,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4247,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1579 u29 29),(R Z5155 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2321,(R (R Z5862 u114 114) u127 127),Z2321,Z2321⟩,⟨Z3341,(R (R Z7255 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z873,(R Z4671 u127 127),Z873,Z873⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5290,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u121 Z2547 121),(R Z6410 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z7534,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z5486,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R Z6844 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4007 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5043 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2185,(R Z5732 u114 114),Z2185,Z2185⟩,⟨Z3071,Z7003,Z3071,Z3071⟩⟩,⟨⟨Z696,(R (R Z4311 u90 90) u127 127),Z696,Z696⟩,⟨Z1634,(R (R Z5189 u84 84) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2386 126),Z6031,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4738 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1849 99),(R Z5316 u90 90),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2643,(R Z6527 u52 52),Z2643,Z2643⟩,⟨Z3579,Z7583,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38952 ok38952)
