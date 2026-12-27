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
private def s18418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033204832) (lf 90117) (lf 90117)) (node (lf 8707709976289488486564) (lf 6272568601973985820684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287332425) (lf 3195179)) (node (node (lf 112711552966797) (lf 954857685714108460) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886417590) (lf 999913478834339920) (lf 12886417590) (lf 12886417590)) (lf 7181475939) (lf 3482023)) (node (node (lf 1252030385236402182) (lf 9150566945342316298294) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 117111478853765) (lf 7315693613) (lf 819749693805658123)) (node (node (lf 15235080355) (lf 9150639022727563657306) (lf 15235080355) (lf 15235080355)) (lf 6375989323) (lf 1153058410315284664) (lf 1117021358502264843))) (node (node (node (lf 1597587) (lf 123151745187880) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 8781559983183671934988) (lf 11879702699) (lf 11879702699)) (lf 12765696389844703002650) (lf 3309887)) (node (node (lf 1433739) (lf 1053936879261270060) (lf 1433739) (lf 1433739)) (lf 12684992669) (lf 15504007335) (lf 3473789)) (node (node (lf 1286173) (lf 8043735284817523802176) (lf 1286173) (lf 1286173)) (lf 48933166948361) (lf 131407076245678) (lf 128652189450292)) (node (node (lf 56628540153895) (lf 666609718919331852) (lf 56628540153895) (lf 56628540153895)) (lf 6510223433) (lf 14093884496544902529118) (lf 14227767336))) (node (node (node (lf 13221798021) (lf 116556688949288) (lf 13221798021) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 6272586621870053474326) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101305037) (lf 3211601)) (node (node (lf 14026940553) (lf 981901273039798324) (lf 14026940553) (lf 14026940553)) (lf 175926223028272) (lf 991273) (lf 1138740)) (node (node (lf 990895282651824268) (lf 9150566955237920948296) (lf 990895282651824268) (lf 990895282651824268)) (lf 120410416455883) (lf 1007667) (lf 954873077803057163)) (node (node (lf 3288670247) (lf 7453178234893030866952) (lf 3288670247) (lf 3288670247)) (lf 1794259) (lf 3293449) (lf 819252))) (node (node (node (lf 1138699) (lf 94564711301164) (lf 1138699) (lf 1138699)) (node (lf 11363716796102272647188) (lf 7674593222366639472676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1843297) (lf 3318163)) (node (node (lf 1220629) (lf 8456536116) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 131407411765419) (lf 1008892084880637963)) (node (node (lf 14966579351) (lf 1008922871475208276) (lf 14966579351) (lf 14966579351)) (lf 12249124497688531386436) (lf 2040053) (lf 116556688949259)) (node (node (lf 15771984035) (lf 8781587002582412951560) (lf 15771984035) (lf 15771984035)) (lf 9003002018649834406036) (lf 3277083) (lf 116561655005256)))) (node (node (node (node (lf 286731) (lf 16643981412) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 909804095509102604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1549304248956297288) (lf 3506477)) (node (node (lf 385041) (lf 8265123224305089069100) (lf 385041) (lf 385041)) (lf 12819194011) (lf 15772475619) (lf 3252619)) (node (node (lf 100066162565266) (lf 9150593966940080570422) (lf 100066162565266) (lf 100066162565266)) (lf 918844288368394372) (lf 15906480301) (lf 981879282806915083)) (node (node (lf 1351717) (lf 1053965465221365856) (lf 1351717) (lf 1351717)) (lf 1712335) (lf 1007723) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 1008906378532012072) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 101165002129428) (lf 11745452199) (lf 11745452199)) (lf 122610245066955) (lf 3506497)) (node (node (lf 1695919) (lf 1116992771199516724) (lf 1695919) (lf 1695919)) (lf 96114251527134608588390430) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 18143888187405) (lf 8634058116775067467840) (lf 18143888187405) (lf 18143888187405)) (lf 5973286921) (lf 7449747505) (lf 918834384642424843)) (node (node (lf 88859811120685952419553286) (lf 909811795379175450) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 123709085524113) (lf 17249018081) (lf 16643981352))) (node (node (node (lf 1122313) (lf 1035951066443415592) (lf 1122313) (lf 1122313)) (node (lf 97318457409680) (lf 7674611231267590848538) (lf 97318457409680) (lf 97318457409680)) (lf 14832738461) (lf 3391829)) (node (node (lf 1543675923) (lf 1117009263874179124) (lf 1543675923) (lf 1543675923)) (lf 106115691389105) (lf 61030076801099) (lf 14228217940)) (node (node (lf 4228128799) (lf 8265096220299510841420) (lf 4228128799) (lf 4228128799)) (lf 129207314800843) (lf 111830139851395718072385586) (lf 954875276826345483)) (node (node (lf 2751766537) (lf 6493992579054663139336) (lf 2751766537) (lf 2751766537)) (lf 14698569875) (lf 3260687) (lf 112162400469046))) (node (node (node (lf 614411) (lf 8633895976193365557292) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 7674638258362913259556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332287299617) (lf 3539297)) (node (node (lf 10182981059645083369476) (lf 136347898544180) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1613893) (lf 1071986469458493610) (lf 94560953106443)) (node (node (lf 10625756950164884652048) (lf 1117009263874310228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 114912724082829) (lf 8121147447) (lf 1117012562409111563)) (node (node (lf 26941055131661) (lf 6051198665889813790732) (lf 26941055131661) (lf 26941055131661)) (lf 14564352151) (lf 3473693) (lf 116561923440716)))) (node (node (node (node (lf 1138821) (lf 16644030584) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 7453250294686092181516) (lf 4228259887) (lf 4228259887)) (lf 16711950553) (lf 3391797)) (node (node (lf 647199) (lf 1008900881242652716) (lf 647199) (lf 647199)) (lf 104466222497946) (lf 15772442787) (lf 3449251)) (node (node (lf 10671595675) (lf 9150639002936354357302) (lf 10671595675) (lf 10671595675)) (lf 15503843529) (lf 69826438324327) (lf 1053936877918584843)) (node (node (lf 55528894341157) (lf 9150639026026098540640) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 2105565) (lf 10469802012))) (node (node (node (lf 10000343173) (lf 1008916274136809512) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 7674584206371291693076) (lf 16040452263) (lf 16040452263)) (lf 999920078253867162) (lf 3342661)) (node (node (lf 3288473609) (lf 981894675969933364) (lf 3288473609) (lf 3288473609)) (lf 12953575583) (lf 843849) (lf 3506559)) (node (node (lf 86322065875085) (lf 1035933474257403968) (lf 86322065875085) (lf 86322065875085)) (lf 14564335817) (lf 974965) (lf 1116992771199516683)) (node (node (lf 126455515504802) (lf 6124949611188743929864) (lf 126455515504802) (lf 126455515504802)) (lf 1008921229322158224) (lf 3252619) (lf 105564659515436))) (node (node (node (lf 9740205152082650513412) (lf 128649974808616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 936849887898239002) (lf 3691421747) (lf 3691421747)) (lf 12913288357932668928030) (lf 3342681)) (node (node (lf 12013707411) (lf 1053962166686400564) (lf 12013707411) (lf 12013707411)) (lf 1153027620231151792) (lf 109412288176133265261609002) (lf 1138788)) (node (node (lf 6375596059) (lf 1008918473428697164) (lf 6375596059) (lf 6375596059)) (lf 8634058124478226456714) (lf 1859795) (lf 1053954470104891403)) (node (node (lf 10994736874783047434250) (lf 7453250292487068925960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12544308436063486623812) (lf 3162391) (lf 12214845494))) (node (node (node (lf 1663115) (lf 864785694911365164) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 7674638259462424887334) (lf 101717107859607) (lf 101717107859607)) (lf 141302345490641) (lf 3391851)) (node (node (lf 954848892909928580) (lf 918834386253217846) (lf 954848892909928580) (lf 954848892909928580)) (lf 55531042086981) (lf 893035) (lf 119852807553035)) (node (node (lf 2885984291) (lf 1053958869493825620) (lf 2885984291) (lf 2885984291)) (lf 8707800064226900869260) (lf 2040055) (lf 1053965465221333003)) (node (node (lf 11068532859376786292748) (lf 828743704692031500) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1827027) (lf 3244321) (lf 123159530176596)))) (node (node (node (node (lf 1204363) (lf 94564711235624) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 7453277316283856453644) (lf 7449468971) (lf 7449468971)) (lf 136904298930377) (lf 3522869)) (node (node (lf 1302673) (lf 1053936877919043628) (lf 1302673) (lf 1302673)) (lf 1548461) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 14698127515) (lf 8486403099391829803072) (lf 14698127515) (lf 14698127515)) (lf 126457663258818) (lf 131407344877774) (lf 105557411659787)) (node (node (lf 11074289796) (lf 128651317035108) (lf 11074289796) (lf 11074289796)) (lf 16040845519) (lf 1810621) (lf 11543085096))) (node (node (node (lf 11074117765) (lf 1008918473160097832) (lf 11074117765) (lf 11074117765)) (node (lf 3288703017) (lf 7674728321559367811092) (lf 3288703017) (lf 3288703017)) (lf 14832853205) (lf 3457357)) (node (node (lf 9731940489) (lf 1008918473160097844) (lf 9731940489) (lf 9731940489)) (lf 12819292319) (lf 827433) (lf 327691)) (node (node (lf 990878240020267148) (lf 1053947874377547840) (lf 990878240020267148) (lf 990878240020267148)) (lf 972891882211803272) (lf 974947) (lf 1008911876090232843)) (node (node (lf 26940786663461) (lf 6051198663690790535176) (lf 26940786663461) (lf 26940786663461)) (lf 1745107) (lf 3383707) (lf 136350985551916))) (node (node (node (lf 109960827576452) (lf 1117021358502264872) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466531) (lf 1071953475719790624) (lf 1466531) (lf 1466531)) (lf 15101321375) (lf 3473755)) (node (node (lf 14161207443) (lf 1117015860944044084) (lf 14161207443) (lf 14161207443)) (lf 1614019) (lf 130307900334283) (lf 16643981323)) (node (node (lf 10671579287) (lf 1117004866230616140) (lf 10671579287) (lf 10671579287)) (lf 44535388921925) (lf 991349) (lf 1008922871206674443)) (node (node (lf 129204227498147) (lf 936849886690279432) (lf 129204227498147) (lf 129204227498147)) (lf 117112149942421) (lf 3326231) (lf 126456722931776))) (node (node (node (lf 112711552868493) (lf 8633995055385167888428) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925142) (lf 936849889374634032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1153045214564942040) (lf 3539307)) (node (node (lf 1237015) (lf 8634031089679745056822) (lf 1237015) (lf 1237015)) (lf 117111478853827) (lf 893029) (lf 136347495235595)) (node (node (lf 12013838499) (lf 1053962166686482522) (lf 12013838499) (lf 12013838499)) (lf 1695823) (lf 2023607) (lf 128649974808587)) (node (node (lf 130304007577771) (lf 7674512144379207122956) (lf 130304007577771) (lf 130304007577771)) (lf 16577716375) (lf 3227943) (lf 14228111444))))) (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 6272586616372495335436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769429) (lf 3375405)) (node (node (lf 7527046280383705464964) (lf 8634031084182186917932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16644513974) (lf 6778806339) (lf 3359091)) (node (node (lf 10256632915856606773254) (lf 1008906378800791606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 117111747289221) (lf 7315497005) (lf 864785690750451723)) (node (node (lf 12013887651) (lf 1053962168028708954) (lf 12013887651) (lf 12013887651)) (lf 7449731147) (lf 9445854497302812229816) (lf 128651317035019))) (node (node (node (lf 1597603) (lf 6711312424) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 6272586620770541846548) (lf 11879702695) (lf 11879702695)) (lf 12765696389844702937114) (lf 3350935)) (node (node (lf 1695883) (lf 1116987274044571692) (lf 1695883) (lf 1695883)) (lf 1564735) (lf 16577847527) (lf 3506557)) (node (node (lf 18143888236565) (lf 954868680830386240) (lf 18143888236565) (lf 18143888236565)) (lf 4899512329) (lf 1076488969238724782) (lf 136347495333899)) (node (node (lf 56628540203047) (lf 909804098797781004) (lf 56628540203047) (lf 56628540203047)) (lf 101553310987325458780586000) (lf 14093884496544902529086) (lf 15033172008))) (node (node (node (lf 73735) (lf 1053962166686400552) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 765696601867157530) (lf 106114751766673) (lf 106114751766673)) (lf 15101304989) (lf 3244369)) (node (node (lf 14027202705) (lf 1008922871206674484) (lf 14027202705) (lf 14027202705)) (lf 175926223028256) (lf 598057) (lf 12885426187)) (node (node (lf 1302559) (lf 1008916274405441608) (lf 1302559) (lf 1302559)) (lf 120410282221763) (lf 811091) (lf 1008916274136809483)) (node (node (lf 2751782921) (lf 738665108095631368) (lf 2751782921) (lf 2751782921)) (lf 1728707) (lf 3162383) (lf 15704342580))) (node (node (node (lf 106507) (lf 1053936877918650412) (lf 106507) (lf 106507)) (node (lf 1387172460461588500) (lf 828755800930730020) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 53332690018385) (lf 3342687)) (node (node (lf 46732801122323) (lf 1117019159478976564) (lf 46732801122323) (lf 46732801122323)) (lf 1859779) (lf 129207851638955) (lf 85768618082315)) (node (node (lf 14966841503) (lf 9150593983432754987092) (lf 14966841503) (lf 14966841503)) (lf 12249124497688531386380) (lf 2007253) (lf 1008926169741606923)) (node (node (lf 8633859947400709554314) (lf 5534689831825006821388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9003002017000365523092) (lf 3326235) (lf 123158724870216)))) (node (node (node (node (lf 548875) (lf 1032292) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 6125057699778824273932) (lf 1433647) (lf 1433647)) (lf 15101272277) (lf 3522861)) (node (node (lf 647185) (lf 981879283478380588) (lf 647185) (lf 647185)) (lf 12013887643) (lf 15504007363) (lf 3375481)) (node (node (lf 1269787) (lf 1053942375477182518) (lf 1269787) (lf 1269787)) (lf 954873085387358340) (lf 1957999) (lf 1008900880973791243)) (node (node (lf 29140078370853) (lf 1117015860944076896) (lf 29140078370853) (lf 29140078370853)) (lf 14966989007) (lf 1007707) (lf 105563585773596))) (node (node (node (lf 4630585349) (lf 954868679756480552) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 936830091722489876) (lf 12819226795) (lf 12819226795)) (lf 122610245066907) (lf 3522881)) (node (node (lf 927837191354318986) (lf 981890277923356724) (lf 927837191354318986) (lf 927837191354318986)) (lf 11732696719070564040734) (lf 843877) (lf 3408255)) (node (node (lf 1279039888305635348) (lf 981890280339488832) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14027399365) (lf 893009) (lf 981884780365135883)) (node (node (lf 88859811120685952352403462) (lf 909820591472197674) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008921229322191048) (lf 17249018049) (lf 1032232))) (node (node (node (lf 9740061023700435124228) (lf 1053965465221333032) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105564995960976) (lf 8191120065332397817882) (lf 105564995960976) (lf 105564995960976)) (lf 1826911) (lf 3424597)) (node (node (lf 1812127763) (lf 116556688949300) (lf 1812127763) (lf 1812127763)) (lf 141300197744825) (lf 61030076604459) (lf 14630469643)) (node (node (lf 6375612447) (lf 8265123241897275113548) (lf 6375612447) (lf 6375612447)) (lf 129207314768067) (lf 2007267) (lf 981896874993221643)) (node (node (lf 3288670217) (lf 7674584199774221926408) (lf 3288670217) (lf 3288670217)) (lf 48933972369477) (lf 3293455) (lf 119858981978166))) (node (node (node (lf 1155211) (lf 9150404810258172526636) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 936849888569327652) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457315920) (lf 3424613)) (node (node (lf 117108525670547) (lf 864791190724673590) (lf 117108525670547) (lf 117108525670547)) (lf 46734412161093) (lf 1062978719843958954) (lf 3489988619)) (node (node (lf 10625756967207516225552) (lf 116556689080404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 112713566560397) (lf 8523800679) (lf 119855223881739)) (node (node (lf 24741897609229) (lf 6124985642184786214924) (lf 24741897609229) (lf 24741897609229)) (lf 1827033) (lf 3490077) (lf 123158993305676)))) (node (node (node (node (lf 1204357) (lf 85768618180636) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 7674611223571009454092) (lf 7449485359) (lf 7449485359)) (lf 16711885001) (lf 3424565)) (node (node (lf 647215) (lf 8634085127377715462188) (lf 647215) (lf 647215)) (lf 103366039781530) (lf 1053968771877191842) (lf 3539321)) (node (node (lf 120407194837147) (lf 1053942376819408950) (lf 120407194837147) (lf 120407194837147)) (lf 1892553) (lf 110621361574202983892762670) (lf 1116987273641295883)) (node (node (lf 94569074278532) (lf 1117015861346893920) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 2105533) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 109957874253864) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 7674593213570546450452) (lf 16040583343) (lf 16040583343)) (lf 999920078253801626) (lf 3195211)) (node (node (lf 5435957257) (lf 109957874253876) (lf 5435957257) (lf 5435957257)) (lf 106115691372719) (lf 843817) (lf 3539327)) (node (node (lf 121506572230805) (lf 1053947873035321408) (lf 121506572230805) (lf 121506572230805)) (lf 14027399305) (lf 958563) (lf 100064014286859)) (node (node (lf 126456052375714) (lf 7231754255613330292744) (lf 126456052375714) (lf 126456052375714)) (lf 1008921229187940496) (lf 3260675) (lf 123156845821996))) (node (node (node (lf 9740205152083120300038) (lf 136347495727144) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499315) (lf 747687700647411744) (lf 1499315) (lf 1499315)) (lf 12913288357382577569822) (lf 3359067)) (node (node (lf 14161191059) (lf 1117012562409111604) (lf 14161191059) (lf 14161191059)) (lf 1153027620231119024) (lf 109412288176133265261412394) (lf 15435874315)) (node (node (lf 4228112407) (lf 1053954470105088076) (lf 4228112407) (lf 4228112407)) (lf 8634058123378647646346) (lf 1859763) (lf 1117004865827602443)) (node (node (lf 11745468587) (lf 7674611221371986198536) (lf 11745468587) (lf 11745468587)) (lf 12544308436063486623764) (lf 3227927) (lf 116561118134336))) (node (node (node (lf 1155085) (lf 9150485875051465343020) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 909828291207708714) (lf 135802102669479) (lf 135802102669479)) (lf 123709890961617) (lf 3441003)) (node (node (lf 116558702747794) (lf 9150503894947532996662) (lf 116558702747794) (lf 116558702747794)) (lf 55531042021381) (lf 7315742821) (lf 123151745089547)) (node (node (lf 2886000675) (lf 1117009264277127252) (lf 2886000675) (lf 2886000675)) (lf 8707854109071898132620) (lf 16712130743) (lf 1053965467436007520)) (node (node (lf 11068532857727317475340) (lf 7010429357724455305228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728663) (lf 3277089) (lf 14227898452)))) (node (node (node (node (lf 1335435) (lf 1116987273641295912) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 7453340366678639755276) (lf 4228243495) (lf 4228243495)) (lf 1794139) (lf 3424567)) (node (node (lf 1433745) (lf 1116987273641754668) (lf 1433745) (lf 1433745)) (lf 1548445) (lf 1892455) (lf 3391869)) (node (node (lf 14698143899) (lf 8043699256020504772672) (lf 14698143899) (lf 14698143899)) (lf 1646665) (lf 131407344877742) (lf 112155286732811)) (node (node (lf 11544076420) (lf 136347898544228) (lf 11544076420) (lf 11544076420)) (lf 1712209) (lf 1153055660864929980) (lf 426024))) (node (node (node (lf 13221601413) (lf 112158642372648) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 7674755343157132083220) (lf 4362477613) (lf 4362477613)) (lf 14832853197) (lf 3490125)) (node (node (lf 11879456909) (lf 112156897542196) (lf 11879456909) (lf 11879456909)) (lf 864796144030826654) (lf 8120999977) (lf 1138728)) (node (node (lf 990895282651873428) (lf 1116998269160849472) (lf 990895282651873428) (lf 990895282651873428)) (lf 1663051) (lf 974931) (lf 105559827677195)) (node (node (lf 22542605918217) (lf 6124985639985762959368) (lf 22542605918217) (lf 22542605918217)) (lf 14698586323) (lf 3178761) (lf 11543756844))) (node (node (node (lf 13422895236) (lf 128651317035048) (lf 13422895236) (lf 13422895236)) (node (lf 1466515) (lf 114361557975072) (lf 1466515) (lf 1466515)) (lf 14967070927) (lf 3490139)) (node (node (lf 12013756563) (lf 123153758814260) (lf 12013756563) (lf 12013756563)) (lf 13624713411) (lf 130307900137643) (lf 1032203)) (node (node (lf 12819095707) (lf 8265123246295321624660) (lf 12819095707) (lf 12819095707)) (lf 44535388921869) (lf 958565) (lf 116554944118795)) (node (node (lf 15772000427) (lf 7453367386077380771848) (lf 15772000427) (lf 15772000427)) (lf 119311307415701) (lf 3162395) (lf 128655746220096))) (node (node (node (lf 95118293049477) (lf 9150503889449974857772) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 936856486981271620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214564942032) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 9150539923744552026166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 117111747289283) (lf 893005) (lf 136348770959400)) (node (node (lf 15235063971) (lf 1117012562409193562) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 1693419988264583256) (lf 136347495727115)) (node (node (lf 97318390243469) (lf 7969660049559096819724) (lf 97318390243469) (lf 97318390243469)) (lf 2023575) (lf 3260711) (lf 14630551642))))) (node (node (node (node (node (lf 286725) (lf 15435874404) (lf 286725) (lf 286725)) (node (lf 8707709976289488486540) (lf 7453178237092054122508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526963769417) (lf 3440941)) (node (node (lf 7527046286980976582794) (lf 9150539918246993887276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 16644571321) (lf 6778806307) (lf 3391859)) (node (node (lf 100615985488019) (lf 8486511180285328752694) (lf 100615985488019) (lf 100615985488019)) (lf 954875284611965122) (lf 15906726093) (lf 918828887084204043)) (node (node (lf 15235113123) (lf 1117012562812010586) (lf 15235113123) (lf 15235113123)) (lf 7449862223) (lf 1121531563521802424) (lf 136347898544139))) (node (node (node (lf 873787397950750852) (lf 128649974415400) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12819243183) (lf 765693303332274196) (lf 12819243183) (lf 12819243183)) (lf 12765696388194831515674) (lf 3408193)) (node (node (lf 1433759) (lf 100062269456436) (lf 1433759) (lf 1433759)) (lf 69823350956087) (lf 16040911015) (lf 3539325)) (node (node (lf 18143888236557) (lf 954868682575216704) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852041) (lf 909393) (lf 136348770959412)) (node (node (lf 88858040197222780681601030) (lf 792714906532446228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114912858317001) (lf 14093884496544902398014) (lf 819240))) (node (node (node (lf 188423) (lf 1117012562409111592) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 7453223280784909303834) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832804045) (lf 3342673)) (node (node (lf 936845489248239752) (lf 116554944118836) (lf 936845489248239752) (lf 936845489248239752)) (lf 175926222913568) (lf 1925227) (lf 13690830859)) (node (node (lf 2214846491) (lf 9150593976835685220424) (lf 2214846491) (lf 2214846491)) (lf 129207314784459) (lf 811059) (lf 109957874253835)) (node (node (lf 26940786647049) (lf 747672307484590088) (lf 26940786647049) (lf 26940786647049)) (lf 1728659) (lf 3211535) (lf 16643981364))) (node (node (node (lf 221195) (lf 94566456131628) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 7453250307880231714852) (lf 1499191) (lf 1499191)) (lf 53332690018337) (lf 3375457)) (node (node (lf 46732801187861) (lf 1117021358502264884) (lf 46732801187861) (lf 46732801187861)) (lf 14161633475) (lf 1071986469458690250) (lf 1053928081825431563)) (node (node (lf 999903581552459926) (lf 1008922873220038740) (lf 999903581552459926) (lf 999903581552459926)) (lf 12249124496039062568972) (lf 2023543) (lf 119853479051275)) (node (node (lf 1417261) (lf 5682263784414951669772) (lf 1417261) (lf 1417261)) (lf 9003002018649834291348) (lf 3375389) (lf 13422592072)))) (node (node (node (node (lf 286739) (lf 128658296356966) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 6272631652368769122316) (lf 3288719403) (lf 3288719403)) (lf 14564368585) (lf 3244337)) (node (node (lf 385035) (lf 8634058105779951190060) (lf 385035) (lf 385035)) (lf 104466222563498) (lf 15504007331) (lf 3408249)) (node (node (lf 10404098780955983101962) (lf 1116992771199893558) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 954875284611965060) (lf 8523735147) (lf 94564711235595)) (node (node (lf 55528357437477) (lf 123153758847072) (lf 55528357437477) (lf 55528357437477)) (lf 16040730831) (lf 208915397509228) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 1008911876090232872) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 6125057704176870785044) (lf 16040452267) (lf 16040452267)) (lf 122610245001371) (lf 3547567)) (node (node (lf 1187857) (lf 105559827677236) (lf 1187857) (lf 1187857)) (lf 12953575607) (lf 6913040425) (lf 3441023)) (node (node (lf 1279039888305635340) (lf 1008911876358930496) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14564270277) (lf 663601) (lf 1008906378532012043)) (node (node (lf 127005875298467) (lf 5460866824533992112136) (lf 127005875298467) (lf 127005875298467)) (lf 941365585509941392) (lf 17248821441) (lf 11543150636))) (node (node (node (lf 9740205138888510980100) (lf 123153758814248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105564995944592) (lf 7453277323980437848090) (lf 105564995944592) (lf 105564995944592)) (lf 69825498701915) (lf 3490133)) (node (node (lf 10134659219) (lf 1008926169741606964) (lf 10134659219) (lf 10134659219)) (lf 869299194305118384) (lf 58830516477995) (lf 15033171979)) (node (node (lf 2080595991) (lf 981896875664425036) (lf 2080595991) (lf 2080595991)) (lf 8043708269824413548682) (lf 2007251) (lf 1008918473160097803)) (node (node (lf 1400875) (lf 6494001586253917896712) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3195157) (lf 12214632502))) (node (node (node (lf 1269899) (lf 8043645201829859950636) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 8781650068370359042084) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457250336) (lf 3457381)) (node (node (lf 117108525670533) (lf 8265042165009354391606) (lf 117108525670533) (lf 117108525670533)) (lf 55530505183301) (lf 1071985919098699946) (lf 100059182333963)) (node (node (lf 1335331) (lf 9150621005030519259220) (lf 1335331) (lf 1335331)) (lf 130305886871693) (lf 8523800631) (lf 123152013983755)) (node (node (lf 11068262641749675245580) (lf 6272559594774731063308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 2023641) (lf 3522845) (lf 13691027532)))) (node (node (node (node (lf 1335429) (lf 981879282806915112) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 7969759128750899150860) (lf 3154468903) (lf 3154468903)) (lf 136904298930389) (lf 3473717)) (node (node (lf 81605370723245044590002182) (lf 9150593961442522431532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 104465551409306) (lf 6778560549) (lf 3187075)) (node (node (lf 10537361555) (lf 1116992771602710582) (lf 10537361555) (lf 10537361555)) (lf 1892547) (lf 131407411994831) (lf 94566456066059)) (node (node (lf 11544076450) (lf 1117019159478976612) (lf 11544076450) (lf 11544076450)) (lf 1827023) (lf 1941725) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 1117002666804314152) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 7674638249566820237332) (lf 1450033) (lf 1450033)) (lf 990912328639266970) (lf 3375437)) (node (node (lf 3288604689) (lf 1117002666804314164) (lf 3288604689) (lf 3288604689)) (lf 106115691372703) (lf 991333) (lf 10469212171)) (node (node (lf 121506572230797) (lf 1116998268758032448) (lf 121506572230797) (lf 121506572230797)) (lf 14564270217) (lf 958547) (lf 918839882200645643)) (node (node (lf 126456052433063) (lf 7453115184498247565320) (lf 126456052433063) (lf 126456052433063)) (lf 1728595) (lf 3318163) (lf 11543543852))) (node (node (node (lf 9664798852) (lf 8456536104) (lf 9664798852) (lf 9664798852)) (node (lf 12282388643) (lf 101166478606368) (lf 12282388643) (lf 12282388643)) (lf 15101321435) (lf 3391835)) (node (node (lf 10403111059) (lf 123152013983796) (lf 10403111059) (lf 10403111059)) (lf 1153027620096901296) (lf 109412288167125515646877738) (lf 15704342539)) (node (node (lf 6375596055) (lf 1117004865827799116) (lf 6375596055) (lf 6375596055)) (lf 8634058124478159274122) (lf 1728691) (lf 112158642372619)) (node (node (lf 129204361732267) (lf 7674638242969750470664) (lf 129204361732267) (lf 129204361732267)) (lf 12544308434414017740820) (lf 3277079) (lf 119859653066816))) (node (node (node (lf 95118293082253) (lf 8265060173910305767468) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617327796375) (lf 936849888971980842) (lf 100617327796375) (lf 100617327796375)) (lf 141302345441489) (lf 3457387)) (node (node (lf 116558232961156) (lf 8265096208204882935862) (lf 116558232961156) (lf 116558232961156)) (lf 97926681079912863791333380) (lf 7315742797) (lf 6711214091)) (node (node (lf 11208532131) (lf 1008926170010091610) (lf 11208532131) (lf 11208532131)) (lf 8707854107422429315212) (lf 2023655) (lf 1117015860944044043)) (node (node (lf 11068532859376786243596) (lf 7231790286609372577804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 2023647) (lf 3162407) (lf 128657088397396)))) (node (node (node (node (lf 1597579) (lf 94566456066088) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 7674755338759085572108) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 3162431)) (node (node (lf 1695889) (lf 94566456524844) (lf 1695889) (lf 1695889)) (lf 12953559213) (lf 7449927719) (lf 3416479)) (node (node (lf 14698111123) (lf 918839883811356736) (lf 14698111123) (lf 14698111123)) (lf 5436416069) (lf 1076488969238724782) (lf 119852807651339)) (node (node (lf 30239724216359) (lf 1117021358905032810) (lf 30239724216359) (lf 30239724216359)) (lf 5436448841) (lf 69826975096895) (lf 12885426216))) (node (node (node (lf 11074183301) (lf 1008922871206674472) (lf 11074183301) (lf 11074183301)) (node (lf 4362477609) (lf 7969930269934786052116) (lf 4362477609) (lf 4362477609)) (lf 14832853149) (lf 3539277)) (node (node (lf 14026940557) (lf 1117004865827602484) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 6778593321) (lf 11543085067)) (node (node (lf 990895282651873420) (lf 918844283602698312) (lf 990895282651873420) (lf 990895282651873420)) (lf 58829979623499) (lf 974899) (lf 1053947873035026443)) (node (node (lf 2751782949) (lf 6493920521460625080328) (lf 2751782949) (lf 2751782949)) (lf 14295916739) (lf 3227913) (lf 14227767348))) (node (node (node (lf 13422952585) (lf 136347898544168) (lf 13422952585) (lf 13422952585)) (node (lf 1387172460461703204) (lf 1071971067906097184) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14967070879) (lf 3539291)) (node (node (lf 14161240211) (lf 128649974808628) (lf 14161240211) (lf 14161240211)) (lf 14161584323) (lf 131407411962059) (lf 85764591550475)) (node (node (lf 14966579355) (lf 981901273710936148) (lf 14966579355) (lf 14966579355)) (lf 42336231399437) (lf 958549) (lf 1053958868151468043)) (node (node (lf 11745452195) (lf 7674728314962298044424) (lf 11745452195) (lf 11745452195)) (lf 121510330671253) (lf 3195163) (lf 12885934144))) (node (node (node (lf 112710479093893) (lf 918828890439909420) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 936859785516154954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1153045214564909264) (lf 3309935)) (node (node (lf 1252017190627065862) (lf 981884781036519478) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 117111747322053) (lf 892973) (lf 8456044555)) (node (node (lf 11476983971) (lf 119855223963738) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 141303956054201) (lf 136348770959460)) (node (node (lf 130304007577741) (lf 8191020978444014092300) (lf 130304007577741) (lf 130304007577741)) (lf 1108007568621060246) (lf 3309863) (lf 136354072559706))))) (node (node (node (node (node (lf 155659) (lf 15704342628) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 765688905285763084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1549291054346960968) (lf 3457325)) (node (node (lf 139275) (lf 954857687458938924) (lf 139275) (lf 139275)) (lf 12819259547) (lf 7181492323) (lf 3424627)) (node (node (lf 12282159251) (lf 8634085132875273601078) (lf 12282159251) (lf 12282159251)) (lf 7822338331541218279556) (lf 15906726061) (lf 954857684640038923)) (node (node (lf 8338730055520019054755) (lf 1035951066443448416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448523) (lf 1040507) (lf 10469310492))) (node (node (node (lf 1089541) (lf 136347495333928) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 792714901499150356) (lf 16040468655) (lf 16040468655)) (lf 122610379350171) (lf 3440961)) (node (node (lf 1695903) (lf 1053942375476805684) (lf 1695903) (lf 1695903)) (lf 11732417495893667069982) (lf 16577781927) (lf 3359103)) (node (node (lf 15944730714125) (lf 981890278594658368) (lf 15944730714125) (lf 15944730714125)) (lf 5436416009) (lf 909361) (lf 8456142859)) (node (node (lf 88859811084653856798556166) (lf 765696607303057434) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912724066449) (lf 14093884496544365527102) (lf 15435874344))) (node (node (node (lf 319495) (lf 123152013983784) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 7231889373497756303386) (lf 105564995961004) (lf 105564995961004)) (lf 14832803997) (lf 3375445)) (node (node (lf 1204243) (lf 1053958868151468084) (lf 1204243) (lf 1204243)) (lf 106115691421881) (lf 59930565173323) (lf 14227767307)) (node (node (lf 2214846487) (lf 1117002666804543560) (lf 2214846487) (lf 2214846487)) (lf 129206509461699) (lf 679987) (lf 109959619084299)) (node (node (lf 3288670245) (lf 6125057697579801018376) (lf 3288670245) (lf 3288670245)) (lf 14698569923) (lf 3244303) (lf 1032244))) (node (node (node (lf 352267) (lf 819749696892747820) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 828759099465662500) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 128651317035060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 15235375299) (lf 1071986469458690218) (lf 85770362912779)) (node (node (lf 53330676293661) (lf 1035944469373681748) (lf 53330676293661) (lf 53330676293661)) (lf 114912724082885) (lf 8523817079) (lf 1053962166686400523)) (node (node (lf 26941055131685) (lf 666609712812425228) (lf 26941055131685) (lf 26941055131685)) (lf 1777875) (lf 3440925) (lf 128656283091016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355146301546) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 828755799320117260) (lf 3288719399) (lf 3288719399)) (lf 16711885013) (lf 3309873)) (node (node (lf 385055) (lf 9150566939844758159404) (lf 385055) (lf 385055)) (lf 104466222563482) (lf 15772442819) (lf 3424633)) (node (node (lf 10404368998033136959498) (lf 100064014663734) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1695945) (lf 8523735143) (lf 1053936877918584839)) (node (node (lf 55528894308389) (lf 9150621011627589025888) (lf 55528894308389) (lf 55528894308389)) (lf 1695947) (lf 2105581) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 105559827677224) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 6493992585651732906004) (lf 12819226791) (lf 12819226791)) (lf 999920078253867210) (lf 3227973)) (node (node (lf 2214731785) (lf 1116998268757737524) (lf 2214731785) (lf 2214731785)) (lf 12953575599) (lf 991335) (lf 3473791)) (node (node (lf 1279038238836817932) (lf 8634085138372831739968) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 13490495625) (lf 1657385143260282928) (lf 1053942375476805643)) (node (node (lf 100067236438178) (lf 6051162634893771505672) (lf 100067236438178) (lf 100067236438178)) (lf 1008921229322190992) (lf 141303889002688) (lf 100067101294636))) (node (node (node (lf 79791760605864921497911300) (lf 126450683117608) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 909828290133966874) (lf 1466419) (lf 1466419)) (lf 12913153249393756454942) (lf 3539285)) (node (node (lf 10403094675) (lf 119853479051316) (lf 10403094675) (lf 10403094675)) (lf 1153027620231151800) (lf 109412288176133265261609034) (lf 819211)) (node (node (lf 4228112411) (lf 9150566957436944203852) (lf 4228112411) (lf 4228112411)) (lf 8634004080183119200394) (lf 2023651) (lf 112156897542155)) (node (node (lf 10994466657705893576714) (lf 7674593206973476683784) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 48933972254741) (lf 3326229) (lf 128655075131446))) (node (node (node (lf 1400971) (lf 9150449846254446313516) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 7453250308979743342630) (lf 105015777091735) (lf 105015777091735)) (lf 123710025212113) (lf 3359083)) (node (node (lf 85771907383428) (lf 8265060179407863906358) (lf 85771907383428) (lf 85771907383428)) (lf 55531042054213) (lf 1941613) (lf 112155286634507)) (node (node (lf 2617548835) (lf 9150639019429028773972) (lf 2617548835) (lf 2617548835)) (lf 8117504253868195217548) (lf 16712130791) (lf 123154631262304)) (node (node (lf 11068532859376786292772) (lf 6493920523659648335884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1777815) (lf 3211553) (lf 13691240524)))) (node (node (node (node (lf 1597573) (lf 1008900880973791272) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 8191120057635816423436) (lf 4228243499) (lf 4228243499)) (lf 136903762026697) (lf 3506485)) (node (node (lf 1187979) (lf 1008900882987483180) (lf 1187979) (lf 1187979)) (lf 1581245) (lf 59930162274341) (lf 3219847)) (node (node (lf 120407060603027) (lf 8043681241621995257920) (lf 120407060603027) (lf 120407060603027)) (lf 1892559) (lf 131407411994799) (lf 100059182432267)) (node (node (lf 94569074278532) (lf 1117021358502264932) (lf 94569074278532) (lf 94569074278532)) (lf 1958095) (lf 1941693) (lf 10470015004))) (node (node (node (lf 10000375941) (lf 981896874993221672) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 936849887495585812) (lf 35737416605737) (lf 35737416605737)) (lf 15101305051) (lf 3440973)) (node (node (lf 5436088337) (lf 954875276826345524) (lf 5436088337) (lf 5436088337)) (lf 12819292335) (lf 827465) (lf 10470121500)) (node (node (lf 846763051944411276) (lf 105561572802624) (lf 846763051944411276) (lf 846763051944411276)) (lf 114912455598217) (lf 1007735) (lf 981890277923356683)) (node (node (lf 1035927981531652258) (lf 7674476113383164837896) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6107603027) (lf 3482023) (lf 128654404042796))) (node (node (node (lf 109960827576452) (lf 1117019159478976552) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388627) (lf 936845484885409824) (lf 12282388627) (lf 12282388627)) (lf 15101321423) (lf 3440987)) (node (node (lf 12013723795) (lf 1053965465221333044) (lf 12013723795) (lf 12013723795)) (lf 5033730115) (lf 131407546245347) (lf 15704612970)) (node (node (lf 6375858207) (lf 9150621000632472748108) (lf 6375858207) (lf 6375858207)) (lf 1679437) (lf 1108019663920054450) (lf 981901273039798283)) (node (node (lf 11611234467) (lf 882806691161735176) (lf 11611234467) (lf 11611234467)) (lf 12544308436063486509076) (lf 3293463) (lf 12885721152))) (node (node (node (lf 112710479126669) (lf 918828888695078956) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 999900283755282474) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1013431976714764496) (lf 3506539)) (node (node (lf 116558702747780) (lf 954863183272247350) (lf 116558702747780) (lf 116558702747780)) (lf 97926681115941660810297348) (lf 7315742765) (lf 128649974317067)) (node (node (lf 11476967587) (lf 8634085152666482901082) (lf 11476967587) (lf 11476967587)) (lf 8707854109071898083468) (lf 16577781943) (lf 123153758814219)) (node (node (lf 97318390292645) (lf 7453151215494289850380) (lf 97318390292645) (lf 97318390292645)) (lf 1826967) (lf 3211559) (lf 136353669906516)))) (node (node (node (node (lf 1335443) (lf 119852807651368) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 8191264172823892541452) (lf 7449600047) (lf 7449600047)) (lf 12765696389844703002698) (lf 3277119)) (node (node (lf 1302667) (lf 9150638997438796218412) (lf 1302667) (lf 1302667)) (lf 12953559197) (lf 16040911075) (lf 3441021)) (node (node (lf 8043492070650799079562) (lf 918839885556187200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 44535120437257) (lf 131407344681134) (lf 6711312395)) (node (node (lf 56628003282983) (lf 1103463281961631756) (lf 56628003282983) (lf 56628003282983)) (lf 6510223437) (lf 69826438225983) (lf 13422362664))) (node (node (node (lf 13221666949) (lf 116554944118824) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 8781587009179482718228) (lf 4362477585) (lf 4362477585)) (lf 15101305045) (lf 3178833)) (node (node (lf 11879456905) (lf 112158642372660) (lf 11879456905) (lf 11879456905)) (lf 35738356162593) (lf 991305) (lf 11543863340)) (node (node (lf 8117414155484147122316) (lf 954873078876897352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 99740291179273090748661770) (lf 1007699) (lf 105561572507659)) (node (node (lf 26940786663433) (lf 7674512142180183867400) (lf 26940786663433) (lf 26940786663433)) (lf 14295916691) (lf 3260681) (lf 15033172020))) (node (node (node (lf 109960827576452) (lf 981879282806980652) (lf 109960827576452) (lf 109960827576452)) (node (lf 1387172460461703188) (lf 6494001601647080685604) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1008928926708908190) (lf 3277151)) (node (node (lf 7748434236364146507923) (lf 136347495727156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235326147) (lf 131407411962027) (lf 918820090991050763)) (node (node (lf 12819095703) (lf 9150566961834990714964) (lf 12819095703) (lf 12819095703)) (lf 44535388872717) (lf 958517) (lf 1117009263874179083)) (node (node (lf 15772016811) (lf 7674755336560062316552) (lf 15772016811) (lf 15772016811)) (lf 9003002018649834406084) (lf 3244315) (lf 112163608428616))) (node (node (node (lf 112711552835717) (lf 8265096202707324796972) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 972891881070067792) (lf 136902151184567) (lf 136902151184567)) (lf 1153045214430691536) (lf 3457393)) (node (node (lf 1252030384766599174) (lf 8634058111277509328950) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 112713432342661) (lf 7315693645) (lf 94561490010123)) (node (node (lf 12013854883) (lf 9150621008329054142554) (lf 12013854883) (lf 12013854883)) (lf 7449747535) (lf 1153058410315284696) (lf 8456536075)) (node (node (lf 6936768500368374268044) (lf 8781316788803793485836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777753) (lf 3162411) (lf 14630764634))))))
set_option maxRecDepth 524288 in
private def p18418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aec07d419b808e066a2d2c5870b491a460a38b0688a70e1422946878ac22ac2342c561157d03f60a380fc8d03051c597467d8b0e2b62027c043009d012e021804a80a3010c028404d80860132029c04300a5134e2c484d289ab162426a44d18b121342267c589099d108e2c58422883f162c20f44998ab61262086c0650219069602381a4821f0194087433f80d20cfa0d5c0470355069e02381a68353011c0d440ff808a03fa080c045020103ee02280fa86c30e7c1b042618abe098212fc55f04bd098e2af826287af15741eb43d58aba0f521e9c55d07a509762af825c83a3019c0e845a18b0e1682212c58b084910862c5842087a315741e845a38b0e168a2d3c5870b4d19ee2b08b4e8ceb1a44343461b8d22186a335c6910cd5199e34e869a8c5b1a54342462b8c5a18aa30cc62d0c31182e316860a8bdb18b42f6465b8cce196a326c6670c9918ee333863a8bd7199c2f5466f8d0219d231cc6810c7119b6340866c8cc71aa433746238c46198a328c6230ca1191631186448c63188c31846618cc219f232fc67b0cbd17ce33d85f28b1b1a942c646a18d46163234dc69b0b191a7e350858c8b671a7c2c6400f8b66003a577c04715dd2c16065804516092b3e0378ace876701bc1d9434d80e20d32041c06b01050d3e038834e86a701c41a941e380de078a2bfc5610afd0f862b183e0810b01ac04243e58ac60f921efc56307bd0f8e2b183e28b0315842c045858ac216122c1c5610b052a260368a88823f01b408f4aa980662aa2303c48f0049166630a81398d02181a09bc1390b3204da5a7c4131561090610880b5057e09025a6c45f0c430f0421a42d38cc21882166c2d30b260b322edc6950bb52d2e05d824a95eb02fc57a4ac780662b1a57ec03300b117261cb80aa812b172404a468981860e24055438b81860e2a02fc01500a900d601a805e8ba700bc57e45c78086025402185c70d12174c59980fa96932c9c0b54aef842a2bba34bc0c3168d18ce34b8632968f01bc11080aa86a301c41a845c3808602542e186950b76013c002819a87170e2c0554b4581762d0a1aac07106a92d0e11180aa9683099c2fe4b3f89921a0a59ec071070e030c0554b3b813a092a59bcb3701292ce6116851e966f171c2de804e88a7167c22942ab8b3e0aaa59ac1e5049103f602180fc966709940d746858b8602520cdc19b034d152634e86850a912cc602181bb0052012a597c0af037e083c2fe4afb808600ac191804c8553050c04c80a50b3e0aa415e824a8bfb010c58586610bfa0694006800515f52c2e02185c10bae2c2a596c0430201187e33d861e96570264052824a8bbf16c42ef462f8d1218ba594c1770409091605d82448beb05d42fa41cf80ce073a593c5b10be12c9601e8198960700f45814b23844606ba590c58d0d1a1a7434d4b1f84462ba258ec01f0026066258dc6ab0cab1a7432a4b198a1612a2347c6910d1d172e2e580948c931a743244b17817e2c2258ac38d0a3d2c4e1c680aa95e3057c57845ff8d2a17fa588c33300b91a9e01786a68bf31a242fc45bd8d1216f254bc04501f9040e02281028d0715242c68a970d0516962dc85a48c031a5c3004b0d808e2c32587c5c701292c360b981a69617012c00180fa961300c402a460f80e20e1c05545b18d12174a081c0950b8e16c42e981028b6b16d430745d18d2a1742580c04516012c1e0228029015e2bb6025809515da16ea2fac22f04da06ba2f0c67b0bc117be2f785f4960b053407d4b0382ea06622eec6950be9171604a85dd0d2e1712580c0cb15ff02542e385b10ba603f257ec0b900a917562ea867b0bf52bee07d804b15f317442f7c6950b7517362f786970b992bde2da85fc95eb00bc02a4af38d5619c634e867095e309bc084419b8bfa02542da85ca832b065400a819a95df05cc0d24aed8d2a170a575c22f15d305d40d7467f82ea06c22dbc5b70cfd015e01a80568d4f02e402c45b98d4e16e434cc6990b192b9e18c839507f92b962b182fd088a0f7a571c17f0302155a566c29f15992b8603b837695bf159c56b46118d3a184256ec62905852b6e559802495b315b42d24ad78b0e169255ac25f0c27163455a86128af715642bd46878d0e1522325c6910c95065e01e81968c8f191c329c6a90ca52b56147829104b2078a569c4930aad2b4634886128927007c0108492959b11245664acf830a08b40f14acd80ee04f21d9c22903c50eae1d5809d076509a62b682a504d12b2e147829300de05dc11581e295930fdc1f880de958f02fc02a447185c211c2562c071071e0b841aa4ac3819a03ba560c29905252afe2b885848c3b1a5430e4abd8aea0c6255dc67b0ba92ae60518024956f16343358ab58d221a7a559c17902f6155a558c5710afd2abe1cc80aa955b11041b94aab87160ec2554c0bf00b12a9e113852088e301c41c7834c88df11c4237859a954b0e2c1d8809908bd2a8e1c4832b15430b6418c433787120ccc18c405781820cdc02b4a9f8b1a0b0434d869d0c492a7622482a10b352a6e224859a953316343298a978d521a6254ac58b09ea0cf42694a938b16140c548c1ef151f163430386810d412a362c5833d08492a162528a8495171aa43534a8981ba047a543c5590ad215ea1dfc3bd077e0092542c17d045206da1b0c4fb06c12a0e11d84fd03dd) (ReplayFast.packedGroup 6 0x12e4374471f8e3e1baa07bc3bb01ed1c7e25c871e9923088c0da44ed89da139a647caf9009909060f382408a3b0e4c11684e10a3932361cc816308bd31160b98c4499170bc45ff4947818611da25fc4b7097d20ce25f8947098220ca25fc4c3097e214a644c5d50201321e1dd8430990b155c16e8c6d891a00921d9c4e117410bd60be83b2805b00b418e849505e92bc61c88c6c8a37035457845198a3202a428d4c8383b608022efc5df021d315e224814088eb0edc1e8416f82de315a092c0e1024911ce23984750b35320627c858c98ff09940804c7d84ce1a0263dc623089d31e630c826298ef18b457f85bb0006012a63ac17303352c3610a8b0c96df06ec5b74c578372315a639c3b901ed31c60a3816a936f277c1ae89b698df0464129828e98db10b422f4c6b84362d02634c5d101f5319e2b385a098cb0d142724b018a1202041bb414d829a2c02630c29b18c130ae2b9827f18552d4e1288b528d2b08f416246658d2a06aa235c56b08d619945458c638a1e1682359c2c10c561aca5f1c2a117c5318621e81190275317e308825e98bb10f42cd4c5b80aa00540d74b7f82922dfa62ccaf90201315e107819a98ab094c629c299051d31460b7821d034d313e55c83188a47027404d8522989b2b8c0d74a9b85362a6a625c41d021d0aae0ab821f055531261e182e70aad311e04b82db007e0092622c215035511f60a980fa868310ec1a0847c98870e4c26e82e7069d310634f866f099d30fe337865897cb0a5c5f24c3d8f821e4407287f2987706c400d80aa98730a5c2cd4c37877215e42ab4c358062016a572c41715c930c6278844d1862150c29d84cf18672bcc2d04c31889a13c45f4841e879b150c1e68498883f113420f43618d360d82617c2a10a12020410246fb8df612e43be4c2d8ade30ae2d58580985316cc613cad104b917be2f7804e984b01c4036843d0865308e2088582984303d409f437388920dca60ec25f0c321a4c2bd4c1580d601bc60a81fe979312d43684a2584a2097a094c29f00d601b460e412781c204fa092c43f1791048e0378129024604940938a24824704a4035806f13da048c5034c1f881611fa60ec4430279305e1db83d28d9301c40368439182d1b0635b86c101ca1b2260dc3d304be306630c864e96e301ac00c801100da2dc409b4c17877610d2511c24b03fd04a6035806f00da280c521812914453056008801b033116de5cb84d08a5f1a7c2db852e982713ec3504c1187620dca607c44d08411886038806d0c41160e2b88582975b2eb42d94c0d845205f40d84c0b95f6302657c80fa8cff088c33f4183830606142ab4c078aae06141494ba1869e0d5421d8ba0980b01a41c0862c88c7086c0ab8b0e88a3118c2284c038ad6168a600c3b708412ffe240849896432fe4055806d05252a1e5908a8697fb08ec54f44ed89da14141a64bfb807a03d20dbc4a5036d02ce059837b15fd2fe6037822b01552fde28284e697eb032406589e497e7089415d4aff808a2bfa5f8c04100492fbe24585770aad2f561c78bd497db13445f5c2a3039a0a325f4c65b0d621964337850d099e2f9e29c85a0849b02ec0414247849a026c123462795a2189a5f2c2ad04a60a325f1c449010205025f0c2d516ba11fa5efc5ab0b3503de21f83de81e703dc00980f297bb13e434c4bdb87762b925ecc22b05752f5e2ae869e875f02f41d74bd585c20c62186c55f0d3d0c16182801706192f4e05e808297a3094430c825c979f19343504bcd8b52115423c4bcb8c720d925e4c3b908160f82269c4f109a52f1e1dd83e2978b018c03381f0978713ec5c54bc18d3e19bc26a4bbf87720f825dec1db1581134e28684d297770a8c1474bb988760d142174bb3887a2eca5dbc5eb0d412ed63318634976704642184bb1889a108a5d7c06500d22e1c1db8657175b192c1e94bab8d1a15ea5d4c39f174f13ec1b14ba581da0f8a5d1c11917430f042184b9f8532166a5cec40b08f107c611d81f0973703940974b998c7a182c0f94b978cde1a7a5cac1db09cd14de2c685370af52e4e3298b869723076c1464b8f8c7219625c5c06900c62e2a5c4c06900ce2e225c6cb210af52e2e1cf8362825b0194031816702591a3e32b868f0af52e2624084d4970f0edc2124b858c7217a25c1c06b02792e0621d843496ff084415f82a696fb00ac05881cb0646013a5bdc211057e172c16982a696f3110c0a04a89844e0e3428e447d88b60f04217442b88562a2223bc47d0b2211da124c22504912dde0ac810896eb054c13380fa8c0f124430344a3893e128c2ab45ef8bde069a5b9c38906312dc607a844702792dbe0b78b310bde06925b6c0c304952dae0af80aa96d314142754b6185760a6c5b04b678836043a5b2c4450b352d8e15d8b6184a60a4a5afc2b101552d76112816307152abe0b18aae96b710341dc8ae495430e645504aaf84662aba5acc5d503512b6601f8ad896af0f6c1854b55804606625a9c25d0c2218941604b518596166a183c2d9060d2d3e1928052964f11940b48b27152d2a86119852084070e5c55041ff8406165c0ff4b2f95762a5a583c5bd00a52b661ed82d906152afe283820485bf163431582c285bb0b7c16e85569563012c57c8b048d5308cc15d46a580961a8e2dd85d1152d1a762dc85a08d3718ec35046958bf6)) (q (ReplayFast.packedGroup 6 0x181664a860499ff143426785390b45260e2c3858b1305049e2af85b30d3e2b4409c826103e601cc09348438972210a67ec18b196932b62b48cac99f7199c31282c4990b009412c8c848fcf10143f34cf9896a262267bc4fd09f2226267ac5670ad2244a679c44d0b492f460c88bd093332284280899899e3157c2f385ed15a216342a0825e99df103c1ef4ced911e32dc4804ceb889a1c32674c191198d338e2b68ce2891b15dc246855699cf06440c7881a99cb156446788e1115a2354452844d0ace338e15285a499c30c0c1bb4cdf85260a3c11581e2950f1564543890e99bb064440a4ccf8a8e333a62fc0e118bd336e151829099b3154c1464cd784a233562d98ccf95a219ac1308ccf0931334e0c5884699a306344104ccf85d203841f14add8bd62b72666c253056e0a32665c5771909332621c83bb008200f41f14bbb95be042c5dd4cc78abe2f42662c2a5153d330e2b082530ae6155a660c4f70ccd2d4e11b8b5295c311245704cbd8c3232f265fccbb11792eae128854917550f361e68682997b14f412e4b6382160a4208fc11f16c60a4213bc25317ca0ab42b9827f05ea09da40ec18f103932ee2c48b7690c313cc27b88609973161c2b38cac8d671acc26d4c2180ee3082471c8e90a22238a65bc191196b094412e4b7785e213d42ae86a10b662ddc31d866b06ca07ac4d54363887a0a6c1b14c7998f216325efc29717bd32be2798cae97a32f442c64cb3852e094c156828e90f332cc28084ff10f132ce44c850312a532c60c889aa995f13dc27a887685bf059c16f464d8792047421846178c2e1864326858d0a7e0f525c4cb8907a932b62af8b8c9957094c5f7482591ba12ec4124ca985c20e3c1a74b63823e2d8a620c589090213cc6204ca78aea155a652c3870761328e0b3880099430d541c38376993f10143f24ba5888a0c0c5d24c9d853a2f7a64dc0c100b1321e010801701e930fe070825e874f0e9c0554bc18ac216a42cd45358786009226dc56d054a168a212c4db0a6614d426a8c3f0849136e34c8bc10ca6136a465c8c11196231a347c56708061a3c6434c9787fe306a465cc9711952f3e5e783d498c713c45e0456b8ad6318a64bc9a7118532565688262991703943cb4c87876e107a641c02504b6191e1e2855687a30edc5c3864707a130de545870c9863005c0cc4bdf8ac22f7a611c04106ed307e17f837697ff134c286866f0d5e168a5f4c587172d2f162878c028f1f03943c74bc18b122f025cbc4d309e22e5a5d1c5710aad2e662ad8b769717059c0954b778b1213cc5bb4b898a8e097a5bbc48117812c9e2c38b018ace2e32578c5870b12239a567c14b164d0ece1c983b288c7011c231445186fa11424d5c4f3191526a62838c82934f143461849a382a2312a3afc563186d1d662788be888a7085c0e7415782ae114a23dc43d08f51d1621c8b888e830574578473b88922c0238fc4f317fd06de11881b68e1b0a9433e470782c61aa237bc43d17451bbe06a8b768d9f16a4611442b82ba10aa31ec4df159d180e1a8834f07760b6c1f144db8a86109223dc11908650d8e08c84310aaa0a4a07bc399045a02aa042c71f192e1c7c37784ef00d2018c033850706c6162c04287090eca180c0c882f103e618f41b240858e3e11ec1b184db0a0e03dc37783570b2e163c034806300ce10b408c89ab1346021405d828905a1180e28384ef00c6019c38487650eae06445cc86028c7b182c31e43638e3e157c277869b0e3e1d1437785950b1e13bc034806317160d941b1875907360e74301847f0d9e1d043ad84b50ebd180e034806309de1bbc1b1839b0e8a2e2c3ac85950b1e307a07bc55f09de1cec64b850701ee16343058bc50d7903de27786ef01ee325c283859500ca01a4031858709b605742158c9506ca0ba464386090bd61b9c3bf812f05e203841f1876081ef1bdc39d87450abe13bc07b8711178a182c2c685870f0503de39d874508961bbc2af84ef00ca01a40318603178a1c344d3869f0d3218e43298b8b06ca108c3ac82e905e21c24383840b01ed269e2c584db02321c22301c44b0abe13bc03280690c06182c329858d0846161c26d81190ed5136e032806900ce26a426d89a68e771d142af84ef0e7a141c39d81390e7e32662c3869e8e77018c03387030c6e1cea64ac63d0c72182c64a4c978e8a1b52649c5870b161daa367c2f10d9d11ee38f87450dde13bc23d8759171618e431e860b192532562af869f190f161c6434c938abe13bc34f85870dee321e03180670e2a18dc3bf46f78e8a141c64384b90ded11ee38f85950b1e11ec23c4637832207ca23dc745081611ec31b86ce8e1b321c386463787fe1bbc2af84ef00d2018c17883650c6e18e432583d10a7e1a7a23dc6ef0b2a163c277806900c6019c3ae85070e0e1d6c0c881f30c1218ec1b1839b08f5321e28387788eb31bbc2ca84ef00d2018c03387710a0e1c2c3b6819103e61814301860915a2194c31d836505d20bc43ac8c8707c603841314c8780ca01a41da83bb084a1d8a5c4c119190d1d16277806900ce1d145c48c928e8b13bc2c4855f172d1d0620c84150e8a0bc43a046ef8dde157c277874f0a0a1de42c48b9700d2019c649c4d30efd1bbe64a8c930a1212e43774c9589de019c031819103e61814568860b0abe09742a0858c9927) (ReplayFast.packedGroup 6 0x158442189830b4e043424c88370ab609dc2d98ad11a6d1266279855b053616cc3ea883b184e09443e5410d8b4e210c4c1855b06c215c413b85ab0ac20a6c24c88d11a221c8445388370ada1694151810d0f6e231a086c6990ca6303c0858291021a2b5224cc4f30b4e210c4c1855b06c216ac14d87c30d3e19b43ea84988f9f199c355856d0cfa1a0c15187ce893316ac42f88c10932063440f4499890213cc24c82ef0cf622c22d3c8431306156c1b082770f8e169c4cc88a117a2244a2d3c4f30ab616cc3e88251184e06442d3484386c216ac2b0829b023210f41e08c39086a32a41b6813c908313bc54d8cae9077063c66e483789de2a6c43c481d8b56208c261867b116520362078bbe8fff237445284d315e634aa2d3c81d10c915ae68e8af30b4d0d8614d8d43130615ac68283610ffe2034405844d106e2fb446e88990abe199c34c86ab0ca61c3448582530a760734428818b046e2a4a41bc44d12a622ec2af86670d321aac32986630e1a23c4129882b8a760734286881597ce1342406cd05130625f44458979129a233c2af8d248fff0a6c4998937123a249c601855f11591f6e0c8823703dd1f3e127828e8f8715c43dbc40f0afd14be19e8b7686c315ac6828d4313060a6c3e7852f06c21f543db855b0b1a1a6430586190ca61f0c0c88a83039a340c29dc44d051a0a4c151810b0b4a14ec21043618ab634144c187db10fa228419e836105d20bc468088868fb71f6c25c885a8fb7156c4c18d050d3e19b43ed819109721c7c174883b1356340442047db8ab6260c45f833d06c232ec1748d01116d14be6a1856b0f9e34144c187db102a210c2ad850d0a5e0e7c25c88368fb7350c3ff47cf9a0a260c3e7880d05361f543ed480d8ab6341448d8929115621b40c8869f096e19b448b871f135619ec17489210b2233ba3e7c55b1306247c438892b12720cf41b08cbb05d2340449247ab8a1a1fd22b5c7ab0536112467b8d4316e215ac3fd880b101a23742af87ce901b350c14d87ab16e2260c14d844919ee1fec405850d0ae215843fa87f30772103c6778bbf01d603b417d8d3f1942342c08881831a6a0a34084826f0b0915ae2b889830ac20a6c4998937124e22b4226850d0abe199c3fa86ab124634ac2b583b9081e33bc5df80eb01da23ac4988cab19091fd6226855d0cce24643558be68fab156c33386990d56194c33188fe8f571eac41587d50ab60a6c67b8d431306199c34c86ab0ca6198c47f87cf889a350c4c1829b089233dc33386ab0ad61c3434c865316e220343fa8c0f02160e9c12987ce901b15c422485610772103c6778bbf01d603b417d8c85101923fe22684810a1a169c68385a09057350c415881589722052415c7d50f56156c14d844919ee350c4c1858d1056182c4688191198e2a0c47f8d47839a094c1468bfd85462ff2415c55b0a1a310469d84b90322207a3eac7db1a86260c14d8cf70f562dc43ea882b0ab61204286891896c7104c2c24919889a199c34c86ab0ca6198c2d38c0f09a20a8c5b1482b8ae211242b0882b16b60ee42078cef177e03ac07682fb190a12dc2558918905712e44154d3b867608ec2ad858d0c1607d40398a830d3e19b438f84cb05d234ec2974841897221023d5c4b90f5534fe2b884490ac20a6c1dc8cef01da34fc6034cf789e233da6a2c2e90931049e0c881268c0b181468ec48109a11816339866f15a21abc68e825e83e7064430281f29a87158414d8119087a350c2b886f70782116c21a8c07069e096c00b82db027633bc07a4d43887a04642b0829b0ae218841e08b810686301c650807d0279301e6038cde9a8306343cd4d3f85f6328269ec58b0b12223269dc39b06dd259601d8d0a874f0a6c4b28cde874b0e941d34d39832230a269bc7b7196e1f3a55bc5890aba2adc4d54d3587fa0e5422f4d33827604f401b80f49a630e441a8452f847614ba697c015003e03d2696c5471529347e01d813e97b30a4c5ec828e92cb005400f8d1e92b721d454688889293256c4a48a8d12c934ae286856d0b411a762b6850d0d3934a615d8ad49a4f161c2c4899c9a4b08ec1cf850d0a5d348e1c8834e987f11342868c3e9803094455a4859913e094c14782a315ae14f412e818b10b1043611082d0801f04342f0800e91972a6460048b7916e2304463833d119525de2c5858912ed260e2c489829a4314dc30c825d0a8214f45c64c0f876e303a68fc0f51a1d347629e85a29a3708dc1604cdb813e336a608c06b00e2025c0518c109a3301b46864d1799420a3268ac18703ba02aa689c06d0036337a688c8e7089a2342687c29b02753436147829100de3282685c29b19420094684c11519bd328612c825b004902ce03480b2956b157c55a46938b1616244c045378d2614da31ecca106e917360e6829082d30a3431e855681cf039c2e68168983b33d460e4c678a1a319a601c33d083d2fb619e89a6890f121c2888bed1805341e29d82a309a210845b1c1cd16c534162788878987f16e463343b5876a151c61f4d03849e097254ac18b04b92a36286833d152a33fc26781cd0546150c148810b15192fa62c3833d17d21a7c34c81cd0cde2a2c14682a319fd34062238cef877233ba66dc0a502c62b5220fc5890d32194c34f866f089a2ec420f810b0a8614ec26a85a5039a336a61fcc3f07c5))) (q (q (ReplayFast.packedGroup 6 0x43414d83b90af2301c08c89848677049c086829b06760d843a28119074f11745ec43619076234a19dc10d05360ac414782a3114624ec48a88e916a62172158c1190ff9098614d8d1304c1049e086829b1a4e049c4cd898b113625a44cb84f70aba0ac42aa824f04a624342b686670d560bd44bd83b7083e2cfc3fa42f5921a265c5d9844b1a550ac6093810d1a4e266c4c58969132e226c27b829b074e1eac4bd4127821a349c3598127112a2364158819104a6331c48442b1821a049c44a88d9032226444c986b30ad2156c693829b0cce1a6434f86ab0cc619b4243871f131e0bbc1898944824f049c08687b884c304641498acb19be0bd414d811905260614011828f056210f437b83c108b610d468a8acd069d049e093856904c2094c1278555021a1acc2ad8d2706c234e408686b30ab6349c14d88e5115212042b6833b11a60edc33a86570ce61ab447f433b821a239424086b30536046421e8bb3086a112c66d845b067632fc392829b159a02ac15785cd0c410d86127855b1a4e34e44744261824e15a408686b30ab6349c14d83a7102209844c0844d0cce1a643558653181e042c659828f12220a8c33e4261821a1acc4088d2704c22f940e684ac84c3120408686b31022156c693829b06c206442c686990d3e1864329866d095a073429d890104a215b41e68260895b156c34c8663090214342684361821a1acc14d88a911a611341b0810b181e196c3588d2a86c311342408293039a1882093c10d0f721dbc08685690d66156c693858d0c3214bc12782530a7a12b41e7855b0d32194c607810b076e163430c829b09020d843418449083e1fd42b684cb024e22a229ec8e9196e2452297c10d0d66156c69385690d32194c2c686190cce1aac3b7829b0a5e26744728981196e1134607891102162162297c55b021a349c35985690d32198c329858d0c32199c355876f05361dcc243852f0a7a0d844a789570fea303c29d85770a16042c17a84a9030a337a29ec10d0ad21acc3b787730ab6349c34c86530a7a042c60787fc8a7b04342b4876f0ee6169c14d8d130d66349c1498acb19be0bd429e452f8ab6300c55b819111a50d861e7852f06c114f6240855b0d32198c14d8293039a134433386ab051e0a8c0c28015090e112461087b7057234543df844d0b4a14f4093831711c51efe18b897e8f6f0a6c14981cd0ab6163430583cf076e113409e87cf00e618dc45447738d66156c69386990ca61634305829b11d224ec4c281910a5e25642248773021634ec5c347738d660a4c0e687db10b91dbe1d38721887a046414d825b1a650e9e08c843d074d1ace28084f3113d18862868d2b15e613422b4c10d12de06344b189731a4e0a6c2b487d512bd15a60868d2712e6232414d8119110a06444b7818d0ab6199c34c8cc70d56198c47d82530526337c24381cd05ea06144b68d1d0aee2c62258c1911a4112b64728cb712210f3e280855b11a6184c6764361917a32dc47943418ad22eaa13bc4ad12fd07be38f83cf04c5063628084f311050436086818d131222442c484f703de09dc48188d50abe09442d98ad1152a211a0f7c10d031a262444884f7053607bc4a8834104a6350c4c6897511aa157c5f44341831a0434448898909ee1624481834112c2111c46a8251156a03844064341831a04344488341131107be086818d125a1dbc2b0844903de240c12985a706c225841dc8b5b19de2e944a18ccb0962261a1b0c10d031a262444884f70b120a6c2ae869f027223545fe825311220a340e6884703162a0a0f7c18d021a24b4448823b03de26221a0c4f70b1215742d98ad111aa334c65a41ef931a0a9428686b2831b04342ad818d1126140446b819106c209dc483825103de0d044bb8c288683046421e86f708b611746548b4c83df04340c688d706c209dc4838893032214040f7897704a2156c61441ef86c209dc086818d11ae224c08c8acd0536241c12881910a021dcc37b834108ba02ac12e82af0c2a0a4409c81cd03de08e442543619a8604340c6892f1126235c14d8977032214042ad869f198e04e44838d47150506363108d430ab6043414d818d06c2225c4448875067a14346204361888e33bc17484f30b12156c14d86990d3e2a2c32986630cda1c7c0c888cd11722a3446d418d89e616242ad86991516194c331818d12b6225a0c6c55b0b1213cc34f866d0d32198c3298a8b06c2094c390818d119a32c44a5472189e625221b0c4f30b12156c34f85b30cda2b441b08721135614bc0c888cc8e4322e465b88ee86c30d84461452f8b1214ba0c6c4f30ab61c840c6883917d22132390c55b0b1213cc34f866d135612e441c4621821a1c8413b86210f7e06442d584f30b12156c2d98c27096e094433d88ec8e4304343108449021a1edc390819119a11c8639084b90a1a21323dbc4b910591c8627985890ab634ec62046218972205a2d3c29b003e342224cc07d18ad0d8643f8cb711e904360868361100d0db60708ab486c304341b082770b561584420836d0b4e207424c880a8b4f16ac3e144998b12157c33386ab05361fec22687ab1a5623da1b6c56106c216ac4208589021a15c413b829b023210f431086f70782301c61c844b08b6117421a824f067632a4566836d015604fc15780e10522073455a87ff11c104361b082770b56) (ReplayFast.packedGroup 6 0x6140b48403187e25720b4c58904ee0b0422683b702d10616390812682d3159c2ac85890af61a3c346868b0ce2152454584cd09922052093c18d02d2111c67b82610536344c086800f024e2f941dc875f030a07bc1ff8c9f07be0be41808d0a83df16240f782f30ace11342bd868b1516319a179c55911c2227442a858d171a062c65e41ef8ab22c9c4be4127831a111c67b810d0b12003c1dc87cd024e1f020c6c169021a003c13081ef1966042c0c685591016159c2bd868d0c221954179844d181e108444088c51a5a20fa179c5891982222a0f7c16904c204342ac8589001e0a6c15881ef08061014440893f09ee199c34f86ab0cde121c189896683df15642c4827705e613dc430888103de219a179c44d0ace162414d82c1076e0cea160c8c5195a23da13bc589111613dc13b42b192d6100c0e6427791fa32b446741cd8b12227427b8a8682d3043400781cd0aaa094c1b58169088e09da0b4c5590b1205a427b88611102219c44e888b080607be1db868f098e0d020e6c10d001e0a6c0f781cd056215642c482c1193e1fec4058b5b18061fb2160c5591602202a13bc58904ee0ac627b87b484ef339409387cc83df0434007829b04ee07bc27b8881113a222c20183b70ace113419d41ef8b1206342ac8b010ab2238444e8d21031621520b4c55919ca199c0b486ab080623dc4b5892319d625720c6c4030fe505a62ac8cad164e243a093c25106da32b2086c00f021a226c46f855f09ee16244cd81690aaa093c129890d024e25ec226869c824f003c086899b024e111c14d811917660bd421a845b0d56317c0f7416982d2003c086899b1136237c2af84f70b120a6c130897b089a199c34f86990d5619bc329882a82d3003c086899b1136237c2af84f7126a05a4129890d0ada0a941b58cf312f505a6007810d126a266c44d88df0abe13dc09385630efa162414d85a7039a25ec2268c030cce1a7c4aa86ab0cde121c38683b9132a0ed448640e397d60b02007c00f079e04341d3400f82d2155408683cf001e111c07183ff07c20f7c076880f0fce0be436b8ca081c705a41e7800f01c606341588253049e33dc2ad85370c3209740c88d3d06c10ac62238253049e155414d8119176610d41c881ef01c230720c6c0e3001e111c1e781690aaa0434359889f1a4e0cf2071c3cf0ab6043447288630a02239c5788b00801f0f3c0b48253024e003c20188c7031a23e44b888830b0e33a2007c16904a6049c1e78cf50ab60484240841f13060ac444688a10e221c3c4418869076e11341a0857b09061214346868b0c921954545847507a6303c56f82f301c6003a158c9830a0233a415889128903049c1e78824801f053c007441f8e4205a21e7c4b5079d0db61ff836d07c10dae1b58720879f049c0b4824f0aaa04341e78ce7088e120427985890ab633521e7c10d0f890dae14d8b71088e094c12d82590aaa1d1408c843508ba343c69480ed013600941a18083027907be22383e3027e0dac3014169821a05a40f783a799f226420f7c1690f6607bc1dc84f30b120e9c223833c879b122c63641ef82d207bc09384bb109507be1e68127074e05a425d83cf102e13cc2c4855b032216cc568866b03dd0f3e25d883c879b05a41d3812709e60f342798cb8879b156c2588896876b2e94655848d004907362b1829b07760464603857903990e9e0b483a70976208213bc27703990e9e0b4810d11b10d866568868867715ec346868b0caa2a2c5dd842082d312d40b442b18a02156c59342778b4e0a6c08c83c10dee10f41478cdf086a117422d82b7002a008c1a78c211641073614d8119074e1bda0b4c10d05361acc0938563088e09dc20d858b07720ed40e682ad17ca32cc2bc81950222060c0b481e30152117c158844d06760cf444f881b031e1434536433d8ab60d8219dc4b9104d0ac62c58127088e04341e641cd8536158c1dc858b088e1acc2ad83cf089a0cec20f810b039a06442d986a10cb60ac421041cd889a1acc14d889f10d612042b684ad039a0a341518ad70d5619545d8833d10f62d6c25b8872895b1134310441f8d66156c1478c07054615942d2433b8b160a6c2b183b9079e113435988e5115215b420f810b0676073414682a315ae1aac32a8bb1067a22f45ad84b711690cee226833a883f2394359828f0526301c15181cd0aea238c2b543cf8772111c1e6436183220d842d943b5824e0ee413b858b088e158c08686b30536344c2ad83cf0af2301c08583cd089a1f142d986a115a2196c29d84210306151c1da825f05ba03844b28140879b1f1435983cc879f049c1dc82770b16111c08686b30ab60f3c226841f0b66199c1b086ab032221bc386886a883f22bc67188a8879f049c13b858b088e043435987c507720f362ad85b306c2064445143618cd62b44131825d01c215146a283e28677239445484810c410ac62a18cce84ef049c2238563021a1acc15883b904c2234c349888f1302064419d890117ca15e4422818304ee2efc20684bd128109de2b1829b1a2603b46858bef04ed0cee24083b9088e156c66b42b1824e158c086829b06760ee42bc82b1180d0cee19d8587021a0d8408c83cf111d0d8609383b9088e158c08686b305360a3c1498bd91a1e301c15181cd19b603842ba874512fe234c4c085110c090cee19d81270ac6)) (q (ReplayFast.packedGroup 6 0xc641f6831b13f6181423485bb0b7e16f42e885f3042e040463889f304ca0af413b47b3933e0df434989fc8f57019c0a3821503762dbc3488c6b04ca0df41bf89f113e627f44ff87a185921c1a356c20d0d591e1e06089f9017e1d123bec3eb13f51dce24483b68d670874060833307121acc24e87728d6717dc2fd86011576040454b826717ea27cc0368afd02b62fe44f480ab13da089435989ee8ee7314457e89e88edf00340d341b98666030402c803313d206e407a89ee8ebf02fc055421780ce085c5874697841e08544f7869713d911de4f8827113d50bce16e8bf083ff0dfc4ff401b803605d44f4847702fa005402c8181065e10640f38b430666267c0bf83ed13f227ec4f3846905e6211a0f3c9ed13d227bc0ff81e70ebd11de4cf818102fe0fb40be8189018202fc4f781ff08ed1d7e0e3881888ef05f44f681e713f627e44f38469133e1a4c23b81c7102d1d1629689ee8e4b14944ff47218292279a38fc27113e11c4657489e88e1f09b44f846fb80ce31d237bc9ed05122792377c0c10d1b028c557442d885a2b122f7c49d0bde1a3236bc3f713f917be00080090bdd1b265a089e28d8307144f446bf93ce051437789e48d7706f456389e88d6f028c292852713f227bc11286888d6705c4356c1e7039d189e68d862715291a762338a5487db0fb41f385568d270fc41fa8ae28c930a64324448b89161fe21fdc3fb0aad044e21e811286bb1a4c51d835d13f11a4e1af835913ed1a3e2cf893c8d1b08740e185c28d071e6c3d080e50f0d19f61c286908c932b040ad828c8917322c3e341eb83d6294c0e189c283d707240de89c483d31e8c3ce81670f0d047e0f48683023e07a434189c883d3071c0e481bd1399047e0e089c6806b02fc01a40f5817e0172078c3b9194d028e5e486fb0142027c008801d003600640788c4f082619ec2d580a300de164c091811e81e303c4008806b00da04dc00c81230d0e103c07a41238b22164c24540f18ade1a3404f80f10d92103c1dc857f1a6a164432440f183d6025c050824b0022006407886c10246006c0cc806b00de07fc35f81e90cf9048e09186b683d7007418980a1012e0064008801b00da30ac2d58c2d052e01640d786871a1a103c16480f516e2305436081930d761a0c4dc81c7137907a60f581e9145d1a360c686fa8d17142454e46838386072c0e48a5e8cfb01ac03789ed13d2079c4f7441993d212544fa40a38146027c038806d0ae205a42bf8591083119d6037806d05320a4203cc07905321424103820903ae030c670802485fb2b9417e83bd0c79047614c811d03ae345a08ec025023a3432339c04116aa0c2a338c5bb009519b63368671096a1e92338c66d0ac21ea2336c4b90ac2130440442e585ca10a41aa466b83ae2b022dcc5b9177d11ee1a2847a85f3057417c465587820f4a073c0230036005414d8d168193158c21c859a810703240a380e6805f00bc04141f983f2091a324c3b9177e0f7c01f8ac28b7300fc1ef45a38aba157c3de43e3888e0f8a0d4c21b0351133e2c484f10b4619bc2678cff0a6616e22d1c6af0d3e14c42d144258b121092323c55d0ccd10562d484150afd188600b8058895f12bc31088530956215a257c4c1096a12bc4274621897212cc4ca45a580521692308c1cb00a51816014804c8c0706fc25845cd836a06c41398ae28b4f2acc59245a5838a012a2b4c0130ad115ee5a38be5050515ae0338065140515a601083088acb051c5a480fa8ab300cc0cc447f8b5211fa114c17d045206ba018c03101e915260e489ba8a8b089c59d8aa68a870d145c044318ae22d8a173c551086210d41738d228a7b0d2c217453b8082100a1d7c369075d077e0ef81d3001d14de0218b36805b0d64016452f80de08a405545118162013a27bc5bf009913ce24484c689a3086c153428f85360a3a266c2991721132626381db19b1131e2838b94874f12941d342b1887a0ac225ec2991351045e21e81168553087c154437182922dea1b7c3710b2a0dba25dc31f00560132258c5fb0b7e012c00281a6829b01940a644ad80620162246c44d0cf9122e0368b82890f041c5734485820e09ea05cc29b00da01bc04f80a116c23462041c0b90105120e2a9854f04f1120614f8b7888eb050409e80cf17f5116e01281151a191166036806f052510862c98140880701c4201441f88be1d0417cc163051d045e08b82f888332d3421944058442089c273440385b600921f0c0070c590f4e172834c879f08bc0d8434f872a0c6219dc43d0792045c19d8d2308690cee21e833b08620d3c08b8ab88227044c21843b78aee09542ab43b58af2191a12ac25504ae00921d3c23103610db62bc83c504ae155a1b5c447077e009407583e086c302041b94341807e03d219ec44317810cee21e842e8603033c09e42f9879210c217ac55d170e13ec54c42f388b211da157c2af16bd090e0888290840b0a8403a824304090b065a3828c8563046421a42778136026415d4261850216020f7c4b910690736221847e831b16a42b884110afd06162b781698b5210642bf4127854a16e45e2410d8d56168a007c00f1002003c40381270aaa04340078169088e06141ff8c9f177e0f7c36880ed05f232820c2c12719ee094c086800f0ab22c9c0e64169824e33dc129824f021a15642c4800f0562) (ReplayFast.packedGroup 6 0x27f4233816b01bb026405282bd057e092c4f740b7802a27ac04f89f9005a086c33240b5813e27e4016801513d6019404689e502b2056c4f1866513e5015604f89f9005a00544f5805500ca000400389e502b2056c4f189f3191e2dd202ac09f13f200b400d801513d6050c0e180550b8500b605b89e68037126c04f89f9002a27ac00d89ad13ce02d4197833513ea27ec24e846913fe0aa404f89f9002a27ac0238143005a037404a862d0cbe18fc1d1835708e2106c22e844f13f90376170801513d6086c10a89f313da056c0b183b2805b027c4fc801513d6011c0a180a513ee0d7416b83a30c86190431f862f0c6618b4016833f042a083c4f484c513da27bc0bb81f703c502d605380990c420c6200dc49b014e006c06e831905b206844fa401b802a27ac10d81a3033e27cc05a801a81bb126c00a89eb036a27ec0e181d1000203720d0c09f13f200544f58047028600ac25d80dd0b7606842e8862d00ca001c4f280fb02b2278a0dac01513d6050c19689f5038606d401589ff0a6e0aa6033806913da14744fb409f813e26b4199809f135a017604c805c83372aec07e416d954e27fa04fc09f020b02bc4f34055843627cc02a80b595f2014a04fc10513ee01a400a89eb038605b44fe80b50286027c4cf819b13fe07444fd82a915f6012c4fa802705b22a8c2ba83e7093e32842ab42a980d200544f581430b7616f42ed846313e6057c0ad89e313ca2fd462541d1802a27ac0e1816d13fa0ca402985bb0b7a1744231805513e5041600a89eb038602d40a1810506360cac4fa802b036a27fc06e8215041e27b44f784e106262a2206ec01513d6011c0a18aed00ca27940ac815b01b906d60e1821d0bdd0416170801513d6070c0b680a717aa2af424d810513ea00ac191804f0b76177458689ed036a2b1408d8ba0836b122427084a8820b029c04c8104816b00544f581c3014e0264045816d13fa0e044fb80b506360c8c4fa810586ce0eb205ac10513fe022c05a85bb00a505b600a89eb028605840b189e318d627ca082c08b012600544f58143070a27f40b0816301bb1b244f940cb96ce0d5205ac5d10bfe022c00a89eb0286032c4f980b513fa058463589e28197057c0ad89e713c62fd407e40b58116024c00a89eb0286029c225838113ee0b84364815917420ecc26289ed02e6074202fc0b513cd01560a1815f02b6171c4f1401b82be056c06589e2802b005400d89ad0e3e06d200dc01b002a279c057815f13e6017c04c80a5009616ec2e085ff0b6a01540d7822902da05d44f689e90482114c59a89ee80ab1c7c00a401b802a029404f899f005200ac4f489f502ea06c40d7857704ea0414179401580be278c00a89ff0036015406e89e6803700544ff805f014e006c1da40898e1e27ca02ac9e300be050c4d689e7015e02244fd8101157616fc1948052802b0e9c04c801500aa279c4f18089055227ea044c9ad00be02bc2a289ff074e05d44f48029009616ec2e8808902860f822e3cbf5152d15164d680af00be050c07c80dd0a8a00040018029020627a410980890ce227ba2a2c05f01ba02bc0a185450096001c60445458086017c0a180af01ba2ac457689e5043e056c4f943b58f7e1ee20dac099014a316a02fc1b500be0ed20dac0a5035e00540da8099076a016425283330f7a27fa1f0ca9702b62fd202fc05f035a1efc4f781c70ab227a202fc099014a017c0d843b5935a02940e489e913e22ba4138826d13c602244f342a9935a050c0ba89e90052086415489f302be056c4f389e317ea02bc35242a993ce05f44f682a3135a05d410c89e9005202bc02585bf0b8217cc2da824113de0aa44fe81610112278a154c14308ca05ac25282bd0a8908660e489e881f30e141f589fc81bb099404c80a5035e08a40ba89ed13d2019c10c80dd0cfa017c4d640dd84ca02940d780a700360222065cb0513c9022604489ff014e0294252852081131ee44d680af019627940ae89fd070a02240a180a5013e010c4cf80f9039227a44f8817515d219fc132827304d612842ab80dd05e627d457d8c0b07c216ea07cc9fd070a03e41328b1f13d21a440b2c22900ce27b207cc9f313fa02bc0a18b0b05a60aa2065c0f9021605944cf86930196022405289ad0b8e0dfc1c189f913ee1f3c1708143014a028c4d6899f15d2099460589f500822a8c201825509420ed22e3c0cb00ca050c05285c6811302944d680890432087c10989ed13e627bc0be815f02b6278c4f286710f9f27a401481c916662ac2338c2b9163d066e021821d093a066c31680050ce119f60b189e70cfa27f20bfc21913fe08344f784a502fd1f2e108821f13de27fc061838d16851f1e11489ec8f7f088c0d887bf13f2129439247bf817e2c4219bc3330c420cda3dec52513f11ee629389ee8f6f0ccc4fc47b38a5a27e23d5cb5902011b5e18d832306320b644fa466582a6011413384ed161e040c2fc800d035513b600380090cc911564ff80a901360dfc1c2838313f227f44fb831506261b5c24484ed08aa0ec236bc313158a115455546058a4e27fa1f6c0c313f20df436b417f817e26b44f380c313f202b404d87ab13d605fc3d981b083032be4596417f815a02fc4d680c313f2279c3d589eb013606c405680bf135a030c4fc89e70f5627ac0bf81810046051c021809d133e)))) (q (q (q (ReplayFast.packedGroup 6 0x1402389e30032005404a89ef16ba030c4f98b4304ce27aa04ac02100360c6401689f9066626b402389e300be0364027402d808e278c06c80210036011c04a89ad005a0c6418d89e30112031c54b804f01662aec4fb85bf01be014c065c1c313d5025629289ff015e1d12027c02100360c6418d804713c602240638a9715fe2aec00084f68037011c4f18089018e0de41ca838f071227f44fb89f902aa01a40168afe800b011c4f18089018e00141bc8395071e0e244fe89f713f20554034802d02050016009804f000a27e400d8c9b1359006e00d89ef0042013c1e28319008e278c063809507d627f40aa80fb1576017c24d804713c602244cf860313d6074425280db13fe27941c2814c812b006c4f7805f13f6035c55d85bf0652184200dc00513f2008402783190032005406580c30d12027c5a38454800b008402783190936022401680ff13fa0fac4fd801b135a053c06b832513de175c55d809515ee16fc4f5804d000a06aa0a7c0ff13fa0fac4fd80d715760c942df814481ff00b4010804f0632126c1e2804713c60224063899f02aa0df4081806509da27944f580db03a1013e18d80d7157616fc07f89ad009e27ac04a89ef028b017c308414386562bec4fa40df808e007c4cf837f06fa27fc4fe81b70372095c21682e501bd025600f80150196088c04a404f81fe26b406b8abb0b7e175c57b831b0112050c02789ef0116032a07fc33313f214b44f780cb015e07fa027c31b0112070c07f804e828706fc05a80ff800a069206cc14713cd035e02389e3018e03fa065c04713c6031c06582270446089411089ff13d627cc4f6849d08fa175462240cb808e278c04480c70032005405586890ebe02b44fc89ad13ce051c07d8103157600042df8142812b05840da89fe808f02240638021133e035406b80d913ca019404a80cb028a27fc113823113de27ac02f804707ee27f40c089f713460e042e24145812a149c4f780d5044a088406b8294821f0ca44fd40cb81aa0b5c4f2409593ce0cbc4ff81e701aa27940a282a902a227dc19789ff003200540a780ab015a06844f5804700ca02240638021012a172c2f08661021e144c26280ca85530cbc4ff81a1093a27aa087c0d513ca051419789ff0a1e06844f5804701aa27940328089003200540a780ab015a02542f0815113ee0aa406c80d7018e00844cf86fb13da043c20d835509c60fea0a8c32f13fe0e0c00c8015029e02ac05681a113d6011c06a89e500ca035c04480c7159227f40a885c513450cbe0a78521133e035c06c84a285af05144f342a9803206844f5814f0439078e13789f0829f078c0a74105820a26b20f1c02d02ad053e0a789f303c627c413786be83c70e3c06a89e500ca02241bc81a113d6011c04a85e1018e27dc4d1839513f9053e0a78397029e036406b899f0946078a10ec0150382070c4f7875f1359078e290814e830306041fd414f803200540a780ad005a02ac0abc38913f1053e4ff80d513ca053c0d089eb008e019404481e303ce025432f80d513ca053c0108019002a0fdc1f789fd13f6167c0ab8451083610744fc89f716e60e9423841e38aea035415180d901ae007c4cf85570912078c14a41e781ae03541c28ac913f9078e62981e283431c7c0d041d18942129c2ab41b9803e06dc26e836c8343007c0d740898342082c00f81af034206e44ff821f011106e60d0820b003e06d625281b08343082c4f5821d13fe06d428f89eb042a27b410d89f30512008400c8013194208744ff801f133e137c0d089fd078a320c1fc80de834327ac10a89ed043a27fc27089f7043627cc14489e513ce06844fc8093011e031c233841d134631ec2f141b593d608741cb89fe834308744ff8015071a1a5a0c0c39309ba2e820b6c52d13de0e3c292816c82c30dfc1c189f9167a27da022c1530b7a0114016821713da16ec003862d043627ac2528c0c82bf054c086818102b300b40a1c327009904360a98045005a0004001802901f627a42d8867f094a27fc06ec37f043e2c3a05bc72113e502d60df8510815f0e5c00a822701461d7a04fc227162501764f380af0099015630289ee8037006c17082d913ea01544fc836f06ba0c743ef405580360304310401b872a0d3c00d89eb094a27fc292805513f1015e00a820b042602d202ac0a3002a030402b8afd0a5e2d0c20c81e68037027c00d89f9072a279c00a80a300aa0174105820f016b1d7c4f7405d869e126c1fb89e3028e01744f9802d0df6053437b409f803627e44f383f713c6051c1f5834f0936024c1bf89ff00aa01744f987ab04ca1c1c4f882cb0d0e0a0a02ec267191206a202ac1bd038227a455489ee8037279c1ca83f713c6051c1a7849b002a030400d89ff0dde27cc05182670156040411685d713da2bdc622401b93ce278c0a381b90d65005600d89ad002a0c6c02e401b802a027c19389f8802b027c4fc801b06fa27f43be801513d6027c4fc801b06fa27f40b189f302c2278c13389e702ba2fd4016846901ba159200dc09f13f200b400a89eb0286268400d89e7016a02dc4f9815f02b6058c4f18bf513fa119c02a89fb15fe2a5c10e85d90c8a194431183a30812101c22884fb0c8e159c086405580aa26b419a805c816f027c4fc802d003602d44f3801513d6011c0a1821b012a17cc05b89e302c2) (ReplayFast.packedGroup 6 0x5240d4821b01ba126c31689ff0a460dec27089f6812b02244f5805504ca017430e89e7055a27cc0a484d080ab022c0298057135a01544f580b10aea025202ac0530116279c1fb89fd0296030c4fc837d07de27ec2348057135a0c944a3805d015a010c02a80b3062620c44768743015d02ce42489050da602be0ce862c80ab014c04589e7018627e41f789fb08d20fdc4a389fd00ba02b402b89ad0086126c0b689f700aa067c0d18828812b014c04d899f07e6313202ec0530116015c4d6899f012a27ac058857500ba27ec1f48ae31646025423b405d80a6015c4d6808b012a27ac05885750b76030c4fc80ad012e00144cf832500ba12ec4f489f5163e05d413a82f2812b16ec02b89ad0386017e029808b018627e4056805700be26b2045c3ef13f6015c4d6832900ae26b44f7808913d602542f883f713fa0fbc4fd89ef00a602b44f3814b08ca05ac4f882bd057e27cc13782768113001400a871f0211017e1f78b4f13f5014e029808913f1014e0458053015e27ac1078057135a06fc02f8043002a0e2405980a3015608b44f68067016a2c3c37d85bd09362df455189f4816b02cc1c48015014602ac11980b68117014c05789eb041e015c4d681bf00be00541bc80b5011627cc5fc89ed019627e406b80d913fe2a8c4fa802b009616ec2ee849d1619032e06589fd00a602bc4f5820f00be015c4d681bf016a022c4f9837f06f627fc4fb8071155d036600a80d713fe0e0c4fb860f06f2014c05789eb041e017c02b89ad037e02d404589f317f2115206bc0cb13fa014c05789eb041e017c02b89ad037e02d4045868d13e5032e02980af13d6083c02f8057135a06fc05a808b13e600541be8385070227e44ff89f70466183a05ac057135a014c05789eb037e001400a899f021209941f983ef07ee27ec4fe837d070a0e044fc89ff13ee028c170860f065208b44f68aef0bba16ec05a8b7d004e27d412a8ccb154500b601689fc815f02bc11880b393fe149c02940af811227e400a8389014602aa044c053046a1d12029c9ef00ae26b40518053093602244f580b30446015c4d680cb02ad022602980a3002a127405789fe80a7028c02b89ad000a00544cf80d700a6070c0e4808913d627a44f88b43163e05d413985f504d60bcc4fa832313ea27cc4ff8395071e0e2418889fd06de0d74347405381ae27fc0518057135a005406d89eb01b22d1c05589ed020a08940338b0d13e617e42ee85bb00a6015c4d6832913f60fac07c846313f9036e06d80a3002a0c5c5a140db8146015c4d6801501b627ac1118689019627e206fcae30361036e06b89ff00ae005406c8b4713da041458685dd0b76015c4d686d700ae014c4d640d98146005405486890f79035e0518015015f089c2e4408980ae26b40e181c913d619fc4f4405780ae27fc05789ef011203043d9408980ae27fc05789ef072e028c4f380150156082c118822d046627ac4f689f3038205cc044849b034e17e4306824113d214b43db8afc8113015c4ff80af13de02243d9405780ae126c3de808981820cda02bc05707121ef202bc057011227bc0e081c713d627a405fc1750ab1022602b80a3002a02fc5a186bb13d5015e051801500ae27ac29389ef017e2d0a02bc9e7002a015c0a486b713e5015e3dc80a300ae005405f8b470ebe27b41128b0d13e617ec30f80d704ce02244f140d7961a17ec30f82a7057a2c342fb860102e6073c0f282468197032c1cb8724819702c400a8c3a818f00541ca80c7044602c461d40c787d627ec192899f13de0fdc34989e3028a16ec2e881b303620994117810102a627ca059c015168602c664880c313f2027e4f8826504e209b44f1815f13e50176014805c812b06fc02f8b068117278c0a986c88113001400a810907ee099415589fc8037088c00d405582963012028c0a3002a1a243dc404f805a27f41c089f7135a013c19883ab06ce27d4191879e809f279c4fd84650f45011e061809e805b028c00a802d044e0e2a016c9e7135a27bc02389eb13ce26b4016899f094a1a4c0d84047805a022c04880930d0231f44f8826513e61c1c15e82cb008e2fd44f2804f08c205ac55085f30936180a027c091191a106c2ef80fc808f0de400a80ab133e0a1c0238c8d07e20fd421384a30aae30e426b8522808f1204550842b094500b6118823313d631f44f9401b8e1e06ba002c04713c6036402389e3000a01444f589f104ce27cc02789ad005a006c24d82650112005402a809513de0b2415d4095808e278c02789ad0036126c04480c700be06fc59784b080ab089411589ef13da017c0df86fa80a3006c0028265003e12945918054809f006c189801300b500b6027802d13e5013e00d800504ca011c4f1801f04ce27ac252822908aa06ba016c02d135a0de400d8019002a1e1c0558bf904661152016c02d06f200141328019003e0054027809b0396070c4f78b4313d5013e0d780ca805b00b404580910036126c02389e30112031c0298a97157612c44f584a513fe03e4087402d8122011c4f180c70d45006e02389e3018e008400d8319005a27e419989ad009e02440458a9715f2050a027c02100360c6401689f9066626b419589f50056011c18d89e3018e006400a809513fa055454b804f157602b405885bf015627bc02882230195025601689f90036)) (q (ReplayFast.packedGroup 6 0x151c5e7417d98ae11242cb83768287050c25f81ef106505de0318069140905d6214839107a505ce28684ce82e3155c0b6c3c9078e00920b5c437179905960168393098d058614c81db157d057e2af80e518f103de03780f682b3158c5b2415799422f620aac24714f1054e06183b082a303fc12f414f976e2e2a0a6c0810a1218f20a4cc19182d051e1c9834c828b115c23c4143896a20ca062c0e519e20312095c7f70f2a03943e24127824e295c2938a5c824f14b42928a588227154c05640df89f6037a087c4f909e2201a06fc4f90fd9024e04980de80a3095c02840f18ac603c207ec01f01f903562d680d4821b01ac5a2401d870e0eba008c01d00210426031856a820b161c66341038722107a080c29b08b503fe2ae861681fb004c19d40fb8a0218da05cc50103e5004600880b881f300f456d4095881e025206fc68b001d037609c81f481b714a416240d9882e2f6a025c5ad08860a7c5f0804a81af11d410440d5888611e2065c509173d031e27e85b2818b039409540b788ba044a05ac5610ae219542ab40b3888a0f7a058c03f16ad02be0f08186815b09e413d822f01bd027e2ae8bac812b0ee45df83df007e0b6418440938a0a2a6a048c587024d023e2868c32811727741ad89da81130e1c1a64037827a00dc09d405f81a614d202ec50518c900ce019805a80af141c0ed80558532081a029c55f153d01466598be5055a0354606827c809f16441bb404d8042005c077404b8b5a0a7c167404583da166412e40438c2633f2016c50703b613aa015c34516d100a62828509001d009e2c5855d1195006e2848360802b1644210400d82b604da004c03b0805001628c8521072613aa001c00904ca00344f5805513c6000c0298005163e27a40bf87c680130024002c00513dd002600689eb000601544f18053002a27cc00489ed02fe27a40ba801a801300544f9800d13d6002402a89e300ae26b402980ad02fa0a244f28ab1004e00a44f481f70325005602980c313f200344f5800900aa278c02b89ad0006024c04780ad043e04344ff804b0b760114634400d93e2014c001820f13de086c4f982c904ee01544f18057135a014c056800d13d22cc42dd85d10006023c63f400d8006086c4f9820f13de0b2410a80af13d900260018057135a00244f5820f043608540dd89ef13e627b44f489f1059202ba004c0030126014c04b8057135a005402e89f304221f2c4f789f9013e0032002c003042227cc10689ed042627fc10789eb0e1e2a12001c00300be27bc02b89ad037e010c4f54003800a015c02f8053018a00ac4fb89e700aa278c04d89ad001227ac00185bb0ba2177401683a900a2013c4ff402d97aa126c3b780fc805701544f1805707060e04016400393ce00244f5805513c6015c4d6805f00a603144f780ad009600ac00189f51546126c0cd860280130024029809b0e22015c4d6805f13de014c05685a50b7617fc044804d13d9022602f89ef00122a14302404380be27bc0028057135a010c360405f80120014048805513c6014c056809d0136025c02b89ad002a030c0b089f913fe0df402f89fd13d627c43d089f3043a31aa004c005012201544f18053015a027404d809700ae26b4132800913d608742fe400984ca024402a89e300a602b402b89ad001227a402f89f9018627bc62c85a480bf015c4d6837d06fe27f44ff84a5018d0026029809b02ea06c400489ef094a1812016c02d13fd010e0ba80530136015c4d681b10012072c4f7400980a6026c00a8161094a27fa002c005008627ac004805d8e1e015c4d68aeb043101360b886ac80870134004c005001201544f1805313ce051c0568057135a010c63b404d80a6027404d80970439002603380650ded001602a89e300a602b402b89ad13e6054c002805d13d5001600489ef000a27cc006c057135a2c7c4f4802900a601544f180c313f2054c0568043045227b410b85bd02b100260028057135a00240e281bf011227a40ba89ea8013014c0568057135a010c02a89e313e6054c0048b0f0bf216c402689eb04ce022c006847c809b001402b89ad009a00a44f4817500a6026c0d7404d80aa278c4f9815300ae26b40218053015a0024576402b80ae26b4015805e801300144f9805513c6014c04d8067000200244f6804d13d205dc044805f0b7617740458ae913d5022e13381a48113014c04d8057135a06fc0d789ea80bf014c0568057009626b2026c00500aa278c4f98057135a071402689eb04ce1bb2026c165000b01544f189f302a6014c0568057135a0014132805f13d6022c0338069000e27b44fb817d009a27d429d89e9011227e406189ef01f62be42d2404d8116001c000826500aa278c0a98053015a015c4d6809513de030c4fc831f1812013204ac08b000e099402a89e302a6279c07d85d705a62dfa045c2650112014c0568057135a010c4fc80c313ce0dc44f7408980ae014c1cd80c500ae027c4d6405f80aa278c4f9815300a602b402b89ad00bb070c6354055811227ac02a808b00ba014c4f380ad00ae26b402189f104de27cc0a4821b0c5a019c4f6805f057a0252045c05307da022a02fc08913d6015c4d6805f037627a404580af83ee091a02fc08913d60154132805d0bba014c04589e7018627e40568057135a010c02f86b915de16f44f681e313e6) (ReplayFast.packedGroup 6 0x4c00c801f06da02b4164827280bf158c0838579003e0c3c1e2831304ae0db415c805f02c6086c33d8593169a138c149405f8ac60db42bc8107078a0c4c00f825704fa09cc02dc3a7024d013658e8021045615a4058801300b6158c0838579088a01340108019003e017c1e2825703a209f40b18097044a0b1a04bc1070af2095c2b183c5088a01340e8827d0026016c158801900421dcc16382a30d120b24142847f034a025c3cf82b503ea12dc423881305be20ba0d2c1a503d50ac61e2825703a20ac2017c05d023200ba18ec31505050c6e25984b910090abe15789af0386282a157c1c9055d0c5e0de8548862b16ac343431189721f32180cb1d17f50ad62ad82b485d708f43eb42e594d206f453842c7823e07c2161c2e50fa509a625c81f084970a840d0424185d608fa106c20d05f9010e27e8042847f07c425c87e4841b063c0f8c7a5096e12ac0f8879e820b161c33386ab0c4a16cc30d82a505960b0c11f810483e30c4c3d341dd83ae0774125820c8293052451241ef854207ba059c4470165044e2a7854b022505be27e81f08297122412040c78abe031c0c58c94820b094426d870d020a09a41c2814b02dd0b062af84fd0d410ade16382b6815702ac16042ff81522cac0618b6d168e333210dc2850435032e22080ca85fb1e6c25c87c081ff039407f42af837a26c20eec1dd19990ab615682ae835f06bc27942f982160a8c62a42f388822f02167c961097220f2021c55f00850abe3da87c103161e92124c5970b1e0abc12482ce85db18c42e742e58fe2059c3c642d78ab62f720bfc11903b605fa109c4f1042505fe0bf836281ff157407f40f78a120e9407b821484730e9400d40dd89fa08e467e818b01b90b2e2c38cc484eb0b2c13a42d381da0efa165cc2b0626050a13acc2b095d01462bc8050846309d411842bb850215cc14242738a9e154c1398482809f163c02741a58972084203bc2bb0281017603b805c82372ef42a9802c80ef0a6c21e8505068a069423d811b0a9a15442378076858f08e411e87b0815302a459d42c598920d3215ec6a705770c0401842b984ae2b4a15bc79904761e7212ac39108bd035e15080d6815b15e412a80ad00490ac62bc82b0856b157c4114005880a0012133c26707550ab61568799031e1eb2158c25709090abe2c7859705a9060622380ed03020f8a059c0b306d60c0c07683e4855b06446a042ab835e2fda154c1d701cd07be03d81ee854f0c2c1158498852b112403e8c2281ef112403e8c1e80ef141455684e516d201dc07b427b81020a8428284490352064c5f1813d03aa07645b680cf04960dcc623837680bb0a6c0d2855100b905b621e811702d9030618a8ca080b3030402c427981da126213bc119190e0d0431e40c181822b820d2c34505610176224834500ba11ec08c811b034909d60118c30834f0814157402b868a00b40d38551005502be12c80ae849b0bc41ea421781ca098c24b8b8882a313fc0a8420f8b0e16ca0f1c7ed0fe60bac3f241ab841e06aa0d1c561049902be24880ae81670ef40594017802e078a03cc44500f105b610b816c805700ac0d1427383ce09f2118c02d02ca0d3210bc06d00e210ca0ffc29f18b902b608380ac8227154408941ef888e03b40a0404d87722efc2dc804d03dd07ee223836b004a0f6c0ff40dd81ba1852050c4fb09fa21d204bc4f1042d01ae037806b012e0284511414d807207ea066c4490299017e012805f019a0ff2117c22f0461056e146815b052506ae3f081ab0fc90906248824084e313f427c87b484df0ddc133cca506e90906303824100de08b212ec119087a0f1c1a58434849b0f0c5d142418a32181c26f84d7014209020f6c1ed0fb10906247822d15721482017c02f027908d627e84fb09f221da118c7df073e1f8a117c3a1073a1faa002c22d154e00142478ab8845b139c27480710c0d08ae01f830a843f0e240a9421d93c2277c26589d284330864193831d13ad086e1e7827a843327641918a7a842f13e442842158e76100c00d42118f22328c3eb40d981b208420cfcc25033d05ae208816a839b16b40e641f787b207da0d3c299034d03f601080fc82ef01940bb42138b1216da03cc09700f1084622282fc823b19d408e420f85de0bb43f4420d8b1e164c10041fb83f609320fac58703e9046e08d820d0866155417c420d823610d2105c32d07f9054612880e505e205420ffc2a1022a04ea0acc50902b107de069834083eb162442d41f3858e2d420f7c0ef0af2121a0f6c79302ce200a0f3c2230b9902de1e080b681570adc15c80aa83c70d4c17f807f0c7906fe25a81be839f0ad405541bf89821e920ddc299099106e616484bc836f102c63941b5887e2e720d9c2a10102112409e404b8252012c06a41af8a2a145c055408b811626dc1ac835f136906a615081a883570bc43ef41a98a120204103417f853205fa0d3c1db19b200b2015c02b0512150a0d2c399169900ae2828345005613a42448aa083472ee42a8843b068a00ac144843282db05b429e80248343141c2cd419f86c62ecc0eb816c81670bec05940478a0e05840ed802d09d2154c32480468117022c4d9419d88722f1a0cdc29b18dd064e15080810a1208220c3c3db0681060601f8d1e82ff076c5de82910aa6094c0b186a9098d03fe07f825f0a82))) (q (q (ReplayFast.packedGroup 6 0xa4c0f084e3006e05c2013c7190b160194034873f00370b0432d8bb080330884122401789aa14cc2c6400d8d3a29d2004c36917a5001602880050012003400c8255002d0066150800d089200a4032806300ce02640538111140604fc0ed8355190e0b6c06c801e802f00240d980090ac2024c0028121010e001c0318067002e0a2450b8a0f0a3615f45038a01159e285200bc2a9022a00140288009001a112401480190136077c0d48c2f0a760664113801f0376005a00cc115000a014400485610126006439d8215007e005200cc061022a03dc006844906ce02b40b082e101990036014806100d2018c0338373142205dc02381d302220a2458a8239143628845528a1f0b3e1d1c25b877e8013002400c8051000a158403180670036009c006803d0212285c143805506a20b140b0857317e50156002806300ce0e1c5098a0708ce1b3201ec289026d009e00280510012048c02b81bb188608c200dc06500c6019c698874103b6280a004c00500c6006402882a100ca01a40338a1102ee0a240ed8a1b001205045048447003600f436586c50d8e1b5427a8026807b0194034806300ce167c510838d143a119c3a68763016a1dc2004c00500c601a40bb806714220a2450d811103b60144004401980a20014034806300ce006450881770512076c0888a1b007a0026031806900ce284459c845f1442287c2cf8008807b00140bb813300d2018c0338a110512075c1458061007a040407680850152035a01ec2e30345006602880050032048c02b8347007a015200cc35100ae00645924051800a0a8421e8119027900b604b8bc2803b18e464c401b99260194034876b0eaa1d842ae8b870ca61a6427f877e800b020401680050013019403487770ed61d545e1801b0c6a2e4c3b04005854200140168c9300ea01ec040806500d2019c00e874d0ec613ec00481270ee10026040874d00ea01ec1508121010e0004030806500ce2ef4283811b0032076c2a9825304b600243b6822d0522291c0b2872d05fa0bc41198b6b148630040418a40803b0184032806700a22ef4283811b03b6096c00e822d14920a445578a4308ce292a028c069022e1d2c4d38750805b0014016807b010210f4030817f033e03f4173844b00a20f1c66181070e6a1cf404a873e820f041c3aa84fb0f061c9c5e185890abe1a6a083c06900ce041c3a887290ada0a945ff41079786025431a8c370e5d00b621e800500f6020403480670e721ddc016817f033e0b9c3b881750a1a134c661866f0e5a1abc26d402d80c210d41e483c700a1001608c8005020e163c03d81150226052c016411380ca01a403381130ee21ddc3b1812789a619dc32d8b8700360b3a089c08100ca01a403181130036045c3b5876117522e3c5c34117822e02543b3411780ca01a45d886590c722f0a05ac4f5084900160408127000a041c3a0858f00f6020409a811702da0d240a58179016904d60408470800b041c2c78061026a01d403d808102fe044408a81db097a06bc00c814b000904d604081278232048e1708352822701a43aa8751134e04643a54107826a0a842b080850b3502c614d80b081f7018c03380f982de13f454740f1827205ba058c085067901b603680b101df104418a40c182ca141c0ed81a681631be425c877a80db01b4058878500da1b3405887230ed201940348bb1089a195c32d8ad10d6203043c082750e6215b424685a10546142c0dd871319fa1be2060c0690eb102c618a86cb0162103c36340b185fa01a4032831507fe0f445d785ab0ac2039435a8093016101b603685ab0ac2030404281ff0d69030614b85ab010a2f7c064843b05fa1b1c18a83ff00ca018c0728b9b0bce192c1eb80b18826090436240978c76304a04ac06900c6019c5d48bb509a501b639187850b0e157c04a8713012e1634305806c812f13f438940958abe1e1404a86391932025c3a984ff0ef5025e01584f10f0102562af87850eea161c034806300ce2ea43a9802b172e1e02036c06300ce03ec3bd405b83161bca026c2b3039d007e04082670e75006e6808447101a0ee416c80eb0532006c0c0806b0246014200dc4470772158c036809501da03ac098801b0ae2340416c806b004a03e42c7804c8037006c036809501da03ac1e680f100da03b4060401b812a016c61a801b003e016c058823e803f06dc04b80950262111c02d8299075602b461781590512007a058c01b012e0862056c0c307561424133401b812a03b402d8bd505b22a8c00d8308812f0084141409587720f8c16c8be307720f8c02d81ef061101ae14c8159012a016e189805a80bf2ca4104405b895e10340108315004715c414085848033008c283849100310156283819902f600660ec801880a30094650866a8043014401084ae80a30c4c0108142809b060c02a40218af2103c010858f0afd008614c80210ac60ee42bc880d0b4e013420785b904a6004c16e831500d60dac0c1859b0402015405d81dc8027004c0774021881e15e4010404d881e15e467780218b2215fa00fc2cd0b5d0066273814709d5004e0268313002606342574013802601341898051042212ac0f64013809a041c2bc832b061e0f14189820b019e03cc2b183dd00be0db408385790026095c00f84930226006402d827c8033058c0f984d91699004e1e281070042) (ReplayFast.packedGroup 6 0x2ec0fe824880cb2a0420e8a5080af019402b4071864208fa037c323047d01b6194823e80d7100411f4069898608fa00dc1190035019e21e801a80cb0f0400d401f96b6007a009c03f0025018e1298459015501862b8858080bb0a9c1824051829e0be416f402b9372070c516400386be000a00bc489002e026c05281d50555007e22281930a120a640d481d70166014439d802b0186007a028c2fb00a1016e224811504ed015e217801a80ab020414c850900be082414a8b1d0429014618181fa808f19b412540458cda024a01ec66d03a100e633683b6806f19b40f3402f8cda169a016c66d0d1500ae3368472805319b42cd40278876006e00d81f0804b0bbc11f401d8cda032a00dc4b90ff5006656c8be28003157c0488000802f01bc0388b68801b2ad42a3809e800300040824007837e001a005c1bf0255001e00388088013076c24481af0182090a003c4b90f5100160678186800306fc03686c3000a000435e40058d72001c00282fc800f062c17e40058abe08ec0318067008a150407d400180020014032806900c6002c3b586e7000e1d845c3865d0bda0022003c6d9000e002c3bb85a90019002e00386cd002e0004649800b0eca0a6400085070db216a42b081a105e610fc3a5801b0ead002e00b86d90b52002c0008c930ac201940348019003a0a640d0843f05ea1d6a00ec01b0532068421f86c68033007432e85ed0532141c36c806500c60bcc00c8b9b0e3500760328069170e0a6400cc5070db216a42b081a105e610fc3a440178db216a40008c9300ca01a403380170cee196c00c801d09e2109200ec00100d2019c5cc8764802f1b642d4800100d2019c00b84d3003301940348767170e108c3ae844b0369005e03480670ca6134c16b8778801b10fc0354007800a1ad436d806500d2001c09685e50ca62ec42f680011926005c3b2400780da1b0a000c0010e4e006400086d900da1cfc00385a90eee04b40b385eb0c521a5437e400780020a64036873f003201940038777025a059c00685e70ec22b4432580c5042e1dfa003c299000e1b6200cc001000a1b9a006c085019100265cd872680030004015801900da00242c38735178613ec31c800c803701a403184ff05e22f2c5eb40198012002c09685e90c7217b4000858700d2018c5d4801700561d3a00bc55b1901002e00286b48013000428385870db2001414c802b00121d343b684ff0dc2156c032806900c61a7c2c686390bda0d9409782e905e203840ce82ce801310dc5e040018db2001414c80090032005c0008771000f10dc0428bc08003161c002806900ce134c33c86770cde17b431d86c500021b8c25c86dc800313c4005800700020194034806300ce0d945eb8ba7061a2e64097839d05ee0bb407440178b0e006c2788095002e1b7a00dc6e50ea204b45c28bc2802f01a4033812d0bd217b4337801680330024036873d0e6a01b436c809502d61ce2004c58700da01a403380090e7a13c4269866f001b0c3438c400987820a6400485390a621b6421d85091782161c034806718c60032004c00908961b6421d82990a122f04002806900ce007404784d280131b6421d8005053214245e0864d085e006400d8009003b1b943b88167025a17942f685eb151619a431485a101b611b200dc43b05321b642848bc10b0e019c2988539001a1434109400d800a1b943b8812d0bda003200cc43b000a0a6436c8509178201a400c859d02e61b943b8816715ba04b200cc43b085e193400486d4801b163427c877880130d0c36c843b053214245e0806900ce13c42698bff0cc60a8c08e80090b0e168c34c400980fe142421d80d919920c0c03c826e800b1b6403680b100120074002800d0eee1c2c39682fd054a094431386f2801b001400e801900120034649801a801b1c24395871d001a094431386f08037018c033801b004a1c54393855f01f1006e03280690e661c0400d8716804b0a94032806917622c6c246400d8e560a943b54009801a111c4068005001e00240f08025032e077c00e806900c6009c0bb82891436282415f82471431009e070806500d204c412285d3149a270452281c500590096002800f0012078403084e319860b4c006c0050032324c13885a300ce1af415682b71521002600281950536094c1468005003200241368293022a15cc007856100c202bc0068607004a312404284ea801b0a6c129828d000a0064004826d00c6019c00682ad141900361328087011a01a403385d300fa11c453789d116de2992004c253053615cc2b0806900c6019c5398a0f1892040c53b802714c6002403e8089001900260338a6300d229cc0318a0f00120036006870b00b60bf2013c06700d229cc0318a0f0072002400686cc80330464002800f05361584013857304a6066c014829304da07846308197005e1ae4031811f00320aba017c43d001e0a6c017402d80c6019c37486eb01721bd2013c005001e017400e8061006e009c16787770e161cb42ae80a104760b2a013c0270e2a1bfc38285870abe00b201bc11904ba0a6c1dd8181016e055a013c06900c6019c01384fd02de182431d8ba90eaa1c6c2af8c98804f018c03380f0803b001400787030e72009c39b805d0e6a140c38c855f0e7e00745e140278e72001401387028053094c14d806100ca01a421e8119149e)) (q (ReplayFast.packedGroup 6 0x13c4004003801e004c17e800b01ca003407985a303e2001c25c87b5101600dc00486d10b0e000c02e8a2719f601a418d8067021e14ac00b83a50029002e00581f0801b004c17e80df0032003401a878900021e5a006c00f01be168c17e800d01fd006600780df0026168c17e804103e2001c00580e501fe012c25c804f101600dc40087b50b0e0142006c0e5001a0f2c00c8587041e300432587cd049a1f2200cc7d1101605443f7400d801a14fc2a08c1a8023340c02f400b89721e42002c0270009000e00580f300320014033806f0056009c0f882fd003a037c07f84b9053201d403187ed002202ec0014019801603cc4d2801903e20bf400e80df02be03fc106804b009212cc402401d8086007200cc0f3032a0ab4517400785fa079401181f1000e08dc079802b134a031a003c02303e20bf40178587018d00160358045000e01b400f806b000a00ac01280190e750016003800500da007c0148055045d001e036801f0756087c22480290a12020400380d6806307c4016c4b9006d007e007801e80530654156807314cd00961178004803f01b400f8023987a12e4341401f81e628a402c84b900b900560f8806903e2003c008801501e6174c14d802900ed005600f8011002a273c0de83011395007e008801f1612026c00780311a5e034c068803d0361007e0088015001e008c00f803b04462c0c0128229009a163c2c9802b00e2081a012c01f04462c0c4e581ad01e60ab41d38071004a00a62c88032804b00141358b03139600e44ee8339092a0094150802d008e00a46548057011608744a9401f844634bc0d84007803e001a004c00905d501d600482fe80e7002415b407180122d2a037c009015101ae342800680cf00245954061801209ea02ec0090421016600481e880af00240fc404f82d2001a026c00700120982024c185000d01162098006808716a400340418ae6001a01fc571000d00ee2b78006806f00243eb403580121e2a017c0090fb900ae0048246804b15f400340239606272c0e389d4802b0044024801503e2008c0048007000a0aec180802f082e07dc19c4023804a070c5304015800e00ac0248011000a00d41118015006e06c40fb8d2f082e0ce200ac01100460014024800704d6005401cc1f7007900d60f881c9160629a2019c67b000d00ae0e581f0802b104c19c4011800e0024008800503e200cc51a82bb02d228ac33d8b2b0152091c25c8211002a2f8c57a810d029a00aa019c1c10396071c51989bf017e28c2008c011146a00cc51c806f01ea26fa019c011146a00d44df803b008228c40e481f0802300fc00480431462011451c804105b2028c0028203093e00cc00883e700720a02022c06f006626fa021c1c703e100fe2938a3e80770b64007830a804f0024140401b84a60a3c0858c0f003500960de81c9038e273c58b82e4804700241408005800e10c40038023000a003c01289d90d4e160c2c88593057a0052012c007000a003c0118a7f00e229ec16c85830b260172011c00914b6001453f82fd00da003c07982c3146e01ac3c74005800e1b3c0048a5b001e001451b80230586009c0128a7a804f003c00481f105fa19cc108818f14d5008e013800f000a008c00a803e80470014013800f00760c1c5f18022807f008c0168304804f003c0028a7b004e01bc4ec40278d4e05f40254005801e001c07980050ade16042c78ad914f601bc02589d9009e01f402c4005800e0fac5ea8027013a15c4256858113b21644037805714f6001402640278632003c643402380120adc0aa40098012004e007800b84d21fca004c00700c209fc17e80090b0e162c005802301c207c414f80670036004c09f80730f7603743e840238012002c2c3800f0915002e00385410a7e0bf464b831480130024011803f03e1002613480230016200401387ed073e010c0708013001201d44034009800e1b4414e831507fe141c0ed820510160024226846b1009004e00385ab008a004a03acbed101501162ca829d003604ea021c2fd03e2011402184b90f690116003806103e209fc18840278046001c0f8800f001616ac02284b91879008e003806104fe01d427e84f900f2219c00384ef062a0bf41ff8149046a009c0114079800e13e427d84f109de0c5417e83ff193a01e40a480270fd901e6003806104fe0bf418a83ff00f2009c60b864f0c32097c131824f0312242c0dc84cc80f3001c030827f11e101d6003831507fe003417e4061800e16ac0304025804a30f2036c6cf000d00fe25c800f187900ae18b802a80472f7c00340218f5e06443e64013853e019c0144011937e01b451e400f800e103c18a8023001e16443e18006801f01d40038cef081e0c5400980110772008403a800719de004c01f80eb001e001c2bc8414801f330c303800e80eb2034003406584a6017e11d862b0c16038c541404d80ca29f200fcb5b08921424608801f0542013413c8198809b00b42d58b5b08921424608801f01020a8412c81d700be05ec073815b0152054c5f9873b19860f645f1404b8356078a005c125009603bc005404b81c2012c24080d5082209d414f84430b5a0a0c03a404b81c2001c208829f0b5a01341688481039a110c14f813b02ba16b40a280bd00960c542bd404d8902073405e85ad08860514094804d063a012a03ac2d50052) (ReplayFast.packedGroup 2 0xc4000800f000a1424001808117c60c04030805b0365000600780030b460bf4138829b000e0004134880a8003161c000820f0b1a2b440048021002100261568064800f09a43da400583e200b400781f1007e001406f80030b460bf400384b91015001e0078587047a014c34c84b90546194c3f980690036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18418 : (runProg 6 (evenMask 217) (s18418,get4 s18418 0) p18418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1124,Z6905,Z1124,Z1124⟩,Z2253,Z3519⟩,⟨⟨Z293,(R Z5271 u114 114),Z293,Z293⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7760 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5486,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1753,(R u62 Z2790 62),Z4195⟩,⟨⟨(R u65 Z853 65),Z5833,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1992 7),(R Z3119 u116 116),Z4715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5081 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),Z7026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2318 u46 46),Z3611⟩,⟨⟨(R u71 Z325 71),(R Z5309 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u126 Z1546 126),(R u99 Z2655 99),Z3877⟩,⟨⟨Z652,Z5609,Z652,Z652⟩,Z1833,(R (R Z2876 u120 120) u127 127),(R Z4300 u90 90)⟩,⟨⟨Z926,Z6031,Z926,Z926⟩,(R u56 Z2047 56),(R Z3232 u64 64),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5156 u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z7176,Z1203,Z1203⟩,(R u126 Z2388 126),Z3690⟩,⟨⟨(R u71 Z367 71),(R Z5374 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 (R u52 Z2684 52) 56),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z704 u80 80),Z5685,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1899,(R u57 Z2944 57),Z4475⟩,⟨⟨(R u52 Z977 52),Z6773,(R u52 Z977 52),(R u52 Z977 52)⟩,(R u121 (R u107 Z2121 107) 121),Z3357,(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z5202 u90 90) u114 114),Z194,Z194⟩,⟨(R Z1312 u28 28),Z7496,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2454,Z3756⟩,⟨⟨Z440,(R (R (R Z5407 u90 90) u114 114) u127 127),Z440,Z440⟩,(R u99 (R u65 Z1698 65) 99),Z2761,Z4095⟩,⟨⟨(R u71 Z749 71),(R Z5768 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1945 u46 46),(R u126 (R u121 Z2992 121) 126),(R Z4587 u127 127)⟩,⟨⟨(R u93 Z1067 93),Z6877,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2185,Z3446,(R (R Z4839 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,(R Z6940 u80 80),Z1128,Z1128⟩,(R (R Z2267 u12 12) u43 43),Z3533⟩,⟨⟨(R u7 Z305 7),Z5285,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1487 93),(R u121 Z2544 121),Z3854⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5492,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R Z1761 u114 114),(R u126 Z2818 126),Z4223⟩,⟨⟨Z864,(R Z5839 u114 114),Z864,Z864⟩,(R u99 (R u71 Z2010 71) 99),(R u62 (R u57 Z3129 57) 62),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5095 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R (R Z7072 u28 28) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2332,Z3618⟩,⟨⟨(R u71 Z332 71),(R Z5325 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1578,(R Z2661 u116 116),Z3881⟩,⟨⟨Z663,Z5628,Z663,Z663⟩,(R u52 Z1838 52),(R u56 Z2888 56),Z4327⟩,⟨⟨Z942,Z6271,Z942,Z942⟩,Z2074,(R u126 Z3302 126),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5173 u84 84),Z141,Z141⟩,⟨(R (R Z1231 u84 84) u120 120),Z7338,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u126 Z2394 126),Z3708⟩,⟨⟨(R u1 Z389 1),(R Z5380 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1637,Z2731,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5710,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1911,(R u57 Z2948 57),Z4515⟩,⟨⟨(R u52 Z986 52),Z6795,(R u52 Z986 52),(R u52 Z986 52)⟩,(R u121 Z2128 121),Z3386,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5218,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),Z7517,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2472,Z3764⟩,⟨⟨(R Z464 u12 12),(R (R Z5417 u90 90) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,Z1712,(R Z2769 u125 125),(R Z4123 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5777 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1954,(R u57 Z3022 57),Z4643⟩,⟨⟨Z1079,Z6887,Z1079,Z1079⟩,(R u107 Z2219 107),Z3455,(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z6976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2274 107),Z3564⟩,⟨⟨(R u7 Z315 7),(R Z5292 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u93 Z1497 93) u125 125),(R u121 Z2551 121),Z3861⟩,⟨⟨(R u93 Z628 93),Z5504,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u99 Z1797 99),Z2836,Z4239⟩,⟨⟨Z882,Z5848,Z882,Z882⟩,(R u71 Z2018 71),(R u126 Z3202 126),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5131 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),Z7090,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2344 u125 125),Z3641⟩,⟨⟨(R u7 Z340 7),(R Z5355 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1582 93),(R u56 (R u52 Z2672 52) 56),Z3885⟩,⟨⟨Z683,(R Z5638 u114 114),Z683,Z683⟩,(R u99 Z1849 99),(R u57 Z2933 57),Z4363⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6718,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2081 u120 120),Z3322,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5179 u84 84) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1239 57),(R Z7357 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2426 u43 43),Z3732⟩,⟨⟨(R u65 Z421 65),(R Z5393 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1656 u80 80),Z2741,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z5732 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1921,(R u121 Z2961 121),Z4539⟩,⟨⟨(R Z1049 u29 29),Z6823,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R Z2157 u46 46),Z3422,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5246 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,Z7583,Z1375,Z1375⟩,Z2488,Z3803⟩,⟨⟨(R Z488 u76 76),(R Z5458 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1729,(R u62 (R u56 Z2774 56) 62),(R Z4159 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5785 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1973,(R u121 (R u107 Z3047 107) 121),Z4659⟩,⟨⟨(R Z1100 u30 30),(R Z6891 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u107 (R u99 Z2226 99) 107),Z3471,(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5067 u84 84) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),Z6986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2285,Z3570⟩,⟨⟨(R u71 Z320 71),(R Z5299 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 (R u93 Z1535 93) 126),Z2585,Z3873⟩,⟨⟨(R u93 Z635 93),Z5593,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u99 (R Z1814 u67 67) 99),(R (R Z2872 u120 120) u127 127),(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5859 u114 114) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u71 Z2023 71),(R u126 Z3209 126),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5141 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1195 56),Z7147,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u126 Z2380 126),Z3675⟩,⟨⟨(R u71 Z361 71),(R Z5366 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1591 93),(R u56 (R u52 Z2679 52) 56),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z700 u80 80),(R Z5649 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,(R Z1870 u116 116),(R u57 Z2939 57),Z4443⟩,⟨⟨Z971,Z6734,Z971,Z971⟩,(R u121 (R u107 Z2112 107) 121),Z3341,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5188 u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7443 u80 80),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u107 Z2434 107),Z3738⟩,⟨⟨(R u65 Z428 65),(R Z5401 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u99 (R u65 Z1689 65) 99),Z2751,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5752 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1925,(R u62 (R u57 Z2966 57) 62),Z4563⟩,⟨⟨Z1056,(R Z6843 u28 28),Z1056,Z1056⟩,Z2171,Z3430,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,Z5264,Z289,Z289⟩,⟨Z1390,(R Z7692 u28 28),Z1390,Z1390⟩,(R Z2503 u80 80),Z3809⟩,⟨⟨Z493,Z5469,Z493,Z493⟩,Z1740,(R u62 (R u56 Z2783 56) 62),(R Z4183 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5824 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1977,(R u121 (R u107 Z3060 107) 121),(R Z4679 u114 114)⟩,⟨⟨Z1106,Z6896,Z1106,Z1106⟩,(R u107 Z2234 107),Z3501,(R (R (R Z4867 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4884 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,Z6920,Z1125,Z1125⟩,Z2254,Z3527⟩,⟨⟨Z296,Z5273,Z296,Z296⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u57 Z2515 57),Z3833⟩,⟨⟨(R Z519 u43 43),(R Z5488 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1756,(R u62 Z2792 62),Z4203⟩,⟨⟨(R u65 Z854 65),(R Z5834 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1993 7),Z3120,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),Z7056,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2319 u46 46),Z3613⟩,⟨⟨(R u71 Z326 71),(R Z5312 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1553,(R u99 Z2656 99),Z3878⟩,⟨⟨Z653,(R Z5611 u114 114),Z653,Z653⟩,(R u52 Z1834 52),(R Z2877 u127 127),(R Z4307 u90 90)⟩,⟨⟨Z935,Z6079,Z935,Z935⟩,Z2052,(R Z3233 u64 64),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5168 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z7295 u80 80),Z1222,Z1222⟩,(R u126 Z2390 126),Z3691⟩,⟨⟨(R u71 Z370 71),(R Z5375 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 (R u52 Z2685 52) 56),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z705,(R Z5687 u114 114),Z705,Z705⟩,Z1902,(R u57 Z2945 57),Z4487⟩,⟨⟨(R u52 Z980 52),(R Z6779 u80 80),(R u52 Z980 52),(R u52 Z980 52)⟩,(R u121 (R u107 Z2123 107) 121),Z3382,(R (R (R Z4795 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5204 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7502 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2459,Z3757⟩,⟨⟨Z450,(R Z5410 u90 90),Z450,Z450⟩,(R u99 (R u65 Z1701 65) 99),Z2764,(R Z4099 u114 114)⟩,⟨⟨(R u71 Z751 71),Z5772,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1948 u46 46),(R u126 (R u121 Z2997 121) 126),Z4623⟩,⟨⟨Z1072,Z6884,Z1072,Z1072⟩,Z2187,Z3449,(R (R Z4842 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z6946,Z1129,Z1129⟩,(R u107 Z2269 107),Z3534⟩,⟨⟨(R u7 Z306 7),(R Z5286 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1490 93),(R u121 Z2547 121),Z3858⟩,⟨⟨Z599,(R Z5495 u114 114),Z599,Z599⟩,(R Z1762 u114 114),Z2825,Z4227⟩,⟨⟨Z875,(R Z5841 u114 114),Z875,Z875⟩,(R u71 Z2012 71),(R u62 (R u57 Z3130 57) 62),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5117 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z7077 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2334,Z3619⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5344 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R Z1579 u29 29),(R u56 (R u52 Z2667 52) 56),Z3882⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5631 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u99 Z1845 99),(R u56 (R u52 Z2890 52) 56),Z4339⟩,⟨⟨Z943,Z6471,Z943,Z943⟩,(R Z2077 u120 120),(R u126 Z3303 126),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5174 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7340,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2401,Z3710⟩,⟨⟨(R u1 Z398 1),(R (R Z5381 u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1639,Z2735,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5725,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1914,(R u121 Z2951 121),Z4523⟩,⟨⟨(R u52 Z989 52),Z6801,(R u52 Z989 52),(R u52 Z989 52)⟩,Z2138,Z3388,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5220,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,(R Z7526 u28 28),Z1369,Z1369⟩,(R (R Z2475 u46 46) u64 64),Z3778⟩,⟨⟨Z473,(R Z5437 u114 114),Z473,Z473⟩,Z1723,(R Z2770 u125 125),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z783 u12 12),(R (R Z5778 u114 114) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1957,(R u57 Z3029 57),(R Z4647 u127 127)⟩,⟨⟨Z1082,Z6888,Z1082,Z1082⟩,(R u107 (R u99 Z2220 99) 107),Z3456,(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4915 u84 84) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),Z6977,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2276 107),Z3566⟩,⟨⟨(R u7 Z316 7),Z5294,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u93 Z1498 93) u125 125),(R Z2556 u114 114),Z3864⟩,⟨⟨Z629,(R Z5505 u127 127),Z629,Z629⟩,(R u107 (R u99 Z1799 99) 107),Z2851,Z4247⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5852 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),(R u126 Z3203 126),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5132 u84 84) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),Z7102,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2345 u125 125),Z3663⟩,⟨⟨(R u7 Z341 7),(R (R Z5357 u90 90) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1584,(R u56 (R u52 Z2673 52) 56),Z3886⟩,⟨⟨Z685,(R Z5639 u114 114),Z685,Z685⟩,(R u99 Z1851 99),(R u57 Z2935 57),(R Z4367 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6723,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2082 u120 120),Z3323,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5181 u84 84) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7398 u80 80),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2427 u43 43),Z3733⟩,⟨⟨(R u65 Z422 65),(R Z5395 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1657 u80 80),Z2743,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5739 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1922,(R u121 Z2962 121),Z4547⟩,⟨⟨(R u93 Z1051 93),Z6824,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2159 u46 46),Z3425,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5256,Z247,Z247⟩,⟨Z1376,(R Z7646 u28 28),Z1376,Z1376⟩,Z2491,Z3805⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5462,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1732,(R u62 Z2777 62),(R Z4163 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5788 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1974,(R u121 Z3048 121),Z4660⟩,⟨⟨(R Z1101 u30 30),Z6892,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u107 (R u99 Z2230 99) 107),Z3472,(R (R (R Z4862 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5071 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),Z7003,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2295,Z3575⟩,⟨⟨(R u71 Z321 71),(R Z5301 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 (R u93 Z1536 93) 126),Z2613,Z3874⟩,⟨⟨(R u93 Z641 93),Z5600,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1818,(R (R Z2873 u120 120) u127 127),(R Z4271 u90 90)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5862 u114 114) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z2030,(R u126 (R Z3210 u125 125) 126),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5147 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1197 56),Z7158,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u126 Z2382 126),Z3677⟩,⟨⟨(R u71 Z363 71),(R (R Z5367 u90 90) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1604 u127 127),(R u52 Z2681 52),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z701 u80 80),(R Z5652 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1871,(R u57 Z2940 57),(R Z4447 u114 114)⟩,⟨⟨Z973,Z6735,Z973,Z973⟩,(R u121 Z2115 121),Z3351,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5189 u84 84) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7448 u28 28) u80 80),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u107 Z2438 107),Z3739⟩,⟨⟨(R u65 Z430 65),(R (R Z5402 u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1692 65),Z2755,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R u71 Z745 71),Z5761,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1928,(R u62 (R u57 Z2970 57) 62),(R Z4567 u114 114)⟩,⟨⟨(R u93 Z1058 93),Z6857,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2177,Z3441,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5266,Z290,Z290⟩,⟨Z1391,(R Z7743 u28 28),Z1391,Z1391⟩,(R Z2504 u80 80),Z3823⟩,⟨⟨(R Z514 u12 12),Z5471,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1743,(R u62 (R u56 Z2786 56) 62),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5826 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),(R (R Z3094 u28 28) u64 64),(R Z4687 u114 114)⟩,⟨⟨Z1114,Z6897,Z1114,Z1114⟩,(R u107 (R u99 Z2235 99) 107),Z3503,(R (R (R Z4877 u12 12) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1126,Z6926,Z1126,Z1126⟩,Z2259,Z3530⟩,⟨⟨Z297,Z5275,Z297,Z297⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u57 Z2516 57),Z3835⟩,⟨⟨Z531,Z5489,Z531,Z531⟩,(R Z1759 u114 114),(R u126 Z2806 126),Z4211⟩,⟨⟨(R u65 Z856 65),(R Z5837 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1997 7),(R Z3121 u116 116),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5084 u84 84) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1163 71),(R Z7070 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2320 u46 46),Z3615⟩,⟨⟨(R u71 Z330 71),(R (R Z5321 u90 90) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1560,(R u99 Z2658 99),Z3879⟩,⟨⟨Z654,(R Z5616 u127 127),Z654,Z654⟩,Z1836,(R u56 (R u52 Z2884 52) 56),(R Z4308 u90 90)⟩,⟨⟨Z938,Z6127,Z938,Z938⟩,Z2057,(R Z3234 u64 64),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),Z7314,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2391 126),Z3696⟩,⟨⟨(R Z386 u80 80),(R (R Z5376 u90 90) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2719,(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z5691,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1905,(R u57 Z2946 57),(R Z4491 u114 114)⟩,⟨⟨Z982,(R Z6780 u80 80),Z982,Z982⟩,(R u121 (R u107 Z2125 107) 121),Z3384,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5207 u90 90) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z7506,Z1341,Z1341⟩,Z2461,Z3758⟩,⟨⟨Z459,(R Z5413 u90 90),Z459,Z459⟩,(R u65 Z1703 65),(R Z2766 u125 125),Z4107⟩,⟨⟨(R Z754 u80 80),(R Z5773 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,(R Z1949 u46 46),Z3018,(R Z4627 u114 114)⟩,⟨⟨Z1076,Z6885,Z1076,Z1076⟩,Z2188,Z3451,(R (R (R Z4843 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4894 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z6947,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2270 107),Z3547⟩,⟨⟨(R u7 Z309 7),Z5288,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R u93 Z1495 93) u125 125),(R u121 Z2548 121),Z3859⟩,⟨⟨(R Z620 u29 29),(R Z5497 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,(R Z1764 u114 114),(R u56 Z2827 56),(R Z4231 u114 114)⟩,⟨⟨Z877,(R (R Z5842 u114 114) u127 127),Z877,Z877⟩,(R u71 Z2013 71),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5120 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z7082,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2336,Z3620⟩,⟨⟨Z334,(R (R Z5346 u90 90) u114 114),Z334,Z334⟩,(R u93 Z1580 93),(R u52 Z2670 52),Z3883⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5632 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u99 Z1846 99),(R u56 (R u52 Z2897 52) 56),Z4343⟩,⟨⟨Z958,Z6713,Z958,Z958⟩,(R Z2079 u120 120),(R u126 Z3306 126),(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5177 u84 84) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7347,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2404,Z3713⟩,⟨⟨(R u65 Z415 65),(R Z5390 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1653 u80 80),Z2738,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5726 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1919,(R u121 Z2952 121),Z4527⟩,⟨⟨Z1023,Z6807,Z1023,Z1023⟩,Z2145,Z3413,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5239,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z7565,Z1372,Z1372⟩,(R (R Z2478 u46 46) u64 64),Z3780⟩,⟨⟨Z484,Z5447,Z484,Z484⟩,Z1724,(R Z2771 u125 125),(R Z4131 u84 84)⟩,⟨⟨Z811,Z5781,Z811,Z811⟩,Z1960,(R u57 Z3031 57),(R Z4651 u114 114)⟩,⟨⟨(R Z1097 u30 30),Z6889,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u107 (R u99 Z2223 99) 107),Z3458,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5065 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z6978,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2280,Z3568⟩,⟨⟨(R u7 Z317 7),Z5296,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R u93 Z1499 93) u125 125),(R u52 Z2576 52),Z3866⟩,⟨⟨(R u93 Z631 93),(R Z5508 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u107 (R u99 Z1805 99) 107),Z2863,(R Z4251 u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5855 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u99 (R u71 Z2021 71) 99),(R u126 Z3207 126),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5136 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z7123,Z1182,Z1182⟩,(R Z2346 u125 125),Z3671⟩,⟨⟨(R u7 Z342 7),(R Z5361 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1585,(R u56 (R u52 Z2677 52) 56),(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z687,(R Z5641 u114 114),Z687,Z687⟩,(R u99 Z1853 99),(R u57 Z2936 57),Z4427⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6725,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2083,Z3326,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z5182 u84 84) u114 114) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z7424 u28 28) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2428 107),Z3735⟩,⟨⟨(R u65 Z424 65),(R (R Z5397 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1658 u80 80),Z2744,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5741 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1923,(R u121 Z2963 121),(R Z4551 u127 127)⟩,⟨⟨Z1053,Z6834,Z1053,Z1053⟩,(R Z2161 u46 46),Z3427,(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5261,Z287,Z287⟩,⟨Z1381,(R Z7647 u28 28),Z1381,Z1381⟩,Z2497,Z3806⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5466,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1735,(R u62 Z2780 62),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5817 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1975,(R u121 (R u107 Z3058 107) 121),Z4667⟩,⟨⟨(R Z1102 u30 30),Z6893,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u107 (R u99 Z2232 99) 107),Z3498,(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5072 u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),Z7022,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z3606⟩,⟨⟨(R u71 Z322 71),(R (R Z5302 u114 114) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1541 126),(R u52 Z2620 52),Z3875⟩,⟨⟨(R u93 Z644 93),(R Z5602 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u52 Z1830 52),(R Z2874 u120 120),(R Z4283 u90 90)⟩,⟨⟨Z922,(R Z5871 u127 127),Z922,Z922⟩,(R u56 Z2042 56),Z3230,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5150 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1200 56),Z7163,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u126 Z2384 126),Z3679⟩,⟨⟨(R u71 Z364 71),(R Z5371 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,(R u52 Z2682 52),(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R Z702 u80 80),(R Z5662 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1879,(R u57 Z2941 57),Z4455⟩,⟨⟨(R u52 Z974 52),Z6737,(R u52 Z974 52),(R u52 Z974 52)⟩,(R u121 Z2117 121),Z3353,(R (R (R Z4789 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5192 u84 84) u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7482 u80 80),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u107 Z2440 107),Z3741⟩,⟨⟨(R u65 Z431 65),(R (R Z5404 u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1694 65),Z2757,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5762 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1931,(R u62 (R u57 Z2971 57) 62),Z4575⟩,⟨⟨(R u93 Z1060 93),Z6858,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2180,Z3443,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5267 u127 127),Z291,Z291⟩,⟨Z1393,(R Z7754 u28 28),Z1393,Z1393⟩,(R Z2505 u80 80),Z3824⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5482 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1749,(R u62 (R u56 Z2787 56) 62),(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5827 u114 114) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),Z3116,(R Z4688 u114 114)⟩,⟨⟨Z1118,Z6898,Z1118,Z1118⟩,(R u107 Z2238 107),Z3505,(R (R Z4881 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,(R Z6934 u80 80),Z1127,Z1127⟩,(R (R Z2264 u12 12) u43 43),Z3531⟩,⟨⟨(R u7 Z302 7),(R Z5276 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u93 Z1485 93),(R u57 Z2518 57),Z3837⟩,⟨⟨(R u107 Z535 107),Z5490,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1760,(R u126 Z2807 126),Z4215⟩,⟨⟨Z859,(R Z5838 u114 114),Z859,Z859⟩,(R u71 Z2007 71),(R u62 (R u57 Z3125 57) 62),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5086 u84 84) u90 90),Z35,Z35⟩,⟨(R u71 Z1165 71),(R Z7071 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2325,Z3616⟩,⟨⟨(R u71 Z331 71),(R Z5323 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1574 u29 29),(R u99 Z2659 99),Z3880⟩,⟨⟨Z657,(R Z5626 u114 114),Z657,Z657⟩,(R u52 Z1837 52),(R u56 (R u52 Z2885 52) 56),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z940,Z6247,Z940,Z940⟩,Z2069,(R Z3235 u64 64),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5172 u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7335,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u126 Z2393 126),Z3707⟩,⟨⟨Z387,(R Z5378 u90 90),Z387,Z387⟩,Z1633,Z2725,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5696 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1909,(R u57 Z2947 57),(R Z4511 u127 127)⟩,⟨⟨(R u52 Z983 52),Z6793,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u121 Z2126 121),Z3385,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5216 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z7512 u28 28),Z1358,Z1358⟩,Z2463,Z3763⟩,⟨⟨(R Z462 u12 12),(R (R Z5414 u90 90) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u65 Z1704 65),(R Z2767 u125 125),(R Z4119 u127 127)⟩,⟨⟨Z774,(R Z5774 u114 114),Z774,Z774⟩,Z1951,(R u57 Z3019 57),Z4635⟩,⟨⟨Z1077,(R Z6886 u80 80),Z1077,Z1077⟩,(R u107 (R u99 Z2217 99) 107),Z3454,(R (R Z4845 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4899 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z6972 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2271 107),Z3550⟩,⟨⟨(R u7 Z314 7),Z5290,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u93 Z1496 93) u125 125),(R u121 Z2550 121),Z3860⟩,⟨⟨(R Z625 u29 29),(R (R Z5498 u114 114) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u107 (R u99 Z1796 99) 107),(R u56 Z2830 56),Z4237⟩,⟨⟨Z879,Z5845,Z879,Z879⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3201 126),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5121 u84 84) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z7084,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2342 u125 125),Z3635⟩,⟨⟨(R u7 Z339 7),(R Z5350 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1581 93),(R u56 (R u52 Z2671 52) 56),Z3884⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5634,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u99 Z1848 99),(R (R u56 Z2902 56) u64 64),Z4355⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6717,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R Z2080 u120 120),(R (R Z3315 u120 120) u127 127),(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5178 u84 84) u114 114),Z164,Z164⟩,⟨Z1235,(R Z7356 u28 28),Z1235,Z1235⟩,(R Z2423 u43 43),Z3715⟩,⟨⟨(R u65 Z418 65),(R (R Z5391 u90 90) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1655 u80 80),Z2740,(R (R (R Z4027 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z719 7),Z5730,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1920,(R u121 Z2955 121),(R Z4531 u114 114)⟩,⟨⟨(R Z1044 u29 29),Z6813,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2151,Z3420,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5245,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z7572,Z1373,Z1373⟩,Z2482,Z3801⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5457,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1726,Z2772,(R Z4147 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5784,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1972,(R u121 Z3046 121),(R Z4652 u114 114)⟩,⟨⟨(R Z1098 u30 30),Z6890,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u107 (R u99 Z2224 99) 107),Z3470,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5066 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z6979,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2282,Z3569⟩,⟨⟨(R u71 Z318 71),(R Z5297 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u126 (R u93 Z1530 93) 126),Z2579,Z3868⟩,⟨⟨Z632,Z5590,Z632,Z632⟩,(R u107 (R u99 Z1808 99) 107),Z2864,(R Z4255 u90 90)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5858 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u99 (R u71 Z2022 71) 99),(R u126 Z3208 126),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5140 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,(R Z7132 u28 28),Z1193,Z1193⟩,(R u126 Z2377 126),Z3674⟩,⟨⟨(R u7 Z343 7),(R Z5363 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1590 93),(R u56 (R u52 Z2678 52) 56),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z699 u80 80),(R (R Z5642 u114 114) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1857,(R u57 Z2938 57),Z4439⟩,⟨⟨(R Z969 u67 67),Z6726,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u57 Z2089 57),Z3335,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5185 u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u121 Z1277 121),(R Z7439 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2432 107),Z3737⟩,⟨⟨(R u65 Z427 65),(R Z5399 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1666 1),Z2746,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z5745,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1924,(R (R u121 Z2964 121) u125 125),Z4559⟩,⟨⟨(R u93 Z1054 93),(R Z6840 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2162 u46 46),Z3428,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z288,(R Z5262 u114 114),Z288,Z288⟩,⟨Z1389,(R Z7649 u28 28),Z1389,Z1389⟩,(R Z2502 u80 80),Z3808⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5467 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1736,(R u62 Z2781 62),(R Z4175 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5819,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1976,(R u121 Z3059 121),(R Z4671 u127 127)⟩,⟨⟨Z1103,Z6895,Z1103,Z1103⟩,(R u107 (R u99 Z2233 99) 107),Z3500,(R (R Z4866 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5080 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z7024,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2316 u46 46),Z3610⟩,⟨⟨(R u71 Z324 71),Z5308,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u126 Z1542 126),(R u99 Z2651 99),Z3876⟩,⟨⟨Z647,(R Z5607 u127 127),Z647,Z647⟩,Z1831,(R (R Z2875 u120 120) u127 127),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨Z924,Z6030,Z924,Z924⟩,(R u56 Z2044 56),Z3231,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5151 u84 84) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1202 56),Z7166,(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u126 Z2386 126),Z3689⟩,⟨⟨(R u71 Z366 71),(R (R Z5372 u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1614,(R u56 (R u52 Z2683 52) 56),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z703,(R Z5666 u114 114),Z703,Z703⟩,Z1894,(R u57 Z2943 57),(R Z4467 u127 127)⟩,⟨⟨Z976,Z6743,Z976,Z976⟩,(R u121 Z2119 121),Z3355,(R (R (R Z4792 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5200 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7490,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2451 u127 127),Z3754⟩,⟨⟨Z436,(R (R Z5406 u90 90) u114 114),Z436,Z436⟩,(R u65 Z1695 65),Z2758,Z4079⟩,⟨⟨(R u71 Z748 71),Z5766,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1937,(R u62 (R u57 Z2972 57) 62),Z4583⟩,⟨⟨(R u93 Z1064 93),Z6869,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2183,Z3445,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z5270,Z292,Z292⟩,⟨Z1427,(R Z7759 u28 28),Z1427,Z1427⟩,(R Z2506 u80 80),Z3829⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5484,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,Z1751,(R u62 Z2789 62),(R Z4191 u90 90)⟩,⟨⟨(R u65 Z851 65),Z5830,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1987 7),(R Z3118 u116 116),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨Z1123,Z6900,Z1123,Z1123⟩,Z2242,Z3517,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18418 ok18418)
