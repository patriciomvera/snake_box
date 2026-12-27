import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s18766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144016568389681176) (lf 90117) (lf 90117)) (node (lf 126455515504774) (lf 9150593972437638709312) (lf 126455515504774) (lf 126455515504774)) (node (lf 12544200349672429731860) (lf 972874282441408560) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3227907)) (node (node (lf 7527046280383705464964) (lf 8633941003393546321948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117015860944044118) (lf 1450033) (lf 1450033)) (lf 15101321375) (lf 3359031)) (node (node (lf 30238650343447) (lf 17046683688) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019871287689374) (lf 7674521155976508391444) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 128108608413863) (lf 3342703)) (node (node (lf 14966579351) (lf 116554004594742) (lf 14966579351) (lf 14966579351)) (node (lf 13758980291) (lf 7305676353091263610912) (lf 13758980291) (lf 13758980291)) (lf 811059) (lf 1026915282100977708))) (node (node (node (lf 1335431) (lf 13690830872) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 128649974693960) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 999907981276201030) (lf 53332287348821) (lf 53332287348821)) (lf 3260685)) (node (node (lf 1433759) (lf 94561624227880) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9372063005305799114848) (lf 3959873587) (lf 3959873587)) (lf 123710025113761) (lf 3522881)) (node (node (lf 5972959257) (lf 94563771940908) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 8191246162823429537812) (lf 4765294659) (lf 4765294659)) (lf 57731139051561) (lf 3219847)) (node (node (lf 864779649745649808) (lf 1053967664244621366) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758972044) (lf 7674737335355692335136) (lf 13758972044) (lf 13758972044)) (lf 8523800663) (lf 9060401224))) (node (node (node (lf 11074117765) (lf 15301640216) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 9371900864724097204300) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769417) (lf 999907975236206660) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 11879456909) (lf 954865381221548072) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 101165808181280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15369789635) (lf 3293515)) (node (node (lf 15944730714125) (lf 9371954890327439704108) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 8191102048734865047574) (lf 47834058006599) (lf 47834058006599)) (lf 130857656139946) (lf 9060286475)) (node (node (lf 12013854883) (lf 12482838586) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 8560226089090658467876) (lf 16040730831) (lf 16040730831)) (lf 16712016089) (lf 1117015861950873696))) (node (node (node (lf 1269899) (lf 774704901438930972) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8634085149367948017748) (lf 3154468903) (lf 3154468903)) (lf 14899888282) (lf 3162411)) (node (node (lf 14161207443) (lf 1035944469373550632) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 7305604284502109274124) (lf 104466155454618) (lf 104466155454618)) (lf 15571132580) (lf 3178841)) (node (node (lf 4228128799) (lf 954868679756480566) (lf 4228128799) (lf 4228128799)) (node (lf 7047028807) (lf 8191291199919214952470) (lf 7047028807) (lf 7047028807)) (lf 140203773485287) (lf 774704900767711243)) (node (node (lf 125355869642914) (lf 9371981919621785370682) (lf 125355869642914) (lf 125355869642914)) (node (lf 123159329751184) (lf 7969885243834116915238) (lf 123159329751184) (lf 123159329751184)) (lf 17114718431) (lf 123151745089560)))) (node (node (node (node (lf 155659) (lf 1053947873035026456) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 126456722931776) (lf 3288670247) (lf 3288670247)) (node (lf 14295908500) (lf 7969930285327948841008) (lf 14295908500) (lf 14295908500)) (lf 3449251)) (node (node (lf 9961593105864873607178) (lf 10469572636) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91880723694654925561987088) (lf 16643981398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1843297) (lf 3359035)) (node (node (lf 10256777031044749778962) (lf 954857684640120876) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 35738356162593) (lf 7674566191972782178324) (lf 35738356162593) (lf 35738356162593)) (lf 8781695141208057757862) (lf 3424627)) (node (node (lf 35736342732825) (lf 14227767350) (lf 35736342732825) (lf 35736342732825)) (node (lf 8634004080183119200394) (lf 101165807730720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023635) (lf 116553870131211))) (node (node (node (lf 1597603) (lf 1053958868151468056) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 15033172040) (lf 102816082649251) (lf 102816082649251)) (node (lf 53332287348809) (lf 972891881070067792) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 1187857) (lf 1008900880973791272) (lf 1187857) (lf 1187857)) (node (lf 102266595197074) (lf 9371999957110039068772) (lf 102266595197074) (lf 102266595197074)) (lf 15101272225) (lf 3195205)) (node (node (lf 10404098780955983101962) (lf 9150503889449974857772) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 8560262109091584475156) (lf 13624729795) (lf 13624729795)) (lf 136355080093924) (lf 3441021)) (node (node (lf 1008911880453079184) (lf 1144040757645852726) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465223) (lf 7969930276531855818784) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 1105992))) (node (node (node (lf 1630343) (lf 16643981336) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 9371972922318135263308) (lf 97318390292621) (lf 97318390292621)) (node (lf 103972048106303450790821912) (lf 1044949469739221060) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3277083)) (node (node (lf 14027202705) (lf 954868679756480552) (lf 14027202705) (lf 14027202705)) (node (lf 2031801) (lf 118759604838488) (lf 2031801) (lf 2031801)) (lf 15772442819) (lf 3490125)) (node (node (lf 10478164980977407000588) (lf 9371972904725949218860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736550504451858498) (lf 972878684648833046) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7315742821) (lf 9060024344)) (node (node (lf 8338730055520019054755) (lf 9371864826031473524794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 7674638259462424887334) (lf 14966972615) (lf 14966972615)) (lf 1007723) (lf 1117021359509012586))) (node (node (node (lf 80999653353768227677749252) (lf 9371720694350722990108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 6510321749) (lf 3326251)) (node (node (lf 1946361877) (lf 704552) (lf 1946361877) (lf 1946361877)) (node (lf 35738356244535) (lf 828752500785184780) (lf 35738356244535) (lf 35738356244535)) (lf 57731273252903) (lf 3490145)) (node (node (lf 6375596059) (lf 1035933474257109046) (lf 6375596059) (lf 6375596059)) (node (lf 5973286981) (lf 828753601236353050) (lf 5973286981) (lf 5973286981)) (lf 140203773485231) (lf 1008892084880637963)) (node (node (lf 125355869642884) (lf 112163071557696) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151171) (lf 828759099868315690) (lf 5839151171) (lf 5839151171)) (lf 140203773386943) (lf 94562832187416)))) (node (node (node (node (lf 548899) (lf 5771952152) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 136352327729216) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 1044939579503476798) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 1433745) (lf 8412724189696705167388) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 9150612004428334268512) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332287299617) (lf 3506491)) (node (node (lf 10604437638) (lf 1144008871808253996) (lf 10604437638) (lf 10604437638)) (node (lf 106115691389105) (lf 936849887495585812) (lf 106115691389105) (lf 106115691389105)) (lf 1908841) (lf 3375481)) (node (node (lf 53328528744465) (lf 125351037157430) (lf 53328528744465) (lf 53328528744465)) (node (lf 59928820162629) (lf 1044936279357980704) (lf 59928820162629) (lf 59928820162629)) (lf 1728691) (lf 918836583665713163))) (node (node (node (lf 303109) (lf 704536) (lf 303109) (lf 303109)) (node (lf 8633913991695816810634) (lf 15704342600) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48934106505241) (lf 1044953873154637912) (lf 48934106505241) (lf 48934106505241)) (lf 3178773)) (node (node (lf 5435957261) (lf 1144008871808172072) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 139653412798566) (lf 20669825044) (lf 20669825044)) (lf 7181475939) (lf 3227975)) (node (node (lf 10537361555) (lf 9371900847131911159852) (lf 10537361555) (lf 10537361555)) (node (lf 55530236715075) (lf 7010483406417541988374) (lf 55530236715075) (lf 55530236715075)) (lf 1925227) (lf 3359103)) (node (node (lf 2886000675) (lf 17046683702) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 7305658340891777351716) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 13690830859))) (node (node (node (lf 1188989886728896516) (lf 837755296490520604) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 96768634470540) (lf 136353133035596) (lf 96768634470540) (lf 96768634470540)) (node (lf 136354476007636) (lf 8560226107782356140102) (lf 136354476007636) (lf 136354476007636)) (lf 3522845)) (node (node (lf 1812127763) (lf 1144019866924613672) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 972886379418288198) (lf 34638576050203) (lf 34638576050203)) (lf 13134568226422340206660) (lf 3260753)) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (node (lf 126457193447558) (lf 936831191234412566) (lf 126457193447558) (lf 126457193447558)) (lf 7315693613) (lf 9060401176)) (node (node (lf 55528357437477) (lf 9371900854828492554298) (lf 55528357437477) (lf 55528357437477)) (node (lf 53331750395977) (lf 909828290939273254) (lf 53331750395977) (lf 53331750395977)) (lf 893021) (lf 85764591550488))) (node (node (node (lf 112710479126669) (lf 1008892084880850972) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 6241820701) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 1144037459110920232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705591) (lf 828759097855049740) (lf 69823216705591) (lf 69823216705591)) (lf 108203214755541699262988326) (lf 3457381)) (node (node (lf 10805829787) (lf 1144019866924613686) (lf 10805829787) (lf 10805829787)) (node (lf 99135754527527676485877828) (lf 7674737332057157451802) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1007735) (lf 9060286504)) (node (node (lf 56628540153895) (lf 9150539929242110165056) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728659) (lf 855785096081817648) (lf 1728659) (lf 1728659)) (lf 2089153) (lf 11543085080)))) (node (node (node (node (lf 1335429) (lf 136347495497752) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1035944469373550664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215151174) (lf 118759604551748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326217)) (node (node (lf 1695883) (lf 125354795368476) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 9150639026026098540640) (lf 105564995944592) (lf 105564995944592)) (lf 123710025179345) (lf 3375425)) (node (node (lf 2214797335) (lf 8412580083304722071596) (lf 2214797335) (lf 2214797335)) (node (lf 12953526449) (lf 972858889278619668) (lf 12953526449) (lf 12953526449)) (lf 66527500754985) (lf 3473785)) (node (node (lf 87046201075363972919787536) (lf 1053965465221333046) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912724082829) (lf 936836688792551456) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495) (lf 12482723851))) (node (node (node (lf 4630618117) (lf 1053965465221333016) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8412670172889455689804) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332377) (lf 7674737351848366751806) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 3288604689) (lf 123151745204264) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 139654620758136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6913024035) (lf 3457353)) (node (node (lf 6862900449933387776138) (lf 1116987273641639980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 8781370837496880168982) (lf 55531042086981) (lf 55531042086981)) (lf 109412288176132714901618730) (lf 3506559)) (node (node (lf 11476967587) (lf 8412580091001303466042) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 7305703376888051138596) (lf 7449862223) (lf 7449862223)) (lf 206716307046488) (lf 136348502523990))) (node (node (node (lf 221195) (lf 85767678656540) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1053958868151484500) (lf 3288719403) (lf 3288719403)) (lf 14967005387) (lf 3227941)) (node (node (lf 12013707411) (lf 1008918473160097832) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 828743704692031500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 128108474425509) (lf 3490133)) (node (node (lf 87971467526284) (lf 1026922976333217846) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933166964805) (lf 7969885235038023893014) (lf 48933166964805) (lf 48933166964805)) (lf 69826438291535) (lf 1105944)) (node (node (lf 88255274378863047984037892) (lf 9150593969139103825978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123159329751244) (lf 1044936279760633894) (lf 123159329751244) (lf 123159329751244)) (lf 14093884496544902529118) (lf 10469212184))) (node (node (node (lf 112711552835717) (lf 102265050841116) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 9372062998708729348180) (lf 16040452267) (lf 16040452267)) (lf 69825498701911) (lf 3424565)) (node (node (lf 954848892909928580) (lf 1144039658134208552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866543) (lf 7305766414088694906892) (lf 140200551866543) (lf 140200551866543)) (lf 131407277777095) (lf 3457387)) (node (node (lf 10671579287) (lf 1026932871938015286) (lf 10671579287) (lf 10671579287)) (node (lf 12175202411205714526218) (lf 7305658338692754096160) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1007715) (lf 94561624227851)) (node (node (lf 10847144912193109418018) (lf 8412724209487914467392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51133264076821) (lf 1044936280431722544) (lf 51133264076821) (lf 51133264076821)) (lf 3162371) (lf 139646432886808))))) (node (node (node (node (node (lf 155653) (lf 105558888153112) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9371954901322555981888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544200348022960848916) (lf 7674737344151785357360) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293443)) (node (node (lf 7527046286980976582794) (lf 105563585773596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189365801) (lf 1053967664244621398) (lf 26941189365801) (lf 26941189365801)) (lf 17114587343) (lf 3408183)) (node (node (lf 47830836387863) (lf 837764092583657516) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371810785588751483038) (lf 828747003763834900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 127008828350631) (lf 3482023)) (node (node (lf 14966841503) (lf 1008922871206674486) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 7305703374689027883040) (lf 129206375243971) (lf 129206375243971)) (lf 679987) (lf 11543085067))) (node (node (node (lf 1335435) (lf 1144026463994478616) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 704584) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106603593) (lf 1044943977549987910) (lf 48934106603593) (lf 48934106603593)) (lf 3326221)) (node (node (lf 1695903) (lf 864785690750451752) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (lf 15101321377) (lf 3547567)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7969930269934786052116) (lf 5033730115) (lf 5033730115)) (lf 66527500509225) (lf 3375485)) (node (node (lf 1008894837821505680) (lf 15301640246) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13960323212) (lf 7969885240535582031904) (lf 13960323212) (lf 13960323212)) (lf 8523800631) (lf 123154362794056))) (node (node (node (lf 11074183301) (lf 15704342552) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 8412724216084984234060) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287234073) (lf 1044943972181000260) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 14026940557) (lf 1008908577555300392) (lf 14026940557) (lf 14026940557)) (node (lf 1573049) (lf 101166076616740) (lf 1573049) (lf 1573049)) (lf 15369789603) (lf 3342667)) (node (node (lf 18143888187405) (lf 8634103141776224976940) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 855785094336987158) (lf 56630687899719) (lf 56630687899719)) (lf 130857655943338) (lf 112159246352395)) (node (node (lf 15235080355) (lf 7822338323837052616762) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 828755801064947750) (lf 13893198023) (lf 13893198023)) (lf 136904835801273) (lf 15301640203))) (node (node (node (lf 1400971) (lf 6862963500321660567580) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (lf 14899822746) (lf 3195179)) (node (node (lf 14161240211) (lf 1053958868151468072) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 7453178237092054122508) (lf 104466155389082) (lf 104466155389082)) (lf 1892455) (lf 3211615)) (node (node (lf 6375612447) (lf 105558888153142) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 8560289131788860375062) (lf 48933703852101) (lf 48933703852101)) (lf 131407411994831) (lf 85765531074571)) (node (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123159329734800) (lf 7969930279830390702118) (lf 123159329734800) (lf 123159329734800)) (lf 17114718399) (lf 128649974317080)))) (node (node (node (node (lf 548875) (lf 12885426200) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 9371981922920320254016) (lf 7046766631) (lf 7046766631)) (node (lf 14497259668) (lf 8191327243009885143088) (lf 14497259668) (lf 14497259668)) (lf 3547567)) (node (node (lf 1187979) (lf 8412634117704157593628) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 17046683734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332690018385) (lf 3391803)) (node (node (lf 86871553228934) (lf 1008900880973873196) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 828753600833699860) (lf 175926223028272) (lf 175926223028272)) (lf 9076843046387410583718) (lf 3473779)) (node (node (lf 53328528777241) (lf 1117009263874179126) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 891813892027105312) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 125353386082358))) (node (node (node (lf 7158066364012550996100) (lf 14227767320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 1117015860944044104) (lf 129205167022243) (lf 129205167022243)) (node (lf 66526963769431) (lf 999913478834339920) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 139277) (lf 1026915279751708712) (lf 139277) (lf 139277)) (node (lf 20669939748) (lf 136354743648356) (lf 20669939748) (lf 20669939748)) (lf 15101206689) (lf 3227973)) (node (node (lf 102815008792731) (lf 9371864818334892130348) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 8560289130689348747284) (lf 14161600707) (lf 14161600707)) (lf 136355080093924) (lf 3473789)) (node (node (lf 1008911880453062800) (lf 15704342582) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6376005711) (lf 8560226086891635212320) (lf 6376005711) (lf 6376005711)) (lf 17114800375) (lf 954875276826345483))) (node (node (node (lf 4899282969) (lf 17046683672) (lf 4899282969) (lf 4899282969)) (node (lf 95119232770189) (lf 126457528238156) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 999917870841004100) (lf 136904298930389) (lf 136904298930389)) (lf 3375389)) (node (node (lf 1204243) (lf 1008911876090232872) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 122058139721822) (lf 16644571321) (lf 16644571321)) (lf 15772442787) (lf 3178833)) (node (node (lf 88521223397525) (lf 128654404042796) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504854519879) (lf 999900282413105174) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 7315742797) (lf 3624075275)) (node (node (lf 1351717) (lf 8412670162993851039802) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 855785095410728998) (lf 16040714439) (lf 16040714439)) (lf 1007675) (lf 1117021359777448042))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490635292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 9150611997831264501844) (lf 7449600047) (lf 7449600047)) (lf 6510321741) (lf 3391789)) (node (node (lf 5704458261) (lf 1026943867054456872) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 828753600296828940) (lf 69823350956091) (lf 69823350956091)) (lf 61029808365607) (lf 3514795)) (node (node (lf 4228112407) (lf 1053947873035026486) (lf 4228112407) (lf 4228112407)) (node (lf 7047028805) (lf 7674611231267590848538) (lf 7047028805) (lf 7047028805)) (lf 1076488969238724782) (lf 10469212171)) (node (node (lf 1368103) (lf 9371864829330008408128) (lf 1368103) (lf 1368103)) (node (lf 1745107) (lf 7305703380186586021930) (lf 1745107) (lf 1745107)) (lf 1148553160883421374) (lf 918828887084204056)))) (node (node (node (node (lf 9518817198302440800260) (lf 123151745351704) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 7046832169) (lf 139650862661696) (lf 7046832169) (lf 7046832169)) (node (lf 47834326425623) (lf 1071961177267748926) (lf 47834326425623) (lf 47834326425623)) (lf 3227913)) (node (node (lf 1695889) (lf 8486511165991677591580) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 9371972933313251541088) (lf 105564995961004) (lf 105564995961004)) (lf 12986944728738600517712) (lf 3522875)) (node (node (lf 18143619768341) (lf 7084387488397454164012) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691323553) (lf 7674701299961603538964) (lf 106115691323553) (lf 106115691323553)) (lf 66527500755045) (lf 3408249)) (node (node (lf 53330676293657) (lf 128649974693942) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388872717) (lf 1071957877122252832) (lf 44535388872717) (lf 44535388872717)) (lf 135255098540210) (lf 918836587893719098))) (node (node (node (lf 565253) (lf 136347495612440) (lf 565253) (lf 565253)) (node (lf 8633913991695749628042) (lf 1117021358502264904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 1071975470918910040) (lf 66526426882073) (lf 66526426882073)) (lf 3195157)) (node (node (lf 270353) (lf 102258474139688) (lf 270353) (lf 270353)) (node (lf 30239992635415) (lf 136355146301546) (lf 30239992635415) (lf 30239992635415)) (lf 6778806339) (lf 3260743)) (node (node (lf 12550643867) (lf 1008900880974135340) (lf 12550643867) (lf 12550643867)) (node (lf 46734412161093) (lf 7305631311597431685142) (lf 46734412161093) (lf 46734412161093)) (lf 59930565173291) (lf 3383707)) (node (node (lf 3422871587) (lf 1144050653250650166) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 7674593222366639472676) (lf 7449731147) (lf 7449731147)) (lf 1693419988264484952) (lf 123154362794070))) (node (node (node (lf 1188989886728962064) (lf 864776894657396764) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 95119165653132) (lf 139651667968076) (lf 95119165653132) (lf 95119165653132)) (node (lf 16644776148) (lf 8191327260602071187536) (lf 16644776148) (lf 16644776148)) (lf 3211553)) (node (node (lf 5570224147) (lf 116553870278696) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957909034) (lf 972891876976427088) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134568226422340206628) (lf 3342673)) (node (node (lf 87971467575444) (lf 918836583665713206) (lf 87971467575444) (lf 87971467575444)) (node (lf 126457663250566) (lf 972859988790247446) (lf 126457663250566) (lf 126457663250566)) (lf 7315497005) (lf 123154362794008)) (node (node (lf 6778331173) (lf 12482953274) (lf 6778331173) (lf 6778331173)) (node (lf 101553310987325458780586000) (lf 936849888703545382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 208915397443676) (lf 1026906483658555416))) (node (node (node (lf 112711552868493) (lf 10469425180) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 9150639019429028773972) (lf 16040468655) (lf 16040468655)) (lf 6241755165) (lf 3309873)) (node (node (lf 117108525670547) (lf 1053967664244621352) (lf 117108525670547) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 7305703363693911605260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 108203214782563297027211302) (lf 3506533)) (node (node (lf 10805829783) (lf 589878) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 7674755346455666966554) (lf 1663051) (lf 1663051)) (lf 974947) (lf 116553870016523)) (node (node (lf 56628540137507) (lf 12885606464) (lf 56628540137507) (lf 56628540137507)) (node (lf 1744981) (lf 101166881472560) (lf 1744981) (lf 1744981)) (lf 2040033) (lf 102258474139672)))) (node (node (node (node (lf 1597573) (lf 112155958018072) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1053958868151468104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 127555697705028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 1302663) (lf 128653330300956) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 9371999954911015813216) (lf 1466419) (lf 1466419)) (lf 15101321433) (lf 3408193)) (node (node (lf 5972893719) (lf 8633941012189639344172) (lf 5972893719) (lf 5972893719)) (node (lf 12953526433) (lf 999880487445495828) (lf 12953526433) (lf 12953526433)) (lf 57731273269289) (lf 3506553)) (node (node (lf 106113677910173) (lf 15033172022) (lf 106113677910173) (lf 106113677910173)) (node (lf 13960323274) (lf 999887084515262496) (lf 13960323274) (lf 13960323274)) (lf 8121147479) (lf 105562176553024))) (node (node (node (lf 2483200005) (lf 15033171992) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 8634031101774372962380) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 7969930293024530235454) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 5436088337) (lf 442408) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 891789700288266252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7181459523) (lf 3162443)) (node (node (lf 1286173) (lf 8412724198492798189612) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 828753600967917590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407411765419) (lf 3539327)) (node (node (lf 12013838499) (lf 8486367067296275890234) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 855785095276511268) (lf 14027448523) (lf 14027448523)) (lf 16712130777) (lf 1026943867054456843))) (node (node (node (lf 352267) (lf 1008892084880736284) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 14227783764) (lf 3288719399) (lf 3288719399)) (lf 14966939803) (lf 3162407)) (node (node (lf 14161191059) (lf 1026932871938015272) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 6272586616372495335436) (lf 105015911276715) (lf 105015911276715)) (lf 15571132642) (lf 3539285)) (node (node (lf 1302559) (lf 1035930175722176566) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 8191246163922941165590) (lf 4899528773) (lf 4899528773)) (lf 13503516619794991923246) (lf 196619)) (node (node (lf 125905692565667) (lf 9371954898024021098554) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008921229322190992) (lf 1071957877524906022) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544902529086) (lf 94560953106456))) (node (node (node (lf 112711552966797) (lf 9371783744745506291740) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 1026943867054456918) (lf 12819226791) (lf 12819226791)) (lf 69825498701903) (lf 3473717)) (node (node (lf 116558702747794) (lf 15435874344) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200551866527) (lf 7674737324360576057356) (lf 140200551866527) (lf 140200551866527)) (lf 131407277777063) (lf 3244399)) (node (node (lf 12819095707) (lf 13690830902) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 7674593220167616217120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007699) (lf 837764092583575563)) (node (node (lf 95668720124038) (lf 8486511185782886891584) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933972254741) (lf 1071957878195994672) (lf 48933972254741) (lf 48933972254741)) (lf 3187075) (lf 864793387331960856))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150296) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 125357211287616) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530389) (lf 7969885249331675054128) (lf 119311307530389) (lf 119311307530389)) (lf 3318163)) (node (node (lf 253969) (lf 9371810766343270563868) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 15301640278) (lf 35737416622121) (lf 35737416622121)) (lf 17114587295) (lf 3424567)) (node (node (lf 47832447000599) (lf 864785690750533676) (lf 47832447000599) (lf 47832447000599)) (node (lf 1144019871287591070) (lf 828750302298767380) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 1318945) (lf 1026937269984591926) (lf 1318945) (lf 1318945)) (node (lf 15772262603) (lf 8560081971703559094304) (lf 15772262603) (lf 15772262603)) (lf 13651140118577370775602) (lf 102258474139659))) (node (node (node (lf 1335443) (lf 1008922871206674456) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 136347495612488) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882133) (lf 1071965575314260038) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 1695919) (lf 918828887084204072) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 15101272273) (lf 3457347)) (node (node (lf 32437673631771) (lf 8412634126500250615852) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 8560226080294565445652) (lf 5033746499) (lf 5033746499)) (lf 136904835916005) (lf 3391869)) (node (node (lf 1008911880453079196) (lf 1144039658134208566) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695823) (lf 8191246169420499304480) (lf 1695823) (lf 1695823)) (lf 7986798679) (lf 125353386082376))) (node (node (node (lf 1237127) (lf 1117021358502264856) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 123158993305676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769369) (lf 972891874627551300) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 11879587985) (lf 12482723880) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 101166479269930) (lf 16644571321) (lf 16644571321)) (lf 15772475619) (lf 3391821)) (node (node (lf 51129505521685) (lf 125355869110316) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027664488512367419458) (lf 101165136642070) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 129207784521898) (lf 123154362793995)) (node (node (lf 12013887651) (lf 8265060181606887161914) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 828759099599880230) (lf 14966972619) (lf 14966972619)) (lf 1121531562716496056) (lf 15435874315))) (node (node (node (lf 1663115) (lf 8412490002516081475612) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (lf 14094516378) (lf 3244331)) (node (node (lf 1220629) (lf 14227767336) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 828750301761896460) (lf 102816283967642) (lf 102816283967642)) (lf 61029942616135) (lf 3318163)) (node (node (lf 2080595991) (lf 1008911876090232886) (lf 2080595991) (lf 2080595991)) (node (lf 5436416069) (lf 828750302701420570) (lf 5436416069) (lf 5436416069)) (lf 131407411994799) (lf 918820090991050763)) (node (node (lf 125355399856260) (lf 139650460008506) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 8560226090190170095654) (lf 1728595) (lf 1728595)) (lf 17114587327) (lf 327704)))) (node (node (node (node (lf 286739) (lf 1144019866924613656) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 128655746220096) (lf 3288670245) (lf 3288670245)) (node (lf 52232775721031) (lf 891817192172601406) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 8634103170363527299168) (lf 106114751783085) (lf 106114751783085)) (lf 53332690018337) (lf 3440955)) (node (node (lf 86871553228934) (lf 11543167020) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028256) (lf 7674593213570546450452) (lf 175926223028256) (lf 175926223028256)) (lf 9076870068535266164902) (lf 3506547)) (node (node (lf 35736342732817) (lf 1144030862041055286) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921925) (lf 972878685319921696) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 125351036895243))) (node (node (node (lf 106501) (lf 1117009263874179096) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 15301640264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332287348761) (lf 1044949475108126800) (lf 53332287348761) (lf 53332287348761)) (lf 3293455)) (node (node (lf 2214731789) (lf 11543085096) (lf 2214731789) (lf 2214731789)) (node (lf 20669939732) (lf 139653278580836) (lf 20669939732) (lf 20669939732)) (lf 1859683) (lf 3342661)) (node (node (lf 10671595675) (lf 954857684774584364) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 6125039690877872898070) (lf 15235342531) (lf 15235342531)) (lf 16644907238) (lf 3506557)) (node (node (lf 2617548835) (lf 1117021358502264886) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8560289137286418513952) (lf 7449747535) (lf 7449747535)) (lf 16712130791) (lf 1008918473160097803))) (node (node (node (lf 1188972293469110276) (lf 774704900767809564) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 97318390243469) (lf 128656551526476) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007636) (lf 7969930297422576746566) (lf 136354476007636) (lf 136354476007636)) (lf 3391773)) (node (node (lf 1543675923) (lf 1026926274868150312) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 972881981371777086) (lf 16644571321) (lf 16644571321)) (lf 1876069) (lf 3211601)) (node (node (lf 88521223397517) (lf 9150638997438796218412) (lf 88521223397517) (lf 88521223397517)) (node (lf 113263053914246) (lf 1044936278686892054) (lf 113263053914246) (lf 113263053914246)) (lf 7315742765) (lf 9060286488)) (node (node (lf 6778298403) (lf 116560715481146) (lf 6778298403) (lf 6778298403)) (node (lf 16040845519) (lf 101166210383910) (lf 16040845519) (lf 16040845519)) (lf 1007725) (lf 16643981323))) (node (node (node (lf 81000834017446539126980612) (lf 864776894657511452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 9371972926716181774420) (lf 11879702699) (lf 11879702699)) (lf 6510321693) (lf 3457325)) (node (node (lf 5704491029) (lf 1053965465221333032) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956087) (lf 828755799320117260) (lf 69823350956087) (lf 69823350956087)) (lf 61029808136231) (lf 3391845)) (node (node (lf 6375596055) (lf 12885426230) (lf 6375596055) (lf 6375596055)) (node (lf 5973352521) (lf 7674701303260138422298) (lf 5973352521) (lf 5973352521)) (lf 1144045712696787118) (lf 9060139048)) (node (node (lf 30239321546787) (lf 8634031095177303195712) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 972878685991010346) (lf 14295916739) (lf 14295916739)) (lf 2089209) (lf 94563771711512)))) (node (node (node (node (lf 1106053) (lf 125351037042712) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 112155958018120) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 108863999754308) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 1302667) (lf 8634085118581622439964) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 126458870415456) (lf 97318457409680) (lf 97318457409680)) (lf 12986944728738600517664) (lf 3309887)) (node (node (lf 1677910037) (lf 102266124582956) (lf 1677910037) (lf 1677910037)) (node (lf 12953575585) (lf 891794094777991188) (lf 12953575585) (lf 12953575585)) (lf 57731273498665) (lf 3424633)) (node (node (lf 87045020344130017658339344) (lf 704566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 100344827939109294114947084) (lf 7305766425083811184672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023543) (lf 954865381221548043))) (node (node (node (lf 1409392645) (lf 1026943867054456856) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 16643981384) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 1071984267011932264) (lf 53332287332425) (lf 53332287332425)) (lf 3227925)) (node (node (lf 401425) (lf 105557411676200) (lf 401425) (lf 401425)) (node (lf 34638307581975) (lf 139653681234026) (lf 34638307581975) (lf 34638307581975)) (lf 7181492323) (lf 3293511)) (node (node (lf 12550660251) (lf 1026915279752052780) (lf 12550660251) (lf 12550660251)) (node (lf 55530505183301) (lf 8191075027137100775446) (lf 55530505183301) (lf 55530505183301)) (lf 61030076604459) (lf 3408255)) (node (node (lf 6644097059) (lf 7527136375461634375738) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 828755800930730020) (lf 6375989319) (lf 6375989319)) (lf 206716307161192) (lf 1106006))) (node (node (node (lf 1138699) (lf 918820090991149084) (lf 1138699) (lf 1138699)) (node (lf 96768634421388) (lf 1008922871206690900) (lf 96768634421388) (lf 96768634421388)) (lf 16644833497) (lf 3244321)) (node (node (lf 10134659219) (lf 589864) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1044953869060997208) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134568224772871192612) (lf 3391829)) (node (node (lf 87971467575436) (lf 954865381221548086) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035941177349128326) (lf 999881586957123606) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 125353386082328)) (node (node (lf 6778363941) (lf 8412724206189379584058) (lf 6778363941) (lf 6778363941)) (node (lf 12396576851988690042896) (lf 972878685722574886) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089087) (lf 1035913683047514136))) (node (node (node (lf 95118293049477) (lf 1144000075715231772) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 1826911) (lf 3375413)) (node (node (lf 117108525670533) (lf 15301640232) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405487) (lf 855785093665898508) (lf 106115691405487) (lf 106115691405487)) (lf 128108608643271) (lf 3408231)) (node (node (lf 12819112095) (lf 139646433034294) (lf 12819112095) (lf 12819112095)) (node (lf 58829174317131) (lf 7305649331493499338784) (lf 58829174317131) (lf 58829174317131)) (lf 974931) (lf 9060401192)) (node (node (lf 10846928735012546469922) (lf 1116998268757917760) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 51132995625029) (lf 891813893100847152) (lf 51132995625029) (lf 51132995625029)) (lf 2040001) (lf 105557411676184)))) (node (node (node (node (lf 1138823) (lf 1026932871938015256) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 14227767368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215052822) (lf 936857586492899398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195149)) (node (node (lf 1433735) (lf 136349911810076) (lf 1433735) (lf 1433735)) (node (lf 450611) (lf 136354475212896) (lf 450611) (lf 450611)) (lf 123710025179297) (lf 3440961)) (node (node (lf 2214797333) (lf 105564659515436) (lf 2214797333) (lf 2214797333)) (node (lf 12953460897) (lf 7674737328758622568468) (lf 12953460897) (lf 12953460897)) (lf 66527500738633) (lf 3539321)) (node (node (lf 106113677893777) (lf 1117015860944044086) (lf 106113677893777) (lf 106113677893777)) (node (lf 114362968260748) (lf 1044923081460056096) (lf 114362968260748) (lf 114362968260748)) (lf 8121147447) (lf 1008911876090232843))) (node (node (node (lf 4630683653) (lf 1117015860944044056) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 116561923440716) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972287513) (lf 936857579513495620) (lf 48933972287513) (lf 48933972287513)) (lf 3277079)) (node (node (lf 5436219409) (lf 139646432886824) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 936830094608564244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504023779) (lf 3195211)) (node (node (lf 18143888236565) (lf 8634085127377715462188) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 7305658333195195957270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 129207851638955) (lf 9059893259)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 1044936279626416164) (lf 14027448519) (lf 14027448519)) (lf 136905775456473) (lf 15033491552))) (node (node (node (lf 614411) (lf 1026906483658653724) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1117009263874195540) (lf 4228259887) (lf 4228259887)) (lf 14161633435) (lf 3211559)) (node (node (lf 10403111059) (lf 13690830888) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 828747003226963980) (lf 105015911211163) (lf 105015911211163)) (lf 127558718603428) (lf 3359063)) (node (node (lf 2214846491) (lf 12482723894) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 8560181045397803286550) (lf 5436416071) (lf 5436416071)) (lf 13503584176538181550126) (lf 136348502523928)) (node (node (lf 125905692565637) (lf 125356808634426) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912791199888) (lf 891803990382641190) (lf 114912791199888) (lf 114912791199888)) (lf 14093884496544902398014) (lf 105557411561496))) (node (node (node (lf 6346382602072256233604) (lf 8412580074508629049372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1053965465221333078) (lf 16040452263) (lf 16040452263)) (lf 12913153249393488019486) (lf 3506485)) (node (node (lf 116558232961156) (lf 15704342568) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144299262110) (lf 828744804740546580) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805324288199) (lf 3285391)) (node (node (lf 14966579355) (lf 1117004865827602486) (lf 14966579355) (lf 14966579355)) (node (lf 13893214411) (lf 8191102054232423186464) (lf 13893214411) (lf 13893214411)) (lf 1007667) (lf 918828887084204043)) (node (node (lf 1035923583015338118) (lf 8634085138372831739968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 7305766433879904206896) (lf 51132995510293) (lf 51132995510293)) (lf 3195139) (lf 102260353220632))))) (node (node (node (node (node (lf 548869) (lf 1035933474257109016) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 9371972915721065496640) (lf 2751782949) (lf 2751782949)) (node (lf 14497259730) (lf 8191246178216592326704) (lf 14497259730) (lf 14497259730)) (lf 3350935)) (node (node (lf 647199) (lf 954848888547246108) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 15435874390) (lf 35737416605737) (lf 35737416605737)) (lf 1144037465621381278) (lf 3522871)) (node (node (lf 10256632915856673923090) (lf 918828887084285996) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1581121) (lf 7305631310497920057364) (lf 1581121) (lf 1581121)) (lf 9076870068535266394278) (lf 3391859)) (node (node (lf 35736342749213) (lf 1053958868151468086) (lf 35736342749213) (lf 35736342749213)) (node (lf 15772246211) (lf 855785095008075808) (lf 15772246211) (lf 15772246211)) (lf 2023651) (lf 9060286518))) (node (node (node (lf 1597587) (lf 1026937269984591896) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1026943867054456904) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106603545) (lf 972888582535184458) (lf 48934106603545) (lf 48934106603545)) (lf 3211535)) (node (node (lf 7600842271574581133446) (lf 954857684640038952) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 9150639028225121796196) (lf 12550824083) (lf 12550824083)) (lf 123709622460577) (lf 3178821)) (node (node (lf 85231410240267290920763402) (lf 112161729380396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97322144410151951708749891) (lf 8781587009179482718228) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 136355080093924) (lf 3416479)) (node (node (lf 8265006124671624773776) (lf 15435874358) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465227) (lf 8560181050895361425440) (lf 5436465227) (lf 5436465227)) (lf 7986798647) (lf 126452897726536))) (node (node (node (lf 1368199) (lf 1144042956669141016) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 125358016593996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426767385) (lf 999913472794427460) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 14027071633) (lf 1144016568389681192) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 108864000188486) (lf 16644571321) (lf 16644571321)) (lf 15504007331) (lf 3457357)) (node (node (lf 10478164982626875817996) (lf 9150611975841031946284) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106405347394) (lf 891813891356016662) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1071985919098699946) (lf 85770966892568)) (node (node (lf 15235113123) (lf 112162668904506) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 7305703377987562766374) (lf 16040714443) (lf 16040714443)) (lf 1040507) (lf 15704342539))) (node (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8634103163766457532500) (lf 4228243495) (lf 4228243495)) (lf 122059885199514) (lf 3260715)) (node (node (lf 1677893651) (lf 1144030862041055272) (lf 1677893651) (lf 1677893651)) (node (lf 1564735) (lf 7305631306099873546252) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 3440993)) (node (node (lf 4228112411) (lf 1026926274868150326) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 7305631313796454940698) (lf 57730333745221) (lf 57730333745221)) (lf 140203773485263) (lf 954848891969896476)) (node (node (lf 1026915284114751620) (lf 12885491776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 8191327237512327004198) (lf 5839167571) (lf 5839167571)) (lf 140204310257855) (lf 864785690750451736)))) (node (node (node (node (lf 548883) (lf 112155286896664) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 9150639008433912496192) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775720983) (lf 972881985465417790) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1302673) (lf 9150539909450900865052) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 125359358771296) (lf 106114751766673) (lf 106114751766673)) (lf 53332689952801) (lf 3473723)) (node (node (lf 10134634630) (lf 1116987273641377836) (lf 10134634630) (lf 10134634630)) (node (lf 175926222913568) (lf 855785094202769428) (lf 175926222913568) (lf 175926222913568)) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 53330676293661) (lf 123151745466422) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 999900283084193824) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 442379))) (node (node (node (lf 172037) (lf 123151745466392) (lf 172037) (lf 172037)) (node (lf 8633859947400709554314) (lf 15435874376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882121) (lf 999917876880851032) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 3288473613) (lf 1116987273641295912) (lf 3288473613) (lf 3288473613)) (node (lf 169328146415636) (lf 136354877866086) (lf 169328146415636) (lf 169328146415636)) (lf 6913040483) (lf 3162439)) (node (node (lf 102814874558611) (lf 116559775957036) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734143692867) (lf 828750302432985110) (lf 46734143692867) (lf 46734143692867)) (lf 16644907236) (lf 3539325)) (node (node (lf 2885984291) (lf 16643981366) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 828753601907441700) (lf 5302214727) (lf 5302214727)) (lf 17114783975) (lf 1026932871938015243))) (node (node (node (lf 1188989885655154692) (lf 85765531172892) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 96768634470564) (lf 9150639015030982262860) (lf 96768634470564) (lf 96768634470564)) (node (lf 15034163412) (lf 8191291226307494019142) (lf 15034163412) (lf 15034163412)) (lf 3473693)) (node (node (lf 1812111379) (lf 12885426216) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 118755510911044) (lf 1531963) (lf 1531963)) (lf 59930162520101) (lf 3244369)) (node (node (lf 86322065875085) (lf 9371999926323713490988) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 891795194289618966) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315693645) (lf 116557292929048)) (node (node (lf 3020234789) (lf 9150539925943575281722) (lf 3020234789) (lf 3020234789)) (node (lf 1712209) (lf 891813892429758502) (lf 1712209) (lf 1712209)) (lf 1007709) (lf 17046683659))) (node (node (node (lf 95118293082253) (lf 954848888547098652) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 6241820749) (lf 3178801)) (node (node (lf 5704425477) (lf 15033172008) (lf 5704425477) (lf 5704425477)) (node (lf 34638576148527) (lf 7305676342096147333132) (lf 34638576148527) (lf 34638576148527)) (lf 108203214782563847118798886) (lf 3424613)) (node (node (lf 6375858207) (lf 1116998268757737526) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 891797393312874522) (lf 7047094345) (lf 7047094345)) (lf 1144045712428351662) (lf 3624206347)) (node (node (lf 30239724216359) (lf 116561118134336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 7674737340853250474026) (lf 1728707) (lf 1728707)) (lf 2089185) (lf 1053936877918584856)))) (node (node (node (node (lf 1204357) (lf 589848) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1008922871206674504) (lf 58827831877675) (lf 58827831877675)) (node (lf 65426780905495) (lf 114361557975108) (lf 65426780905495) (lf 65426780905495)) (lf 3293449)) (node (node (lf 1433739) (lf 123155772080156) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 128657893703776) (lf 105564995960976) (lf 105564995960976)) (lf 12986944727638820388896) (lf 3350935)) (node (node (lf 48929945346069) (lf 9371783753541599313964) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288670369) (lf 936830091722784788) (lf 106115288670369) (lf 106115288670369)) (lf 66527500755017) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 1026943867054456886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939107644646129676) (lf 891800691847757856) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523817079) (lf 1026922976333217803))) (node (node (node (lf 2483134469) (lf 1035951066443415576) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 17046683720) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 891817184522174526) (lf 66526963769429) (lf 66526963769429)) (lf 3277077)) (node (node (lf 663569) (lf 116553870131240) (lf 663569) (lf 663569)) (node (lf 65424633159703) (lf 9372063010803357253738) (lf 65424633159703) (lf 65424633159703)) (lf 6913024067) (lf 3342663)) (node (node (lf 12550627475) (lf 1053936877918928940) (lf 12550627475) (lf 12550627475)) (node (lf 55531042054213) (lf 8560009908611962896406) (lf 55531042054213) (lf 55531042054213)) (lf 109412288167125515646877738) (lf 3441023)) (node (node (lf 11208532131) (lf 8265006138411358617658) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 828759099465662500) (lf 7449731143) (lf 7449731143)) (lf 206716307161176) (lf 704523))) (node (node (node (lf 106507) (lf 954848888546983964) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1026937269984608340) (lf 1433647) (lf 1433647)) (lf 136354476007636) (lf 3277089)) (node (node (lf 10403094675) (lf 954875276826345512) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1071975466825269336) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13134568226422339960868) (lf 3424597)) (node (node (lf 86321998758028) (lf 1008908577555300406) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 69826438324327) (lf 128652189450264)) (node (node (lf 6778298373) (lf 123157785346106) (lf 6778298373) (lf 6778298373)) (node (lf 12396644407632502259728) (lf 999900283486847014) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 69826438225983) (lf 1053928081825431576))) (node (node (node (lf 112710479093893) (lf 7084387479601361141788) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 53332690001999) (lf 3391797)) (node (node (lf 85771907383428) (lf 1117018059967332392) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 891813890684928012) (lf 106115691405471) (lf 106115691405471)) (lf 128108608643239) (lf 3457383)) (node (node (lf 14966595743) (lf 954875276826345526) (lf 14966595743) (lf 14966595743)) (node (lf 58829174300739) (lf 828753601639006240) (lf 58829174300739) (lf 58829174300739)) (lf 974899) (lf 1105960)) (node (node (lf 10847144907794660253730) (lf 1144019866924793920) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 51133264076869) (lf 972878686393663536) (lf 51133264076869) (lf 51133264076869)) (lf 1843393) (lf 442392)))) (node (node (node (node (lf 1204359) (lf 1053954470104891416) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 123151745466440) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 972886383511928902) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 1695879) (lf 139648446742556) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 139653010145376) (lf 483379) (lf 483379)) (lf 15101321425) (lf 3473729)) (node (node (lf 5972893717) (lf 9371810775139363586092) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 7969885233938512265236) (lf 1597507) (lf 1597507)) (lf 66527500738601) (lf 3187075)) (node (node (lf 123708011454621) (lf 1144037459110920246) (lf 123708011454621) (lf 123708011454621)) (node (lf 114362968260748) (lf 7453376406470775062560) (lf 114362968260748) (lf 114362968260748)) (lf 8523800679) (lf 12885426187))) (node (node (node (lf 10000375941) (lf 1053967664244621336) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 9150539935839179931724) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 972886377069330500) (lf 66526426865689) (lf 66526426865689)) (lf 3293463)) (node (node (lf 10805715085) (lf 864793387331960872) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 101165137092630) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15772459235) (lf 3244363)) (node (node (lf 18143888236557) (lf 123156845821996) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115943860034904068) (lf 7674593214670058078230) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 130857656139978) (lf 9060024331)) (node (node (lf 11476983971) (lf 9371810782835944980538) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 7674737337554715590692) (lf 14966989007) (lf 14966989007)) (lf 136905775325369) (lf 15033171979))) (node (node (node (lf 1155211) (lf 10469310492) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (lf 14899888330) (lf 3309863)) (node (node (lf 12013723795) (lf 1008922871206674472) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 7010456379322219577356) (lf 104466155454634) (lf 104466155454634)) (lf 15369781412) (lf 3490135)) (node (node (lf 2214846487) (lf 918839882200645686) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 7969930271034297679894) (lf 5973286983) (lf 5973286983)) (lf 110621361574202983892762670) (lf 139647037456408)) (node (node (lf 94569074278532) (lf 9371972912422530613306) (lf 94569074278532) (lf 94569074278532)) (node (lf 1008921229322190992) (lf 7674737338654227218470) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783967) (lf 116553870016536))) (node (node (node (lf 7526974222789667537028) (lf 8486367050803601473564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 15033172054) (lf 16040583343) (lf 16040583343)) (lf 17114603743) (lf 3522869)) (node (node (lf 116558702747780) (lf 16643981352) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019871287689390) (lf 7305586274501646270484) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 135805324288167) (lf 3309935)) (node (node (lf 12819095703) (lf 1144026463994478646) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 8560036935707285307424) (lf 129206509478091) (lf 129206509478091)) (lf 811091) (lf 954857684640038923)) (node (node (lf 126455045701766) (lf 123158187999296) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544200349672429731908) (lf 891809487940780080) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3219847) (lf 1053944574500093976))))))
set_option maxRecDepth 524288 in
private def p18766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49a036c05700d9086e02d821a82530164094406980ae01a21bdc05d06f50de602e837880d7015c035421d80b608722ecc5c70bb10b4e2e582d285b3172c16c42d78b960b5a16ac5cb05a9176e2e385da8dfb1c5c38446858e2e1a12377c7170ddd1bae393870c8d8b1c9c362466b8e4e19aa326c7270c99180638786008cb31c3c32c46358e1e18d235dc71f1a0117e638f85f88d471c7c35d46a18d461a82349c6a30d2519fe351867e8ca31a8c32846e98dd61ba236cc6eb0db11b2637586c8864f1c0c19346f98e061be237bc7030ded1b1e38186c68d731c0c35c46f18e061bc2301c7330c051a5e34b87008da71a5c36946ad8d2e1ab232bc6fd0cad17f639085fc8d531c8435445d38e5e174a392c72d0ba51c3639285d28e171cac2e947058e52174a2c2c70d0b091a9638585848c071c142c243278d4a0c9a009c6030025180630080128bfb17f400945f98bf2004a2eec5c70bb932260318c8898d301246344c73818e31ca040c05f01010e26032838883ff011c0ff41fd808e07f2100c047040108ce0318232845b018c116422f80c608ba118c063046101fe02f807e80fb017c03e408380be020a086c045021904e6030813886a301241a8435380920d4a63ac32918e9080e0238202821701140854d1d899200aa68dc67b0cdb1c0c3364cc9816a332268cc17302210d5602483549a2f031c1f04d158b861152372c49d0ccf05dc24346498cce192234ac6e50d291b0e34b86c28c871c7c3214d1380ae02bc11f803700d118ae0e98c64811318ac0444877877e029a302c60500d921ae43582ed10ed18de37e8636851708d41454ca386120652312c08919461892688c6af0c1d189e04486bd0c4d32c61308cb08d7b1c8435e4cc38112330c0844d0f86ca0f4a001c2b500051bfe016806c8abb1b9437f855c9a1b024c14b4d0b8c261992317c62f0111342608c81089a0f023c682c0a10529340e30986ce99d704646754d018c4a02220f4c1e903ed1c1e39387070b0933fe17588b29973129c1f0465f840e00c4026463f823202cc104825b000507d624783d68007000c372865f03ea00340028cb88007185c31f800299fb035467c4cfb814a0f8267cc0450302043267ac04501aa33d2355c70f0d55043e022810e99ef011467ac17302191ade34b86b698ff054463f46058c0a02220efc041049606e40ef4cf38c26187a674c0a119d1086602d821899e30a1c1874cef85d60c2a676c7350d171c9c3454ceb8166057c0ca81070c761952333c6fd0ccd33a6047829699cf031414b4ce58da61a5c311465d80be0304126865c99c71c5434e4ce18b6a337e2e987130e4e1c9266ec04501aa043a39cc5970b691c5638b87148c5b18b404446df8dbe1bac39c46d58e4e1b5266dc11305591a6614f82ac8d130c2c34c86888bbb168423c85dc99b30a7c1554cd785420bc416a47318e661cc465446338c661c843084cd58782029a667c29f199d198638f866099a705fc0884cd18caa184e3878612822301140884cc984123322667c2ab192e0b52666c7330d11332e06384a7035119c665385b48c3b19c430e46638cc619c6338828a999300bc0264cc78e421872657ccaf0515183630685dc8d6b1834654465d808201f232dc05b0362331c10d865d0c0f1c8433146058c4a1c7c30d45fb8d6e0224303862e800f196c32f85fb0c0a183c35a80068c5318a40444007800e0142358c70f0d61331e0d881f68007013400181068ce31c843384cc58776029a660ccc1011118ee387863a998718ec3878628998318ac31e81068ce718143394007800e0d1a31cc71f0c7132fe0268cad811232b430741fb808e07ea65ec71f0cb5191639086448d5f1c7c35745ff825219142ff8cbb8c4e0222085c0d5021532e6083804d0c721c7c3074cb78ca632d639086329967181432f41e98cbe0224302862c83c3078400c81e8996306c40fa4caf811219bc656c71f0c4932ae2cb85db18c3317c2d94723803600a40ef460d8e621834343c7230ba50c062cb8c6085ff0c0405082fe8c17182c3434c97992e1a220e1c1c10386164a654c5971935324e6498688994f1c4c33bc7270ced182638a86090d3a0c2a652c2810615328e2fd86cb07a9328605284868d33183434c4c9f8b46177264ec30d057a1a64340c7330d01326e2e385dc8cf319e418686090d3932663988c978e6619d20dec2ad0ba606f433c4c95820a0af2384c7090b091b5e38b86d699271ccc3884c918c121a1415e46dd8e661b72647c2e105c60a941174c8d8e2e19e2645c5a9085a041420d4c8984ea08ba643c38507351b9e24983e38e2a1c5c37343d987b2024c1f14c858b460bb415d4c8387ce0ffa640c2e105ca018c0dc8277045d31fe06a80f698fb03dc01281e498f717cc2974c798126028c0d1434d80920d3231ec6fd0c790d3e1a784f589ea13f42c94c778132027c01541bd8e2e1ca20ddc1bb037a164a63ac04907860d322e2c3cd014d06ae2d685c4834b06ac04781a498e71284638c3bf07c131be139856e98db05dc0d085f7034531ae1de83e098d30ef41a64c678b3a11142db4c658b6a134c631c7130ddb1c9c3764c618b6a176c62fc71118bb1ccc3984c5b8b3610cc2db4c5998b2298c53fc42514fd3166215843714b5315e2ce85b698ab172c15082e905a5080e0df82750405) (ReplayFast.packedGroup 6 0x1d363a687530f66110c3d04753885a10c43d1474d8ea61d342148750969734b46054b419a5a301a18bc31715fa30bc0248c21008a2d2c20887b495fb027c04d85ed090d0c5e04f809b0bda121c18b476d8eda046408e8afc8edb2c1408a8b2e8b7f007c00a80fc862f1d6404d808d008a30ac2e185bf168206a47088b61062e1db25a0c7591856170c023804516fa2d8c5a04b7d809204645be8bad174a0d843b84b63809201145b18b5b06c2082c3b84bc185da1c045d9c30b0d421cea5bdc13302a52cfe33b82ac8f4f1e8c3a681930f35142e08c811d16010c5e00a8021176607942858047008a012c3c387a703e22f9459f821302322f2418b8b7a97570274046829696fb011c5be820b17591d9e3b38dfe96f7011c5bd820b17552ece0238bc10422082c5d94bc1808e2f941038bc08edb1d243ba81050ed9385e1048207176d142e0248047097a142a70ac0491c2708245fa4c2b9856384604f808d07c107a612d81e8993b05940b38c9c9c1f16342c881c8970b0c841ac834487970f2c1aa4b7f970a08245bf4e0d8146024c0d44e0b8ac613142824e0984be02bc31441c3838607ea703c0e1021919a610d86690d2e156a702c04309bd380e0c98d510b7138062cd859d132937fe3a380ed0e9d1d9e07480eb0ecd37f638986ed09a137ee2c082ae9bf312c42684dcb8aea15dc6e54df782ea36426fac5970b6537ce1c283a09be301ec12842478aa2074414382469bdf0bb41864ded979a0d6c5e74deb97862f4429a8bda9bd31c1464682aa95db08fc5764de780ca01842314d939b2612521ffc6d907fd2c0e2aa85da95b32c14581813f15b1379638986770d31378e156867f0e3a16da392c0e50e49378602f806304a1377e2698ddd8de219ea6edc29d01d20ab26ecc29d0559355e02f80611aad375e17883009bab1c4c33b8cd89ba712c42694d57833e0552392c469086e1c9438286d91aad374607e81569b9f03940ab4dc780ca01846e34c958b5232526e6c3e7084e10026e5c4010db70ab433f86da9b93017c03081549b8f0fac2324dc5805a01326e1c70b0de213426e0c2bd1b7616d26dfc5cb0dd5324664887369b7b0af46ddc60b0e3936e61f0839e9ae735cc1ff41c5838a071c2c94db7854a36d62c981c705c936ce243808f07bd36c606483de9b5f06b42fc4dad89da0d2a6d5c21317b136a60bd82dd0271369e2cf85da9b4b03140ba80a69b4703146d0c177014d367e1e583529b3b0ef41ee4d9b837208b26ccc5170a2628b2398c7310e21318e63185b489ab12c426a4cdf9b22029c03082e48583337c62b42b9857215dc1604d97808603f26cac27105f9364e3748724993f00f464f4d9180c609dc053463386d20fec027863301e1342e68582189b1f08e46c6c1b10431362e12c81af046e086a6c4c3b709ca0d1a6c3c17901ba04326bac3c31ae936160bd82dd04ee0bf214cc0c101010a4e14c80910525360e646869c9b0301ec0ac40ff81ae04e207dc0ff002e03ea6bfc277060935f61f584069af7112c2054d79879a15ba6bbc0c307bd35d619483549ae71b643924d418a9235022bfc6d50dda13442bf83fe9ae311bc19c83969adf0fac2044d6d85d60b5a6b5c07b1ad304cc0ab4d67853a0bb415e45378e161be429b4d65844e0b926b1c4bf0a7d35861c2845e9abf04cc2304d5d8b2e16da6adc2770605356638985b69aaf1c5420085750b6d355607a8408828f11b40a34d5387d6117a6a8cce30619353e07681489a9b109469f4d4b844e15026a4c5d30ae216da6a3ccdf0b65351611382de85b30a7c16c4d43837208ba6a0c05d00b634e269fccdf0b6d34f62f382e0828f016402b818f028d34ee38a85b69a7312c429b4d3780860792688c3471a22014243bc177018e21da667c033016a084c1b58050997b131429f4605815e0e3c01c860498033004602836917fd30061ad835f180132c606e8cf68e5b01a46678196820f05ac15a8106843b08243968261036233243078cbd0cc232c410e82b50e1934d60588039072601b2071c13901c6117a699c31d02a212ac0d24d1d89963472698c3bf090d0cb6196832b0b2534be1de83549a5b032414b4d2b87561aea694c02501ed349e0168365072634960278cf399e601aa1ebc6d307ad348e25f84da852309cc1484313862609c4673412784ca18a2006c2d104c6190c3308127001a0872093c2d102ce049a32cc2f7014d17160c185c483b306bc10d865903b134861908344999f331c32946a5879a333a193c3270d49171613f85c49a3f0f241a94d0f897e1512668ccd1032d333e2f48cce9a13190c094472b8c2618d431d872b009d340614f82d299af0e4c0354721817e1c82667c27f0add32ae24c83e0993f0fec07846638172198a396c0b504b208dc3964c7d8c0619d2399c321068d1cbe2f4827f0609198e12c86628e5b06bc018821b1a160132395c0f108460422394c5d30d420c322f1c27f0bc60c12393c259046e06bc331c6630435196632c86648c3b1874034472189560f822ffc05d0bfd181602b86048c1b171c306434f80920d3a38fc0b71a1d07d61d581f48d6b171c35a43018b8e0c0238bc04318f91c3e0af8d088c7f057c31f46ff80ae1bfa32dc2610cb51c362e58cce8e13172c66b47038b8e32aa380c5c7193d14e62e485388a6f172429b412780b2)) (q (ReplayFast.packedGroup 6 0x1345ef8b5715f62dc40af807d027208d416780030cba09245df8bef0cbe06b41308d0a8007007c04d8139059e01140248b57008e2f7c601821919920824001860f187219846d48d8d17dd0136024804506ca2d3c1b28049008e2f740af8007019a04ec00f83650e8e04f40a1811d016600bc024804d15762bdc18c8af304323324104863f0006183c30882b705662be431c8da90e1e2bbc02d821d0bfa1aec1f4837709760c9a026c72b0092001c026860786322bf2026c6070432026c00f815f02720b3c1b2811d0166012422d8bff1882082424783ab0006013461b87a50e89181e0468015073601fa10cc049003e096c133826117fa36a45f5404d811a005403e823502be033408e80b3005e012435d8cbb1982183c303804d19921c0c0f6875d04322faa3a3c13d00922dba395c72b02be0114024816316b6127c708472b813e023439583e08e071c0c02487b3040e2ee2395c0070f6a19543b38613023a02cc0178049008e01143a38b3d019a1cac2528be08e8f1d9c08e80e5013e023466484a50e8e0f7404e808d0092360414a8c008f6b1224003811d0166065c003876782760394252840b0ecd1dd624787b88ebb023400a824b00f917f602d81b10bf91cf6089875886e3163420441b3881e10a421780050f81001e0d98007094a3844003c37106d60d9400381b30092307439e8c508e930464668804c8e7b170c16685f708a912a611f806c86e3001c0d98049182a0dc439e874909522e5a3a4c049008a2d3c08c87588e7b012461e836f1a2a310a1b8c09f011a0f8402480070366011c5ee8045169e129c5cb811906e2082c3a446b9897a136a1b8c007009201145a781b3094e2e5c08c83cf182a107c62183710b861ae43ae80898e3216e2003c35d06b6001c0d980890e791d4620a87508e7b027c046804516a212941f044198b3616da0d9c00708321ed402480450e9e06cc39e836d16ae300c20787748f6b01143da835b06be2d4c00380890f6b012402287b516b20da45a747b59c2201243ac811b023212ac5d147a78b6a329c15647a5813a026c2fb85ef06091dd610487748ebf17dc1f04419800e0c6402480450832307c5a3840f02361d4220cc35b06be306218cc3191755022620a87b4800f001c044841889af377426b474f86be0d6c1ae8c448e7b01246268365187d1c0e14082090f65106604e80490bee10642258703093e2d02381c0491756300c1b68c04889717dc04e835d06be112c24f8bab1811112e5a58c528833011c20c835d06b60d7c2258c4b0b7f17bc2fb809d01360114251849f17522d7c31f82b5060a30ea225cbe7093e2f8a20cc0490832307c610836d093e307220cc5f30bee0b1220bc7310e7107a610281e88113107c00380890092011c022841706ca0dac1ad85bf08961c0c6278bdf16ae12745d080b30232057c3ae87510b3616cc38987110cee317436e841908fe1d7c64d82670006081c1574703883e01240228499094e2d6c5d281190f4d105e00384170eb117a65cb835d1731142e62384a71735105e0248045082e0d746208b4f093a1e9220bc417188e2d4424e81191731105e24c84a716aa04645cd4007800e1ef21a0c577055907e638986771bb106d615a8c38836701240238be106da2f7a044c089009206cc58a8b1c836701240448b21008a2bfc7088499163e046c3a8842f08461d746bd874e8113027c046835d06c20d7c0448b29164a32ac5954089811238441ad835d162d02261ad835f06c20d740038045163606d45888b230b86127458480b30a162af40238b0d1622011458087510e7a1d741a18413082e0d042d98711036602241348267164e2c4c38185e8836b126458c408982be022431686571966057c0fc810505960c1c0cc41b3836a06cc30140098d661ac431e862900120422003c489000d2cd6258854909a52cc6297852d0ee312f426f4007800e1dc2597c4af09a11dc63b8835f06b61ee404f808d07c231123b8c0050ee21ee404f808d00920f8462645e98bd21d7a286c6770561142628685870a112cb65a2811917112c1e1ad8c1695c32b845b3814115cd2b860a1813d15c11ee61b2836d06ba00140248455187d10662c1857708311e9e3ae87510b3616e438987110cee1b74156858308311e9608c8b968f3701240228b33022a2c1a3c3c5970bb11dde1c2853e8ee3110421487b88e9b01ec1d14741800a113233cc32506f117ee38983178cee0aaa080cde50b71001e22a8005862e1d342fa80050b86001c04e808d0092011c1ae8bcf0eee0a5c70a4007800e1d62008c6790d31001e04d85f5011a06a43a680050b860c5c0248047008a1d043d3878717162ddc5978b8f07520ad405b8101020a2e1c3978b9304d217ec6d64005813617d404687590352011c5ae8005023204543cd87710f4a0ac433b869b061e0a041098b7e800b2d7404d85f5011a06a418b87a7016e027c04d8049008e011459a8b3716662cb4243820b075213a40038005166207da002c011000a3442598c26904ce2ce42f48b3096bb026c2fa808d0eb206a418b8049008a0dbc1ae8b5d02322e9a3d2c1cb03a613843d24b6186ca2d3a58ac04906ba0d9458a4afd86ba0d9460a474d8bea1d341618afd185d1ece0248047176208345e347a398fa0aaa3d0cddd05551d4e04f809b090d0c5e2fa82c3062d) (ReplayFast.packedGroup 6 0x31943898581062d1e862bb87a09737039420f850d8a1a16e2554c94f0aa22aa2510c42b088228825ccc2ed0bb92e560ea81d3115122be0ea81d3115d2e4e03b83a2971f0b941708277045d2e0e16089a497030f442494b7f8b1e0b7a5bec62b11411dd669f87050aee1dd25aac1cf11d513565aa84d49233152448c4b7981ca10225b8c41f16f23762445cb7108d611b44454b7981ca102a5bac47310b52dc6521847311212dbe1f58b6780861022304c6090b692d8e2a48c631bf12d1e1408b468de7154437543ff87fe1bca5b0c1d503a6228a2cfc5570b3e17625afc29d0e0e35625aec3390afd2d6e0758aba9233153448c4b5983a622c2438c46910e1169e14e85a70c052d5e1738ca4914f074c4534b559bba0ac25a9c13308c216342c88c8109bd2d460ea85fb8bf6315a1fec5b70e261bb433b84d507fa0ac25a7c0711ba12d2e36d8476968f06141874b4583aa2d0614e82aa94f7109421b8a7a967b15242a6854b12492ce621b8b3781da2aea599c04100fd1ca6176872896630a041274abb9b962aea595cca70b652ca61f8813708c1100e33e867f0db2174c2bd8402800b153c0024b2786520f0c1c44b258aae369a2fdc29d0bf52c8e2d6850e96431a64156829d12b12c7e0c781891069289e28685b68eb31d6443e4815902a289c2238834902b11042228814860b028c18247d7831e1f5a1f1c49507c616ca58ec5971a752c6e20f84068f670bb43d94b19966213823a2c59b0e892c5e1368232962b009c00d80fc962703941564b1187ce1bf2586c0eb05592c26140830e94af10ac52b4b018a9234e257fc3cf0e992bee2d182ed0bb52be6072812302ad2bde64b8d0095e70bac39c8c931a012bbe2d7850e8f4b1e9439b4ae7886e109453e4ae1884a10ec5114abd9932176a55dc5b70e9f1c4c33b86d50e9d29be2c184008ecf171c3b343418dd61c143898c8d068216d244ec5250d71219633a82aa90bb155c54a47518aae29ba21cc4390ea114362868712909b02f43124811896218ae28f862a900b006c0f247c1851e09523dec2d9192e33623dcc7310b6d14e625a85570a711ed604e802a83f307e462b47b39aa2315a3d2c7150e711e6e44e80ed14e91dd664682ac8ecf1bac38987388e1b0bac386475f84da0a5a3aec7130b651d660c58804886b10d421b842114491d4621a84211021069e0b881a68a6f17242a485368e9f10042c182ac8a6f12c429b47498b8e165c69f47478b3634fa3a2c42b1a7d1d0e05987488e831114701472d815a1cb2002c51300091cfe02b8e088e7b0efc6d943198a920c6215bc3cf056d12a601b84a88e5f02c466b472b84e23692137c0b11a4d07d605d81f4838307040ff4219874e08620dac26f036913562a484d48e1f0bb4380470383061cba37fc0ab0dfd16fe2df80810cbf006400d822f014a0e2231fc13308c5181e09985fd88c2164417245e980b2016c16c45bf8122024c1178029071115ae1e68279014d142e0ea8244897704cc145447781d63732225c26f04010f2e012801703c90dde0db81fe865f12fc26e4327878e09e429d856a86330ce426a431186222a942a78a4c8623152c2a48a46856f0d7400a42b38372078a145c3eb08c103fe0be80fe843b165c63085d884330c8c1c6837883ef13e41e541e9837e32220dac4fb040106ce26483830a7d05fe0bf81cf03a621920bfc84d03aa217204fc17f06090236113824e808f109c216843314c9001e2a784d0800b16642578dfd0b69000e0038005000601141af835b16a5001e02380050006027c04683e1000d012630786a306f1011e2528003000a001e022835b06ba2d42002c0030092011c1ad835d03d200140d985e9093a06d42854005808e000c0038115000907a600381150006011c00284a5008d06d600381150ea2000a002c4550ea200120d9c73d000d06b62ec8c5f0b6d04e60d681e8820f32cc0fb409b82be02e466140478136000c1ae835f020e011c5f18007022a1d44629800306ba0d7c2df844a820f026c003811500061d4424f800306be0d6c625409b813e02341f0874f000501363af8d2c803f05b420a81088007000c003801f009a04543ac404d809201140d9401f8956384200ac01506ca0dac6284015987a0dbc62140038092000c5c5801506322e0a00ac007009201140018b33019a011c5bc80e50f36026c00f8cc904b6183c3308639020e2e54026813b002a2b9c5708da902722e041678d8e802b001c0018049009a04ec072879b008e2de466486170ce6096c10480b5011a0054145807c809b01240228b33019a03943cd804716f233243078611196a331c05a802f01e201345d08b9706660cbc03585fd15ce2e040ef8b751b5e01743a18399173d013602483cf06ca17a2001c049008a1cac00181b5009a057c0d9cb6116ad0136003811d016600bc0248047008a08645ef8b5718060334664820904b6183c3a4863909121c3c0d98c4d0e7e013210cc007023a02cc024804706ca08640cb86550c2608746648bdc843b01245ff41b58092181c0da421989121dd20dac0030e56001c0248047008a30745ef8b57019a2eac1838311036a33aa026c15f019a0474059802f0c1e184430a86390d7632d432b870f01e2065c1f9848908ee1d02001c72b000e0474059809b011a01240238045003e005409d8143027a))) (q (q (ReplayFast.packedGroup 6 0xff455b813305c20b9417382150cbe15dc4d681d5055d15de09982e5042a0b84173846907fa1bac5ff85370e6a15dc1b98bef1935197e37e89b28b53007426ac59110590ff62a8854912990fde5a58a74855f04cc2d1829d055e183410a84750bf9007600e83f707f3027454743f787ee007404e8a6908d20fe44a185c907fa24d21fcc3f7013a0074534843708d20fe21fecba117c50fe655285c90a9a0b043a3899087ef007404e81c996962aaa05ec0bd07a9071e0ea88e081131a8c30d40818de2022200ec5f10039008e2ce8b5e803b00745318023039217242a481c70101072649e8a7d1332075421285fa838f173c3da84b1038e0754499890b084a0f9c5af41c787fa0fdc1fc84d481031c145f18c8d12662d144c7402396962a7200ec09d174216a40e481c7086e11a4099808115762f8401180e50d4216440a9815708ca061403b8381003a0c3218cc1231801071e5a58ab31696072423485c909621c1464686ef038e075449c8b11121d071e5a581c906322d040e3897c8b5302742d485511232246a2d4c1c90cbe16a24b0c71312c5197e21b846912c116a60e48469169627d450783e70b92152425887050b5225ba0e4cb4b14ea197c0e3c133004616446af8485054e300c07e8071018e0e8a011c133143a008c5dc8c8105ca0b845c781e905f600640e38b4f0391287e09983eb143e11946aa8a7e980b17c441647a3853a1e8a5dcc0251771300e0d480fc90bb217454f4b0d853a2c325acc1d516b11bf60ea829d055d16a614e85a90df92c4614e85a916212d2e2fa8b4a97432e842a6854912892ffe0ea82ae97631c3c64c8b409753074c5284b539b6a2e3a5a5c5ed08431084416c1331abe11944168bea964f11a45344ab988d224ba00ec2e7003929fe1c0867c88430fac2104a5d83a622b2528cb411bba374a50fca1d00462e3c17282e1003200840128277038a0bec05383eb169d2876241837d08c527b60ea8de891e7073c4794813865a0d5236dc0eb0db503f60a98155007e03f2211c423143e109c409482f891e0e522ecc0e1021d10f605183de8847108c21e882e813b02742fa85d8884304cc210494b87a2279a2ecc09d0bda1762494ca5b08522872392c4011752364a2ecc13316a620b42cf85910b7f2fac232459f85ca35fc170443581d62d2a210c59107e22e3c00c8a5c8667024c243409d886a16fc19985f116a611d42108a9d156e252c099809d14ea11a4375873515662ae44d787010b3e168c1738aaf0bb20b8c170855503d216442c5850f164e1192210c33316a611d421a84210266252c2df892908d210dc4f685c91b260614392815293db10dc23485f112961d2455a4929947a11ac62c8bfe884310d44a58bb108422a5c4cd85c914fe0b02210cbb1086a2ff2199c5bf086a27b44948c0314ea11a45598a511512172421083e71ae60ccc51a4ab78b8e172455b4c0393da2a7250cc3c5071127b621a85bf129627b432f8469086e020450c4c0181ca054a50cc43708d2252c4b0465f98b2252c5ad865e93db10d44a585bf0f6a2ec4522846f18b234fc04085c913f925865068a1912d9197e04089ed14322582040c1330eea2f8407286a10102054c00c8185171e0c342c882e708ca197c1714bff94e228644c44bfd88de29125f7c4750c7d2d6e2358a3c8d4f10fc5ad45f98bf21a9c19e4be38b3635325dfc29d05792ec62df8a629433172416046e78dce16da040c15302ae02fc04048e197c219fc155857d0aee34fa469c8e10a2e146446948e19432148c4704a65853a167415d409d8b1e130c5c7401d85c20b8c00e82a50139297607e8be28bbf0a1c185443582662d4c21a85e505c20b8c2c8858f054e018c23285df00ee38140ab443582662d4c4168435090d20b604a8bb0886b0efc1be839a803b018400e8be6845319f416f41c98042072411480a6808f299421a8be5105a011c52e4a6594ca29fc5f7409d813a2efa532ca5514ca10bc50b4509869a1422011c06100462e3a5f7ca2b08462a025f5c3c5090d027604e822e97c72f8c170817502a52f9e17082e300c619f25eec06100c60b8a5dfc67d00562ee60978b8e8f531ea42198447143d1ea6409842f105d000e00187a88cfb0a94153802a8b7f2efc5ee83eb1b8e12ec0998483090a101c204847508ca107c07280f301ea0dcc2ef838900522e3c14d85f10b7e0b9c4a58be7055a19f433f86e913d211ac2e98bb909252f9e156867b0cfe19dc363869b061a06140c9815500ce208423583950ba62ee62e48bb892c716dc2ce859b12c516fe64782e3012216fc0d4815497cb10ac222883097c7054c0ab80bf03512f8638e8d4897bf030c1f04bdd977e2f742f68a9c97bb2efc1f58dc7097604cc20384090906119420f80e501e603d42ef838900522e3c14d8de30f6b166c2ce898e8bbf04cc1c085df0bca36dc3da8c8e979303c465b8196978f11542034bbf87d6371c25d813308ca0f145d884869297252c2a5854d124d2ee61e88a3092532ee42a5854d12512ee64a68553149d2eb61f2858317592ece5d985da976302840c18c8e843b11e4215821c975b2c4c2044bab80ca0f0c5938b4f014d0abe382870b191a19b4157824500ce373a5d4c0e5030a054a5d2c1cf1681252e526855312952e86552855112951dd63ba85710afa378a5cfc739062f) (ReplayFast.packedGroup 6 0x18ba344cc5505d21a22541c335000d29fe572813d15b929f60a08b6494c329ec53088fe94f729ec47a851311f529ee28c851f154529865558515155d29662908aaa94af00c40274a4f805a01a2084c0d1021128ce06c80f6845b071411640e382f60b740714a21805a013a16ac2a105a9224e0c0811090ff1ab431147d591261f540c9887e8a4b12f429284dc837f06fc13a81fa943f05cc0a94a1d84e63434637449387720eb42494a1b8c7618041f487c88dc70e14232427d84fa080220dc0eb167d0c5e18b857308350c5e18b85b48c8b0e9c1ea447d88fa04a432286e2926f0e1c22f4703873235da212c425126e3572109c2130e0501160228be701ba00aa507c4ed09ce308a4fac8fd0a9623724f6c5a319221c024d9c17100c2031c66248f3805e033c09e80b3025223cc02749ad876a2e124d0c3a908222e124c9c3af064a0d124c7c0cf02ba04a24b5c369071e3492319c02f0c6513ce25f8540847b13cc11e82be8a6725ac34d42b597aa0ad4607441381ca35ba11ec4130c0507661308533047a133c0ec4981898a352a4bec5a1192217724b7c1330b220b822c4c58b0b1204cc69e8d5e92d71a2c4a7496381da37624a7c29f05a9253615082ba92870d6c624493d8b960a7c301493985420ba415d49378e261b54641437186e2137a49acd4b044e2dfa499c07b074112a605784a88db7057464e428f86ca00cc027428d851e0a34053447788ee0a7c36d492d9aa216d2494c29f124703a46f1492184e6368a48dc18f08da125248ccae71436110453047318e6237d23e0c06f0f81243e6ba8d2f0735130626084da91e7191430847f385d61fca181c18306051d16235874491a3356c0ba817b02a9231e17686088b3f05d42cf48bd85d62af466c48b9842e090a400c29f100122de38e85b287db0fb420448a797d22bb45da484583060b82416c2e905a9207617682eb1205200617582d48fdb34c423145fd826217f23f4c48708c51f2e13682730a8110f6047843c8e5f00e439747c9819a04223dcc3eb178d1ed65fb820917a91ea62d18d668f4b0bac18647a387020e6a2ebcc0f185e175c619438987e204c41c48a1908c90e2622f8461071204c463b47a1825a11823c5c5971b7a35723c3c8bd118e0ba446847478e8e33fc45a465f8cbe385c5d7478197ca1ea23aac1cf19b1197e106865e8ea70efc1ed474785da0bc445f41ad8b2e06b216bc2eb193633b416b472592d6155c4b4470397f208245ec46fd88ea179a377c07b073d1b7e6078bf706122e3236bc2eb05a51ad61748800887310e4494465f9c2e2f1206dc6850e6d036606c80db0b25084e109820b178919666ea87388c4b07c464245fd87e211822d4c4bf044e15042d481330bfa1c0c17145e78f4a1e1a2d4c4bf044e15042a280650bee16a217ac2f50cb116a62d481330bfa0b8c2f887530b8916a6037828f04a115de545842f146d135631588e48843108449084470fd9108621784330fd10ff65708a5b086620aa1fcc4d705550abe2cb859d13610a960ea8b9e83cf147449141c9826611920dec51d0a3e235207ec2ed0615027609980fc80430754453401d80420fe40108b4b013a007455381bd08562a0a0dec09d1696008400e8aa71286268447985fa803b06f400e8591180900762f38021013a2c9c04e80210392079c00e85c902660b841738ba117061ad41608479132106f60de842083cf29ec52b41bd803a07242e48021013a0fac2f38dc70536162c20480e5055a19fc38e81e7037a11ac1528a1f103a319c4bc42a58eaa319c3c541e7803a371c010809d0a9a2cf43c08a1e839302740e48021804216442d48b1b055e16a40f38021053616443da840901ca378a0f3cb4b0aee079c5108845088628ca0f3c5a90aee00840f3829b0b2210240728de30b3616744c941e783ce135401041e78aee2d2c4a681d50f920ff43e585a900420a942c58591013a287c2f88409149e03d423582c703ce2b0c32f45a98b5200822bbc0210536164409985a9105a357c232837308120394156867b0df22c0410a85e505c50abe0108591055e2d2c5e3441b8f42134a010c5e70042106c49e81d50aa20abc00e8a9b0b2e2e7c28f88ec883715dc2588549055e00843da841a8aef007441683e5055e00843da84b10a92172431580231171106e31588df087e1f8217bc5a1020a1c3c36f841a83d302ec31241c78b2e1ee2040c08109a500862f386d70aee071c2cb85c7003a2ee4099882d05c22e3c17283e5003200840f4842b086e1bf44c08a5903aa12c43d141e9803a20b417383e503d20bdc49b85dd163a1cda17bc09d1742165c2e384b100462df20f4c1e9042a0bdc17a82e7003a20b42c6858907ca165c2e386ef08d229c404e8ba10962008c31588b68dfb10ac21b892c8ddf07542a881330b2e171c5ff87050dd618342c086ef0e6a11d423c84d30bb6118c28985551756143c54346d78dae175421046d78bce071a32fc1d50e0a32345bc82b08aef04cc2bb82ae8bcf04cc2bbc2e107d612ec41685e716a50fde28f8900838f0abc00e809d14ee11a421b83f7129e2aa40e343f7855e007453b843708d204cc17282150b92152438285370dae0dcc232863f07ca11d439242af969602745558b4b153a2d2c4a883f7003a0abc14d846916960ff455b89ec855f0fdc5a5801d08d2)) (q (ReplayFast.packedGroup 6 0x2536174894d1b76310211bc23714b306f451687f58a4623d211bca3514b223fa005c23715d100263fa800b00112b8e02b805d15c5302629a8c0892a30a1c4a84c618b26317e1f883ef0055314e69680a51455313e5b083c71a95313602081e496eb11ac5ba4831888e10bc4184889951e2a1423c8aac84c3279c444818f145106c60d88261043521ee26582250a81217642e8a968ad7018c2b5486d811e028c1f0486b90d621b443d4c4b9baa16ca61acc5718be2bea507cc35141e2f6243acba901da1f62295c52b10e921361d6884c945703241f048198f0228ac21688188807100c1564a258f0220cc51284431501249e2a8854f124d31261c28cbc8a67048c299432f8a5a0cba623c52d1a451f2e3e58d2c988b16743d34b2b96561a62621c561197931062cc85190b6930fe1758c3a947b29c42a58a3c8a6714cc1864c3d910603a44054c3b861a338c39c4885938e153c4ee45658aca32f2435c86d10d521d65308c3090db21d444282f110d930e60558dc4831b0ee412f8163031a32ba61bc46d1b7d30ae056806c98430ba416a487585d60ba443a4a1794ee11a454f49fd942e357244ac9cd01da21e2133c1131685098e133826317851f5e3eb89fd112a062441c4c1d9076202c0c787d88e1b072c3864b37827a1e9248bc89914d22cdc55549139226245a2c5c58b0b22071259ec15d167929562a78a5489f7057427d48b98a9a22e232cc51f0cb102f61d680bc871300941c44c0f88e2353a605c2091b5519e61d7867898130e344dc49bb875226ea148c0c90521301e0b98cca8a0f13142834a2181562882028c02d00a11c0e1dd8702935b10344d6498f827a263a05fc151017d1ca62e387288713005c1c44a518a922942285c5510a152ce62388b38967b02b459e4c059afa03ea084c1650211293e11c8a4e8c3b09e429d8d42815f02bc30e488195fa307213dc27b04011f5e3eb818b032622023ebc7d710111dd65bc87748aff11ac19c84370afd17e634282ba897312bc25c85f896bb31d41cd4a5588de2d7250bcce30f49134e37686d509a617446e6482587020e82398c3c107c1131e0b181610e6108ce26284c7046510e62a2853f04f215ba211c4390846285c412843114a906a606281a882332ddc08c8b3a980716746704add83a61bc243fc039067621fc03546f18e16174c378867f15b930062a881d50dda19dc56ecadd09a52c0e2568573160615025ffc7fb0b1a1b8a5fbc4451ab92e062358b8091e7057c0cb44fb823a23ca1fcc29f07f103fe1f5838501fe102213ec4fb04f92fbe0338239114d0cb6196834c8e87057c3a14633819e18ca5f5c3b106f12fa60aa803f02a52f9e021804102ad15e6382857909a102fe05f8be5807e01fa240c4810f412f2621b8d4683c7009400b81e29773089c1294bb58dda19dc6fd84d2975715e463240f7804e006c07b4ba981d603a44464ba180ca0f146d04923853a248a5cfc2411a360aaa5cac2bd081e1c02324c64902512e3e10b82d28bbf0bb42ef4b859abe2e140e4441b853a106c3898c5a970b21145f54b838306121a5b0c2270a891fee1c2854482df0eac0b786ba8fc302e45b046b58fc21ad417682f10ff52df605d8d2a8697138c1a54b65893231c2399c6b10e652d8612f86288e670ea41ab873296bf12fc26f4b55894e0f6a5a9c3611b11281e0648a06969f02940fe4ad9876e13b41a34a0784e633524f0c0b30242013a004c009068926ee1ab8d20809b028c04780a1009907160e2823286570cac20449b9874e0c8c1bd49b782c2097435d466984ca19a232dc205046e196a4d4c32918d125a6037815892cf15442a7892a887f10fc2228a5e92b726ec56c491f92d2278417489a8922f269450382e913bd244e489896705e226e2489c2ed05d6256240ec96905da0bac4ad47f98ff2241448982f1123d1fe640e891105d2245a35ac7e10d6a20323f0c7e10ff125964b282f1136d19161c6864487af02dc1b683d687ab33941ea47f599860024108c00f0689081e1088bbd040e2f62108c20b04222eba3f9c2e502f60b7a3f0c7f30fe91f763f087dc92af0bac1768956919711a423688568fc31f840c9818b10a51f86465818910b51f763f087dd031e1f425a5c095014d23365b088cc967f154c12247e998ae324c62a40958132025403280610fd10056288836100292cf609f81969663026404a84868a0b16bc2628504964f35d4697839e954b12f45524b1d8a922ea2138c24904e20b940bd80a69637174453fc51f14fd2c46015813717cd2c0611382a7026e0b92576c06300ca343a573c227011a094c060807e8dcb35f43a68933077601ec25d813302aa05dc66585f10dc92b962a783168ce316743388b4087af013c1eb861895c32e545aa893a95bb160415546e18d5e1b823aec5510eb90f7e24483de9587031412a428f816e0a3a55ec59d12592ade28f8a848cb3074c32c4aa9898a15842a04aa785d23154185821516612a960df850e81ff119407f845e8ebb075418b457f8afe1d72282c5610a0929fe0e9831692430f34490463f870a18fa53ec2f10b3a14644a68dbb0e7121160be88448a0f16bc2b08506929b07c44a642a58b2e15441524a0b819a057c5e442d385e20a8416949bb937629f453f49bb828629fa4b4ca0b13760bc44b440518156014254dc1610176) (q (ReplayFast.packedGroup 6 0x1bb43ef8b349393145c4e44a1f871202721fac3f51082145c1fa85b105962a14082852f113e2d321fac3f50a9229fa1fac51713920fd447249a784a62c5c12a430f861e0a04102824f037e2dda42bc20917e11f7e0e983f50fbe376c42b487588aa2e32421c95d134e26c41758b2482031fdc4ae898901d60402353c7f70d4e26223a0c875175220aa2a6cc3d1bb1085e00e85c90b3a145c5678217136e15344218741122927e653b8acd10550fd62a48c570e2217242ce829d07ea34fa4b5c46b1805227e0888d8719ba287a14cc29913dd1d061748740912f220c0c988968fa717bc44f47598fa62c7c3ac89f8929b02ac4b542239bce088a003c437000d16662cc894c944b02ac52749238ae2248a1c4c0270711286e02c8ae28b170b6c2c549f38b422e52069c0d3143526de2348bc8909b097c426427180be09c24b5c03912d511f60b4847c924717345d548918b3a248a43ec28117dd18ce08f863290ef02e44db44d182c62df2259cbdd10ed01165ee804484532f741144331866212cc26847d390fa1f4c0c98890939316e438986770b9212c45124603888e180a401c0471861180e217880287eb12c45b183f50c0526164cd84691311085e4f7898914e224bc10b89cc921729b42348a928df72614234899685f72184236890a85f30bec17c86fa93332dec6b4818500ea125423a8222883717ec3fb4299883627ca126c24d05311a9e353897a93232adc4744987934629a4420841b1509260e4cd84371311144e4d18513134d25064d1851f117524ae4ca84330fed223621588e888e311c4446846d14c511c62348471112d166e2cd859d1321247e14e895c8bc705ec2f14135826a23ec2318591108923ee09a8464903b207448f48d5886e272a413ca2d158e290a21fc43f104d232e495846b128121c64f582e9139121be4cc8469130d216e438898308da21ba42acb7511b211b442a47f591f611c446a46b990b6232c46f4403853a03b419c84028a2f1ae428b45638b62158a146c28d102d1ae63fa85110b621ae42b147f58a221ae43fa42c188d60b023fac51d0fe92b4e061825095a3165c2ed4acf803a2a5c4ff899b127e085c4eb485b88e211a442d487188e221c210bc2170fd12b366ec87a91597044c3d94ac999262e3a0acc04100860562421c8430a9a1fc2517ca2f16b6298a517c46917f923ee46b847310ad23562378854906f23bc23488e48a2f145c46a8519145d145e291851711f520d63ea8189031e20da270c51109c1209e41a8437104d2b1e2378a5e8667023c1994ac5849e313412846a788de1a9a55fc183014d28e666c8d8319dd28b623584691471158e11b89731366158c3898677145a0a7415581d311a92a961648c309417044c50547278e4e3152518c3870a7d27b603d81548d07041415082f10d06325216ac2f118ba333416a870092fb04144be46838d0628c44f642d588ea0b52518c4750d160b5616a812305151d0e10a8b028ac716d439c859d12e900c601887428787158c70583c31979143e2878cbc8a0b11b4670428d8866288a0d9c56103660d34282412b82560a324d9c5f1136527065a08dd9039603944e04a25975a008a50ac433142926ce2f689b2940f0e1462149c19b022d1c57749b38bde0b1c40c84550a5e08dc618456b96362b72001c0030ad525be0018c60926f000c5d049218006281a138c00304e121de0018b1090cb000c5a54229800608a2146c00305191dd600189b28ebf000c49042f580060bd233ec0030cf91cce0018df68e57000c6c846fb8006337a352c0030e55173e00188768b8b000c2e240a78006029a015c003005515fe0c4830e8aeb09646a5450f98ea143a008c18901d200421ffc30b042a0a046f8400788de0ce42bf85730aea0ffc003449795fe125a2d3c1d3095e0a742d388648abf01ec1294547898a15842a345278b9e17343ba4487844e2dfc5b0444d92de0722004c5c7001228da16ec44d05ba1b8a226c3850ff6150c26286a481c7358431f858d01c509861e68486801317b400440e3870a1fec07184628013270400482610b5e15846b184f318ea2a92130cc47001317bc130804704c217bc22685c90b8e149c27184c50ac21ddc56b83d9159e2b4c1d68009159a09ac65e855f18ea1bec3998ad08a4f29842938ad488ff000c62f89370055119e12c859284c317b42f787b884b3000c68e40098be20b1451282e70b9e1734233841f146a2f84350867f06160c340c28a3104c200242f7844c80132b2c0b180b90ebe0bec2f8857d16520a2c6a9810d1b0a31d455f8ac5158e2b2412c83b519b60022130ca2505ce173c2e68be10d420c342f8847f04c12b265658d53082a31d45634a318ebe15f45898b7a88cf2b24233847f1031119e564875f05f62b2c511840f081a2afc5638d871c0e31d42334a258be2279a4c0c5611301206640c8a2493831724518475f8b962702111c0030c0e357c1118c5e818b03143af4c6386420cea628c1cb0bf5311660f8bd509da30ca0f7c2a103de0bbc15d4b49853a3112577c07b04a92ba6042804e8aff153c2bf42b5856a2d22229c453183112e6262856115dd12de3bb858d1ac10b9625b84b8845708ac1724943844e3594171858f0306178c6a542b7856e250c628458b84ee162a20cc59b0832338c187820d144d137626181b709b9) (ReplayFast.packedGroup 6 0x29a2378c59710be204444d46a78a9e1baa2b5c659138d0f1e4e1865911ad001e54b8a4d000e29c2095c227090e0b8c49a83c702550b5644282d5134515464188a590aa10fde1fb8aac83cf079c4a245518bee20c44148551104221d415285c7115222944b588a08aa320c42fb88290aa21a9c0e9875d1246232c3784551906217dc41487390e2619dc2a885c70ad520a6416882910e920b641687390e2619dc440885d1249220639c87130cee165c2e388810aa6085c5708b41132d220649d846b110120b64d2882d1291220624d876690eb22c43ae88f8905323ac46d846b105121765d28978888311045c0455182021542423c1cf176d111e1f3893c83db07b42238a1490870fac2d88bc6907f11ac3b3483d907a27d4670483d91de11ac46e483b8b62125a3a7c0ed1b961d3c2d94839925e258c43348318b622c62074c0e90fed14b62538b908a1f37641568a6f13110a36418828c892f125c287852c906705f4053482d839e19c221cc3850eee10e41e0839a9057219c4868ddb0fe115462a78551120d208649388209053165c2e3873919c21c4c41086f30a9e2292410c8ab0aa6236a00ac01513651176696845d0ddd206e55c893e8ac3158447f40978116025c14b8de08ac32544508450f897e16bc2b0850e8acf15a42b380a6849b01041264807900e23d2150c59d0542370240cc90d0aa625ea407c3850dc6118c2c685e10eed20262a7897a8ffb111421587fc900f153c46e44198596106226ec1ff092e1372401c9a310820414542441988aa1062400c01900f91ffe4eb89ff105a266a3f7cb830dbd1f8e2a2853f0ad2366a3d0c4850f411f7e573803f17711f66547854f14891f5e22188168d4f259c35347d38852018c12c8a31005513be25784ee879b0f3421c477193ba154448a475798421b6c62a475188d22752249c9d708d2273223dc4751aa506b6249847b03591b962a785d28aff15fc4ab89648db708540918bfe8d4f29242a989488acb13142b28d9b0a89192632482f105da26d2324c95305d6257a2fcc13307de0e1c2324305814a0c122dfc5bf08d221722dfca770ea229c22bfc9db14060ba44cf45798b46176c2fc87368a1b20842a7884089d320d440344e787061512272c5bf08c1126e49389450aa6291a22bc52f046e115c4014443888620ea20cc4191861125e0df827d09e5106620c8818890317d4297444387a2208220cc7810831046e5ea811b167510c621884e709d23092218cbcf09ca2f6a217cbcf06ba2f4a214c5410a86019412c4407812202840d142b79a0a068a0ccc0b30331005600a82b686df101c1b783651835106e4408afd160d106620c8443085220ca20cc83d08622a02203cc2d06d6305a1fec801166e1a62187c54f0ecd0b0615785b4853316d438987150dda15e2133c0e5039628f210bc46b19c107be4988ba511cd04361748c21027a2af2040c081021a24aa0f6c81b085e203a086c08107fa167428b85b50e2619dc5b84081810226ac04085170b3a16cc3898677021a1f8c0f68ba50fdd07b6040810d10121f8c28b859d0b661c4434087130cee0b0417688470bde145c2ce85b30e2619dc2d882cb0102043440487e303da2d040e5871d0d421f5c0d2830e83db08d428b859d0b661c4434087130d1604ec10b87ff05420ba461089390fd207bc15e86db03da086c0688648842f145c2ce85b30e2619dc10b88290eae145c2ce85b30e3a1a8438d86e90e221a04389867713823764160881f01ca0bb423788470bde266441c42179682376408081cb01ca0dc441f410d8a2e16742d987130cee02045868a710a2e16742d987130cee272428b859d0b661c4c33b8081161a04340c9c4131bb1043653388e30203074c5a04081842e1fdc040821712da145c45d890d0b721c743508cf1039e047428640818a2e0a6404082170b721c743508873117615fc074820d0a19020614c82170a2e020445d810113121a9c09980eb00f626540aa81850831020614c8217032602042f78517053216e43888c5d0e2619dc10b810d12f61b944ae884319b2072c3b8410d87160a6410b85ef0a2e16e438986770b620b2c4d883eb0712120408683f512ba0bfc34c89fd05d6099a1fac3eb0976126c20341938a2e16e438d86e907ea17442a5899b12f6064c24b43f58a2e16e438986770b921bac1fa897b0dca2574209869887eb11ac4cd40818a2e085c45d808113450a6610b896c810312c42a481d30101085e14c821707ea145c2ce85b30e2619dc3ec841b12c620aa20dc7df083515363df81470ed50a6610b851710ea16742d987130cee153414c87110d02376c16082ed0fa521d62d882cb0b3a16cc38986770a9a069443a884b8312225a14ccddb10bd085e10b85170b3a16cc38986770fca0a645d287f08533202c3f2859d0b661c7435087110d021c4c33b82990bde212c17682c18b3a2d04304820514c90a6641d880b0b922704410854b0581085e14c8217145a17bc28b859d0b661c4434087130cee2c344fc4299945a0a6251ecd81018b2bbc062855e842f28b428b859d0b661c7435087130cee172414c8b0d042e270451e8a2f1a7d1f7e3ef8dd8945b0fd428b859d0b661c4c33b89c99bb22d043efc0e503960dc21fac7df07ea145c420859d0b661c4c33b8ddb11311f7e4e4851707ea16742d987130cee))))) (q (q (q (ReplayFast.packedGroup 6 0x14142158526824b26f461b89fe81ff05fc04085ef0d16074c14e859d0b9a133c38383e51ac21b8c23a81230ffe233c08687fd123503a603c859d0326020429885b50eba19c438981d3039a1a2c2ce888310f231541748abd0cc6182203cc0c101d221cc07f812480e7089c5dc807900e6085c02f867d04521fcc17c856706fe150a092c75d032602040bf85ef024a038c17d41258eba0b3c07280ed1ade038c48440ff832605fc04085d101fe25b2074ce0110e6002407487a681ff21cc2f78385133638044ca8b39031e10ac4c4847b07c503060c9808102fe03fc09280c10ce2072c04682c6818303fc092859d032616d4388875d0e3a1a8462e87130cee02040bf86710202072c0468145123a1e0c38780fd15f606346f7408d844e02345dc821700be01e433e8229060a03020a2c75d10cd04964d8819301fe1d74439896d01021ce4389871d0cee1a8448680e9055a0ac414d81cb054103fe0c9808101fe08d40a2859d053a19c45a485b503a61c4c388871d0d16317434086a1053e049408689e501fa2bec6f7870f190a02e412d83b9030e1e6465741258b3a16d438987110d022d2433881cd03ae26f4509868b0bd2172c33b8ddb053a167429882f104e20b4c3848a65057a12b40d881250e0e034c332429f832616742da871d0d421c4c345867103a60204298886b11060c3418580b90e4e21e20a2c2c1028a21cc4ae8341136105160c9896c81ff064c040817f053e16d4389871d0cee1a2c350875d0ff20b6448e830d16921d7426687570ee2218c0a280ff05a90b664888861120a0ff4481429f8b2e167414f4193837a064c2f889b10ce2074c48042c7853e2d64338429f8eba24420c9c7390e260b1c2a48677053e0bcc2fb819305b2266a179c739058e1c4c2a485c70bee11c4375429f858e152414f86f085b311b43b342c7853e1ce438986771356040447e40e3870a2d84243858d01c50a7e0bf87390e223174389868b0cee165c1c2829f058e0fac6a986e308ea048c64d85e705ce155449a8543042a0b644ae810111890b1e14f85f70e721c4c33b82c705e6040435c42f3858e05fc1c287390e261b5433b82f30b1a2d841388c59112a143a179c7390e223174389868b0b2e1b8c6b0812308ea1c2464d85e705ce155449a89d710f22ce44e642c790b621cc4c489830e9d0a7e2fb817f05e6131414f83eb058d0bce0bf83850bee1ce43888c5d0b2e175421c858d0992132c6b0847519360b9c16380ff0742102401f84b2858f0b1c23887390e2619dc2e386f310710b1e39c87130b8e216c379890c853f1ddc6b085550df909c639c87130d16375c1698555042a15020bfc4cd04e2147c0bf88dc84e3001c0e58671000e072c404831682ff001c0e5854f02fe0c5a004c29f123d001e4188009148e0f1c41880070012166c138888b05e616c418782c7034a1d64560430f8e0a2f8c3a28d3f191a297c5b8899684e320c418782710bde0fda138c831001209c2187c30f08e620c4004831105e6171c3a48687150a0fa414e82ed07210fa6418800913450f1e004883115090e4662e868113e50bce4188009061e268c54282f30a190d06389871d0cee1a2c35083fc8623001c418800914090c3e004883111310a866a28b57011904ae57982eb0e850026004851f0256202453f4299842a1b5a004c8dd106200240bfc51d0ac500262a78007010220c4187831700121fd4239884f02fe1f7c42882e90fa2216408282a08013153c3b38299066a0c440048c02862320c4188430f800e020445a800710a611cc2a7875d18060c3c45185cb11921f7c45f4311936625d214cc2990ae615c46e1430f88e6153c20142f58172282a179c433112109c62cd884104e22a1433f8433116d0b7633b8c0110550b563b382cf126203b443442cf868215c42be87a684e3210444c8ddb1345085e26484e6835b0c1c41a41919bce11fa071c2dd01c5030606082708257074c33840078be2145c0958007025e29fc480412f8a9e294a095c00710622ab2003c007106204ac403812f107e15ac46e412f800e04ac2fb89d70cb223ba095c831148e04bc235812b000e1ce4388883105aa1d9a097c5f710622a3a095c0070bee165c2e388310256201c09783c7136e1a9a097c831100e165c2e382170b8e1ce4389846f061e2c6c46f412b8bee20c44138a8f148e165c53484370ece222454286e707221092003c5f710221544418812b0622001c09785970b8e0644258862b1079064639c871311fa074c2098bb4825f0c1c52382cf0e721c6c37487110dba1a042cb8a8f0f862104444846b088a105c2f38441035a1254373826b098e064454d862d0d6e1a54179829d150a200c64582bf083a0fa456c400790621544408812b062217dc39c87130dda04bc40f87390e26165c2e3846f000e12c426a412f825620c439c871b0dd210fc4138a8f111212540c28a1e825702345dc87c100be01d409582f5189e163c12c812f1ac9207e46e81d3166a2ed440f80eb14751a9e4e2865911b111be23786a6902320c42fb8811104220a4403c54f0ad6201a410c88b0ece1f6428684450b2e22144948898902317dc39c87130cee15444188811104220a63b38a7f10a920864038101101120462cb85c71062222c4088ce110620c443efc7df1add204644585970b8e33843ec88991672) (ReplayFast.packedGroup 6 0x28bc23882cf0246066c2494123945e025411a8471059e26140918493053e09643ab868d191a2d120cdc837097e28bc09180950ba2073c3aa867b0cda1fec10a8243050e0a7a062c837018a048c04a83c3053d048e51785f1043a11c404a8235059e06742d8819b070a13142a28565042a0abc0e284e1008e16cc38986770d1626142388095046a0b3c5d2812305a623c423481ee838b08740cd8c490aaa06740c685f10df60714485419b833a145c04a821f10de24642fd81cf0335087e2f88471012a08d4167819d0926285c4c28ac90e71087610e8836838b11c404a8235059e09d4178819d15a2071439a821f0d162e3a10ec21d033a2c6c12c421d88e2025411a82cf092617c450b819d012a087454a85190e721c4c33b8754843b17c450b82c9033a11a4469821d14b5087e546846914cd06762fa82bc833723b423488e28247230c23488c0818b29c42348a96812b03142f880c508e228bc40d808b04520254485818d04c1025604a8229018a048c0c682bc824703142388a2f1036022c11482e90df6145c2cb843f0b661c4c388868b18ba048c13a813313da28bc238881b1ad604cc062819d19ea066c23a870105ce0b8c226821f126d09d63a889ca83370314238819b033a28bc40d822908c60df4228831d062a0c6c05382b504ea37c2091c2d30e1208540918df1063a27b2114c5f5018b031451741578266089c1fe40c5818a08a415081568453206c17d85d114fe20da0abc0c510360bec018847104520a640ab829904520bec16a8471024a04cc6b58a9913da039452881851bb2072c33b8aef0d362c2217dc47101320962174ca6b08d22a4216ac5170579055e16a82e902ad0b564e7846913b10316062881a826304c41f886e2859f049400e40c588e228bc2f68095018a28bc2f682ce818b026409989ed018a0bec07f8be70cf906c612a824f00ea06c2167c471053e124c167846907ca2a7a167c3e514ed09665348469151d07162d182f10bb61cd434582d30db61c220cfc3911839062e0c584e8813302646c089ed01ae018403d819f013236044f680d700c201ec1678aef04da02644f68d8101ae0b5412c808b026611740e242d58b0e137c04c8d8113da035c030807b059d067e167855e81330264255874c8133022c7068d170e99022e499874d0776022c0cf8d1681170264045807b1b0227b406b82cf904a0e8a04ccaef063a27b403d82cf02660b52045c065011602646ab83e10ddd09665af8aed04b20e8a1fec9430c0d0fa60378ac312d1055e0ab80e50d3219d433b8ccd0d360ffc680415780f636040ab81850a650f96175807b07ca1a6c33b868b0d322be44a743e58f4a33bc0c2828113da2bbc091870c81130c8c1c78beb011201aa1f1c3bf157d006600c8d28824f016c09343c7915e23dc0e7894685770aec51a851707c628dc4d982bb146a20c415d8a3503960f1a1f1c2bb146a158c15d8a350e721c4c33b83e303962d044b941df83be055a1f1c2bb106228d21e6caf70d310f1e33889728577205c2f98a290bda28dc4b982bb05da17d44f342bb853a17b451b897d1445036e2d182bb01b61c021e1c287039e22e468d875485b30b64502427184e221021d1c1dd03b600aa1d0cbcb041630421cfc4d9079506b605c823f1a260624144418b8faa06b40c589fa8723225c0c5884b13fd08c600e823086230dac1884299931611a44ce41458b020a64581413597260792038c385028a18fc09a858d093e01c21c1c4f91b3d03ee07d8b0486ff0e9c1c6871e86df1a8c10c42118c721abc20a83b50422007a1a0c3410fce0a1c3f84341850e202a195c7470f0d0c662a38c7509710c461b08b96861f029468641a98352028467342fb8b3e0b8217cce0d1a2d0bce5e783b517ad0b76202876c85b323d4143894485ab2d7c4d342cf8986076c26f42c98aaa0b242df42c787020b1a164c4bf0eed0b1e1f787a31a62117a160c73b0bb90af654e82a188d229d214fc9ff08d227ba0eac1d514b909c60ea81d30fb5099e07b832a84c32a842348a7884b30e0c499422993e211a450041c998ea0e820dec3eb09c906ce24180a6836308940c8418f878606ca04bc6770d1603a2018c18d010201cc26681c9006201ec04b8229036212ac6c0815502b2035c12c87cb031d06c61c286ee806300c40de875d084100c60c685b100620b2c130403180e600c40e4807b094a0e8a018c1c9031a01cc2d884cd059606c413085b103c20b2c14984890276158c2978bbd17f20dbc10688cd0a5a08340188309169a334c60842618b62133429781bd186101c61cf853f0a8a01c40014217879a14fa0e4c18d00e613340e4826112821e0410b426183921e040d8422980f6157c57782211a5a0e8a0e4c18d0b6213342978418824b072409242178bf6099c0fc4125828a163409241c98266203a0c8c5fd032106c628f84cd12822d44456418d8bee16c43dc818c83271154295417f8b6205fa0c7cdf115de06e469b418d8b6217dc0bfc4cd0592115a0a2c385039104961c287770c7e04d4130410d870a04b423140ff80522012074c6990632253a060c0c31be501e655481bf0a0d01ce0de817f0326020406080e900f219c40e580730b3a16d416e871281d301e42ce85b50e361ba4389868b0ce22d2407480c1032617bc07f8125021a22544eb89d307d6)) (q (ReplayFast.packedGroup 6 0x35c5b48051091200fc1b48a210c2a195c59e8cf516ed035e0688b3b02f2042a068c03902760144244803f01ae10442078bcf17ae03440a58b7711e6194c66381ef00d503465b480d102ca00e409d80e100d6342430d40e187260e3c5e989a917a1035e02885f7007204ec07086b30c42035c397806b179e2f4c081c38b077a03e603483dc81c304ec0288489007e18f432b810911e62da40a58b7681af0c841ac8039091200fc4d089ad06920d144c98bd317ae138c04383b717a212845ed8b770e5a08d41488bc504720c9c5e14053944202ac679400183ea058c05d803f0d9e1b4400086130cae28840298a5703322bac1428baf0cba2f12063c06907160e4c5f28aea81870d9415d4051818601442118bd48187014422740bf818e0a3a054c3ab09160f5a028c051071602fa028c05117a62f341b283f3007e00cc14786110d52318c19d8bcf064602a205fc05117a600fc3eb408b8dc21122028c3d907160fcc01f8bcd006601440458bcf1bda318c35686191442013c57580b51a662f12045c3bd1a2d01465e6806916ee01446358dec80a302cc019803f009e18443548c6306762f3c18f8c68807f04645bb80c302322ddc034805117a6129c01f886d034500fe08c8b7700a22f4c253803f15d600b4055806902760be41f083d9014a0e941de83bb07820e2c5e78bd117b601ac192861f0c361ac43518b5306f62f642988deb0462022c240403f80a22f4c05f839917a204645bb803f029a2da40a88b0b019e04ec08a811f16762f5460380f911260c5418e8bd717962f141d8825d016a17fa05fc0bf00a20f645e940bf82322ddc01f8151161601445e984a7023e2f5201fc05117a604645bb8069017e068c2538bd50236047c01f8b0a817f01445e98bcd02322ddc0ad817102ee05d40b98b6917ae2f2c59d8059022a2c2c69980bf178a0e2c1cc80b504ba2f4419183b10c4e2faa028c06901ae04645bb80e100a20682070c0e1179e04645bb8173167605dc5eb8415079e10bc51140518bee03845e7811916ee01a406b81a302e62cec0bb8bd7082a05c45b4805902ea2f2c0ad8c79034a101c1d48051079e10bc05b8115161602fc18e838b0be22f14426825d17b618a42b786b10695035e028811916ee054406b8b0a81f305a44498bd681c301441e7811916ee03845858c7501f100fe01f8c7e81f30e6c05f40e182322ddc06bc115019101460288bcc8193346459d40c580960aea061cbd50236047c67a8b0a817b02c41ea806a80a30d945758393079e04645bb805101860c4c05e40c382322ddc0ca8393018608d469a86230da61c7c24481a902320c745bb40c382322ddc1898bcb032a02c402b8069018604ec397861b052a095c35d816b02ce066a061c11916ee0c4c5e58195072602c402b806901861b3436586bd052a095c13682730d7605bc5e18bdb02ce2f5c60480c481871c7c24482b6817b2f2c030806300ca2f745b48bc3073a0b443c9405195d62f1405e86ab178a2bac02880bd8726187c35f86cf0dfe12a405e823504722ebc5ed8bc30372187413c822f17a214c44dc4051978a0e4c01c805702322ddc358861300a2030c667865f041a0324585804301ae03845e78cf5167603e4426838317b503e60818a2281c32c2c08c8b7706420ea41a38c6313760cf42d283f3095e03e467a84d302962cec37a8b6902ca213427740d79616009c06580d501ae2cec5b48165109a2f6c0fb8bcf06420ea41a38c6313760cf42d282e509de134c37a40c982322ddc08a8b3b035a2f3c0648cf7004e038427a8350835b0c8419e84cd079633da0ceccf7167506561d683ab17b61d7c5eb4187872621fa090cbcd005a37b41b28c7517a631a45e880f70276022208cc185023a2c2c66e81188193037c67b40c78c321b4c1bf80a8818b06b45b4406980d20aea061cc0b00a1000636786cb0c261344000804e815331d45e8406980d22f4c1b28bcc80d301a45ed82bb1bda2f341c1836b17b101b622d8b6880d3030c575802d018e2ddc05480c517ae01a46f6806d009e046408e8cfd161501b60348bcf076e03145eb80c9178a097c0618aeb00ae031c5bb80a90c1e01b435d815d16d101a60348bd5018a2f5c24c8bcd01922f1412f80c315d6024c68f834d18ea0ccc271831f17a217541d9838f06f2157436040c5818e2ddc0b180c315d60ee405480c9178a097c5e6873f0c26023c0628ded033a31a463a8bd10c0a08d439140c596ee03145104069979a03245e2825f01862bac0168057018e2ddc054836913c2183c0348bd70772058c35d4069815203240618aeb018e2ddc5e6802d06d227840c386150cae1844663861302422f14049809100da2da409f815d129a289403481950c661cfc5e88bc3046a0c2458583b708b2366c6a18bcb00862f3c16d853d05660ca41a784da80db1844663860f179a03245e2825f01862bac0168057018e2ddc05481c510ee1aec5e5815f1676037403681ef871e06b2036c06d00d608e409d8da9178507161d981ad88b62f420c3c6170ce618446638613178a097c32f8baf0952344c11f838f027e0a245e88b69030e1cfc22d83b917ad067602b86bb0cde32ec663802d178a197c5d781ad197d066e5b481239b0e2cea062c119023a042c5854095812a048c062409588e2025411a8123003a124a091c095046a) (q (ReplayFast.packedGroup 6 0x2f0c5e6803d07f60c8c1b480b30066184430986a906760e3c575805f0b8a2f6c093815d02be2da405e8b3a804300345ea802d161600fc5e98491005e0f5a006cbd7001a00842178bd700d22d92010cbd700d200841df804107c100860008bd1001a2f3c1d78325179a010401086cd17a602ec3224041979a00045e8803f0912126401c8bd280431af40008bd100d200845e983bf07b60e2c1bc40218d7a0862007c6190da61912006c3c9069a01a4016800d07da02c2006c3c91955000663a800115d600345bb802d1616050c0078bcd007a00fc07c838b1bda014a000c04d001a2ddc000839917a60e2c5e6805116d201640ae806b00da0084020806500d2095c0538183179609ac131825d17b62f1429d8249100208ba036c02d001a01440a9406b86ae0ea40f4405188b60086000839917a62f341ab83a9001a2ddc05d838b005a2c2c01f8bd70042058c247819707a604f43678b690d6201444dd404186fa000607c8bd3179a00040068b77005a2c2c01f828f0c1e190c22d898f16d100060068b7701f22f4c05d8bcd007e2f5c0b1848f0042065c09d83650001008601f80d517990036006806900422bac02083bb07322d52020cbd3009a03241d48041007e2f34147860f0c72184c05b8069003e2f5c22d893716d2095c02c81650c5101060168b0b019603340ce4021804231d46f64021805a2c2c0108b6902822f3401e803f00a60e2c084402180ae00b4585803f19622cec066845b17ae05b4010877504ae31d45e782f3082a02ac661402199622cec22d8bd7005a2c2c0668bcd007e2f4c02683570752006e00f84150c821adc690400d801a2f5c0368b6900d62bac5ea837300d202a405680b517a62f141dd839918ea09345e7835f003604ec1ef8088803710340168b0b007e001c5e683fb011626b2006c00d00d62bac00d807b005a2c2c5ea8bcd07f60e645e98363081601b45b48887005a2c2c034813d18da2dda00dc02d00d62bac006840b179a01a4585806d16d2033c1c5839917a6006c03e813b007e2f5464f86370c2a0a3a00dc02d16162f541fd803d06c600fc0208baf051e18443548021067d00360168b0b00da2da4067806b15d62f5401f8069179a0034041813b193e18cc31880851a1100360168b0b179a00f40368b69019e01640358aeb17aa01a411a800d0036010450c8baf0a620da427d8b77126e095c1108bc3035e086c332860106420132006cbcd005a2c2c0368b69019e01ac5758bd5007e01a403f813b193e18c432180d116ee00341c4812902ca0672068c02d16162f540368b69019e00fc64f863501a10036298813b08b22da4016806902a624dc0bb84a304422f0c0068bcb0bca1392036c06d021502f606e8cf880db0dcc0368bd3015b02dc054406d86e601a422d8bd700da04ec05480b501662f145bb831d0956069a036c02d081601a40358aeb08b62f5c1cc83bb17aa0dcc585806d166602a45e68007016a0fec4478bc50be636c2036c06b15d6116c5eb8373029a2ddc05980a880d701ac5bb80ad17ae01b40358b77005a2c2c0a180d10c6a0382035cbd500ca00fc63a8bcf06be288405e806b16d102f61b980bd0217116c5eb40af98e62f5a056c02d16162f5401f80ad02c6050c246800f032e19545e686b1015d02f605580a997aa2f440168b0b005e00fc05e80a917a503c61b482ba818f176423040bd97aa00b4585802f007e2f341b4804f0c1e1abc057c9ad018d019e11f820f04be02ba026cc75179d00d61e882ba801f2f4c033803f179a003c1ab8bcf18ea0e740268442801f2f4c5e6803f005a2c2c01a810b17aa003c1f980bd179e02c6026844e801f1cbc30f8635016200d40c3800f01e1042e397861f0c6a02c41fd8c9f001e061a05ec3a907260d5c05e406b805a2c2c0a080cf0c1e18443218cc700d604a2084c02d16162da40a080ab007e01a45e6826f0c662f4c5ea83bb16a901ae0168b0b028201a40b4816717ae2f2c1e287330d4a01aa07cc3bb01f103860168b0b027a033c01f8bd5193e2f32068c02d1616033c0ae80d0817f00fc139827f178a02fc5e540d78c662f32068c6470251031e4d48bce817f02e46514089805a2c2c06783b5081a11f2028c415024501365e6848917a600fc05f4039851e340c1bf402d805a00e4602403380662782016cbcd00d201440688aeb005a02ac02b80c7007e030c5e984a709320ef45bb8bd702c6035c5e883b106460e3c0448b6900c2038435f86c30c26188c026862e81c30de45e8404d987230ac12b8283014e01345e24089827e022206bcc75018d034602880d1094a2f4a068c06900722f9406383cf16b9031e5e780d117a60ea40638bcc81a32f3402884a716ee12645eb80b3179e00fc1ad8033009e183c1088cdd1675031e01c8051091200fc063828f1a061c7a01cc051091200fc09d803915d605440a78b7716d205745e680d117a602ec0cb80d58caa184c14740d1979a00e4575815116ee053c5b4815d00a204ec244803f006602cc0cb86550c26013c1b484a517a900e601c8bcc80d72f0c5128bc4807302ac02880d117aa035459d80390276122401f806904de2f4c2538b7711e619543298613198e28840358ded0716367206ac0d117aa014409d8489007e035467c8bd704de2f4c2538b7702c6065c32a861302422882068c0d11676) (ReplayFast.packedGroup 6 0xce14e805700b60a1c0e78b9e802300443e785ed0f990046063879f002202d42e3805900b6007423681470c9619446668d6d01921ec4372879900661f0a064c05900b6004400e81470c9633346b680b501c61e62060c79100661eba00ec01d0ed500463e680c7002217cc3ce4011816a171c3e6801d0022038c01985f30f5a1eec2a7876908e6016402e80570e16174c3638651072e052419c80e51ade298a008c79905d600743b580110eb502d63e380c1016a17a43cc40c1816a017402d868f0df2350429c87c50f321f0c3e6805900b614940e587bc816b032405a87c701821f342f987be8183007406085c701961dac0a386510ba5032e2a587b08193031c3cf40b5818e1e7c3e685f301920fc41f780b48193175406480cb0f9a17cc1538137108a1392065c7cd0be6175405a838111f60b1a064c7cd0be62ca422f8381016b1f3400e805500ba016c3b587bf0f8e1534236864f0a6e1be43e185390746033a00ec7cd018e17cc2f680cb0192007402f879f00aa02d404a87bf0f0603443e787b10b8e154c38540d180ba015c36387cf0f1e1ec417685a30aa618344178728819717b402c805b01961f3c3cf879905ae16843db40cb8bda1efc3e784790f6d032606480cb0266055c0aa8e0d01aa17b406840d580aa04cc50d80d700aa35a40998a1b162a286406a40d7826605542f6837d01a2199c06ac13302aa35a42fe84611b2e164412a86a505c1032e2f680c900b2015c02d879f01962b6c4688adf0f9e0bac3cc40d182aa0a2c0bb81bc819317b406440cf8a4a1f12064c0cf00f61efc3cf87b10f9e0aec1e880c905da1e3a064c07b01a201bc03a805900ba016c5b98b6b16da092c12482770192088c1e2818310c90326064830303610346381843d0fd9033e2f680cb8f7e016402d81330f3e1f3c3cc8d6d05d61edc34982c0819311ac02c805d00ae016c3cf87cf0f8e1e642a58d6d072a1b2434840c78bea1f32060c46d08d61d9205fc84302fd02f62d8800c817706c4110806f090a06ca05bc87b036205640c840b587d617e45c28d550cf902c654a81f1133502be2e98ce10cfe2d0428940ad96ce0792055c09119f502a62a789a2813b080c0e0827b05bd022e1a8835300522d3a044c98901d61fda043c2670699021614e8bb105da2f0410280da8107130407f407f8b3a1c5428b85b480e312bc08081d30a2a377a036c65f00d100f6188803c80a722ec47f800f801e014c07288ef111a07e2034c05301ca003c4778069119e01b447f85ed120222ec6ec867518ba2e64474406d80a6039400788ef0fca11140fc88ba80d317c4480800f0bea23fc47787e517ee1c4c33b805301ca01a2035c3710019014e6b787e51176003c04a805311c901a66ec88ba80cb16745df403395da00ca02fc0710249003e2f789010bee233c45d800f0fc9014e14e843511d1003e474800f11ca017c38787370d0a04143d4400f91d2003c1f3842705ed003e02f847500a6062442f818505da0c1c2ea88e9020a003c2fe82c31686027417f405f88ea014c0c4885f11d212ec34188c480a723a4176805311de10b423c897d0b060bda029c8e91bde1a7438a8c5b0be623fa028c2eb0289013e0608c86806700cc5af404d9afa2e6c6b7404986821f92020c3350a9e14840e984d7020100fe20d82ba807b2e9c1ad8b9c807310c45074033897e2d840ed81dd16020e1c015402d83e20002010c07504a1006e1048bfa801f361c44980c6801b07840068945059a003a006c01b001a0754010867112190086006875d003700340f081e7058a2504007851f16a21f942198990801f0a4c16c884711e90036149856103c20f1c1668bb6800300345bb801b17a6003c00080ae801f006c5e98021179a00345bb806906d232e45ea400180362f4c010800d16ee00fc0008a210e422baa000c00117a20ec40078bcd06460122007c01b17a6040c007401b80022f445e6803f003500865e6800f00022f4401f83bd17a6006e147836f0c1d003e0068b771a3200b4585802f00422cec066800117a22f3c19283af001a2ddc01f8bcd1bda006c01c8bd7082205dc5ea849d001e2f4c69886790d7e1aac19e84cd1365003e0008bd1007e0a3c05b800e804300b45858b3b019a00045e88bcf075e00345bb803f00d20e2c0108bd3179a37b400d803317ad00e601e8d210d661adc31e861915d21f22019c4a10ea500860008bd1071a2f32006cbcd004200345e9848f00022f4401f8038804302cc010802d16162f3401e800117a200341d8816308ea017401f86290c26013c22f8ded07de31a2010cbcd00020aec1b58ded17b20ef41a984f909fa2f6c65e832d04d609945e5858b178500365e68bd7001a00045e88021075e2f3c1d38bd307662f6c0198bd5005a2c2c01789e10c2a195c30886a90c1e198404383a500d20fec191833b07160e3c1ba8aeb09f6017c5b4817d0006029c4908bc3017e2f1409d8d8b16662eba019cbd5179a0d9c0204021979a00cc5ed800d17aa00841ac8367179e01061c18bd8804300cc5ed8021179605840068bd517ae00045e8805d005a2c2c034802f01660104131800302fa2da409e80d6806700cc5e64041995a2782019c021179609ac0b0800d17aa00045e8805d06d202cc6568032804300345ea8bd700022f440168b0b00d2060c01083bf0e56)))) (q (q (ReplayFast.packedGroup 6 0x1a5c02b400f808e01cc17684e3010216742d88a61001e0b6444c85b50602105c53e81f10e321c442ac89dd125a1bdc62e8681044e058c0c480110c4a0ae4581863b003d011e271859d0b622984463401f8546007c2784033810202340ab80068013175448989dd001200cc006c5b1001900ce4d18a05010236642cb85311546131401980471a020f343f4868d0d261a2c342873b0d36299403285db195227cc186825b022e03341dc8058808f14c410a85410aaa22f432d85788067165c5d98a390d122f041dc81af0cd100ae1ae82ba801b08d40064021987e061417580e88007014c00184bf1076136a001c5ef00060254039843f0135000e001801500a617c42d8800d1a4617c42d8800d092e014a00ac0530be2055a001c06b0bde05fc023859b0192014c02785fd1bce000c2f7817f0be2011c01985b70e2619dc031838700e22aa401080770396094c05d806f00ea1c0c2b3802b0f4235d470781b5002901de0bf8095015202ba010c5fd0bd61504214858d00421e846ca40718bfa14ec11082250bd61f4c17e817b02ea2fa2031c0531bce118c22f812d0b1a14fc2b380c700c62c82027c5ef02fe011c001859b087e16dc38986770e361ba404a847500ee12540c2804f164203944b4806a80c7072c07283e8809f011c2f7817f087e166c2db871b0dd2025423a80030e2601dc24a818509061214029804f00e237242b3404f80c6013c053407793ae1f646df40718bde05fc023859b087e16dc38d86e90e2619dc23a8053012a12540c280c10a8501ae023809e809f05fc2cd843f0b6e1c4c04a8221093636fc4ee40038bde014c0198385026201ac241804f000614fc2a1858d0b1e018c23380771b71000e24184850ad2029c001806117fd01ae6f384b7021a013c2b340478b62014c01984bf00d6011c1c28a070fc60cba023c0330bde01ac41881cb0b62011c2f7809500e101ae0298aed097e01ac41881db032225bc2f082a909e6358c22d80d903bd03262f7817f087d02ee12780bb04a9027e2f880bc813716c448b40718bf6206447040538be20202019c5ef00a600cc0bf807114d100ce029817f0066026c1f3809f106231444ca409f87ce2a1204dc0950066014c0bf809b00e200cc02985950b6e1c4434087130cee025455d80ef0b5605fc2d78a85122e2a8c4d18589168227742cc87e9013e36fc0ec8938813717c44b085f10daa10040768a050be2165441885171106072c6258589137901c62d580530be202042d78c4680a716ac53a80710b5616bc5578033012a16544d78a89053a0f9c029809b1566172425a85850db210042c4879a813716ac4d780690b5e2abc26e802d0be20b12029c5ab1512014c4f1407180e216ac5554071819216ac47f85ab0b5e2abc065857b0a2a074c2578587019e0f9c0388b1d0136153c53985550eee28fa067c5ab1511032e2d385cd00e103262d589ae806716ac023400b914e00cc0058af0818f33642fd89588183116c0a980e5164102be47080af0b9623544eb40a98bf602a44bc40b58b622a9204fc5a5088d011604f804480b72bec38783b905da0a74350867f0c160c2c1868b41190a02e40b1805a813707c42d2829d168219ec33a86f70d0208f203fc35f057501ae0ee8830802300443f0405f802232fa02ec01101a5016e008813880b3004404d4057802218ba02ac0110c51004e008801280a711dc4244033914e21f411d8bb6803b0efc4194011803a1dbc008800f003b00cc3e78011003a014c389878f019231043e284c500aa1cd434d8afb0bbe15546a587828067032400e801100a61c4c62087c500aa26043c180330f1d01563cc805b002200743c78c5500fe1a32029c68b0bd21e64029867700b2015c0088053000e032402a8d6f026617e407a80f30cfa08ac015405780a619dc02b80598396104c158405780ae0a740648b5f002200c43c6405780ae007400880530cee0c1c2d882ad01ca01aa02bc05701c6032202bc0c90cee014c00e8011060e01540ab800703962dbc155829b1aca351409b85e30ae9014e34580c900ba014c02b87ab0bd2038c3ca405780ba014c02f80570192038c34580110062032a02bc0590d161934064801d060e015c2f48c0f0f22055c3b2405f80a61a2c02f84cd019217a4060405f8192038c05a4053819e031c0e580d100be072c335801d002216c402b805b04820a1c02940d18cd6007402b805b0efe09041438772819f19ac00e80570f86033c3bf82470ee5033e3e1866b00ae016c285805f8efa0164345864d0192015c2f48c0f0ef6017c3b040c796be032202ec01100ba031c06788310f85033e33b866b0396033c5a08778818f0e2c34580d10396031a068c0c9003a0c1c0088831000e055c06540c78d1619dc32680c9168217a4063878d0b521e12067c05700b62cfa02ec6c50d1619ac00e801100ae016c2a7805d00e61e2462a8795019e1dfc12281d10ee5033e064801d060e055a064c011003a0c1c040401d802200740348e010b6a148c15d401d8f3e0074064405d80ba015c2a78d70819717a43cb40c9802206343e1401d8e2619dc00e40c780b2015c3b18c0f0f1100763c7801d002102d634585e90cee00443c2801d9682072c4184011818e1e7c00e80110f05007603481cf050e007402b805b048202d40c480330e9502d6336869f19e1) (ReplayFast.packedGroup 6 0x8c02080130b1a011c0018731007d01060348007003e081a01bc0930062024c00383ed069a01cc03180148063001c03980f70e2e0d3401f8015016e197c053402b80b600840158019803207ec04880a5010e0f8401f402b80b601cc3b68055037e00ac05b804b005b07841388049176d00ae02d80730eda008c023803e80470f643eb80328043016c02b401d98d2030c019401b803602fa003c05b000d006e000801b09da384a003c01d006200cc0038020803b0074011802b0066001c027402b812a01a401587b50a02307a011c0b7006200ca00ec05f004630bc199804d00b201d46198069006e2fb400e8065005a309c2a185351569007602f8023185e0ccc026807500b230cc034803717da00740168c270082021429a89aa8083150c01bc2030f6900b602f8333078a01443f7401d80be008c617805918660074019806f00ce155c0388c87012e01e200ec05f0666013403a8b311a621cf41f1801d0b9e060402086df04020ad404d89b08047017c0118a8700ba2ac2011c0371862008c034805f04fa027c3da402388ea00b460f8c45004609ec2eb402380be008a016c47500be022c1a980b50bae01a401689b080b301346bc40318062030c60c402180fe03c460a400b8042002c0548bf08043002c0548bbb1822304c0108af4801b00d400680af12fd004602c8010801f0164007400d80b20032022c059008902fe02c818a8093016402440bd80b20be205dc059061d02e602c8ce8816f016462940b580b20c12059c0590afd02be02c8648815b016440e40a980b21fe2053c0590fb9027e02c8a1c81370164392409780b2252a001cb23000502560d58002811b16f400140898b76000a040c5ad000501e602c89e880ef016417f407580b20a5a039c059034901c602c8a0c80df0164504406b80b20a4a033c05913fd019602c8a1280c701640cf4033806630a40788c168067007c6168033182d007e2e08002802b000c20f80150b86007c01e8b8880c30164161402380462a2a02bc0590e82015a02fc5ed0005017623c8a9480b717cc00140598bea000a02bc1a5033e03ea02ac89d0005014e5dd820d17e1003e000800f0426314c01d4051809a24da027cc19007a307a001c069018a000a026c0a1194101061c2804108ca163410b404b958a06dc127404798ea0e6c003c00707b100ee01d8046806f00dc0344047805630b2020c38508c500f61ad82ba80770d8415d40378a360aea019c36b057500c61b682ba80470d0c15d4021806e019a00ec0610039007e5c585c31745005601e82ba802706ec056400380062122008c28712d900363248870801302cc02f400589ee13fc2c94003851a001400181cb1c0217ec0448a26800f07241de8bde800b000c28b81cb0099000e4188007057600442d88005000610ec19b800c80070aec003851d002a1ce43888c5d0e261a2c37680310022001400180090102007c009897715062b9402881cb0066255200fc2bb000e147400a87390e221a043898677001202fc244807302760bb42cb8b411bb2075c3d4860905ea24b200ac005000e00c4008800300120aec28e8073010215dc2dc87130e3a1a2c3508015131a29043ae8ae51262072c0ab8aa713a1005633b8a5512fe2c344114013800626341528908800b002400382bb0a3a00c400a80130e721c4c388871d0cee317434080050a9e07b400f8808800b0aec003851d002a004c39c871300620024002802100460bb439c87110d021c4c33b8c010f5237643f581131875008e60089068043001415d80070a3a005400987390e221a0462e87130d1619dc38e80310022002403981ed003e0c5c01081cb0066254a00fc7a91bb22b2c00f40058576001c28e801500261ce438986ed0e22317438e8011001201cc05f8081066a001454183f500b629fc09588b2802b001c2f780be802700440038073017e0fd417f85b105960aec28e801318f63042009c031025e29fc1954009800e02fc15d851d00e600442f78009002a00c41fa8603004616cc4b889eb101a26fc389871113ee0a742a78335165601041fc86ed0d0232540828331165e00ec07381cd05de0afc0838012804716c415d80070a3a01cc05f8015002217bc1fa82ff059631ec60886b500961d1a00ac2bb000e00444f78337087616c4006c2cb08a500262cb859d12e1001e0088a051346002400885b1010216740118007102a16dc3f48711042a1a0449c81eb06320b2c0c94007801a0044004800713ba00544a2400d80220032011c5ef0013004405e80110012001c4d14009934600440408157004600440048aac80470abc00880810b6a1c4c388871d18ba1a84011892d030a055c1858281008e025c4ef40478e020c0423a8555016d008e4c3801101020b9c4898d450b222de45a4401f83f217ec01d829d0d42171c3d98c3505da071c3c5805b01fa32141dc825f02c613ac0f980b900aa017401140118bee06342d88815046e14bc22a80b4801f082c6114007800e01cc5024007800e138c2d8852900e62a1400880030b62001c6cc8b4901ca0fb427182bb06a20d0c1628c22800f003c00f83f7000d007e0038511010201e453d400780e62a8c04086710396001c2d880110b5e14bc0c7401180e62ab4007ca59001e0bb4040859d0b6a0c0420b871d0d420c2c12f83b90a6237bc0b180b90ab6)) (q (ReplayFast.packedGroup 4 0x13142b6800900b6140c006800e8013009c00b8003004a0284022808f0bb2341c03e822d03c6256c00540018006043c0138017004a0444050800700be01140448cd30146037c0ad8d1919ba07f42b78813000200e40568c13161e30345c383a1076e09a4017811d0011003e01d803301863052006ca2b15a60f82001c06900b6000c06280228007000c003805b001a01a402a801300f600440e4801f001d004600680690006015400981bf0022157c0db8134802701ac062802c802306fc003805b000600342278055010202dc05580bd1be2070c16e802c801b016c00883d90066004c000805f04f6112c1bb809d00d2014c00680b28023017c034805b000e004404e801f040e003c109808301760d52008c00300b6004410081ff0122029401483e106aa00fa008c007002201ec04c801f040e003c07f8b268023000403b806b10ae197c05680a90e4607c4487801117ea00f45f94013802601a452581f112f5004e01a80b100d1000e001800700b601cc0098091012608041a98019006200fc00a80b7014e197c109804309b2023451940199ade0082009c00300b600846b7800700e603dc00c8351007e005405b83e10782006c0534003800e008402d80730056015401b80030eda03dc38b8031165a02ec32f80a7003a0052001c0550102) (q (ReplayFast.packedGroup 2 0x1764088810f0142009406f8001000e00140fe4007800604440878001000e000c2ec80df011a164c05c839f00d90006001810f004e044405180df0142001c02f85d90112164c00084c50ada1424001810f004e005c01281110142001c02f804501be334c05185d90112164c00082331b0e337468c889f097a) (ReplayFast.packedGroup 0 0x610006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18766 : (runProg 6 (evenMask 217) (s18766,get4 s18766 0) p18766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h107 h109 h110 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s18766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4825 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5636,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2159 u58 58),(R Z7708 u98 98),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3321⟩,⟨⟨Z296,Z4987,Z296,Z296⟩,⟨Z1182,(R Z5800 u107 107),Z1182,Z1182⟩,(R u109 Z2431 109),Z3572⟩,⟨⟨Z499,(R (R (R Z5191 u56 56) u84 84) u120 120),Z499,Z499⟩,⟨(R Z1602 u91 91),Z7048,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2649,Z3825⟩,⟨⟨(R u71 Z749 71),(R (R Z5464 u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u109 Z1902 109),Z7427,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z2946 57),Z4230⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5676 u100 100) u107 107),Z1053,Z1053⟩,⟨Z2243,(R Z7751 u28 28),Z2243,Z2243⟩,Z3376⟩,⟨⟨(R u71 Z330 71),(R (R Z5058 u84 84) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5852,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2489,Z3619⟩,⟨⟨(R u4 Z564 4),(R (R Z5249 u100 100) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z7155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2682,Z3868⟩,⟨⟨(R Z805 u76 76),(R Z5495 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7469,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u57 Z3030 57),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),Z5716,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2259,(R Z7800 u98 98),Z2259,Z2259⟩,Z3430⟩,⟨⟨(R u71 Z363 71),(R Z5105 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z6311 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2541 121),Z3668⟩,⟨⟨Z657,Z5297,Z657,Z657⟩,⟨Z1770,Z7224,Z1770,Z1770⟩,(R (R Z2767 u118 118) u125 125),(R Z3927 u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),Z7559,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u128 Z3114 128),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4922 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5770,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3517⟩,⟨⟨(R u65 Z428 65),(R Z5152 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6925,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3725⟩,⟨⟨(R u7 Z713 7),(R Z5433 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1828 4),Z7284,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2862,Z4055⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5580,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7614,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u128 Z3245 128),(R (R Z4761 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4834 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5644 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7723,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3333⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1203,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1203,Z1203⟩,Z2454,Z3589⟩,⟨⟨(R Z515 u3 3),(R Z5212 u91 91),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1614,Z7077,Z1614,Z1614⟩,Z2662,Z3837⟩,⟨⟨Z770,(R (R (R Z5470 u56 56) u91 91) u120 120),Z770,Z770⟩,⟨Z1920,(R (R Z7445 u28 28) u98 98),Z1920,Z1920⟩,(R u121 Z2956 121),(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4864 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1060,Z1060⟩,⟨Z2247,(R Z7759 u28 28),Z2247,Z2247⟩,Z3385⟩,⟨⟨Z334,(R Z5066 u84 84),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u91 91),Z5859,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u128 Z2499 128),Z3633⟩,⟨⟨(R Z621 u45 45),Z5266,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1698 65),Z7168,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2714 u84 84) u120 120),Z3876⟩,⟨⟨(R Z809 u76 76),(R Z5502 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1984 7),Z7479,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5742,Z1105,Z1105⟩,⟨Z2266,(R Z7810 u98 98),Z2266,Z2266⟩,Z3446⟩,⟨⟨(R u71 Z370 71),(R Z5117 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6555 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 Z2550 121),Z3677⟩,⟨⟨(R Z677 u30 30),Z5302,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1789 u3 3),(R Z7253 u28 28),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u62 Z2777 62),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z859,Z5541,Z859,Z859⟩,⟨(R u71 Z2021 71),Z7583,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z3129 57) 62),Z4714⟩⟩,⟨⟨⟨Z268,Z4936,Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2360 62),Z3525⟩,⟨⟨(R u26 Z452 26),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1554,(R Z6949 u28 28),Z1554,Z1554⟩,Z2623,Z3762⟩,⟨⟨(R u7 Z720 7),(R Z5438 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1833 4),(R Z7322 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2866,Z4095⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5605 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R Z7633 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3257,(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R Z5650 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,(R Z7739 u28 28),Z2198,Z2198⟩,Z3352⟩,⟨⟨(R u71 Z321 71),Z5036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5841,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2472,Z3595⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5221 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1637,(R Z7132 u28 28),Z1637,Z1637⟩,Z2666,Z3858⟩,⟨⟨Z776,(R (R Z5475 u91 91) u107 107),Z776,Z776⟩,⟨Z1936,(R Z7451 u28 28),Z1936,Z1936⟩,(R u121 Z2963 121),Z4379⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1073,(R (R (R Z5702 u56 56) u100 100) u120 120),Z1073,Z1073⟩,⟨Z2251,(R Z7764 u28 28),Z2251,Z2251⟩,Z3412⟩,⟨⟨(R u7 Z338 7),(R Z5072 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5867 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2512 57),Z3645⟩,⟨⟨(R u109 Z632 109),Z5276,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1715,Z7193,Z1715,Z1715⟩,Z2719,Z3880⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z7494,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4907 u84 84),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5750 u56 56) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7825,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3458⟩,⟨⟨(R u1 Z398 1),(R Z5126 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6639,Z1461,Z1461⟩,(R Z2581 u58 58),Z3692⟩,⟨⟨Z689,(R (R Z5310 u56 56) u120 120),Z689,Z689⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7267 u98 98),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u62 Z2790 62),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z877,Z5550,Z877,Z877⟩,⟨Z2041,(R Z7591 u28 28),Z2041,Z2041⟩,(R u62 Z3191 62),(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4959 u91 91),Z288,Z288⟩,⟨(R u71 Z1163 71),(R (R Z5783 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2367 62),Z3546⟩,⟨⟨Z462,(R Z5177 u84 84),Z462,Z462⟩,⟨Z1566,(R Z6982 u28 28),Z1566,Z1566⟩,Z2637,Z3780⟩,⟨⟨(R u71 Z733 71),(R Z5442 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1839,Z7378,Z1839,Z1839⟩,(R u57 Z2938 57),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z926,Z5615,Z926,Z926⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7688 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u128 (R u126 Z3294 126) 128),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4847 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5667 u100 100),Z1044,Z1044⟩,⟨Z2210,(R (R Z7744 u28 28) u98 98),Z2210,Z2210⟩,Z3359⟩,⟨⟨(R u71 Z326 71),(R (R Z5044 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5848,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2485,Z3614⟩,⟨⟨(R u4 Z551 4),Z5241,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 Z1650 128),(R Z7148 u98 98),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2675,Z3862⟩,⟨⟨Z783,(R Z5490 u91 91),Z783,Z783⟩,⟨Z1954,(R Z7463 u98 98),Z1954,Z1954⟩,(R u57 Z3020 57),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4885 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5711,Z1079,Z1079⟩,⟨Z2255,Z7777,Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u7 Z342 7),(R (R Z5095 u84 84) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),(R (R Z5872 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u57 Z2522 57),Z3656⟩,⟨⟨Z646,(R Z5283 u107 107),Z646,Z646⟩,⟨Z1729,Z7201,Z1729,Z1729⟩,Z2745,Z3885⟩,⟨⟨(R u65 Z843 65),Z5515,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z7515,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5757 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u109 Z2332 109),Z3491⟩,⟨⟨(R u65 Z421 65),(R Z5141 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z6891 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2590,Z3713⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5425 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1820,Z7274,Z1820,Z1820⟩,Z2842,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨Z887,Z5570,Z887,Z887⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7595 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3232 u64 64),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z4976 u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1171 71),Z5788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2407,Z3566⟩,⟨⟨(R Z488 u76 76),(R Z5182 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1594,Z7002,Z1594,Z1594⟩,Z2645,Z3806⟩,⟨⟨(R u71 Z742 71),(R Z5458 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u45 45),Z7416,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2942 57),(R Z4195 u91 91)⟩,⟨⟨(R Z943 u3 3),Z5632,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2149,(R Z7695 u28 28),Z2149,Z2149⟩,Z3317,(R (R Z4812 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4829 u76 76) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z5637,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2161 u58 58),Z7713,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3325⟩,⟨⟨Z297,(R (R Z4988 u56 56) u120 120),Z297,Z297⟩,⟨Z1183,(R Z5803 u107 107),Z1183,Z1183⟩,(R u109 Z2441 109),Z3574⟩,⟨⟨Z500,(R Z5208 u91 91),Z500,Z500⟩,⟨Z1603,(R Z7058 u28 28),Z1603,Z1603⟩,Z2655,Z3830⟩,⟨⟨(R u71 Z751 71),(R Z5466 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,Z7437,Z1903,Z1903⟩,(R u57 Z2947 57),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4858 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1054,Z1054⟩,⟨Z2244,(R Z7752 u28 28),Z2244,Z2244⟩,Z3380⟩,⟨⟨(R u71 Z331 71),(R Z5060 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),(R (R Z5854 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u128 Z2490 128),Z3620⟩,⟨⟨Z599,(R (R (R Z5255 u56 56) u100 100) u120 120),Z599,Z599⟩,⟨(R u1 Z1666 1),Z7163,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2686,Z3873⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7470,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u57 Z3031 57),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5732,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2260,(R Z7801 u98 98),Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u71 Z364 71),(R Z5108 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z6363 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 Z2542 121),Z3670⟩,⟨⟨Z663,Z5299,Z663,Z663⟩,⟨Z1773,(R Z7248 u28 28),Z1773,Z1773⟩,(R (R Z2769 u118 118) u125 125),Z3931⟩,⟨⟨(R u65 Z853 65),Z5532,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R Z7568 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3117,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4923,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5153 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6926,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2613,Z3752⟩,⟨⟨(R u7 Z714 7),(R (R Z5434 u91 91) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,Z7290,Z1829,Z1829⟩,Z2863,(R Z4063 u91 91)⟩,⟨⟨(R Z913 u84 84),(R (R Z5584 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7623,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u128 Z3246 128),(R (R Z4764 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z5646,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7727,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),Z5006,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2459,Z3591⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5215 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7097 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2663,Z3839⟩,⟨⟨Z771,(R Z5471 u91 91),Z771,Z771⟩,⟨Z1924,(R Z7446 u28 28),Z1924,Z1924⟩,(R u121 Z2957 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R Z5691 u100 100),Z1067,Z1067⟩,⟨Z2248,(R Z7760 u28 28),Z2248,Z2248⟩,Z3386⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z5067 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5860 u56 56) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u128 Z2500 128),Z3635⟩,⟨⟨Z628,Z5267,Z628,Z628⟩,⟨(R u65 Z1700 65),Z7170,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2716 u84 84) u100 100),Z3877⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1986 7),Z7481,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3045 121),Z4515⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1108,(R (R Z5744 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2280,(R Z7812 u98 98),Z2280,Z2280⟩,Z3451⟩,⟨⟨Z387,(R Z5120 u84 84),Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6559 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u121 Z2551 121),Z3689⟩,⟨⟨Z679,(R (R Z5307 u56 56) u120 120),Z679,Z679⟩,⟨(R Z1790 u3 3),(R Z7254 u28 28),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u62 Z2780 62),(R (R Z3991 u76 76) u91 91)⟩,⟨⟨Z864,Z5545,Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z7588 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z3131 57) 62),Z4716⟩⟩,⟨⟨⟨Z269,(R Z4952 u91 91),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5777,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2362 62),Z3528⟩,⟨⟨(R u26 Z456 26),(R Z5172 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1557,(R Z6961 u28 28),Z1557,Z1557⟩,Z2626,Z3763⟩,⟨⟨(R u7 Z722 7),(R Z5439 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1834 4),Z7338,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2874 u120 120),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z917,Z5607,Z917,Z917⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7636,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z3263 u125 125),(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4842 u76 76) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z989 4),(R (R Z5651 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2204,(R Z7740 u28 28),Z2204,Z2204⟩,Z3353⟩,⟨⟨(R u71 Z322 71),Z5037,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5842,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2475 u64 64),Z3596⟩,⟨⟨Z547,Z5222,Z547,Z547⟩,⟨Z1640,Z7140,Z1640,Z1640⟩,Z2668,Z3859⟩,⟨⟨Z777,(R (R Z5477 u91 91) u107 107),Z777,Z777⟩,⟨Z1937,(R Z7452 u28 28),Z1937,Z1937⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4380⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4874 u76 76) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1075,(R Z5703 u100 100),Z1075,Z1075⟩,⟨Z2252,(R Z7765 u28 28),Z2252,Z2252⟩,Z3413⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5088 u84 84) u91 91),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1355,(R (R Z5869 u56 56) u120 120),Z1355,Z1355⟩,(R u57 Z2515 57),Z3647⟩,⟨⟨(R u109 Z635 109),(R Z5278 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1723,Z7195,Z1723,Z1723⟩,Z2726,Z3881⟩,⟨⟨(R u1 Z825 1),(R Z5508 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),Z7496,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3092 u58 58) u64 64),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4908 u84 84),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5751 u56 56) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7843,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3470⟩,⟨⟨(R u1 Z402 1),(R (R Z5128 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1469 u30 30),Z6675,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2582 u58 58),Z3696⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5420 u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7268 u98 98),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u62 Z2792 62),(R Z4022 u76 76)⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2052,(R Z7592 u28 28),Z2052,Z2052⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4963 u56 56) u91 91) u120 120),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2368 62),Z3550⟩,⟨⟨Z473,(R Z5179 u84 84),Z473,Z473⟩,⟨Z1574,Z6985,Z1574,Z1574⟩,Z2639,Z3782⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z7383,Z1871,Z1871⟩,(R u57 Z2939 57),(R Z4151 u84 84)⟩,⟨⟨Z932,(R (R (R Z5622 u56 56) u107 107) u120 120),Z932,Z932⟩,⟨Z2136,(R (R Z7689 u28 28) u98 98),Z2136,Z2136⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4799 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4850 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5668 u100 100),Z1046,Z1046⟩,⟨Z2212,(R (R Z7746 u28 28) u98 98),Z2212,Z2212⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R (R Z5051 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5849,Z1235,Z1235⟩,(R u128 Z2486 128),Z3615⟩,⟨⟨(R u4 Z555 4),Z5243,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 Z1651 128),(R Z7149 u98 98),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2676,Z3863⟩,⟨⟨Z787,(R (R (R Z5491 u56 56) u91 91) u120 120),Z787,Z787⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7465 u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u57 Z3021 57),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5713,Z1082,Z1082⟩,⟨Z2256,Z7787,Z2256,Z2256⟩,Z3425⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z6075,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2524 57),Z3661⟩,⟨⟨Z652,Z5292,Z652,Z652⟩,⟨Z1734,(R Z7217 u28 28),Z1734,Z1734⟩,Z2761,Z3886⟩,⟨⟨(R u65 Z845 65),Z5516,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z7522 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u128 Z3103 128),Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u109 Z2336 109),Z3498⟩,⟨⟨(R u65 Z422 65),(R Z5142 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,Z6920,Z1484,Z1484⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3715⟩,⟨⟨Z705,(R Z5426 u91 91),Z705,Z705⟩,⟨(R u4 Z1822 4),Z7275,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2848 u56 56),(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z897,Z5571,Z897,Z897⟩,⟨(R Z2078 u100 100),(R Z7596 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3233 u64 64),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨Z293,Z4978,Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z5796 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2409,Z3568⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1595,Z7017,Z1595,Z1595⟩,Z2646,Z3821⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,Z7418,Z1894,Z1894⟩,(R u57 Z2943 57),Z4199⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5633,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2151,(R Z7696 u28 28),Z2151,Z2151⟩,Z3318,(R Z4813 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4832 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R (R Z5640 u56 56) u120 120),Z971,Z971⟩,⟨Z2166,Z7714,Z2166,Z2166⟩,Z3326⟩,⟨⟨(R u7 Z304 7),Z4990,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1187,Z1187⟩,(R u109 Z2443 109),Z3575⟩,⟨⟨Z503,(R Z5209 u91 91),Z503,Z503⟩,⟨(R Z1604 u91 91),(R Z7072 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2660,Z3833⟩,⟨⟨Z758,(R Z5467 u91 91),Z758,Z758⟩,⟨(R u109 Z1905 109),Z7442,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u57 Z2948 57) u58 58),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4861 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R (R Z5678 u100 100) u107 107),Z1056,Z1056⟩,⟨Z2245,(R Z7753 u28 28),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u71 Z332 71),(R Z5062 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R Z5857 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u128 Z2497 128),Z3627⟩,⟨⟨Z602,Z5262,Z602,Z602⟩,⟨(R u1 Z1672 1),Z7165,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2694,Z3874⟩,⟨⟨(R Z807 u76 76),(R Z5498 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1977,Z7471,Z1977,Z1977⟩,(R u57 Z3032 57),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4899 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5735 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2261,(R Z7808 u98 98),Z2261,Z2261⟩,Z3443⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6455 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u121 Z2544 121),Z3672⟩,⟨⟨Z665,(R (R Z5300 u56 56) u120 120),Z665,Z665⟩,⟨(R Z1787 u3 3),(R (R Z7249 u28 28) u98 98),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z2770 u118 118) u125 125),Z3947⟩,⟨⟨(R u65 Z854 65),Z5535,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R Z7578 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3121 u122 122),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4931,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3521⟩,⟨⟨Z440,(R (R (R Z5154 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6936 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2619,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5436 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1831 4),(R Z7297 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2864,Z4079⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5585 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z7625,Z2083,Z2083⟩,(R u128 Z3247 128),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4837 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5647 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2194,(R Z7734 u28 28),Z2194,Z2194⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R (R Z5018 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5839,Z1210,Z1210⟩,Z2461,Z3593⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7102,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2664,Z3840⟩,⟨⟨Z772,(R Z5472 u91 91),Z772,Z772⟩,⟨Z1925,(R Z7449 u28 28),Z1925,Z1925⟩,(R u121 Z2961 121),(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4866 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1070,Z1070⟩,⟨Z2249,(R Z7761 u28 28),Z2249,Z2249⟩,Z3388⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5861 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2507,Z3641⟩,⟨⟨(R u109 Z629 109),(R Z5268 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1701 65),Z7189,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z3878⟩,⟨⟨(R u1 Z814 1),(R Z5504 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z7486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121),Z4527⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4904 u84 84),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1114,(R (R Z5747 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z2289 u100 100) u107 107),Z7823,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3452⟩,⟨⟨(R u1 Z389 1),(R Z5121 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6587,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2560,Z3690⟩,⟨⟨Z680,Z5308,Z680,Z680⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7255 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u62 Z2781 62),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u26 Z873 26),(R (R Z5548 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2023 71),(R (R Z7589 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3181 62),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z4953 u91 91),Z270,Z270⟩,⟨(R u71 Z1158 71),Z5778,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2364 62),Z3531⟩,⟨⟨(R u26 Z459 26),(R Z5174 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1560,(R Z6972 u28 28),Z1560,Z1560⟩,Z2632,Z3776⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1836 4),Z7365,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2875 u120 120),(R (R Z4130 u84 84) u91 91)⟩,⟨⟨Z919,Z5613,Z919,Z919⟩,⟨(R u121 Z2117 121),(R Z7648 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4843 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5654 u100 100) u107 107),Z1023,Z1023⟩,⟨Z2207,(R (R Z7741 u28 28) u98 98),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u71 Z324 71),Z5038,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2477 u64 64),Z3611⟩,⟨⟨(R u4 Z548 4),(R (R Z5232 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 Z1642 128),(R Z7145 u98 98),(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2670,Z3860⟩,⟨⟨Z779,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z779,Z779⟩,⟨Z1948,Z7454,Z1948,Z1948⟩,Z3018,Z4383⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4883 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨Z2253,(R Z7768 u28 28),Z2253,Z2253⟩,Z3415⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5089 u84 84) u91 91),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1358,(R (R Z5870 u56 56) u120 120),Z1358,Z1358⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨(R u109 Z641 109),(R Z5279 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1724,Z7199,Z1724,Z1724⟩,Z2735,Z3882⟩,⟨⟨(R u1 Z827 1),Z5510,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),(R Z7502 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4910 u84 84),Z194,Z194⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5754 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3471⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z6695,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2585 u58 58),Z3708⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5421 u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1817 u107 107),(R Z7269 u98 98),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2825,(R Z4026 u76 76)⟩,⟨⟨(R u26 Z882 26),Z5566,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2053 u56 56),(R Z7593 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3211,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4965 u91 91),Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2401,Z3563⟩,⟨⟨Z484,(R (R (R Z5180 u56 56) u84 84) u120 120),Z484,Z484⟩,⟨Z1581,(R Z6992 u28 28),Z1581,Z1581⟩,Z2642,Z3786⟩,⟨⟨(R u71 Z739 71),(R (R Z5453 u91 91) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1874,Z7404,Z1874,Z1874⟩,(R u57 Z2940 57),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z938 u3 3),(R Z5623 u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2141,(R Z7690 u28 28),Z2141,Z2141⟩,(R u128 (R u126 Z3303 126) 128),(R (R Z4800 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4853 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1049,Z1049⟩,⟨Z2214,(R Z7749 u28 28),Z2214,Z2214⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R (R Z5054 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5850 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2487,Z3616⟩,⟨⟨(R u4 Z557 4),(R (R Z5244 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 Z1652 128),Z7153,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2680,Z3864⟩,⟨⟨Z798,(R Z5492 u91 91),Z798,Z798⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7466 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u57 Z3022 57),Z4443⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4887 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R (R Z5714 u56 56) u120 120),Z1083,Z1083⟩,⟨Z2257,(R Z7798 u98 98),Z2257,Z2257⟩,Z3427⟩,⟨⟨(R u7 Z344 7),(R (R Z5101 u84 84) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z6151,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2535 121),Z3663⟩,⟨⟨Z653,Z5294,Z653,Z653⟩,⟨Z1735,Z7220,Z1735,Z1735⟩,Z2764,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5518 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z7529 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3105,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5759 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u109 Z2339 109),Z3500⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z6922 u28 28),Z1487,Z1487⟩,(R (R Z2608 u118 118) u122 122),Z3716⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1825 4),Z7276,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2850 u56 56),(R Z4042 u76 76)⟩,⟨⟨Z909,(R (R Z5574 u56 56) u120 120),Z909,Z909⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7605 u98 98),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R Z3234 u64 64),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨Z294,Z4985,Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5798 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2423 u45 45),Z3569⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1600 u91 91),(R Z7043 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2647,Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5462 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u109 Z1899 109),Z7420,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z2944 57),Z4211⟩,⟨⟨(R Z966 u84 84),Z5634,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2154,Z7698,Z2154,Z2154⟩,Z3319,(R (R Z4817 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4833 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z5642,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z7715,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3328⟩,⟨⟨(R u7 Z315 7),(R Z4992 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1193,Z1193⟩,(R Z2452 u107 107),Z3579⟩,⟨⟨(R Z514 u3 3),(R Z5211 u91 91),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1606,Z7075,Z1606,Z1606⟩,Z2661,Z3835⟩,⟨⟨Z761,(R Z5469 u91 91),Z761,Z761⟩,⟨(R u109 Z1914 109),(R Z7444 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u121 Z2955 121),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4862 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5687 u100 100),Z1058,Z1058⟩,⟨Z2246,(R Z7755 u28 28),Z2246,Z2246⟩,Z3384⟩,⟨⟨(R u71 Z333 71),(R Z5063 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z5858,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2498,Z3632⟩,⟨⟨Z620,(R (R Z5265 u56 56) u120 120),Z620,Z620⟩,⟨Z1680,Z7166,Z1680,Z1680⟩,(R (R Z2713 u100 100) u120 120),Z3875⟩,⟨⟨Z808,(R (R (R Z5500 u56 56) u91 91) u120 120),Z808,Z808⟩,⟨(R u7 Z1981 7),Z7472,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4900 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5740 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2262,(R Z7809 u98 98),Z2262,Z2262⟩,Z3445⟩,⟨⟨(R u71 Z369 71),(R Z5114 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6543 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,(R u121 Z2548 121),Z3675⟩,⟨⟨(R Z676 u30 30),Z5301,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1788 u3 3),(R Z7250 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2771 u125 125),(R Z3974 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5539 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z7581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4711 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4934 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5775,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u109 Z2347 109) u125 125),Z3522⟩,⟨⟨(R u26 Z443 26),(R Z5156 u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1553,Z6939,Z1553,Z1553⟩,Z2620,Z3760⟩,⟨⟨(R u7 Z719 7),(R Z5437 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,Z7300,Z1832,Z1832⟩,Z2865,Z4082⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5595 u56 56) u100 100) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z7627,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3256,(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4838 u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z5648,Z983,Z983⟩,⟨Z2196,(R Z7737 u28 28),Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u71 Z320 71),Z5019,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5840 u56 56) u120 120),Z1222,Z1222⟩,Z2463,Z3594⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5220 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7128 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2665,Z3854⟩,⟨⟨Z774,(R (R Z5474 u91 91) u107 107),Z774,Z774⟩,⟨Z1931,(R Z7450 u28 28),Z1931,Z1931⟩,(R u121 Z2962 121),(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4869 u76 76) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1072,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1072,Z1072⟩,⟨Z2250,(R Z7763 u28 28),Z2250,Z2250⟩,Z3390⟩,⟨⟨(R u7 Z337 7),(R Z5071 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5866 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u57 Z2509 57),Z3642⟩,⟨⟨Z631,(R (R Z5274 u56 56) u120 120),Z631,Z631⟩,⟨Z1714,(R Z7192 u28 28),Z1714,Z1714⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z3879⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),(R Z7491 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3055 121),Z4531⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4906 u84 84) u91 91),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5748,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7824,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3455⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z6615 u98 98),Z1447,Z1447⟩,Z2567,Z3691⟩,⟨⟨Z683,Z5309,Z683,Z683⟩,⟨(R Z1814 u100 100),(R Z7265 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 Z2789 62),(R Z4010 u76 76)⟩,⟨⟨(R u26 Z875 26),Z5549,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2030,(R Z7590 u28 28),Z2030,Z2030⟩,(R u62 Z3182 62),(R (R Z4727 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R Z4956 u91 91),Z287,Z287⟩,⟨(R u71 Z1161 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2365 62),Z3545⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1564,Z6975,Z1564,Z1564⟩,Z2635,Z3778⟩,⟨⟨(R u7 Z725 7),(R Z5441 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u4 Z1837 4),(R Z7370 u98 98),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2876 u120 120),(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z922,(R (R Z5614 u56 56) u120 120),Z922,Z922⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7668,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u128 (R u126 Z3293 126) 128),(R Z4780 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5665 u100 100),Z1032,Z1032⟩,⟨Z2209,(R (R Z7743 u28 28) u98 98),Z2209,Z2209⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R (R Z5039 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5847 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2480 u64 64),Z3613⟩,⟨⟨Z550,Z5234,Z550,Z550⟩,⟨Z1649,(R Z7147 u98 98),Z1649,Z1649⟩,Z2674,Z3861⟩,⟨⟨Z780,(R Z5488 u91 91),Z780,Z780⟩,⟨Z1949,(R Z7461 u98 98),Z1949,Z1949⟩,(R u57 Z3019 57),Z4399⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4884 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1077,Z1077⟩,⟨Z2254,(R Z7769 u98 98),Z2254,Z2254⟩,Z3417⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z5092 u84 84) u91 91),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1361,Z5871,Z1361,Z1361⟩,(R u57 Z2521 57),Z3651⟩,⟨⟨(R u109 Z644 109),(R Z5281 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1726,Z7200,Z1726,Z1726⟩,Z2744,Z3883⟩,⟨⟨(R u65 Z840 65),Z5514,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z7512 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5755 u107 107),Z1129,Z1129⟩,(R (R Z2294 u76 76) u100 100),Z3472⟩,⟨⟨(R u65 Z418 65),(R Z5138 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z6699,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2586 u58 58),Z3710⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5424 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1819,Z7273,Z1819,Z1819⟩,Z2836,(R Z4036 u76 76)⟩,⟨⟨(R u26 Z884 26),(R (R Z5569 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2055 u56 56),(R Z7594 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3231,(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z291,Z4966,Z291,Z291⟩,⟨(R u71 Z1169 71),(R (R Z5787 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2406,Z3564⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5181 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1582,(R Z6994 u28 28),Z1582,Z1582⟩,Z2643,Z3789⟩,⟨⟨(R u71 Z740 71),(R Z5454 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1883,(R Z7413 u28 28),Z1883,Z1883⟩,(R u57 Z2941 57),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z940 u3 3),(R Z5624 u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2147,(R Z7693 u28 28),Z2147,Z2147⟩,(R u128 (R u126 Z3306 126) 128),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4855 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R (R Z5673 u100 100) u107 107),Z1051,Z1051⟩,⟨Z2242,(R Z7750 u28 28),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R (R Z5055 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5851 u56 56) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u128 Z2488 128),Z3617⟩,⟨⟨(R u4 Z561 4),Z5246,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1659,Z7154,Z1659,Z1659⟩,Z2681,Z3866⟩,⟨⟨Z800,(R Z5493 u91 91),Z800,Z800⟩,⟨(R (R Z1974 u110 110) u118 118),Z7468,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3029 57),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4890 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5715,Z1088,Z1088⟩,⟨Z2258,(R Z7799 u98 98),Z2258,Z2258⟩,Z3428⟩,⟨⟨(R u71 Z362 71),(R Z5102 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z6195 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2538 121),Z3665⟩,⟨⟨Z654,(R (R Z5295 u56 56) u120 120),Z654,Z654⟩,⟨Z1738,Z7222,Z1738,Z1738⟩,(R (R Z2766 u118 118) u125 125),(R Z3903 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5520,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),Z7547,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3107,(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3505⟩,⟨⟨(R u65 Z427 65),(R Z5150 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6923,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3722⟩,⟨⟨(R u7 Z710 7),(R Z5432 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1827 4),Z7283,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2851,(R Z4046 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5576,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u120 120),Z7613,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u128 Z3243 128),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨Z295,Z4986,Z295,Z295⟩,⟨(R u71 Z1175 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u109 Z2430 109),Z3570⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1601 u91 91),Z7046,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2648,Z3824⟩,⟨⟨(R u71 Z748 71),(R Z5463 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,Z7421,Z1900,Z1900⟩,(R u57 Z2945 57),Z4215⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5635 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2157 u58 58),(R Z7705 u98 98),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3320,(R Z4822 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18766 ok18766)
