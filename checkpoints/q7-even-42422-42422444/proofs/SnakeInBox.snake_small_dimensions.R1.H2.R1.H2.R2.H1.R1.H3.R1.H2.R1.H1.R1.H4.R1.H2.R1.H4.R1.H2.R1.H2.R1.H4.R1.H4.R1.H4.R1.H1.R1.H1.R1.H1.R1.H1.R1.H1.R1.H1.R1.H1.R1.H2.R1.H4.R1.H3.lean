import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40155 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7969732112650693017622) (lf 90117)) (node (lf 35736342732817) (lf 15033524320) (lf 35736342732817) (lf 35736342732817)) (node (lf 5570617411) (lf 8634085127377715462188) (lf 5570617411) (lf 5570617411)) (node (lf 128108608413863) (lf 6493920521460625080328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 79174032212100) (lf 3457381) (lf 7674593220167616217120) (lf 79174032212100)) (node (lf 88859811120685952419553286) (lf 1026922976333217816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1941645) (lf 864793387868880954) (lf 1941645) (lf 1941645)) (node (lf 61030076833839) (lf 7305676339897124077576) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 116557561364504) (lf 8781442903887011250214) (lf 10805715085)) (node (lf 1062946280693858444) (lf 85766739247132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 1117015860944044104) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956300009) (lf 6125012663782550487052) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 48929945329673) (lf 9060401206) (lf 1044949475108126800) (lf 48929945329673)) (node (lf 2031801) (lf 12482723880) (lf 2031801) (lf 2031801)) (node (lf 12986944728738332016672) (lf 9371999957110039068772) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3244351) (lf 855785094336987158) (lf 1138823)) (node (lf 1008911880453079196) (lf 15704342539) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125358554235012) (lf 12482723894) (lf 125358554235012) (lf 125358554235012)) (node (lf 57731273498697) (lf 828744803935240200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 24740957921293) (lf 3359091) (lf 7305766425083811184672) (lf 24740957921293)) (node (lf 57727649128457) (lf 589848) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 8412724206189379584058) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696787118) (lf 936849886690279432) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5570224147) (lf 774704907143184412) (lf 8560226090190170095654) (lf 5570224147)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 8412724220483030745172) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007675) (lf 828753600296828940) (lf 1007675) (lf 1007675))) (node (node (lf 12550643867) (lf 102263910219834) (lf 8560226107782356140102) (lf 12550643867)) (node (lf 102816283967642) (lf 123151745466408) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214162190496) (lf 1103463281961631756) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326223) (lf 828755799856988180) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8191291199919214952470) (lf 2483134469)) (node (lf 15235080355) (lf 1035913683047514136) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250566) (lf 1026937269984591926) (lf 126457663250566) (lf 126457663250566)) (node (lf 16644907238) (lf 6125039683181291503624) (lf 16644907238) (lf 16644907238))) (node (node (lf 385031) (lf 3391869) (lf 7969741127546529169444) (lf 385031)) (node (lf 129205167055019) (lf 139646433148952) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101206673) (lf 12885491776) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 8560199052099731406856) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 105562176487464) (lf 891813893100847152) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 8634085118581622439964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899822746) (lf 9372062998708729348180) (lf 14899822746) (lf 14899822746)) (node (lf 141304358887647) (lf 7969885229540465754124) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521223348365) (lf 126452897726536) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 1144050653250650152) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930162520101) (lf 1103490771497566246) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293467) (lf 7969849205141493235732) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3539285) (lf 7305703371390492999706) (lf 581639)) (node (lf 1026915284114751620) (lf 1026915279751708696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 15033172022) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071986469458690218) (lf 8191093033839028895752) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433759) (lf 9060286475) (lf 7305766427282834440228) (lf 1433759)) (node (lf 11068532857727317475340) (lf 774704900767809564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531274456747122708) (lf 128655746220096) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 94567060275244) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 20669939748) (lf 1053936877918584872) (lf 20669939748) (lf 20669939748)) (node (lf 15101321423) (lf 8634103170363527299168) (lf 15101321423) (lf 15101321423)) (node (lf 17248821441) (lf 6125012668180596998164) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 125353386082390) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 6124949611188743929864) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309863) (lf 6051252714582900473878) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 7305658333195195957270) (lf 155659)) (node (lf 87046200935750735069642768) (lf 1035953267949748324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663171) (lf 8634103141776224976940) (lf 1663171) (lf 1663171)) (node (lf 135805726941383) (lf 7453151213295266594824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9664798854) (lf 3457383) (lf 7305676353091263610912) (lf 9664798854)) (node (lf 126455045701766) (lf 954868679756480536) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 105565599039546) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 828759097586614280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 123154631229464) (lf 936849888703545382) (lf 11879456905)) (node (lf 4228259887) (lf 1026906483658768412) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 15435874376) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 7305604284502109274124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573011789929414664) (lf 125353386082358) (lf 1044957171689521246) (lf 10330573011789929414664)) (node (lf 34638576050203) (lf 116553870278696) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 139653412798566) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3375425) (lf 972878684648833046) (lf 1204363)) (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1008911876090232886) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 7674521149379438624776) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293082253) (lf 3506547) (lf 8191246169420499304480) (lf 95118293082253)) (node (lf 1400875) (lf 1008922871206674456) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 125356808634426) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1071957875511640072) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 85771235688476) (lf 828759099868315690) (lf 14161191059)) (node (lf 16040452263) (lf 1008892084880998428) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 9150593983432754987092) (lf 136354476007636) (lf 136354476007636)) (node (lf 208915397443676) (lf 7305676342096147333132) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1286173) (lf 1116994971498381370) (lf 8781695123058330501190) (lf 1286173)) (node (lf 69823350956091) (lf 1026943867054456872) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 936830094608564244) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 7305703368091958116372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 8560289131788860375062) (lf 11074084997)) (node (lf 1351717) (lf 94560953106456) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1117009263874179126) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 7674566185375712411656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 7305676355290286866468) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 15033171992) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839151171) (lf 9150539929242110165056) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 8191327221019652587528) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 116553870016523) (lf 1044936280431722544) (lf 954848892909928580)) (node (lf 105564995960976) (lf 9371972895929856196636) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321693) (lf 15033172054) (lf 6510321693) (lf 6510321693)) (node (lf 140204310257855) (lf 8191327223218675843084) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86321998758028) (lf 116557561380948) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299262110) (lf 1008900880973873196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603340847750594596) (lf 118759604838488) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522845) (lf 8191246162823429537812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3277145) (lf 7453376403172240179226) (lf 1630343)) (node (lf 1368103) (lf 102258474139672) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 1053967664244621366) (lf 15772246211) (lf 15772246211)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 85771235328024) (lf 7969930278730879074340) (lf 1187857)) (node (lf 130304007577771) (lf 1026906483658653724) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109332) (lf 116554004594760) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 94567328825388) (lf 1044939579503476798) (lf 86871553228934)) (node (lf 30239992635415) (lf 102258474139688) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862815) (lf 126458870415456) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 8781343814799604269076) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 1106006) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744817) (lf 1008900880974020652) (lf 141300197744817) (lf 141300197744817)) (node (lf 65427854647335) (lf 7010393326728413020168) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162411) (lf 7305631311597431685142) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 8560036930209727168534) (lf 548883)) (node (lf 123705863954589) (lf 15301959780) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 128654404042796) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 8559955857719852957704) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 221195) (lf 3441003) (lf 8191147090228696973344) (lf 221195)) (node (lf 22542605918217) (lf 1053947873035026456) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1144016568389795898) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 7674638242969750470664) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 128652189450264) (lf 1071957877524906022) (lf 14027202705)) (node (lf 7449468971) (lf 8412553052910864777244) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 17046683720) (lf 53332287332425) (lf 53332287332425)) (node (lf 136904835801273) (lf 7010483400919983849484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437673631771) (lf 128652189450294) (lf 7969885257028256448574) (lf 32437673631771)) (node (lf 11585104749883086422042) (lf 136347495497768) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 139654620758136) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7969849206241004863510) (lf 1597587)) (node (lf 3422871587) (lf 17046790270) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 1116998268757737526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 8781325793804024987656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10537246853) (lf 3424633) (lf 8560226086891635212320) (lf 10537246853)) (node (lf 90068884478223274941366282) (lf 14227767320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 128655343566906) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 7969849198544423469064) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 85771235803164) (lf 909828291207708714) (lf 12013756563)) (node (lf 35737416622121) (lf 8412670146501176623132) (lf 35737416622121) (lf 35737416622121)) (node (lf 16644833497) (lf 9150611997831264501844) (lf 16644833497) (lf 16644833497)) (node (lf 2089087) (lf 8560081960708442816524) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 1026926277217255488) (lf 8191327260602071187536) (lf 18143888187405)) (node (lf 34638576148511) (lf 1144037459110920232) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789603) (lf 1103500666028621846) (lf 15369789603) (lf 15369789603)) (node (lf 3293463) (lf 8560081965106489327636) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3211601) (lf 828750302701420570) (lf 1155205)) (node (lf 6778331173) (lf 123151745089560) (lf 6778331173) (lf 6778331173)) (node (lf 57730333810761) (lf 126450683002934) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176132714901618730) (lf 6125057697579801018376) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433745) (lf 3408255) (lf 7969786163542802956324) (lf 1433745)) (node (lf 26941055131685) (lf 1144039658134208536) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 8486511185782886891584) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 5534689831825006821388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558702747780) (lf 128652189450280) (lf 7674737344151785357360) (lf 116558702747780)) (node (lf 483379) (lf 139648446742556) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 15301640278) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708849987774) (lf 6051207677487115059220) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214846487) (lf 1053958870366240852) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287591070) (lf 1144008871808253996) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676963) (lf 1103500669249847366) (lf 15906676963) (lf 15906676963)) (node (lf 3277089) (lf 8191291198819703324692) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 828752502127362080) (lf 40133852274697)) (node (lf 30239724216359) (lf 5771804696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712331) (lf 1053968763756265526) (lf 1712331) (lf 1712331)) (node (lf 15906726117) (lf 7674593206973476683784) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 94567328481304) (lf 8560262117887677497380) (lf 5435957261)) (node (lf 97318390243469) (lf 774704901438930972) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 14227767368) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 5682272791614206427148) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 11543863340) (lf 999907981276201030) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 125351036895272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 9371999954911015813216) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 6493974571253223391252) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 136348770959446) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 8634031084182186917932) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777123) (lf 7969624018563054534664) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326251) (lf 8560009908611962896406) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 828759098526138390) (lf 1138821)) (node (lf 123708011454621) (lf 15435874315) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674947) (lf 102259413696566) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266164902) (lf 6051207670890045292552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 3285391) (lf 972878685319921696) (lf 1269899)) (node (lf 57727112241161) (lf 5771952152) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 9371900854828492554298) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8781442887394336833544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 139647037456408) (lf 7969885243834116915238) (lf 1812111379)) (node (lf 11879702699) (lf 7822284264148849655836) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 1053958868151484500) (lf 48933972287513) (lf 48933972287513)) (node (lf 9187586568371679461560) (lf 6125057699778824273932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102815008792731) (lf 136348770959414) (lf 8191264204709729747014) (lf 102815008792731)) (node (lf 102816351084699) (lf 1035944469373550632) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909264) (lf 134702523547656) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211535) (lf 7674593213570546450452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8191246163922941165590) (lf 872488965)) (node (lf 12013838499) (lf 864776894657298456) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 589878) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355080093924) (lf 7010456377123196321800) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 253969) (lf 3539321) (lf 6494001601647080685604) (lf 253969)) (node (lf 102815948431523) (lf 125351037157400) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513254010252492816) (lf 139650460008506) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 679987) (lf 7969885227341442498568) (lf 679987) (lf 679987))) (node (node (lf 1946361877) (lf 10470121500) (lf 7453376411968333201450) (lf 1946361877)) (node (lf 11215908654132681342992) (lf 10469687324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966939803) (lf 128657088397396) (lf 14966939803) (lf 14966939803)) (node (lf 14093884496544902398014) (lf 1044936278015803404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164980977407000588) (lf 1116998270033264704) (lf 8781695132953935151192) (lf 10478164980977407000588)) (node (lf 96114251522628260181950494) (lf 15435874344) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442819) (lf 972865488697360416) (lf 15772442819) (lf 15772442819)) (node (lf 3162395) (lf 999900282278887444) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3391829) (lf 7305649328194964455450) (lf 1105927)) (node (lf 125905692565667) (lf 94562832187416) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098593320968) (lf 139646433148982) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407411962059) (lf 7010501413119470108680) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 9059893259) (lf 891813892295540772) (lf 1695883)) (node (lf 26941055082509) (lf 15704342552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456747122770) (lf 125357211287616) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 139647037456424) (lf 7969930285327948841008) (lf 47830836387863)) (node (lf 12550824083) (lf 94562832187432) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393488019486) (lf 15704342614) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17249067233) (lf 7305586274501646270484) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112411) (lf 1117009265149542484) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8486340038001930223660) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 5460866824533992112136) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 8560262109091584475156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 7969732118148251156512) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 139646432886808) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 1117021358502264886) (lf 15906463885) (lf 15906463885)) (node (lf 15906676909) (lf 8781397851398063046664) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 102263909990424) (lf 7305703377987562766374) (lf 3288604689)) (node (lf 792728653582860428) (lf 94568469331996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 136347495612488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264484952) (lf 828744804203675660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233367) (lf 102263909990454) (lf 972888582535184458) (lf 48930482233367)) (node (lf 93696104730988573316399126) (lf 102259413696552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287299617) (lf 126459138850916) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 1053936877918928940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407277777095) (lf 5903624711100845686792) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 8560027923010472411158) (lf 155653)) (node (lf 53330676293661) (lf 1117015861950873696) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 123156845821996) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 828743704423596040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79174032212100) (lf 3506533) (lf 7969741125347505913888) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 12482723864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332376204) (lf 7822284280641524072506) (lf 129756332376204) (lf 129756332376204)) (node (lf 69826438324303) (lf 7674611221371986198536) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456909) (lf 9060401176) (lf 855785095410728998) (lf 11879456909)) (node (lf 1433647) (lf 954848888547098652) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 1053967664244621384) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956299993) (lf 6272586616372495335436) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 48930482233353) (lf 9328836662) (lf 999917876880851032) (lf 48930482233353)) (node (lf 16644571321) (lf 1116994970222805032) (lf 16644571321) (lf 16644571321)) (node (lf 12986944727638820388896) (lf 136354743648356) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227913) (lf 6272631656766815633428) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3277119) (lf 891813891356016662) (lf 1204359)) (node (lf 8265006124671624773776) (lf 15704612970) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 1116994970222805046) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 7010438362724686807048) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 8560145022098342395936) (lf 80999653353768227677749252)) (node (lf 10920940892388331929636) (lf 136347495497752) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 123157785346106) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712428351662) (lf 972878683709308936) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 85771235541020) (lf 8191327237512327004198) (lf 10134659219)) (node (lf 12819226795) (lf 9371810766343270563868) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 8486511196778003169364) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007725) (lf 7305658327697637818380) (lf 1007725) (lf 1007725))) (node (node (lf 12550660251) (lf 1026922976333217803) (lf 8191327255104513048646) (lf 12550660251)) (node (lf 855786745484361882) (lf 126450683002920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 1103490769752735756) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 7969759133148945661972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 12013887651) (lf 1053928081825431576) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1035944469373550646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907236) (lf 6493974564656153624584) (lf 16644907236) (lf 16644907236))) (node (node (lf 385055) (lf 3416479) (lf 8191102056431446442020) (lf 385055)) (node (lf 129205167022243) (lf 1026943867054456856) (lf 129205167022243) (lf 129205167022243)) (node (lf 123159329751184) (lf 1144019866924679232) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007219) (lf 7969930263337716285448) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 9060286504) (lf 909828291610361904) (lf 117108525670547)) (node (lf 105564995961004) (lf 123155772080156) (lf 105564995961004) (lf 105564995961004)) (node (lf 14094516378) (lf 1026943867054456918) (lf 14094516378) (lf 14094516378)) (node (lf 141304358887615) (lf 8191246158425383026700) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 720662262378037388) (lf 1105992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117023) (lf 837764092583657516) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603340847951945826) (lf 101166479269930) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3326235) (lf 7453376399873705295892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3359063) (lf 891813891624452122) (lf 1122439)) (node (lf 125355399856260) (lf 1053936877918584856) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695947) (lf 1117015860944044086) (lf 1695947) (lf 1695947)) (node (lf 1071986469458493610) (lf 8560027915313891016712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695903) (lf 9060401163) (lf 7674737337554715590692) (lf 1695903)) (node (lf 11068532859376786243596) (lf 85765531172892) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14564368595) (lf 136352327729216) (lf 14564368595) (lf 14564368595)) (node (lf 8523800679) (lf 7305577262904345001996) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 954857684640038923) (lf 936853188446388286) (lf 84023517438318590189256710)) (node (lf 20669939732) (lf 11543085096) (lf 20669939732) (lf 20669939732)) (node (lf 17114603743) (lf 125359358771296) (lf 17114603743) (lf 17114603743)) (node (lf 1157564758855778496) (lf 6272586620770541846548) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10805829787) (lf 125353654517846) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 9150449846254446313516) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 6272523563778688778248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 6125039690877872898070) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 7674593214670058078230) (lf 286731)) (node (lf 87046201075363972919787536) (lf 15301640199) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1728707) (lf 125355869110316) (lf 1728707) (lf 1728707)) (node (lf 135805726941351) (lf 7674512142180183867400) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9664798852) (lf 3228009) (lf 8560054950105794822176) (lf 9664798852)) (node (lf 126455515504774) (lf 105558888153112) (lf 126455515504774) (lf 126455515504774)) (node (lf 6376005711) (lf 9150449853951027707962) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 7010555456314998652936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 125353386082328) (lf 972878685722574886) (lf 14026940553)) (node (lf 7449485359) (lf 10469425180) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 15704342600) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 7453178237092054122508) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573015638421454856) (lf 125353654517814) (lf 1071984267011932264) (lf 10330573015638421454856)) (node (lf 11585104751532957909034) (lf 125351037042728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490641) (lf 136355146301546) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3408193) (lf 999900282413105174) (lf 1335435)) (node (lf 2617548835) (lf 16643981323) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1026926274868150326) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 7969669054559328321544) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10537279629) (lf 3252619) (lf 8560181050895361425440) (lf 10537279629)) (node (lf 58827831877675) (lf 1026937269984591896) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 9371972912422530613306) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7305766411889671651336) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 954848891969896476) (lf 7305703380186586021930) (lf 10403111059)) (node (lf 16040583343) (lf 1053928081825792028) (lf 16040583343) (lf 16040583343)) (node (lf 15034163412) (lf 8486529211176512684116) (lf 15034163412) (lf 15034163412)) (node (lf 2105589) (lf 8560054939110678544396) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236565) (lf 105562176553024) (lf 8191291228506517274698) (lf 18143888236565)) (node (lf 35738356211743) (lf 1053965465221333032) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 747680009770287126) (lf 7181459523) (lf 7181459523)) (node (lf 3211543) (lf 7453277320681902964756) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122437) (lf 3244363) (lf 6051252716781923729434) (lf 1122437)) (node (lf 6778298403) (lf 102258474024984) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745223) (lf 1144030862041055286) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609034) (lf 7969714090555602108424) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187979) (lf 3539325) (lf 8560054952304818077732) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1117015860944044056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839151123) (lf 9371900858127027437632) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747794) (lf 9060401192) (lf 1071957878195994672) (lf 116558702747794)) (node (lf 105564995944592) (lf 126454307012636) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241820701) (lf 1117015860944044118) (lf 6241820701) (lf 6241820701)) (node (lf 140203773386943) (lf 8560262104693537964044) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87971467526284) (lf 1008922874092453972) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019871287689390) (lf 1026915279751790636) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1603340847951945764) (lf 122058139721822) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3178785) (lf 8560181044298291658772) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3211615) (lf 7674737332057157451802) (lf 1122313)) (node (lf 25841275035683) (lf 105557411676184) (lf 25841275035683) (lf 25841275035683)) (node (lf 1925323) (lf 15301640246) (lf 1925323) (lf 1925323)) (node (lf 7315742821) (lf 7010510420318724866056) (lf 7315742821) (lf 7315742821))) (node (node (lf 1140957193) (lf 9060024344) (lf 8191291207615796346916) (lf 1140957193)) (node (lf 95119232770189) (lf 1053928081825529884) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 1008922871206674504) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871553228934) (lf 1035922481624170540) (lf 1071961177267748926) (lf 86871553228934)) (node (lf 34638307581975) (lf 116553870131240) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587343) (lf 9150621011627589025888) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 6051252713483388846100) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 704523) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 11543314476) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 7305541231908302716936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195179) (lf 7674566193072293806102) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 6494019608349008805910) (lf 548899)) (node (lf 123708011454623) (lf 1117018060974129252) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 9150638997438796218412) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 8781316786604770230280) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 352267) (lf 3457387) (lf 855785095008075808) (lf 352267)) (node (lf 57727112241189) (lf 12885426200) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 8412670162993851039802) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 7969786148149640167432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252833928) (lf 1105944) (lf 7305766428382346068006) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 102265050841116) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1008922871206690900) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 7305631306099873546252) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85231410240267290920763402) (lf 1105974) (lf 8560181067388035842110) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 116554004594728) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622460577) (lf 134704670924888) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3522881) (lf 7453376400973216923670) (lf 1597603)) (node (lf 6644097059) (lf 85764591550488) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 5771952182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 6125012661583527231496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988677) (lf 3449251) (lf 8191327234213792120864) (lf 11610988677)) (node (lf 90068884532267569981440010) (lf 1117009263874179096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 9150639005135377612858) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007667) (lf 8560145008904202862600) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 1035913685531148316) (lf 936849888971980842) (lf 14161240211)) (node (lf 35737416605737) (lf 8486457122796149047324) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 9371972926716181774420) (lf 136354476007636) (lf 136354476007636)) (node (lf 69826438225983) (lf 855785093665898508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521685) (lf 1035933476472012864) (lf 8560262142076933308496) (lf 51129505521685)) (node (lf 69823216705591) (lf 1053967664244621352) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 972859991139221526) (lf 15772475619) (lf 15772475619)) (node (lf 3326231) (lf 855785094202769428) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 6778363941) (lf 128649974317080) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 128649974693942) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245323) (lf 6272631650169745866760) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 3441023) (lf 8560081973902582349860) (lf 1695889)) (node (lf 26941055131661) (lf 1053968763756265496) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 8634085138372831739968) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1105960) (lf 7969885249331675054128) (lf 1237015)) (node (lf 3959873587) (lf 94561624227880) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001951) (lf 1144039658134208598) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061708313116862) (lf 6272568606372032331796) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228128799) (lf 14228185172) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196232862) (lf 7084387488397454164012) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307497681061) (lf 1103500669920936016) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326241) (lf 8560226080294565445652) (lf 3326241) (lf 3326241)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 7010501426313609642016) (lf 40134926016521)) (node (lf 56628540153895) (lf 125351036895256) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906513099) (lf 15435874358) (lf 15906513099) (lf 15906513099)) (node (lf 1941739) (lf 7969741112153366380552) (lf 1941739) (lf 1941739))) (node (node (lf 2214731785) (lf 9060139032) (lf 8560289139485441769508) (lf 2214731785)) (node (lf 130304007577765) (lf 6862963500321660567580) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 123151745466440) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 6051207673089068548108) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 1116987274916986924) (lf 1044943977549987910) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 126450682740776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018385) (lf 136354475212896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 139647037456470) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 116559775957036) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 8559919828922833928200) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391789) (lf 8781370837496880168982) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 7305703369191469744150) (lf 1204357)) (node (lf 123708011454609) (lf 15436177510) (lf 123708011454609) (lf 123708011454609)) (node (lf 1876181) (lf 954865381221548086) (lf 1876181) (lf 1876181)) (node (lf 9076870067985174806694) (lf 6124994647185017716744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 3309935) (lf 999900283084193824) (lf 1400971)) (node (lf 26940786647049) (lf 123151745351704) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 1008908577555529786) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712696983758) (lf 855785093397463048) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5570207763) (lf 139647305891864) (lf 8560181054193896308774) (lf 5570207763)) (node (lf 11879702695) (lf 864776896133988380) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 14227783764) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854496202495295672) (lf 828752500785184780) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10671595675) (lf 102263910105146) (lf 8560199086184591867974) (lf 10671595675)) (node (lf 104466155454634) (lf 1053958868151468072) (lf 104466155454634) (lf 104466155454634)) (node (lf 1013431976446263456) (lf 1103490769484300296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244303) (lf 7969741118750436147220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8560181045397803286550) (lf 1409359877)) (node (lf 15235063971) (lf 85766739034136) (lf 15235063971) (lf 15235063971)) (node (lf 113263053914246) (lf 139646433034294) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355080093924) (lf 7305604282303086018568) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385041) (lf 3187075) (lf 828753601907441700) (lf 385041)) (node (lf 129204227498147) (lf 128649974693912) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791076880) (lf 9372062984415078187066) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13651140118577370775602) (lf 8191246156226359771144) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 46731190542357) (lf 9060139048) (lf 7674737340853250474026) (lf 46731190542357)) (node (lf 11215908654132681310224) (lf 1116978477548617756) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14161633435) (lf 9150639019429028773972) (lf 14161633435) (lf 14161633435)) (node (lf 14093884496544365527102) (lf 7305766414088694906892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521223397525) (lf 9060401224) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 15704342568) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442787) (lf 972867687720615972) (lf 15772442787) (lf 15772442787)) (node (lf 3195163) (lf 1044936278552674324) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3424597) (lf 828753601236353050) (lf 73735)) (node (lf 125905692565637) (lf 954857684640038936) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1026943867054456886) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 9060024331) (lf 936849888569327652) (lf 1302663)) (node (lf 59926403915789) (lf 1117021358502264856) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200349672429731860) (lf 9371972915721065496640) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 139647305891880) (lf 8560226095687728234544) (lf 47832447000599)) (node (lf 102266595197074) (lf 954857684640038952) (lf 102266595197074) (lf 102266595197074)) (node (lf 12913288357932668928030) (lf 16643981398) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 17249067201) (lf 7674521155976508391444) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375596059) (lf 1144030862913814612) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 8633913990591875072044) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229092) (lf 5534653800828964536328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 8560289130689348747284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605864921497911300) (lf 3375461) (lf 8560027928508030550048) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 864793387331960856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1941713) (lf 16643981366) (lf 1941713) (lf 1941713)) (node (lf 1941677) (lf 6494019600652427411464) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 105562176487448) (lf 7674638259462424887334) (lf 5436088337)) (node (lf 1062946280693907620) (lf 9371720694350722990108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 1026943867054456904) (lf 1777753) (lf 1777753)) (node (lf 206716307161192) (lf 7305586270103599759372) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945346057) (lf 105562176487478) (lf 1044946176573243466) (lf 48929945346057)) (node (lf 1573049) (lf 954865381221548072) (lf 1573049) (lf 1573049)) (node (lf 12986944728738600517712) (lf 9371981942711529554020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 1053965467167572064) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231053472) (lf 11543429164) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777063) (lf 6051198663690790535176) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211569) (lf 828752501456273430) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 6494001593950499291158) (lf 286725)) (node (lf 53330676293657) (lf 1117015862219309152) (lf 53330676293657) (lf 53330676293657)) (node (lf 11880144581317376917571) (lf 9150593961442522431532) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 131407143526567) (lf 7010429355525432049672) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174032212100) (lf 3539301) (lf 8191102054232423186464) (lf 79174032212100)) (node (lf 95668720124038) (lf 1144016568389681176) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 8412580091001303466042) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7969759126551875895304) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 9328836632) (lf 891813892429758502) (lf 14026940557)) (node (lf 3288719403) (lf 85767678771228) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 15301640264) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 828747003226963980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330320810210796666888) (lf 123154362794038) (lf 1044953873154637912) (lf 10330320810210796666888)) (node (lf 16644571321) (lf 1026926274868150312) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 139653278580836) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3309887) (lf 909828289865531414) (lf 1335431)) (node (lf 1008911880453079184) (lf 1117021359509012586) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47833655337027) (lf 105557948629046) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 7305586267904576503816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887580933094851559428) (lf 3424627) (lf 7674737335355692335136) (lf 9887580933094851559428)) (node (lf 10920940888539839889416) (lf 139646433034264) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966972619) (lf 9150593969139103825978) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 999900281473581064) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 837755296490422283) (lf 8560262118987189125158) (lf 10403094675)) (node (lf 16040452267) (lf 954848888547246108) (lf 16040452267) (lf 16040452267)) (node (lf 103971162662587912732344344) (lf 8634085149367948017748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007709) (lf 8560036924712169029644) (lf 1007709) (lf 1007709))) (node (node (lf 12550627475) (lf 12482723851) (lf 8560262136579375169606) (lf 12550627475)) (node (lf 1564735) (lf 704552) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 891789700288266252) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 828759098391920660) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 8191327228716233981974) (lf 9463472261)) (node (lf 15235113123) (lf 10469212184) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 1053958868151468086) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 828750301493461000) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 3441021) (lf 8560036937906308562980) (lf 647199)) (node (lf 6862972516324592599178) (lf 1035951066443415576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8191291192222633558024) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 9328721960) (lf 936849889374634032) (lf 117108525670533)) (node (lf 97318457409680) (lf 8634103132980131954716) (lf 97318457409680) (lf 97318457409680)) (node (lf 122059885199514) (lf 1035951066443415638) (lf 122059885199514) (lf 122059885199514)) (node (lf 141304358756543) (lf 8560181039900245147660) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87971467575444) (lf 1138760) (lf 87971467575444) (lf 87971467575444)) (node (lf 140200551866543) (lf 864785690750533676) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134568226422340206628) (lf 134703463465030) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3490135) (lf 936849887898239002) (lf 1237127)) (node (lf 1026915284114751620) (lf 11543085080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1144037459110920246) (lf 15772278987) (lf 15772278987)) (node (lf 1062978719843958954) (lf 6272640657369000624136) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695919) (lf 123154362793995) (lf 7969885242734605287460) (lf 1695919)) (node (lf 97318390292645) (lf 954848888546983964) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 139650862661696) (lf 14295916693) (lf 14295916693)) (node (lf 8523800663) (lf 7453151215494289850380) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 954857688331354156) (lf 972881985465417790) (lf 84023517546408279848181766)) (node (lf 169328146415636) (lf 1116987273641295912) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101321375) (lf 9150612004428334268512) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 126453166162006) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 9371810775139363586092) (lf 141300197744825) (lf 141300197744825)) (node (lf 56631493189671) (lf 6493884492663606050824) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408169) (lf 828750302432985110) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 7969741119849947774998) (lf 548875)) (node (lf 87046201075363972785569808) (lf 15301927012) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1859779) (lf 9150611975841031946284) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 7969660047360073564168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3309929) (lf 7305703374689027883040) (lf 1138699)) (node (lf 1035923583015338118) (lf 1026926274868150296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 102260353335354) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 7305703361494888349704) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 126452897726488) (lf 999900283486847014) (lf 11879587985)) (node (lf 3154468903) (lf 1144000075715231772) (lf 3154468903) (lf 3154468903)) (node (lf 48934106505241) (lf 1117021358502264904) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956185273) (lf 6272613637970259607564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573015638421438472) (lf 126452897726518) (lf 7453376422963449479230) (lf 10330573015638421438472)) (node (lf 11585104751532957909018) (lf 128649974579240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025113761) (lf 139653681234026) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 7969732111551181389844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1044936278686892054) (lf 1597579)) (node (lf 2885984291) (lf 16644137080) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 1035933474257109046) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 8191029983444245594120) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11611021453) (lf 3375481) (lf 7674755349754201849888) (lf 11611021453)) (node (lf 58827831894059) (lf 1035944469373550616) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 126456320278586) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7453340364479616499720) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 954848892238331932) (lf 8560081977201117233194) (lf 12013723795)) (node (lf 1450033) (lf 10469572636) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 8634103163766457532500) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105581) (lf 828759097855049740) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 105562176667712) (lf 8191327257303536304202) (lf 18143888236557)) (node (lf 69823350956087) (lf 15033172008) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 101165137092630) (lf 15504023779) (lf 15504023779)) (node (lf 3227927) (lf 7674638249566820237332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 6125039693076896153626) (lf 10000375941)) (node (lf 3020234789) (lf 4832165912) (lf 3020234789) (lf 3020234789)) (node (lf 48933166964745) (lf 123151745466422) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 8191075019440519381000) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187975) (lf 3359103) (lf 828759099465662500) (lf 1187975)) (node (lf 8633913991695749628042) (lf 1053967664244621336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1745107) (lf 1008911876090413120) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 8781623031379431981064) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 123154362794024) (lf 7305766433879904206896) (lf 116558232961156)) (node (lf 1466419) (lf 128653330300956) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1144037459110920278) (lf 1826911) (lf 1826911)) (node (lf 1153061708850118878) (lf 5682272796012252938260) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1302559) (lf 1026937272601968724) (lf 1302559) (lf 1302559)) (node (lf 1144019871287689374) (lf 1053936877918666796) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15638241507) (lf 134705745166440) (lf 15638241507) (lf 15638241507)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553)))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 6125057710773940551712) (lf 22541666164741)) (node (lf 30239321546787) (lf 4832280600) (lf 30239321546787) (lf 30239321546787)) (node (lf 15772278987) (lf 1117018059967332406) (lf 15772278987) (lf 15772278987)) (node (lf 7315742765) (lf 7305658325498614562824) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 9328459800) (lf 8560226089090658467876) (lf 2214731789)) (node (lf 130303739125925) (lf 10469310492) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775720983) (lf 1035944469373550664) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 8559955859918876213260) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134634630) (lf 1053936880133685292) (lf 936857586492899398) (lf 10134634630)) (node (lf 65424633159703) (lf 5771804712) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587295) (lf 128657893703776) (lf 17114587295) (lf 17114587295)) (node (lf 3252619) (lf 6125039689778361270292) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1138774) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 954857684774584364) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 7453115184498247565320) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244331) (lf 7969714098252183502870) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 828755799991205910) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1053968765970890854) (lf 106113677893777) (lf 106113677893777)) (node (lf 1745091) (lf 9371999926323713490988) (lf 1745091) (lf 1745091)) (node (lf 8781695141208057757862) (lf 5682272789415183171592) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 3539307) (lf 891813892027105312) (lf 614411)) (node (lf 26940786663433) (lf 1144019866924613656) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 116560715481146) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 8191147077034557440008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 196619) (lf 7453376409769309945894) (lf 1204243)) (node (lf 7449468967) (lf 9371783744745506291740) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 1026937269984608340) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360888) (lf 7674566187574735667212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404098780955983101962) (lf 442379) (lf 7969930293024530235454) (lf 10404098780955983101962)) (node (lf 105015911276699) (lf 1008922871206674472) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441441) (lf 666607519896076296) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 7010510426915794632724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 774704900767711256) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 123151745351734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 6493947543058389352456) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11611119757) (lf 3473785) (lf 8560262115688654241824) (lf 11611119757)) (node (lf 102816082665643) (lf 1144030862041055256) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750363153) (lf 9371999934020294885434) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 7453376393276635529224) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1053928084040663068) (lf 972878685991010346) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 116558702215196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005387) (lf 8634112170965712289876) (lf 14967005387) (lf 14967005387)) (node (lf 14093884496544902529118) (lf 891813890684928012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164982626875818004) (lf 12886007872) (lf 8781623070961850581072) (lf 10478164982626875818004)) (node (lf 96111964126363120197550110) (lf 15301640232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1103490770692259866) (lf 15504007363) (lf 15504007363)) (node (lf 3408153) (lf 891813891221798932) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3342673) (lf 7305631313796454940698) (lf 1220741)) (node (lf 6778298373) (lf 327704) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874249) (lf 704566) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407546245291) (lf 6493992579054663139336) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302667) (lf 3506559) (lf 8781442902787499622436) (lf 1302667)) (node (lf 24741897609229) (lf 15435874328) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269))) (node (node (lf 30238247673875) (lf 1138728) (lf 8191246178216592326704) (lf 30238247673875)) (node (lf 3691405331) (lf 837764092583575592) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701855) (lf 1053968763756265558) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 828744804740546580) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375612447) (lf 14227767307) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 837764094462738476) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 972891876976427088) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 8781587009179482718228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 7305649331493499338784) (lf 40134926082057)) (node (lf 30239724199971) (lf 128649974431768) (lf 30239724199971) (lf 30239724199971)) (node (lf 1941707) (lf 1144040757645852726) (lf 1941707) (lf 1941707)) (node (lf 15906726061) (lf 8191102041038283653128) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 3624075275) (lf 828755801064947750) (lf 3288473609)) (node (lf 130304007577741) (lf 7822194192156302082076) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 128649974693960) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654621749478) (lf 6272568601973985820684) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 48929945346069) (lf 1144008872681259052) (lf 1071965575314260038) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 442408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 139653010145376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 139647305891926) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 9371900847131911159852) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608643239) (lf 5534689829625983565832) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457325) (lf 6125057705276382412822) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 7674638250666331865110) (lf 1335429)) (node (lf 864779649745649808) (lf 1117019160754192486) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1745029) (lf 1026922976333217846) (lf 1745029) (lf 1745029)) (node (lf 1908841) (lf 6272568599774962565128) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3342703) (lf 1044936279357980704) (lf 1663115)) (node (lf 57727649128485) (lf 125351037042712) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448519) (lf 1026922976333447226) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983726) (lf 891813890416492552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812127763) (lf 85771235426332) (lf 7969930279830390702118) (lf 1812127763)) (node (lf 12819243183) (lf 8486367050803601473564) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 1117009263874195540) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 7305649320498383061004) (lf 1040507) (lf 1040507))) (node (node (lf 102814874558611) (lf 954865381221548043) (lf 7969930297422576746566) (lf 102814874558611)) (node (lf 104466155454618) (lf 14227767336) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564909216) (lf 1103496267042521096) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260687) (lf 8560036929110215540756) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 7674755344256643710998) (lf 2483101701)) (node (lf 11476983971) (lf 85767678558232) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 116554004594742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638249700) (lf 7969687068957837836296) (lf 15638249700) (lf 15638249700))) (node (node (lf 647185) (lf 3219847) (lf 7305658340891777351716) (lf 647185)) (node (lf 129205167038635) (lf 704536) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396644407632502259728) (lf 105558888218688) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 8560181037701221892104) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 3624206347) (lf 8560262121186212380714) (lf 5704458261)) (node (lf 106114751783085) (lf 1144000075715493916) (lf 106114751783085) (lf 106114751783085)) (node (lf 14899888330) (lf 136353669906516) (lf 14899888330) (lf 14899888330)) (node (lf 141304358953199) (lf 7453376395475658784780) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521223397517) (lf 123154362794056) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 16643981352) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 1044925281758674980) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 7305766418486741418004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3473749) (lf 7305658335394219212826) (lf 188423)) (node (lf 94569074278532) (lf 94563771711512) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174300739) (lf 1035951066443415606) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 9060139019) (lf 972878685588357156) (lf 1433735)) (node (lf 11068262641749675245580) (lf 1144042956669141016) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 126456722931776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836371475) (lf 94561624227851) (lf 8191327243009885143088) (lf 47830836371475)) (node (lf 3422855189) (lf 1008900880973791272) (lf 3422855189) (lf 3422855189)) (node (lf 105785658228184424395685918) (lf 17046683734) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249018081) (lf 7969669061156398088212) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 123154362794070) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 102266124582956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869319544422404) (lf 3391845) (lf 828753601639006240) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 102260353220632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712269) (lf 17046683702) (lf 1712269) (lf 1712269)) (node (lf 1957999) (lf 828755799051681800) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 9060286488) (lf 7969786164642314584102) (lf 5436219409)) (node (lf 1062946280693907596) (lf 837755296490635292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348821) (lf 1053965465221333064) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 7674521151578461880332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619751945) (lf 9060286518) (lf 972891881070067792) (lf 18143619751945)) (node (lf 16644571321) (lf 1008908577555300392) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600517664) (lf 128658162139236) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3383707) (lf 8560009907512451268628) (lf 3383707) (lf 3383707))) (node (node (lf 35736342732825) (lf 15033491552) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027619828400288) (lf 1116987273641639980) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805324288199) (lf 6124985639985762959368) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244337) (lf 7305649325995941199894) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 828753600967917590) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1144037459715145824) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630403) (lf 8486529189186280128556) (lf 1630403) (lf 1630403)) (node (lf 127008828350631) (lf 7305577260705321746440) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9195012228) (lf 3359079) (lf 8560036935707285307424) (lf 9195012228)) (node (lf 1035923583015338118) (lf 105557948629016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 8486367067296275890234) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 8560054936911655288840) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 123154362794008) (lf 909828290939273254) (lf 10805715081)) (node (lf 3288719399) (lf 1008892084880850972) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1053968763756265544) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 7010456379322219577356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330573015638421454868) (lf 123154631229494) (lf 1071975470918910040) (lf 10330573015638421454868)) (node (lf 1531963) (lf 12885426216) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 136354877866086) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 828752501322055700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3350935) (lf 936849887629803542) (lf 1597575)) (node (lf 1008911880453062800) (lf 1117021359777448042) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56629748359235) (lf 954868679756480566) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500754985) (lf 7453160220494521352200) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 7969885240535582031904) (lf 9887652990688889487364)) (node (lf 10920940892388331913224) (lf 116554004594712) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 8634103149472806371386) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 1044936277747367944) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 837755301926486044) (lf 8560289140584953397286) (lf 12013707411)) (node (lf 12819226791) (lf 85767678918684) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 828755799320117260) (lf 893021) (lf 893021))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 8560289158177139441734) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 136347495612456) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 7010555462912068419604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 8560262110191096102934) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1144000075715018776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 14227767350) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084331) (lf 7305631303900850290696) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647215) (lf 3473789) (lf 828755800930730020) (lf 647215)) (node (lf 8633859947400709554314) (lf 1053965465221333016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 116557292929064) (lf 972878686393663536) (lf 85771907383428)) (node (lf 864788446912544912) (lf 125354795368476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 1053965465221333078) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388959) (lf 7969930265536739541004) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87971467575436) (lf 136348502523976) (lf 87971467575436) (lf 87971467575436)) (node (lf 140200551866527) (lf 94563771793452) (lf 140200551866527) (lf 140200551866527)) (node (lf 1603338648727339044) (lf 108864000188486) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473693) (lf 7969885233938512265236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3178841) (lf 1044936278955327514) (lf 1368199)) (node (lf 125355869642884) (lf 1116987273641295896) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663171) (lf 1035953265466703926) (lf 1663171) (lf 1663171)) (node (lf 1071985919098699946) (lf 6494001586253917896712) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 85770966892568) (lf 8560181053094384680996) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 1008892084880736284) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368533) (lf 9372062987713613070400) (lf 14564368533) (lf 14564368533)) (node (lf 8523800631) (lf 7674512144379207122956) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 94567060389932) (lf 999903583229689918) (lf 84023517546408279781031942)) (node (lf 20669825044) (lf 1144008871808172072) (lf 20669825044) (lf 20669825044)) (node (lf 140202833862863) (lf 9371972933313251541088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3187075) (lf 7010456383720266088468) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 128652189450326) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 94563771940908) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 828739306377019400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457321) (lf 7010483406417541988374) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 8191102048734865047574) (lf 286739)) (node (lf 106113677910173) (lf 15301640203) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 126455380754476) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 8191020976244990836744) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 3391851) (lf 7674638256163890004000) (lf 106507)) (node (lf 26940786663461) (lf 1035933474257109016) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 12482838586) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 7453277314084833198088) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 126453166161944) (lf 1044936279760633894) (lf 14027071633)) (node (lf 4228243499) (lf 7084387479601361141788) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882073) (lf 16643981384) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 828750301761896460) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 126453166161974) (lf 7674737351848366751806) (lf 1269787)) (node (lf 11585104751532957843482) (lf 589864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345490593) (lf 9372063010803357253738) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3473729) (lf 7305766419586253045782) (lf 1335443)) (node (lf 2886000675) (lf 17046683659) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 12885426230) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139051561) (lf 8559964864919107715080) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293049477) (lf 3408249) (lf 7969930276531855818784) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 1053958868151468056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 9371981919621785370682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007715) (lf 7674701293364533772296) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 85770967367708) (lf 855785095679164458) (lf 14161207443)) (node (lf 35737416622125) (lf 1116978477548503068) (lf 35737416622125) (lf 35737416622125)) (node (lf 16644776148) (lf 125358553464916) (lf 16644776148) (lf 16644776148)) (node (lf 17181868268) (lf 7305703363693911605260) (lf 17181868268) (lf 17181868268))) (node (node (lf 15944730714125) (lf 1008911878707740736) (lf 8560262138778398425162) (lf 15944730714125)) (node (lf 34638576148527) (lf 1117015860944044072) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 1103490770423824406) (lf 15772459235) (lf 15772459235)) (node (lf 3277079) (lf 7969786154746709934100) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 6272613645666841002010) (lf 11074117765)) (node (lf 55528357437477) (lf 116553870016536) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 125351037157430) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288167125515646877738) (lf 8560009900915381501960) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302673) (lf 3383707) (lf 7305703376888051138596) (lf 1302673)) (node (lf 1417261) (lf 15301640216) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 12885606464) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 8560289124092278980616) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 126453166161960) (lf 7453376415266868084784) (lf 954848892909928580)) (node (lf 450611) (lf 136349911810076) (lf 450611) (lf 450611)) (node (lf 53332690001999) (lf 1053967664244621398) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153061708850118846) (lf 5903633724897170210836) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214846491) (lf 1035944471588290644) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 11543167020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425509) (lf 127555697860712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244321) (lf 7969930269934786052116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 6272631663363885400096) (lf 40133852209157)) (node (lf 56627600613411) (lf 116553870131224) (lf 56627600613411) (lf 56627600613411)) (node (lf 15772246211) (lf 1144039658134208566) (lf 15772246211) (lf 15772246211)) (node (lf 7315693613) (lf 7453232278088559411208) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 94567060045848) (lf 8191327236412815376420) (lf 3288473613)) (node (lf 130303739125901) (lf 1144000075715117084) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 1053958868151468104) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 8781316788803793485836) (lf 17114800375) (lf 17114800375))) (node (node (lf 10604437638) (lf 11543085067) (lf 972886383511928902) (lf 10604437638)) (node (lf 11437260579116744491030) (lf 123151745204264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1144037465621381278) (lf 9150639026026098540640) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260675) (lf 6272613642368306118676) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 136348502523990) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 8412670155297269645356) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563297027211302) (lf 7674476113383164837896) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309867) (lf 8191075027137100775446) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7969759134248457289750) (lf 1106053)) (node (lf 123705863938193) (lf 15436144742) (lf 123705863938193) (lf 123705863938193)) (node (lf 1876163) (lf 136350985551916) (lf 1876163) (lf 1876163)) (node (lf 9076843046387410583718) (lf 5903633718300100444168) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 3162479) (lf 936849888300892192) (lf 1155211)) (node (lf 57727649128487) (lf 116553870278680) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 9150539925943575281722) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 8560081958509419560968) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 136348502523928) (lf 7674737338654227218470) (lf 1543675923)) (node (lf 7449600047) (lf 864776895194464284) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 1035944469373567060) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812229816) (lf 8191075021639542636556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404224882845061103626) (lf 1138742) (lf 7969903275824812474438) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 1026937269984591912) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 1103464381204840456) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3457347) (lf 7969885235038023893014) (lf 1089541)) (node (lf 11476967587) (lf 85765531074584) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 128649974579254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 828747002958528520) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 8560289137286418513952) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 123151745466392) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502259728) (lf 136351925076026) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 7674737322161552801800) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 10469212171) (lf 1044936280029069354) (lf 1220629)) (node (lf 11215841098488869093392) (lf 9371900838335818137628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005339) (lf 126458065109076) (lf 14967005339) (lf 14967005339)) (node (lf 14093884496544902529086) (lf 936849886958714892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164982626875817996) (lf 12885426187) (lf 8560289168072744091736) (lf 10478164982626875817996)) (node (lf 96114251527134608588390430) (lf 1117018059967332392) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 1103490771094913056) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 936849887495585812) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1351813) (lf 3375445) (lf 8560009910810986151962) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 864785690750451736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 136347495612470) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307900137643) (lf 828752500516749320) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 3539327) (lf 855785095276511268) (lf 1433739)) (node (lf 59926403964965) (lf 1144040757645852696) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 30238650343447) (lf 136348502523944) (lf 8560181059691454447664) (lf 30238650343447)) (node (lf 12550824099) (lf 864785690750451752) (lf 12550824099) (lf 12550824099)) (node (lf 69825364418639) (lf 15435874390) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067257) (lf 7010438369321756573716) (lf 17249067257) (lf 17249067257))) (node (node (lf 2080595991) (lf 14228217940) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8412553061706957799468) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638241445) (lf 1044953869060997208) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8191327227616722354196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 7674584212968361459744) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 442392) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663117) (lf 15704342582) (lf 1663117) (lf 1663117)) (node (lf 1941733) (lf 8560036922513145774088) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 9328574488) (lf 828759099599880230) (lf 5435957257)) (node (lf 130303739076749) (lf 8412490002516081475612) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 704584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 102258474139659) (lf 936859785516154954) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 136347495350312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332689952801) (lf 9372063005305799114848) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 7305631310497920057364) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231119024) (lf 1026915279752052780) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805726957799) (lf 5682263782215928414216) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522861) (lf 6272631657866327261206) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7969786155846221561878) (lf 1597573)) (node (lf 1008894837821505680) (lf 15704580202) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1876101) (lf 1035930175722176566) (lf 1876101) (lf 1876101)) (node (lf 66527500755045) (lf 6493929528659879837704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3482023) (lf 1071957877122252832) (lf 1155085)) (node (lf 57727112224777) (lf 128649974579224) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 12482953274) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 909828288926007304) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422740499) (lf 774704900767711243) (lf 8191291208715307974694) (lf 3422740499)) (node (lf 16040468655) (lf 8633941003393546321948) (lf 16040468655) (lf 16040468655)) (node (lf 53332287234073) (lf 1144030862041071700) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007723) (lf 8560027917512914272268) (lf 1007723) (lf 1007723))) (node (node (lf 10537361555) (lf 954865384912748602) (lf 8191291226307494019142) (lf 10537361555)) (node (lf 104466155389082) (lf 1144030862041055272) (lf 104466155389082) (lf 104466155389082)) (node (lf 1153045214564843680) (lf 1103500665089097736) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7969930271034297679894) (lf 1409392645)) (node (lf 12013854883) (lf 1026906483658555416) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 1008922871206674486) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093924) (lf 6051252706886319079432) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 3375485) (lf 7674593222366639472676) (lf 385035)) (node (lf 102816082649251) (lf 136347495612440) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101206735) (lf 1053947873035092032) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 5704491029) (lf 102263909990440) (lf 855785096081817648) (lf 5704491029)) (node (lf 106114751766673) (lf 8486511165991677591580) (lf 106114751766673) (lf 106114751766673)) (node (lf 14899888282) (lf 139652204838996) (lf 14899888282) (lf 14899888282)) (node (lf 141304358953183) (lf 7674737324360576057356) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117051) (lf 17046683688) (lf 140200686117051) (lf 140200686117051)) (node (lf 59930430972003) (lf 134702523793446) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277083) (lf 7674701299961603538964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3490133) (lf 828755800259641370) (lf 319495)) (node (lf 125355869642914) (lf 1008900880973791256) (lf 125355869642914) (lf 125355869642914)) (node (lf 1486230763019452426) (lf 1053965465221333046) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1071986469458690250) (lf 7969732104954111623176) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 105562176487435) (lf 1044936279626416164) (lf 1695879)) (node (lf 11068532859376786292772) (lf 16643981336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531274456545771540) (lf 9371981922920320254016) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 837764092583575563) (lf 891817192172601406) (lf 47832447049751)) (node (lf 169328146415636) (lf 1026915279751708712) (lf 169328146415636) (lf 169328146415636)) (node (lf 12913288357382309134366) (lf 8486529217773582450784) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17249018049) (lf 8559964871516177481748) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 123154631229526) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 9371783753541599313964) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 6051162634893771505672) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260711) (lf 7305604289999667413014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014209030) (lf 3424613) (lf 7305658338692754096160) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 1008908577555300376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513037) (lf 1144050653250650166) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324327) (lf 7010528434717234380808) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 116557292929048) (lf 8560081975002093977638) (lf 9731940489)) (node (lf 1062944631225090188) (lf 864776894657511452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603593) (lf 15033172040) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307046488) (lf 7969669056758351577100) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233365) (lf 116557561364534) (lf 999913478834339920) (lf 48930482233365)) (node (lf 16644571321) (lf 1053944574500093992) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600452128) (lf 9150639028225121796196) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 8781370836397368541204) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777241) (lf 15033171979) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 8412724198492798189612) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 6272559592575707807752) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 7674584207470803320854) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p40155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130a9acc06503e605aa9abc3e307094d46032812326a14d5611b82fc82db01940b6535380ca4d460f2816a9087209c421534f87c20d223ecc7d901914d3611b825c8f331e6406452b1871203249588192a6974ca41ef5349a5fe081a9a3c38107f105a60918168a68b1e0c3c75343823a0582157c389055d4a36033928ca66b038499a534181260aba99fc33307bd4cf61d483d8a677234440cc8c310314ce602d80f303a2081c0b093378f5a1f3a99ac0cf06914cce3888384a66304341a4479590aa209c3ca443b80d21274203843aa65f1fbc996c86f0f250bc608182f106814cae18d8348a5c7025c08182f125c54ca6458882c8ee71dcc42a47718fde00544378770a64f0c6c14253258df64c8e39488af11862302990c2a3263f20243f3c89f0fcd4c76032812302d91de63bc885ea51b0c6c946531b90ea15f298cc6db0df522c645988b0a62f1e7c064486590ca21e446a485991862162939c17106c548ae1a883628fd31fa49158334902f0f649398816a62b08641fd47398dca154439c531386a20d82988c35307660e32466c8cf119a49fa987c4ad0d414c3625080e6a61707b41e9416980ca07c40b452f786a24bda984c05f0f3a1f7c064868505051fae06492af0fd54c1e45d87e8a60b012491a5303845e179c14147dd91561f72980c1f102dd4bfe3e7878391561e0a0b7c06502dd4bae02f829525d5021e0318047010d4bf61ea833aa5f705dc10352f980ba03249648166a5ef0d84933838ca5eb233c40b52f3821e164c11252f181c60f4a3fdd27d0df51e363fd878ca5df1fac3fdc7fb066d4bb6023920aa5d700ec03b52e9917a1e32973d295066d477e35d872923be22823bec77d0e714b963be927ea5c7013c05b52d78126017c11792d705624b863ed92df917a1faa963d2c70fb94b7610c83fca5b7017c96b52c3819202943ecc79711761e2a3bac8430ee703243ba87a08ecf1f643f087670ee61dfc42092c2907b1e6c064476d81921e5c3cd87670eda1dfc41e92c3a58601ea96cc8ab10794b5e117827ca5ab0ffc2798436a5a701dc0018160a5a301248ff52cf81460cd43c687fb917a1fea966c09d0936039a965d2c901914b1696280c88f5b22ac3d652c98f5a4b1e455879aa58b1e7491081608fff1dcc3ff52c3800e10ca3d4c8bb0f514b0602e803d01e605dc95fc07725270324949877ea57b0c9c95dc06705091efe44c87bea57309446a152b7808a47fa951d2a30fb14ad60eb8160a56722ec3ec47bb917a1eea41cc8bb10714ac63dd92af917a1e62956c7cb04114aae07f8080a553048c0b447af8f5e22643ef52a782c201dc952c7a9254722ec3bf47a5917a1e92133c09b04cd4a863b987e0a53f2344447c8c3111d4a7618e810306894a6e3f080c90ee61e7a133c3230591097e12f801d04cd4a66117827aa52f0cd494ac0c90ff24a4e45d8796a523033c06883d2a51f019c193928d846a0a12945c4e702994a2636d8737239b473437c51cf80d2101c21f48bf803e00cc12e40838096020a3bec8cd0efa205645f8728879b1b6c8e743cb879a03841e5477b8ef62052933d267102d4a1e11f82410da10d7e09b824906bd1de63bc88b6a50b1b5c39752838a9207fc2be52818dba189437c527f8db649aa92ed25d102d49f64578805918620123bbc8b10eee20b41ec527b865a0f6293cc767109e12e293bc0e50add49d643b877910620f6a939c77d105149c63738738a4df08141ed526d9052203e467880ea4d71c7439c4807900e0f6c3bb882ca4d32334933c8cf100549961b192198e524864403526382b60dca452c8a50d75216e459885aa4c31bbc3a747b78ef21eda92fc0750a1a38aa92ec8cf1159496e10c85a0a4b31ddc4098372a4af13dc92ac85710c7233c4315253873a0e7c1ab82c6a4a322cc403524f8156085c0e3524d842a02ac0e3524b8dda14240ad84f8a4931afc397524786460b12922c321058d21d645888b310e9490e3ab8714a4831b9c1d68370a47f13fc91ec4c709b148ee11c8237074148e61ce83a1013608dc19182c6a46f0efc1ce523580c6021a919d2331d86111c75c471b8eba1c6a919c4511d8e112c75b5231828e00bc131522f8eba190a916c3370fb248ae45d87f8a4531d6c397522781a6038c10f445188a2111475e522580d210ea911c83f244322643d7521f80d2128c21e85fd8be617f4368521d81b2037c01a521b8e5221fc90cc8b3118908ee11c823b0da1485e03484a3087548563888532a42719ec6055211895a039a907c6f10e31483624384baa417041c8ff4227819a036c1114221844e033c11052098da61c6a903c6d30dde1c5a902c58d2407127c261520180c6042404251ff80c602128fec10d23f70fb41a451f98dde1bcc31c51f7863e1a8a8fac5970e5d47ce2c5872ea3e307a48f7c21d043e47b63b0872ea3d712748f4c069080e10f28f3c49d0985020e031810b0105479624e843aa3c71b8429086fca3c31b0439751df919e22fa8eec3250591476e11e82c4a3b31bec2e291d7915e21f6461887ca3ab1b048e9c67b0e5d4746306828ca39f1bec39b91cd915a472e46788cca3931b7c28786fca38b471469391c78a0235228e2c5070a26346a8e1c6e10df9470626784d1006946fe37e86ad06c146f63908353074e0e2a146c23d06420a328ddc2730545) (ReplayFast.packedGroup 6 0x28c99782b08fd3024c168822d0fd14e361f1837aa70b1ca441983da8817103420586d0a6eb1c341be474386561d0c1e852078eae481a9b8c37126db203c401536b860a0b4411692efa5de0ac29b1c04723fd4d86183828f259f03bc02082d9259d1e363c680a2a65b05dc95a53118e221902984d3e90985032607e80c88fd30c143f452cf811e4b3a981c08f27694bde02f932ca58f017c963477d8e3a1df2972c31526114b5e04a936ca5ab123c9d3476780c21d9a960c1d12581487e207921e855f024c157528986124d82938c09526e148ce1899390a463018498148cf89224b52465c71d25c90f3638e83cc9193187491948c780a648c2462c1d1279d02160348084918701a49dd48bd83a24dd245dc1d126c522ce24493849157023c9c648a9861a4b5a452c72125ed227e3909310913b1c74944489b8e3a49c2228c45308a101ee02d807a80ef016c03b407d80b601f203cc05b00f101fe02d807e8ca31c7c328464f8e3e193a326c71f0c99192e38f864a832702440c9427b80be09ea053c08f014d0ac604982b0832b02440ca41978122065a219c0610865028e04780a288630184218443780c210da21ac061086909fe02f827e8507017c141427d80be09f2140c05f0501059e02e816682c701740b1416580ba05920b0c05d02c1117e04a845e814b023c05242b381260aca230c09508c11cd638e873487171c841c543918e420e421c7c721071d0e36390838c8e6f1c7439b473b8e3a1cea44cc8b31149204e459881290ff22cc43f4897918622a23f9c8c30fe51f1646187c48ed722ac3b5488b9156222a3d3c8ab0f4d21e645d936a8ecb22ec3b248479176225a41ac8bb108d20ce41a8832903f20d440f480d906a20323fbc8350fed1f2641a87c890ef21e443b485f90f2217a202c89f0809224e44f88929113227c4444845913e2112440c89f11011dbe467876e910f233c4434827904e2272438c82710e12156413885490df21bc44d488d90de22323ebc86f0fad21b644c886c90d3226443447d191321f423b4c8bd0ed11f5645e87d48e53232c39448c191921ca2454c8c10e51229e46387289143231439446bb91521aea41bc8a70d751dbe45086ba880b20dc20240158ede00523b5c76b00291da63b480148ecb1d9400a534981e6016c9a453fd8712076418783b4a533017c94c52b5823a017495a53fb893a1102993c067264d1ce638e8738a48b026c92252478136491a921c6d324851c6e369871aa42719dc909520f8da6483a8f2c06923c9481608792048bb71b542ed51d180ce4742144c06705110a1e03382868517019c14542cd81360b32162c09b05890b1e04d82c68593026c16451db8136476a165c09b05951c4e369871289d31b5c27440b7812e02da0b5c06502d51c5636987148e331b4c38c47178da61c5a0d3c099034d10fe034843ea42f103c90b53f982164b429fbc04b24150a36033828ca7eb1d6439747e98fd20ac29f9c6770e5d4fc60c18208a6934d2403b52a980ca4aa29f7c5b900694fb63b1872ea7d720243fac89f0fe94bae07a92eaa7d311fc8fa53e787e21cbc33b8260a7cb07940b753e3812e02dc10f934304394f8633d82faa7bf0c2407c83d706694d0e3b091d28f2f076402f836b26850326064848b0aee1e5c45d884f097510f6011803108794f760f48589043d4f6e2c48220888701a422153d9821e130a9ebc7110a614f562c493d383d215ba412c86f10494096883836b20492136413884c8f7322ec3dc53d1811e03bc16c804101454f3e08b817102c14f3604c81ef27714f2e12891d8a79308d49e3c32925754f160f280e6a78708d413153c1846a09823f5c7eb05654efe0249200a3bb026c8ee52ab8952186a064c0fd091603223cec79d01910116022806325554ef6024920a8113033c06d8088a777044424e80e6a77304449dbc49f01cd4dee00a937b0f1d0206012801d01014ed63ec80a6961f2bf41d68b0e8117012c04553b3863e0d229d8c31d07a54ebe1678336a75b0f5c10353ab820a072a93cc0c924f21e5a9d4c8390efd4e9e02d80950eea4e0a9d2c7bb10754e8e07283d28883019c30084408f3f03243cf886f11361ccc344537187fe4dc2963d2c701914a661869298a74304449ce539f9076212645e8848a73b026c18c80e6a737016c064879711761dfc03d800526594e66086821ea59303249648162a72f019c18d80e6a72307640489390a72b034c0728344a7270dac9535391823a4e3e1b592f8a71b00e4053538b81921e7c437889b0d114e260698348a70f1e0c3f6536d81ea123c9b65383890e016c1ff9382a70b016c9c1c44908651e6e3cd80c8a7031f64051537f86561a829bec3250d411e6e3cd878300f51e863d080c8a6f722ac3b553798e660ee29bbc4e70a654dd602d817702c54dce06780e106894dc63248460850b038406d8284a6df1e0c429536d8542113c3b6c05b0ed94ce60bb9338a6d71e5c064532da53609f2451c8c311461aea3f0d32d0fc14da62c984c2a6cf016c148803d00ed4d963c187fca6c705dc0798295060e4a9a9b0c3d706754b4e0e680cf01c21ccc1db83d506914a9e02d92d310de1f8413d800f000a4a9a969c05b0f0e1ec496952c7a58e0a02411c89910454d7e1678340a55f005406492af0ed11fbe43787eea6bb048c9ac535b81ca)) (q (ReplayFast.packedGroup 6 0x27404d866d0cde262c4c855b98986120aadbc35124c956d601c8079268a22aa4c5d449131556ce9b68372a9f353e445055b1aa3213627b3cf6703623c1aad7c1ab035a3b82ad6c31b2b3d56ae35486b509ed56a6402889705b60d9a40ac66d0556205497a838aab4f090c12286d0ab4b1cac1ab95a38da209141d055a181260c1498b559f846a0a1a9cfc48f07fe10dc9cf84608ecb017c1158764ab3b0fb41a0559b8bce10d2accc11d2591565e04a849110f15656150910eab270c4c0f0883cab2303bc07c8ddcab1f15d42bc8ec4ab1b07b41cb81a6ab170434ac4c1e701cd561e23a872eab0b0434ac1c1e901cd560618c8344aaff0c64172957d846e0b12abdc3ed07c645328dfc3db105620b440288b1237d55e6312861f1a09233646688acaaef475c37d55758b4e1722ab9d55b01ce02641d05571a646470aa57d4af086155be774817b1da155b63ae9568aad705cc0c0901eaad30dec38b54bd821e0404773437789121124a5e843486df0dbc3568376aacf00e4052556580a605329c8c30d0c924e42ab1c1d7023a064a9b7d36f097155869a280a2aabf21dc460555d81d600e4a2d81a90149556e04d832301cd55663398660aaaf045c08e8ed2aaab1da43c052c980ba4b229c3d3872681554e1699551845e4d02aa7c0572a9b175c131554b80ae00d2aa4c22d05aa4d02aa3c7590e99551606980d10e961a82aa1c33f0cf602b417e5541860a08b416882b0aa7f125c2ef8432aa7b07ac095816aaa3f128ca8f52cb83a24b2c0b2553b83da0e5c19183c8aa730e5c92355378a8e15ec439834b90b213821a1c34b01a20d0aa9ad251105954ce05a81caaa630ff4a2885a0aa5f16942e2552d898e13f426d552b898e54aa46ac57d10ee2352a95c4fd0e72136c42d88d2aa531d7c3975527824a069a0a5c1510036052aa92c32307a1548e2939514aa4312b4351551f881e110aa8ec3650d6e1722a8dc34f101a0d82a8cc85f1181545e1a783ad07b249041478360aa2b133427455138cd65362a88c3a9071d543e05a950d83420722a84c6db0b5e11ac29e95090cbd542e3b08598aa1319f42a68734aa0f0d3c1d683728c9f229c449864eaa0b0af41d055038b5e197aa80c21907f153fe235853ca9fb068429f54fb8b6200d2a7cc85b09b553de36d86fca9eb0c8c1e754f3915e1bf2a78c6d527e553be45884db0d561bf20dbc549036d53b628984d8a9d7133429e54e9a6520f6aa73c2170422039a0dcc13f03711fde3fb82e0a9cb0af433054e38e521a9c37e54e1a6461be2a6fc2bd073553761a88390a9b708dc16354d9812a024ca6854d7a6461bf2a6ac749073906de048808f040606daa69c8b10df953462d3864ea6170c8c1cb930aa99f017c42092d9254220f4005827ca99b02542498878a997025c08080e6a993006c12e54c7840e1f3405154c580a6098aa2dc10f28b5530e974883aa9830ffc22794bf886652f69d4807aa97707a408793b6a447017427988cf2446059aa5cc1b1014552de18483d7076952d636a8262a96716cc32f54b186120f5c98b8825076952be9d48078a95b0c7ca55c4a10d3d52a60959352a94f16cc35054a58bbe1a1aa51c31d068952860ee836b02c14ed614a93b5061a08bc975877f25664c1c94c82b306d62292a4fc12503c606ec0d354498ce25122a4ec1a7026614f2a4dc70f0e5d52662ca872ea92f033c1a2549582220d129f7c5bb27dd182624f856e8c07180c30486d0a927025c0e4441381c205aa208c41308221b42958c093061e4ac23f5c093061e0e243f552a3a54609f28b0c36b0f2e1ebc13d5025a04a4582a48c31d07c251faa47c3f30e5d523624e8442a9170c7408683e70681522691d8262a90f1f7413d54858ae2130aa41c22b26ce4a8c13d54818212022aa3fc111069151f60869458a8f71dfc2458878a8f301940f880e6a8ef163411254758bae190aa39c02f028d51c69a280a4a8df215425e546d8ce61992a35d26d07b151a600d91fea8cf0c7c1a05465863e0d129e2c0652789518e2039436a8c30f9ca2fc31d266151760f3821ca8b71634111545987ce0d22a2bc38903b2064aa2ac3e1063a0d22a29c3bd01cd514618e81f5277148460fa9210a89f16cc332544d8cea0bfaa1fc03124491f3697487cc906f12b4a1f4405880a20da908c32b2421512e25491e8a89316bc33254478f4e1e3aa22c7a502814bfe97f8208a887101ca20c4a9244950fe3a59424a7230b549c8532f807203ac997543d86a20e2aa1dc0d1019e0f22a1cc03304c550de2fc8442802b058c9108014a613040498454358bae50ce388864285ef0bdc3975431a5ea20521f2c3e50e5d50be2039224a85721e43d0877f108650aaa16c7110a5d50ae03d9429800e10c2916c3070bc248b413e542789e6059a956c8792559509619586a2a847161426152ef81f24bbaa10c7450e5d503ea0783c8a83f08bc98382b3283b0e1c1e4541b8ffe0ceaa0cc5dd0885505e11d8264a82b1e0c03d5413895647a29dac0f5060a0b449da54118ede200aa07c32b0e99503633a82faa81712ac07354098e9615baa03c6730e5d50163a5832b07a1500e90d85c8a80319cc5dd52ef860a4bba9ffc5d708414fa61c383d507914f3e2eb840708414eee3f782b0a76b08b401e82b1270e01da9d3c67505f94e46020822d265f) (q (ReplayFast.packedGroup 6 0x255450d835304e624c41bc89830c7a23c21bcca111436255492c837910f60944a9743799436288c2d480d901ae1a7c375895504e61d7c40788870ede17ac2f6867f146249841d2837909e227b2498c097013619e417e82ff065a092499093129243035c01592bb030a036404e809b124218eca24869f132e255450d8a2304e624b687a91070c924442490c91b01ae00ac95d8185132e255450d8273221d246e48d8955143618a44e2491b934e061482680d701aa246c37886f307a6035c01592bb01b2027404d8a2d132e255451890250c5a0ecc508912f2892288c350864922d5246e30e818511e228b4488c9550c622712480c6f111e31d7c38a48e9914249441b04149a54601ea050c9a7030a265c4808761127e02840a4896911e21c5c4c188e912d923c6490809d0132149c4b288f1098e24b4ae648e98c8a036406b80d50de21bbc4b586a507a625d433f83b322d505260c28761127e41340a48931122224d4155809b11d2056c80a4911813a00b400c809b2892260c38b8527084105260c28761124624fc48d898b055624444c187170a4e05224c1c0d901ae027404d86c50de21bbc1d84149805200640a4904d01ae035404e8099133615041e985891305244604e809913ce23dc2a0854313a2153426295cd1221246e1d988f7013a02644cd85410a8627d44ed854d098a573448d498b81ae035404d912f13360f4a4bfc54b0276573a050c0a1145925c637585a923bd24e616c8f26925b15342a04929813a02642a0492381ae241601592ba920323dc01680190842205606c80cb013a025c33b95b885af557c2be40a1932e23dc4b880a1030a0b5c49c881513ae0aac3368353012e00a400c809b0a9650c479381af02923e8240ac8150afe274240ac0a105ae24e4390854b0afe1b84ad78897115e1bf428d89108aff027404d9449005a006421042db8d76217c26c42d7927e2802050c971014223dc2bf809d01320b5c16d85471202478c2a08543115a27242a684c510c6492a16dc5710e423f7440a851305b5205604e809b125219b433789d12892273216dc1f90e42027404b898b10ee160c25891c3115e225c334848285af06142bf86e10e42025c04d892d0a8e144c37e88af100a225c98982db05ae3c9a2bfc571120a248a050cf9512fe3e542a489710e42061482680a10cde225c45788f72386141c4e443b18d46199a050c6e10a921c8404e8097011a026c04c94ef1182225c43b88af23c61bf428380a113ce51244f140a186a61524155881520be4054793913107620ebc05081ad2b32121c248857ea9df027404d866d1422512420d89d09f2b25c40c28f949f4f19f439b4f958a92144c4c5885f09ae06a439080970052006409f814f09b61aac37e8edf2b5222ba4c5c721116e23048e1898a9ecb3dcc7b281ad1dbd3d9e457880524553bc61b1880d11721bf24c1c9831ece0e247784f75812e026c17e82f90cf256fa7b7c5c51ec722044044987869e04e41b14979869e0d8a49fc097013225e2482c7211316261c482893f12ff23dc4bf4f5389264e2a7a6c3b307993bc604b80991de23d9a786d2192625268645788052625267e2d385c49337027404c85630a81260e04d8f63130606b40d78f6e93073d8c04b809b1db606ac78649798432071a49fc5470a262304450885f29dd24a6480897f13964c8c8f14185830a025c0148019013223dc493c14d0391241604b809911f304dc0e44185830a23de04e80991e01061647c818512f223dc491897f06a20d8c405885f0a96573c4c148f991f204e409f890091f323a409e892c830b027404c88f9030a152c49388e906a60d8c2a1854110061314498854d10c61bb40ad850309f123e60148019028e413404d80991202267c1a983631006203c4e486ed02b63d4c1b94185805200640a380d700564aec06591ff209a026c04c88f9124e23a448e835306c6200c405880f10be061448289291bea056c498492986a605dc0c18f5306e61aac26d49059eda37e47a7836b052a3dd41f08f70830b0d4c1b1880b0f6e247447480290032051c06591ff03f20f8c0c28075125123e60148019028e035c01592bb019647fc826890511f224fc1a7836310161edc4d081f907c6061403a899a830b0614702836b1bf9268604b80991e9a056c4d04f4d9e9a3b440d68f4e9ea73d4c1c48f4c92131bb49314905805200640a380d700564aec06591ff209a035404e80990a82150c2a684c5120a158c1e9890911da246c1d98f951ece381414a83ed1f4d24261a995cd13ea0d8c1d9880b1eae381442f817b09b524161a9890906c6202c42f952d09b614544824909921257344ef55cf898e140c26d55cd8a961bb40ad8503027613e492a84daab97136cae4c3632b8f20344304fdd812e02640e34f01899a150a778cf0106d63d347ee81b11de1413606a802902d53d8601c80768be317c43684f01812e02648268f6103623c02a18c72128620e42a5ac0970032026c0159229296a0bfaae2c66d05560e4432688931039413e45388810b853d8e04b809b01323c0c82781b11ec5570e17e95c181ae032c1a454c1891e5302adfc0190056098aadec721112d56be511866d12e120563908814a4b328443358a229ecf025c04c8f119ece56bc7ba81af1e21414e92c88d29ecf3d9c82955bb86e626463bd88b89317) (ReplayFast.packedGroup 6 0x1124b12903722320f8c489919100ea0dac49d49b581b6033411296251226036c066822500c6392c4fe820513695896b108912ac4701a40318ec90892468ab10c06900ca112481b8177214d587eb029182ac3b4d9c3bf827910f1584e31b9612ac3713bc7fa561980d2019c0318e6d2c2f42f414d90f8ac2b01a40338063088a114c7365411a8220d82aebc6372bad584e4c98273142d584614782911d25583e7b183609d9b01a40318ecd0bce3ae28dac0db00d2019481f919d06d6179c8ca94052369583606f80db0add40ae1a4915891f723ec1bd902aac17019403190011cbe05dc83c50839c3e05d4700494180ce01940318e73201a05dc84148fb91f6019c4a089bd24aa44724a0c941137b582c4de89dd0a3e26ea4dec5090a1a26f2b05c90711fa1414481560381be036cb01494191f6037c06680631282130c7614941a056582c47d925500ca40fc3af80df01b6005c012856f2bc21bbc14a82910e26456487483ed04c642bc31b817712814576a3f915cac1723ec4f490412c112506475894111e54556a3f9154ac1301a403280631d9238b42778ebaa05723ecb02902aa083019403480df019a130c8d89041233e113427789baa057460c034917100ca40acb03c4ef13d1581606f80db2c0a1d5c2b7560581be036cb0250b781be036c0668065216e58240bd81832056581c7f25609a16e037c06d80cd00ca460c81481772132581e112875f2c0b1c5cb01c6ef0add42de06f80db019a018c85b82250ebe1c5c377856f1d4942de85b806500c626ce75181791c4123ee06f80db11f615bc4d9551da1525474701806500c657b60b88e20aa3b019485490b780c63912854d0a902ee05f47aa50a99ee605cc7f2504980d23ddc7be95ed209140e614187af02cd403e71481711c1539360b990269367244c06d80cd00ca547438887091c9a089492a904113665782726c9132a3a1c440318e4d24aa3b12726c06700ca393481c900e9c9b01a40bb8e4d216e42a4824c44f128540e60348065209240e422782991285492e2a3924aa94f185ca538618ac0301a48b855ff87aa57c2afec3ad113657ee1ec95f99066235aafac28f1d2d57a600b80250cee579e33d8264abcb06840e2497b930a08144bd55d3900a0d8a4d5c9bd11fa08144d5515b82ee05f47ad49b193ba08144d648fbaba61c44034806511f6250c92a89b12bc240d422790429363019403195e11c5123eeae9871111f61bbc06f80cd1362130c4d950fb82b626ea4d9c06900ce018c00b80252bce098cae589b31d6e3b1c73885e3142d26ce033806500ea25f44e082732242402c150817721f60fb4af449b18dde019c00b802511fa23cc92a95e72bea098cafb95cb22422506139890c91f71d5c37786d301be03344a089b311f626c426188fd01ba033403395e72bea57dc890829522b657941a055f780d2019c2278299222d57d6034806700c63adc7638e710bc618bc48695f3ab96242a4d8c06900ce018c10289bd00ea495475b8ec72be639c247dc0df019a26ac47d8075098601a403380631d6e3b1c4d88e709367036c066822501be130caf449b18bc618bc4d995cb136157ce2f1862f13f2572c4fb494181b60334112806900c623ac4a689431282081492a8e49214a113c85855f181ba03341a44e4d80ce018c8428e4d053242daaf7c2e50681262e1df83fa925724ac4c555ed80ce018c7be8f6d053237e27d8cfb11c020a647c855ebab8e48aaaf4c06700c6392484082992161579e03380632bce57a485fd0bf05323972af4c06700c60a4c14f8e70abcf019c0318ec722420a4487655e585e61cbaae9c6d32ba5578e48688fd085a240aae9c0df01ba0334033806500c6130c81391091d42574caf082950522451486d834505e648a2af0c8eb2bbf252c0ad893aabbb395c1478e88abb7019c0318e6921ee0a6c85d55d9852a0a4486655d792fa09cc4e055d380c63a84033910901ba036c06682250692574c8a295d5852a23aaae9c06500c6409c7508177212d57461488ec6ab9701a403395af8b5a185aad4c06900c63a7414890d8aabf01a40318e9d052a4502a95c017004a098aa8ed17f24ab037c06684c2a497131ca8e92552495547609e952ca9df47fca5bc01d2575513e3c2883f089210c40038078a863074ca5b5415860e4bda9bcc76704f94c8693683daa54708ac92cc31504f9477e25b941510a544c60259234a25f4874221505f8956110a812c0e301a6089280ac68f0b6618427d0c32105d20d127cac0d301a21d2c3524f27861603bc41e4e83a50e4aea598c2cf05a60b1c7414a3183c20c5c9bc4a2380ba077c98b4a01824e00740a349f5819a032c2048055006927b6186828293cf04bc0b549e3837e549a4edc1dd02cd1fc615887f1104e1a1a4ebc20529d21bfa4e8c21b0982167a4e6c6df0dc231524d3d4e70b3d265e4cb8a3f027a2cc24cbc139027e2aaa4c5c8e7027e23fa495c139027a24aa4c1cf891f1a13bc7a8497580ce0a1c01580e692db22bc43e85c292d71bcc3a6485d90ba137435a86b90b923d8c1b1485d90ba2184440880d2a3925a62d385c28d571aac35695ca92cb079caad49358db61be2498c5472a552486396846509050b8e33d80b505f9093e337824f06660b8a48dc3ad07b5221e04e809b289d0de648d89a7014206144908721132e)))) (q (q (ReplayFast.packedGroup 6 0x245c37e92810dfe1b64486861d0c5657ca815c5ad0bb5285eafa8e76928f037406686430cf20d120aac30700b21e6498b94150ed24a842f485e5023e048413d876f02aa22b437c89168c33285c4a3861d0c3228a40129377089a587c37f88b710ee16042bd85492c1a40aab11c8490fb558862d285c2a36b03cc0338065207e44748d890e902ee074401e822b00ee4d243bf83d5256646d41ec904186264e4a815c0f301be0374066806700ca4104261903f223a43a40bb81d1007a0a44115807726921dfc1ea92b3205646d6033911d00ca40fc18388bb236a09f2b0fd377089a251c30c8a290eea037c0668067004a130c88e960d21d20a444ab561380ce4474183829100ca40fc06d80cd02ee42bc10f8225035207041ea92cf1e8d58362eb94c4a6ef1dd4a618a2901be03340349612928f186451480df019a01a44a3960d08ae4ddcb09c4c323394dde3ba9376ac1b1dd4a6180690eea14c48d249198e9624624a3c44d089e1864514877501be03349bb84c32365186651480df019a251c30c844f2c17130c7e954bf900a0d9a30cca2901be033403494be8c2b18643628614928f28a406f80cd00d2251ca5fc4c31f89251e51494bf128d580e06d80cd0449251e226925500ce3e649ff8f8b0522251ab00c027002e1b5c36a8420abbf577c22b95e1889a45caaefd16f089e4612aedd02902ee42629ffc027002e4ffaa9bd5d92bb5251ea9b89469453274c031806914523a742298a1722dd57762eb952aa0ab06c44bd4f099e1241540d78f129e1306c40d58f08945328a485b845508a6274c3ba806900ca14c481b8fc702e6545448b890311fe1bfc2a38779247d28a685b845508a6274c3ba80db019a01a451482250a620fc46e88a0d8e5e53c45064a29826e42dc22a845313a61dd42989621122e240c36f86ff115e22b4402886306c61ae427b4a1f80d201947f481731eed28363348a1f145228342d3896d0dfd575e46d8878ab371b6c39a5599852223aaa8ec46b0cbd4b2e1b58313259542de3ba90b72987147428289eea16f01a44e98063142e3ae24e9c775088a111c51486ff115e216485b89d30a8e48fc4f450b7a16e52fe3ba90faa88f0f8c11250fb8836190a85bc7751452111c22286ff116e21dc457887d0892036c06680631d4e3b2c92193771c2242dc20d8a0d122605c4808857d044a1c9c1f885c3250a169c50f50b780c6111c22284491d96427e3ba8528a0930ffc22f4ecd83ae56624c0c06700c639cc0328e2b0e8e1bcc3a48ecd13023ac27f7c8af1fcf20141b04fe384a24c4a7b3cf670dfd285e3ba85309357036c0668225138125ee0529447028123f6031808f012a379c23b8e9e8eeb036c06688fb11fa285c4bd87110eea26ac11284e71382244a4d5c0dd019a01a403389ab220a254c1a4955e93570374066806700c6009c00b84491cd210844a985d7069257723bac77512252386403922a8eeb036c50b80cd044a23f44bd871111f601a4033806500c6016447089ab12fa425483e8e451fca426c244836b01ee055c0ad9093280a427c18a87752b3526ee03480631d3a111c75349b180d2018c70884471c0d25ee06d8a17019a244c11288fd136225ec0bb81731376139c824497b936225ec06d8a17019a089447d89ab01ee037c06d806900ce01947f78ff11fd23f8c2b782990912178c3b38ff31fce09f27f9c013000a52fa7f3c31506263fcc3a58fe6936325ec06d8a17019a08940328063136226ac70b49b192f6244c87d899292f7036c50b80cd1226089447d90b7202226c4921815b12f5490e034806500c638bc2238e24a16f01a40328455089240ec0bb90aaa02301a40318e4f088e391a801c06900c618a42168ebc943f19cc50f4ff58dde490a50bc93b1225270603280632a3924ee47e893b0e2223ec4dd89c1138611240348065204605cc2738fb4938324ec4f4899302b623f4388806500c638824ddc52b11f905560ab8155255d2636a6180a493030dac4c6493b8ebe23f447d806500c624ec4dd89bf0892111c71795e100ca26fc2248063088e38bc0338e770e12009c00b80251302572c13184211cc6139c1478e111d2e05c41f68e4e9303018c4df844700ce112473b8a1704e610b44c049bf8e1201a40338063002e00944df8e6d1d7a270431482931cb6098cae58a169383018c03480652bbe38924dfc06900ca115403a95e1207526ee47d80630e2a580cb0089b58892111c767493b92fa019403190fb0ebe1b4c06e80cd00ce005c01289431276404470d82a1053e40147fa834504c6250633c872e927701940318017004a250c13989c10de2572c4df826304a2400c14c8e1891fb01944de893b2bae1d7c4a0871311fa25f4b0189bb02b641124a0c953127626f4033806511fa25f44a0961321f640324a0c9532bae26d44de8067002e009485b82632c16250486083ed053643f2b05c291052a582c1f690d0ac0b3e6c1488f8cabaf26f41bd961e936b24ec4de80db019a018c76496052c0658343ab8713136a08944d58e4a936b01940318e2b2bc2019c0318e7300ca38ac00b80252bae098c72f828f1d260f84758836b04a2262249dc063137a23ec36980cd00ce019400b80252c465814b01960d0eae1c4c4da893b1c5639ccaf0961304c6397c1478e9307c24984397867b28c924ee034806700ca) (q (ReplayFast.packedGroup 6 0x33403480650986563c8b7902309da05ec481558fa32a01942269601205213cc23d91f52bb6240a8cac0692c5236566ca844d216711248be4d95a2de284e229916c91df01a40318619119223bc2228ec68b17047c2c583ef2be1256627989e88b1736542a6858b0b3a2564af84619889a18624acd25507c2256450989bd215f01940318e4b1d8638ac2bb84f313b9284e24a806700ca0164224844d215e447481f919501e605dc27988e32595256692a806912b226f4b12919c92b31534034806500c6391c75c958f1c4a13b44ee48ef80d2018c4648eca8c33112422791b28b171cbc06e80cd07da10ae33d8346823f047c30c8a13085623bc2c5960101ba033485948ef8856256408f8619142623baaa4c22f25ed411618695489e8f19bc12983671ba73d8c2e548efac02162c119844d089e1124033806500b200948d9911d1ba640fc8ac872f2c1a03d414a90e9007a19ec2408f4705b223bcb0a4959823e1864509842b0b1601a40328025208a08c4265895908a640d4b06817b2b32438a4acc4cb00d208c406e806500b200948b79037233a374407b960d0b42439401e872f23fa454cac3867b09020c1c8cb8f41090e256296dc30d25b545762b183d0a2ab0a44a4150b3a3a60d12822c619023e284c215858b2c0208ca7edc59701ea01a403390bd1e4600f416c88ab268a01da2cbc32d052a58622c5c0dd00d21d842cb8b311fb6162c8aa4fdb80d257c48a8845322a52cc63b080dd089211344b3858b2be245624b3d15d2361165e033806500b2009407a89670892113c2268b31052a38048d89045236e58342cb90ef216611f401e81d12c2a3d22700c7590ec2037406d80650b1e162c857903f11760dac1e891949663448c2c5911c92cf01a44b3916f22e2114c2c5916c92cf1d743b0837c92a707749c9442b9426186408f806900c600947ed88c92c5210ac2658ebd2c1a396c4b387612be2254c746496780c601a4012960d1cb601947128d9b1d6e037402c85a10e5e47f47469587090219ec07e83071d6a37ac243804112b30b6446fc8ef260510aeb14806900c6232470080dd00ce019402c802512b2367c7158e731d863b2c244960d1cbe08ac46f85a10e5e47f474984810cf603f4183828f1be2010416c842b11df23bc0ac896691bf019c0318e730456019471580dd01b61d843ac858f2be2392c74980fb051e237c1e88eb091bf0c1c0e8805906d60f5c13d88df25352566b14806900c62324700806700ca00942228e711c523b1c277960d1cba2cc43b087590eba163caf88e491d2205e4147895912ae03e402c86db263222b48e5873524d6125c1eb88df2595367646693189663018c6ce80dd004a168439791fd1d22120433d867312ce2cc46f7562980d2018c74e8ea3088a3a82b0fd6271c895856183822b05b210ae98180a708561e3cb02c7dd04f956ae1e48eaa92a70a3c4a95423851e50527edc619142638047ebc47b2c0247ca7eac6ef0e253f460338063060e0c147324fc98ff625e27dfc2d305b2394a707c68d0e9d3806b0489e89b2b008c00b8d949bef037406683449b2b1b5c0a64a139362047a4f9c027002e19dc21049b18046005c94549198522436a30cc61913f923fe06d80cd00d2087c11281a903820f549b08f40913b1ab41b145e9915e20144bc44f786d6463a265c06900ce4464b0a91168803439422990e2846308c42298455234908c68ce84572341047e118811f00d2018c70386190bd108c608f806900c6381c1188fc508aa114c07b806300d2381c0328f591f923f1c2c48f7702ee3f2c7da871100ce3e5c48b852f11b2016420d890312161b7c37c88af115a21f443195ab09ee171c26484cb007a08acaaa93668463018c034811f1c0e3f240328f5924aa16147e3817b1206142c27f89172a4623fa08fc0df019a047c224844f089a08c47ec8fd328463f6a118c11f0c3208c492a840090f70a544a64401889210022f4c90700ea2532200c4012bba3e2a200c0671f320a444a64231823e113422784490c3201942f4887b1f6e3f3c38885891ef203cc8ad8da900ce3e647db80651eb6016448188d9122e10b427884f508521be4456823108020c541898fd51f7e227448c487b80ca16142c68f5d1ef605dca8a806727fe581447545e9ac023f5c7e885e58b2208ce23d872e823f018c7078619023e1dd44de85311c19047e03180671bfa01946fa8e0300b2587c6fc81d12c4e38342c28e0b1362122422380fb0e22047c21684f109ea08cc2018401012a024470485391bed100e03180671bfa03740668313060e38149a78e00880307443ce93170fa24a84200423380c6383470187111b2a019c6fe822b046608c46fd887b115a175c2e386f9142510060e8828302b60e0c1ea820a846308cc118876e823f018c6ca80671bfa01946fa805911c627bc200840306260dac41e92f925b2004408f8121086e17a42f296288807018c4f98e128803179c18a883d25b210dc008840308024be41b683692c531be43b788acac4f05e42778902ac3f16242c695f59c1a111470549f39c0a0f343a589f293f71de437c49f78b4617342d989f713f619ac2e155f38986382aa61c83f25b2488441e800902c518662b88775298618629bbc8090fce0a9230cc7751452186406f80cd00c6130c2988ec2a503169c33585c4921b) (ReplayFast.packedGroup 6 0x3826031806900ca38940ba89028cab0324031806900ca389474e8e091d6e195475c817508a2142c7ad806900c6366c09b8f6b8e5e54544f94f5b8e1a245a32ac06300d2382475b89bd0192019471281171d3a366c489815b02e2056472385950b123aec71b872f0cf6122c033806900c639b406e80cd1ed6195418383131d1a55ec1a346559eda019c03480631cda037402c80250f3a20f43df88230fba3d6c74082c5058e0e1c32a8ebf032e28c471d83971d553db606e806900c6009404980951d023ad432b82c69ed70374066806900c603f4ace8e8c9eb708bc18692990506177432090029c6f018c03485951b36149c4f9872e9c1326f4031806900ca38940648e091c8e384e0b889129c1700fc07690549c13018c03480651c4a16342c98ebb09da3ae24dec06300d226f474e4e079c0e15dc4fe4e07945227f24dfc4ed0a0a142c3ba8a02937b018c03489bd1d7214c438892551d6e26fc4894a0dab1a38da4d8c59111cb11fc397486d860e0c3473d455d86d622ea201c17725fe01da200c2d9014d09de2c9925482ab22d437f411f89e6240a064c4010046005c945811f01925804200840304ee26c40aa855d089e17947e9455d89e6077c2b8849501be0374033806300b2382c6fe8a0d1c2211c423e85930bc638246ec8df9119e0ffc076883b107e4b64424886d107a11842ae83150c8a1cc43508e1282ab047c064840111ca100c13b89b109e613ec30e871102aa116442288b51b531bfc4f7415588022394388811f0192100c13b89b109e6077c24a960109f6019c7d48e071eb611f423b8f991b523eb47e6809507fe05527adc06700b23b9c76c8edd08e2164c7728ed5012a05dcb154e07ac0212544d881df0e223ea470384710b2603ac01c808f09e6077c24a806700b2190c32085d70bba3d6c7b8807502ee3db4b0a8f6a9ee3019c02c962b1f020a6c4a54f5b80ce01647c88f711f563e140bb88cf27524d9a703cf771f5926c6b0080650bca3d6a13bc4030192047c032827709e649547ad42778806047c064849511ca580420084fb00ce01944d8844f1c0e1c4492a8f5b1f3236a40ef8fbd1dce11dc2408fcd07fe3e2c7d6809502ab0c1c14a80f5089e0164b15883d00de4b640aa8437001e09dc97c4fbdac0249543888f771f5a3ea64a38f8babe23e261f7872e9eef03ac01c80671f32016400b8025052a0c1cb0a93031f160b3c7acc5d704c1381e06f80cd2c1526c603180df019a57ca201c11f01921254472840100c611242238e111362106c20185712429100e0318a0d0836100c0328df503be01643b980fb1bf248542ca94f08ee71dcc25d4a0d811e02546ec84771c1126c6064844911ca111c0318e1128661002064c8e52c02100427d811f01b603340348063215e26c47e28e0708aa3f2c38880c90ae215dc7bb822507e22832064c06900c6381c22a8fcb288e3ddc03480651eb2018c70381771f7a077c07b80671f2e153402c80c91dc611dc7e1853d2b2e13343bf93ff26ce3e22064c06900ca3d640318e0702ee3ef40ef848b01ee0164047879d0fa2032410595ff1f51511e03480631c0e11547e587112c021534297853109c61654ac3853c9f7b019c0348f97060e0c4c7d48fbd27030f84af849b193621002857c40124aa3f1eb0085e491cb580420080df019a239423d8dd591fe130a6e8c80d06cd23fe2c8872e91cb1004034806311ca139c7018fb508923eda472c40111ca26c47db48e591ca005c03180230892053470148e5880201a44d88fb48b171b7c37e4401823e1534033806500c600942c58dd1232a3f1c20088ff092a23bc4728e931d8638ac73980fd060e13cc471960d1446397c950822b051e09ec1b58eb11baa58bc2cc4dd581b60334a2390ae91cb23fc477854d09d623944de48ff80d2018c464854d00ca3adc75c8e251d7a15cc27689dd11cb166438689ef0a46240a200c06900ca3754265840108a640d48a884ed2c5110060348231099615340328025233a454c81b80f709160a5418381df2c1a100401e938111fe429c2bb88e525814e0606d80cd00d201642cc859b0ec208740d481c11e82023c16c93809bab46542a6806700ca009424a8619089e1134224911d1baa40fc8ac960d03be13cc07a82952c5a43a4471806f0456584ca0a8599084e1c340aa4dd18b16047c0328059004a587c92a8dd1089e1134b0096252c663d7480f904701ea0a5423d960d23ea40047f6803d08fa0754b0a8efeac67047c4ac8dd0ac4b019c03289592019374608f806900ce01946e891192c4a40226e8c11f0b16587c92a806900ca01640128dd11b5e40dc7ac901b08ae03d414a8307207611ecb0691f51ffa3fa4238803d0306075481980772b2e1dfa6e8d61f24aa01a4489817b02ee3744853847b23e958c637d927d06c558be06e80db0ec21d641e8562d892a01640ef84f311c658ae07a8295060e21e4964877f000601dab14c2951295587e08f806900ca018cb0f8eb912b238aab0fc11f00d20194031961f1c4a589627689e8ac3f13ac4f4458b8b163f1cafac0dd2c024954a3f95db88f647b2ac7c4ed12053f3e1f6947e9f8f01a4ac78fcf1f8e114c7e24fcf889a11247e7558f80d2018cafa8e068b17047c06f80cd00d20194031858b232a563c74e8e211d463664261847b23ea587aac7d19501be))) (q (ReplayFast.packedGroup 6 0xf240ca81a120d5239e0b9806900ce016488d91a122ae469c18380f725d6077ca3d48e3915601a403388e3223646848ab9193060e03dc14a895291c701a403384552bee445c8a8918f060e03d44a948ab80d2019481a845520751e4e07a806900ce019481b911923220a54183895289ef47d492a442b81ba033421544b387da57c2202c47d04610da6a4c960285e31954064806905e242541b4908d080a37dc17a80691b6e3e2a202c06900763c4c075840509661e3c05244b3880a01a478980eb00ca3fa408b806720fe04dc50f803b0f061e9c03b936702820a6483a84d727fe42aa202c0691e2603ac0328fe9022e019c83f8137143e037406d80cd004606a478481a7070e12cc85081dd06260daca5093930f620a444129075076a0f541a082cf05ca101484444b38046036c0d3838701ba033403483e12b1a42249af840580ce01a483f822f061a03ac9a087ef0f2622aa1b4c0c900d201941788fe9022e019c83f81370caa287c06d802325d60c1c3bf93070f5252848508369035210147898f092b1a069c84483872aa51016064865505e201a41b481a9026e287c033907f25d61e1c3ff8307052a03d40668017275e02da1b4c06900ca3fa408b8137143e019c83f92eb0efe1ea4a5090a10f021f543d292e901ea00ec0a084d706d24294034847d014a3c4a1b4c06700d241fc14a80f5019a009c00b802508aa42ac9ff842120ea16f411580a504ae3c4c16782d1016e4224a9c81c485e3032432a806900ce0194079817d11c60da41788405018a074480490352036153c975878910aa12ea202c655019205f4079803b00d2019c03284b3222e40d48a8811725d60a54183877f08061ea42b888bd137e467446d840489671954064817d01e600ec034806700ca11542a782090f9e1e0c3d380770b2e13dc97590090966446a27bc06900ca455c80d84b3a7fe045c26b814088bb01a4033955f22090bc61b4865501e6032401d8069026e0374033806508ba12cc2a784f71b8a44148118eb703a2100c0e595a9090247b417844f789ee16ae1f0837a8a9f15c47b844f7819219541b484b308aa238c2a784530b56045caff84f68a9f01a403384cb1b82153c88d45ab80d201946d790372076153e3888fa889ef05f4079803b00d2074499c820726920dac3e7829123261e9c870814109ae4ffa259c36911c61954064806900ce01948b69117206a045caf883d507c213dc99c445d86d21954064817d11cd10160e8811702fa03cc01d80590efe1e043c287a910f21e943e888bd0282082426b85710a9e427a1b4c8e30caa03240be80f301b60334034806700ca008c00b81a9036206ac1b49117206a3cfc83581d1016e069c1678387080a4b8c17390e322764d9c115830d270d101601180db034e0e1c0328069206a019c88b91511eee4bac14a93930efe463c983958d2aa244ea1b4c0c9036206a432a817d01e601a4066806700ca016400b845308aa36d41b48daf2046402477d9037207602dc3888477059e3ea4819901b1eee025424392eb052a1dfc3c388790ffe07ec19a4369804606a406d80c90caa11546da81a70362238c03480cd00ce005c1b484cb1b824414791911b0e2202dc7d48477090243e488a8095090e10147b683970b2e42f488983092581101603480671b821c447d4947505f50da60e880c9022e06a4011865508aa36d422981ab036205f4079803b00d201642598da51e6a3d146d18f410e223ea47978f7725d60a5445d93930efe1e041b683691e761ea4ac688bd1e52024c9da8f5b10f2132422e85ab080912ce471865500d203240668017016e19ec25989fd232a371475b872f1256161c23b84e30a7927f6b008f8a896711dc7bb80cd002e02dc33d80db004607440d3838708a605f407980692c021cbc7cc8ebb091612cc2439199232e161c4fe4f998126025489c914f072e0a549c9918c9eef01a4011830706260c348a6958d22553aee0668017016e0b3c0e8811702fa03cc01d806900b221e43cc92c50efe4b7c03b92eb0b2e09b47b69341225536d60d5817d01e601a4033806500b236d4784905d20c63f7c0e88477090241a47c58095090e4184975830725253ade4718655019205f4034916d1ee2241a704c1cb11cd238e06f80cd11c6130a6cdc7ad022e2314136876a937b4d1497545978b2e01a4b0c89b18522433a471c47d0caa03240be81370396239c064865508fa06c40be847b00ca01a477d8da323e61cbc7a185912b1e3d0232ac06900c603240328d9b1d3a389408b86551c123ae44718e4702e207440b187ad0f9e26f475d8eb71eee03b44d84f778ae2018c03480651c4a07440b88d9b041206c44d8c9b11bd53aee2b8806300d2019471281d1022e05c40b187ad0f9e1ecc4388d9b019a005c07d8209035206c46f580b70cf61cbc2c38ebb091615627b8c577145138de0d88e369edb033400b82eb016d3d6e049822f0ed138de07680a491c701a40318e091d72019471281171c6e238c92a8eb691c7580c031806900ca38941f18eab03ba019c73683ed1d1a0c1c1b588e301fa3d6c97c9233011e38ec0de8dea9eb712cc4fe4e3780d2018c7048eb900ca389471b811711c608641c248e380ce01a40318e6d00ca389406d80cd27ba087410f8ebb07da0f8c2c981df1d1a3aac75b830701fa0dac24588e325f1) (q (ReplayFast.packedGroup 6 0xbc6240872f0b2a089413ac3eb1d3609ae1b58992844f018c11380651c4201c408f8275044e018c038826b1d4226ec223919509f63a942c489d3130a1dd450180631d4a019471080671cd201a41b5836d1d36367437c8a07115e1d2c3a4887d1d52179c4fc89f70c3509d6113806304d63a84038848901920194710811700ce39a406e80db00b2391446c81d101f6153c48382750f5a528446281631d3613cc75282f10f3a1f441a0c20b07aa4572178c06300ce39a413888ea84eb018c0328e2103a2019c734805900461f3c41e820906260c340d481ab1d36283473e426b81be0334261826b044e01c403185930b1a3a8c75284eb120509ae0318065044e38840388e452c4e240c75184f30b0a3a92113c22700e623aa113c071089e1124033822704d644248c093672bba436a135c0c90076089c03b826b2bea5774a9b426b80e2113c135847122f509ae038844f044e0324033910f25d645249b390df00ca40b408b80692bbe00ec03b8059012a123c1ff826b0f5609dc84e88c503a2366c138883c84d701948168067221e037406680590ed23d6c136826b226e4b1417281d103ba0d0484e83e722d1089e038844f0892032401d80dd00ce019402c80250efe1e0441a92e9044e443c8169181022e11c423e917b1e72123c1ff8461014e3d6c32282cf058e44da113c77f0f521e0403884490192019c032827505e246548139109022e52848b1845d044e1624215917e844f032403884492c024ba401d847508ee3cdc05281a9044e132e1f5872e88bb0324038844900ca409c08b806722121e043d2877f007601648bb809507fe1d947ad90db22664ffc26b814103523db4af4848285e309d4038844d01be033403282f126d240a2178c071089a037c066936900e249542c6811f230509d63bf87a90f02032401d8071089a019c032805911b2117417890992052442c23888c503a2045c8bc848f07fe09d222ec0c900ca23643bf87a90f0201c4224803b00ce016484b9027221223140e8811702c61094214827584ea1da2178c0c900ca58043c092e900e2112401d847b11fe11f422e82f10a9a23ec298445d9fca38dc77c42f1819223643bf87a900e2045c178909b0857077c202c4f302c50bc606481170efe1ea43c0803b00e2019c02c88bd118a074421284f308521da4886827584ea21e2038c4050caa01a403882f101be0334215917308aa4da48b6442b880a0324032806900e2408c32a817300ce44141788017004a09dc8b680f708561dfc9b3954d21b110ae038865501920194034902302e6045c178840504ee45b407b845d0b1245c40ef848b0f2616546e284cb22820f9c215872e899701a4033910500b20a5418395d688bb1954038806901920bc4032902302e6101413b916d01ee019c8828059099645c40ef848b10f6450422e830725d6575c3bf487b80e21954064806500d2408c0b9811705e2101413b916d01ee132c8b881df09161e4c06e80cd28b11e4e03280692046019c882805922be0c4c1b5859791ba4b12265c07100d20bc40329023080a09dc8b6861d09f6019c882854d0eea28a450184cb0b2e0dac4c2459780d245040fc915f07ce26bc1ee93290dfd132e32a806900e20bc4202827722da1534514806710f64412202c655019201940348071204605cc1788d9522de49542c6958f22e101c61788655019201a403284b300e21014ab5915308a6115c8a8915700d222ac79780eb00ce43e4265878126ce577486744cb81d601a4032901b00ce43e401d802325d2029405395dd035206bc2cb90cf20c20b547bb912b290656341b5914c880b01c4b0082f101921954265840509021cbc1f89374880b01a420244cb91c6045c0b980f501b601a40338059099608c447384710f26115c88d919b060e4bac3bf87810f524ba4a50919307c655744a991a68f2705cc07a80db00d2019c02c91190f26465c18392eb07c61dfc3c092e92aba254c8d148e79e8a115c7a044cb91c605cc07a84b3007601a44fe84cb25d61dfc3c087a925d257744738f3f08a63d024fec9fd2bba165a4fec47102e603d401d80770efe1e043d492e92bba3f6c18388e7240a27f2473c069004a029405381af08020b3c16988e720b254e486449fd80d201647a18f3d12a7077cacb48e381ea00ec034806700ca005c0129009206e0a54229818108ae40d403b903b0f024ba44558efb014e0b3c16c8f591ff922aeb0080df261101c6b0080c90caa0bc4259806900ca09dc45587112bba165c471817300e2406c7fe892b205e27f477d89bf12a606f408c8fde93fb0194034806702e6402409c8307259e0f541be495380ca01a40339009060e580413b903500b226fc0de89531fbe1efc04881d90f3a121c23b9032937f036c066801727c5254e0328069035206f47ef81d9032924ae388935691c7195406482f1096601a413b88ab2bba165c388803b00ca238c07b80770efe1ea449595d52036045ca509357229924ae03482771156577438884b30076019c87c806500d2019c80480f711b201642cb80770efe4d5c889830903ba21e42438fdb08ee4452473c06900ca3ff487081172941238e32a82f100d209dc2598067222e57548a848ab8966037406d80cd00d2019c4558173022e236447183e32c0608742c481a911ce115488b9151233e4bac0ef877f0f72) (ReplayFast.packedGroup 6 0x13cc20d89e10e1e18bc4a5470f80c63b1c13b8e4e8a9f384c06443698192384c1b4445d8456508a1b4c071088e1224224811f044e11741b4854f27ae404232ad52b1c7d153eb01876507c60fb4b00806700c6005c012872f090211d433b867b1bc237cc6f28de91bda4f9c388863901fa0c1c0ee836b012a377c2ee828f258d0da622e8071088e1124b00811f044e018c2a785950caa37cc4df848104320da232ad6010e221cbc2ea86428a9f112480887110c86106c297445d80e2112408f80c9022e089c01f854f0caa1c3c293845d21f6404222ec58901e2027c04784470912112425880dd00ce018c02c8025090619ec33982c708ba39dc7608e87136a0ffc1868f5b03be1e6222ec08f01ba019c03180592bba47f43c98e671d2a3a3c73d886d03be0ffc22e479380c601647e88fbf11bd1c3eb008017004a1c3cb01876507da1cbc48987a50cf64f9ca1980f1088e1124033806300b21e4a3d2c0f1088e1124033806300b217542ec87939cee3a5c2cb8e628e1f1124808871108361e4a32ac11f00e2089c2a796010caa11d420d872f0e1e1d943c9c4490c8640423b2c3f12c051956038811f0892580432a811f00e2089c2a7960108ea106c917872e8b2f08ac183828f080258543c78157290d153ea169601089227cc04f854f0b2e195680885952b0d165ea4d85328a9f12c44f9848289ef130c72444f583a203e4964445d9eb61e62214c1b101da531a1b6c0df01ba0334388947f128e130c32183418daa47b2135d2eb0f024ba401d80a7059e045c975877f0f5252843c092e9089e00ec02c8023004a09ac05282d3035206bc1a095dd20ae428ca9c908a868341cc837958d209509ae047826a85e31124b00844f0076045c0338059210242c41788f15011e03acaee907704d708ac1359367084a5552178c2f12bba41da178c067210200ec02c822b090211dc7c590ad211e02541ff955525d509ae1158291011e03ac9b3877f0f524acc3b28163084e030c13e411f85e201c41358449089a0d04033911d019205cc113811f23620db42d0842909664562214c067223a05ccaea436d80e211242268e0116610d0603882f10192045c1358173023e3f5cb00847108fa11ec8f68071089e1124064803b089a037403391b722463d248d68967011e0ffc975877f0eca577487742f1819209ac0b98071023e0bc413580c902e61dd448b42f181be0334261807104d611242268067223a23bc22780c9026e0bc427984f50df222dc45c951510ee20cc9ff90e905222534033911d21d20a442c0857b0a9246d2178c0c904d605cc48142758a9251143d5426b84d6581c038426b80e209d41358429120509ae13a8063019209ac46c8e4b00ce39cc113807105e20dac758834100c6392c761854f120e58bc2d0434183a2019c0318e73022e037c066805929223a4c18380f90f3a4b243e884f32c12130c06e80db0ae20d02178c8d903a2018c08b805905e24b1407d80ed1d8611f46f842f180ce018c739830706263a4c9c08eb084d709ac13a88f284d7036c11380c9022e09d4031836d1d8601c4244845d01ba019c739836b1d620f44135962f0b322604a02813700d2578c178861b13e61b2c274426b844e01c41b686550192045c13a80631d86122422e80dd01b6033402c8223035213dc1358eb10b2e0f241c387930f3a1efcab181a11c791e4e031836d1d861e4c0ef815f216e27723c9c22700e20db447780631d86032408b8275091211742cb826b01b6033411184f70caa07e46cf80671ce6016496281df216e1dd44d78a031f522534749828f237d195603380631ce6037418391fd1d25165e0318d9f01e203f46f88e9309023e2a135c06300ce09ac73944f7811e02446f881bd1c79117603380631ce601641f683e31d263ac418380fd06d607742cb436d84ea01c406f80cd06da130a1eec3df0b0621dc418436d80c6163408f8ec884eb018c06481711c96019c739822701b6033413a822507c609ac7584275819204dc113806302e2392c6cf827507e23daa13ac07100c6032411381711c9609d4761848900ce39cc06e80db019a016410e81a905e247f4749830701fa12044f48df102b2023c01f92c285e301c40318d9f0e5e163c4ac8ec884eb018c6cf847b09ed089e0648063044e09d4178817302ea3a8a178c27500e201940318e21089a40a213ac0c9026e089c4e0806300e2019413a8e21089209dc7264275819204dc11389c100e2036c066806302e609d42798ea50b12089449d853084eb018c11380c902e6366409b89c104ee3a844dd82751356165439789f30baa149c321427580ce018c11380c902e639a409b89c104ee3a841788e5704560db413a8227019204dc4e08219027224ba13ac227019205cc47e8117026e270403880db019a018c02c821f035209d424084751bce3a7c07880a507fe4dea178c063044e03240b982f11bce023c1b680671cd213ec09b89c103f201c406d80cd00b2122422389bb01e24ffc22e89ab043a162429381a91d4a26b44f780a503be1bfc3c588b910f220cc183831307b9117600b8227019205cc4dd85d7004a579c13ac06700c6089c06481731cd2366409b89c104ea1cba178c06700c6089c06481731cd2366409b89c101b60334178436d80ce018c11380c902e639a46cc81371382036c066803f1bce))))) (q (q (q (ReplayFast.packedGroup 6 0x497a704c67f1a6d291e09f813d148d283628a8a0c88a352fc45742318462114251cc13f027a28e2703c5a71c0318b49e54df7803e098a6f8c6bd0e5d37be28984e09bdb009406e82cc9bcf0cfc18047e18eb61f826eec6d32a51376e07082249b8b537493393129b83233437e46518b5219fc3284db78752327a6dac0dd006917a62f491c29b63218440689789b5f53a48e14da991624c626d2cb4f027e34f26d1d25106c5367e0f180e69b3709241b34d99912e22bc98c48a5875222926cbc3190691365609f84e11663571c1b34af7847a0c8416647e18ea61d4437987e095d3034406782cd005e069a514c6ef0ea1287e1018ce28a23144428984fd19f1283628884fd1531088e0f18222940f08dc131464f8e3e19ac2d3864e94074c8c37f440381e6100a4fec0f723bd275e29089d693f319cca8449f783b24ac23f5c1d90fd501c630f807093e703dca2749ef811e3c9a4f6c0fd067527a602f959293c303cc9f8437781ee0dda4eec1df2445274e24b94a4939f0c4c8b049c1852e48b24dfc0f725a9231608688c4823f19d408f4401808210024dec31b29dd26ee0ed8196936b19ac4b449b1863a562a4d7c4c72b9926b601f94b8855f0c3c15749ab81f24a224c9c48f24e126161889230919f01844674981847e0a22387c0570e1d25b601f8e3692cf0c7c8fe49598cd655d24abc3ad1135254e0fa9404929b151ca96494b83d2516a042c1090109251e338950292771d5c7ea492f8eae498248bc32123b5244e2f387d4921b06842a049078342240e29f86cf074123f6048809329b923ee256832501cd23ce364839a91df094c17048eb8432167a473c1a10d35225611a92ba8fef19dc5078669011e024c33d8673144225bca6c82530fee2252471c13d2b9d237e363871691bb0efc3a748d986360a2a464c02f0036098a462c3ed044522ae11a828890f71b3430b486d8b5e19c42ed486382ee4102422c0f50fa920c616893de8fc3129c192865d0d3d1f567f993788f4b08bc4f647938eb21d42118c231119118661d082e5247111461188ec708a23b2a118c61904610db601c836c8ecb08ac189827a8e1f0b942eb869d846e098234dc4cd0a7d19560f795268b2f1b4420585918b6e00d22c0c6db239a1cd22a7c3a107a513de2fc905e896708f492244598bae015c130864305da1c2c397436d81d6558403b4369ac2e0a544d842f18bf60a2a13ac6730b7211a432f426b84d609341288af684d72b841298ae8844f07c41e8418b8d36039434e411f857a0bea08dc7d50fb5036e02880b68193140c284850f1a5101c636e85a512da1bea02cc5a50c3e1bec457887d11461c8c2e140278bce496200bc06500e2005c0138059089a112481f9255004e005c03880c900ca01642268449207e11f477f813701b63fb40d8817d1c11036e02c844d00ca112481f847b1b6247d202cc06500c6019c7158e1b088a112c7148e2f08f657d470f925500b238b427595dd1c320a3c4a5405980ca018c6cb91f2804f01940318017044e01c406d80cd00ce009c02c811b1b2e386c70b82770eca580c10f8e2907aa0fb40d492431c3e577470c872f26c212046ed411b81be03342618449023658040328feb09021d94397411b81be03342619601089e112403280db019a019c8058feb20863bf4aee9603043e1c447d48fff07aa06a49b0901c80b3009c0328017044e01c4064806700b200ec224844f02fa580408d92552016410c77e87111f5238dc4de901c8237037c06684c32c0205f4224806500ce402c24084771f1640f480e848f07fe4bac3bf883508bd0166031801700ca009c92a8e071c51009e7e38017004e01940318e2924860164aee8e1880b3019400b8063004e38a411380712c02490c38880c91f52387c07e84470912019c70d84fb00b2010c115828f11d6255c46d894b060e10b421286df282a09f437c87db115a22dc3b488630f6e046c0c581d509f1009e038801700ca089c06481370076112422790430e22009c7f5915b002e01c422780650892410cb008227023e3ea480e411f802e0194038844900ce575480540278e220194033900b2c0257742ca8fff052208ac259901d01ea0c1c39785d50c7212042ee8efd04fa1f8420040178a9e047c11380170e220324038836909ee009c30e84fb04d6116442288b5121909ae08f80c900e2089c1b4801709ee009c033803b05e211f41b6827512061614279908521223c5c07a826a84eb03240388227023e0da400b84f7004e1c4427d827489ef089c08f80170e220da427d8071019209dcaee84f7007605cc2c0827584ea21d4486458182e6019c2c4890309e6447cacc90ea89ef089c00b811f04ee1c4430e836909f601c40318459108a22d427b85891d8a13cc6d444f7ac0209dcaee80631cba019c738871101b603343b29603043e1cbc7d483d503523a449b084811bdd09d627d8117120e14cc2c084d70b0609d421540278e225804033806300b205cc7208e4908f611f41b68ddd1c8600fcac888ff0a66106c2cb8654802f0da408f822700e203242a7891302e6005c3c9806309ee009c23d8e490a6216244ac8ec489ef037c06680630b221d9427b4027ac021cba00bc027002e108438795cb0e1214ba2c8c5910b2a3922387c06700c61c3c3d285e31ce209dc72047a5827a273a3c9c5270eea) (q (ReplayFast.packedGroup 6 0x4c262b584630a81471e8e390bca60701a4a0548e984a623a25d9c24d17653c060d08f0090bb094c42e51978dde465a97fc41108854bae4978325058d4b5609e95c8a59f07140e3804d02994b0e1948e82a563015c12e5043a08633cc2818a9aa4cf04bc0b6504389fe146455b473f8e7e497c8214d1d803a3472930c1a124cd410e39f926120854a2e68d850519e14a262a683a51ee14a0e1bd8ff4a29b136c8a682d6a087106c0d0904322b249ec367927da42a150a93dc3a12a4a0e728e3c01d005e471a938c1a1232940de09e9036a4cf1b3c26a90bd003a471a930c75729e1497e3af94f08dc71c742d486e31132116c2628542a4b3034c2b75195877e46526c7c71d0e3e363a91fc137038927ee36f89fb247d49562a6890ca4970d3c93250778a3641da922c54d0ea1488e1a783729733467440683610d661ab4a6b4b89973218943138b8899db34e43368bf2973333b43188b98a3bf0d3c3708370a38f05348ef4efd86660f6239fd4f1083606848218efd0e8a0e741cf86cf06b2026c2a1841f0e7d3bf60d0841b2086456433b856f01b2037c23184a9095a150c20b841f0d8e1b2c36784d5006a0e842598efd0c3619028acc0d522b1410e821890ca367025c04e80cb01b256e26f7c09900422ff2694c5471bdd3476017814c956746cc85a8577236d14468da839a848f009412382bf01cd0326694851123422acc0648d1c9a5334a48e39222a48715449254d299a2634a42858ceaa463489430a522f8132035406b83d117f948b604c802b2179488e68084ff1a95486e25284a720654856252856ea3bf467c1ce81e703892ff61ce839f013646d2533ca670a122ff28edc09901360e7a8ebc0cb01aa08947ee51cd833a42f28dfd1bf0a1e148c67951bf9536142c55b49c3802e270a8dac35706b200d28d8c099292546b611281c6a32b0e7c1ce809b0d9246528d1c3bf07f1468628385211579467e0e281c9020208928cec8b929c5466e08284c2a3330c6416351978eae55a28cac75b077e494c1cf9193864a1d3a6dac6df0dc2313239fc1a129e2119c39f87452b4a36d492951918eb60efc3a8518f9b1619b460b47198c6e1c628c6c21507f545ee36384e30e2545deafd8736a2c709341b051618c2e184c8aec4ab2449456607081f524a516062a885070b01454e11d825ca2a307240e284632995453e04e84a3124e039a47cc8a1114e49443fa836505c2027c47c514d826e07e40e2513b849a406a837c551250540ce3ab90329afb35f43158d0a8fc31f843ad906e982335f43378c109b47368c35386b31de144e698c8fe7a3b222bc35b8fe6a2671ab4b075123809a02da228c4510dfd447e60a866f1b0144567b1952ea227141c28e8cf4a1f70eb439c4b5d84a609445ae4807827207f440350ef8b6e1b42875c25304a22d92870c075031942f61d0839d06460b1a85bd57118dd42be366839aa15b21fc2e450a3a3ae1be2850ce0116a5427e09b89789b47535c45086ad1b45426e1268ba8a1233dbc1b3503589f625e409b95148eef1ddc37d49698cd655dc4b45009865a40d2371d009253e1b8a847c66f112d2d5e129825116ad423690d8968a11721bc4205089827a136a842d2bb0c2d420602b84208dc719fc3718734a0ff0d3c45194f2a0ef04f476150758a26316a839c4f31dd52e5e1268b96937b04244de506f877e23ca835d5c909c1402e263876e9fab2284928900a91073f544414b6784a22d9a834c5510e69418e0d183c70a7e1b1c3a850618a8e2c1a82ec34f0dd61dba82cc5db083e53ea82bc3a524f541567b18366a097217c91e50439fa6118c0d089070a7e1b3c1ce832308ee107c16381c7124e00944b24db19b62253281fc53b0da140f609e8a3aa077094c7e5cfcb2385400e0d09002924f02ac4935037ab92238a0dac18f036940d60fc83dea0671bbc3a6501d84a6406e1a783609ba3374439450118a02144c6a1500b84a60d9a804c5a90cfe192a801d1e10a7d3ffea8d87289ffb129c0734fef8a263fa609f8ec29fbf080c9c24fdb9ec60d927ebc5131d871aac7614807875a201a7eac85f09c13dfe93e86f89ed33da47bf81ad1ddd3f4e26a81a50a7d3f46405880d10be1ca435884de91e723cc3a84fcda43617127e5c34f1fdd3f1e378861a9f8b48ac1b1834f18393f0e22886fc9f7f02748e084e90812050c01a4fbd90fe256267dcfbd19f6148c5614fbd8a3a148454e4fad81c60f427d5c20314853dde7bb8cfd0a422a7a43ac57d10ea1be27d4c6db29a53e66a4f859c9eef14742858d469ee31d5c51449c7802e271a6d7c3ad1b5d3db60c794dc9ed700c400f814c9eb707247acc13706c53d261a783649e8b04f41b14f438da61d743974f41865a0f7a79fd34b0df934562838d149e7b19aca684f3b8dce0eb439b4f35826e063c0e44f278332071a791c8af10b253b278bc75912d53c563ad874c9e27499ca1e4f09a45649f498c4eff8de6186a77ec245046e176a6d4cda911a53bee28985011a8d3be6280851719ed3b2628991c69d8b49a439b4ec38dfa0d2e1a588ae9d831ae426d4ebb9fde1bfa403c80712f11f861df87e09b331c746cc4eb7915e1bea44ec897114222bc928889d0df53a5e31b85ad1d1d3a56a8c84de9d231c447224e8f8de21842726c80306c138de33f8d089c5b19fc6b44e1382b6) (ReplayFast.packedGroup 6 0x1544627486590ca38b44328c129207404468a4865848e1b5c35684790e7e13340d088f911ee150c1a686c910ca04dc1b1880d1172333448591e313111ab639f8d7b08f31b8c356834d144a11e46b78c0118be094c1b0880d11721b8448186fa95b7297c2918be8944b1b8c23c8a2522262b6c28f8d0c944b11e43568a25069a1b3c0d0854310ca04dc77886df0dc2314a512ca251c5a1ab2512c4790dc628945138c790d5a1b243618ccc98f33d143564c3d84a63f6c4ac44798d5a1b3c39d86ad0d860d3436781a1242a53f42a1845b10ca04dc1b1880911263cf4154839f0e8a1cbc7a286cf034253f42a1856d11ee1b243618ccd08f203348d6473b83421cea5ccc34d14a3094c5cc486588ee072242dd1330b891ab647c86ac8b2316d42c846ad90b6219460082530cde1ab41238d710db644e4481c62d1755219648185a70cd61ab442d8db510c9240e1239215098a1ab442d8db50b4e19ac38f8e01124e2dba432ce01172a146c52844f98dca056c4ab886509f123a6290850714b921fe36d8dc082ab05542e2485b91f2240c474885b0db61c741238c29034248541ce90bd0742131400e802510fe141c2898c79187a346412985a7198921fe1239215074a131443f8fc717f21ce47d488d29f8f1cfc60886db0e3a169c49390a090ff12cc15483bd07760e9412392150d961b1c26286db0e3a21fc2a38d390e7e30442d389271c022daa63cc5070a262fb243fc2530cde068436d871d2816228444b877d0d6e21fc468854d0aa2171439b85410c3e19f48a7861b1aad172633785c89207240c3988c138dc6068490a839d24f61b048ac81e70a82071c23c93ec8b93094c1a78361101222042e44b99ac1e2562481c8f910b523a60d088e90d5923e60d088e9873a1b5c26688e7242a1d249f3485b8d5a091c39f8d3f0a8e144c42d8c15223e2e6242dc6ad048e34fc289854703420e84154871f0cd62284327885b08b6150c48684c50a9a4532356c6e30e7e360c3718d730dc6305c48182470d5a0d342a386e31826363c47446ad92061b8c12385471826363c0d0839d07420e941548fc70d5a31e412988f88d5b06841d082a9073a0e942a38c13112e502c32788d10d5a116c92a926a9f8f511463f4f45848e38b63679214982719bc3358c1292071b8c69e48f983421b9c1a788f90efa0aa42a689029b031cfc6b14d7b8dc6360a6a6c0fd09712e661298b9882ab22040aa4d3581fa0c2c9734247a4e2091a493c6e120fd23560c7923e848f068412386cf0a860274a7e856d06b20d5c46a89f52809091e0d09309245a30a491c83a1073a42f425983c7003a091449382469a5746340734ccd834213349918543083a4f2a39dd19524291b8e371873f1ac61b8c39d8d6c998b0d3ca084c29805e47325b3c61d2505267e05881ca91ab0894967473b8342169c335871f0dc623548ca9215098a1b2c367924d245a0e741d090bd074a0ef41dd82a9096600940738463121a153425684a91f8e25c439d93ff18ca3534a19889091ab068433586e30da6235426688f7242a5014377813727ce0d341b1880911024a0c30e8b5d133d235646a926092e338b46ba48d58b4e1c7c37181a1238e475c1a6835925d65014967839f026e07e41d283631006201441583db198a30a466686ed201522661a78f448eeb094c5b346e391324f8c3ba873f0342485426286cb0d9e1334608922d073a48e41d090bd249a0e941de84b3048e118c486854d095a12a47e3897111aa508c2a3926b1a5a310469588d3069e1b8a4b8cd8118de34cc6bd871f069e151c4b84899a2a21c749f187750342485426286cb0d9e1334916839d24720e8485e83a5077a12cc94f8547288e493468c8c45048e1b9439c834f08c6234c44c890d0b4a12b42548fc71a69511e0d083a109660aa41ce83bd074a42f491c922d0da61d7c3978669249a091c231890d0a9a12b4254873b1f8e382294fc1a10eea485436783a105520e741d293e30da61d7c397866922a21c7444b88d10e724a7c5fc8c53288b094c1a788f8a53f06841ce83a50e3a1b4c3af872f0cd2225c46883a10552193c22d890d0a9a4a7aa19c34f0dda22628a8d3e30eea485436386cf099a13540d090bd004a0e841ce83bd249a556c231890d0a9a36348a885471a7d454638f86d30ebe1cbc3349433259e1c5c0fc84fb05ad235639f93e328461dd490a86c70d9e133426a81a1217a009400e839d07760ef41d2875f259e50cc0a681f90e2e454427d890d0a9a23549355433873a42f41f1802f259d4a7e39c889b18a91cee9ff929f0e7550b60b9901e98233044336866b1815508e37286e7189d502e12988f8a4d3255c934901aa80b07148cf80e103ce494a9ffc5a70c994fc6128937aa7cf568c85e53e38eea49869309215834253f42a1915924294f7e2a38d2ea7af151c5f9508d8e3e42329e5c467236949862669260a76b11e40e34775a4e21dd29c3c41d082a46d29c0c25116c54dee80d8f63133d4de61a7937584a64d86b07899ea6af041c0e552eb86ae0e4c9754c078b52301a3bac6ef0da606849ab84cd11ce23dc2a1841d0a9a119c3ba91b526454d5e3ab86ef0a5655a29a5d26f269354d41b15345900a1ed22f5c2730bd54ce63ab892f095a28a2991d309245a42f41d0839d003a009401783232b4e0f1c07384cd124d))) (q (ReplayFast.packedGroup 6 0x33163358cc4a7ff19ac9ff48eb8ec223aa200c0ef080126b607689ac94531d5c51453798cf24de265ac71d196951d602f961ca5a70c5c96952cb80be4b2a7a9c0951ea54b1602e92c4a8b7074ca58541f861a507aa2cc05d2985514e0e89214a89f1f7c3c2944780ee001413e49f382ee27cc2249221117a004400194aea5ab0cfc19e80e69df71d6477d48e391c60d4496a45b58b6a4892514c6ef0e9a0cac51454458de61a643a75433a95a1d4aa11c10f2619504610d9348a81753a437d540582723bc29f6c4630a794f9e18f9584a6930f0c1e080e69df7158c2cf4d25a692464a677c2030a9215f249acefb19de147469248cd919a24d26f3c30105fe0cf416641c38152379a028c05100aa070a9f1c099013a150a9efc6c70d9204d26f7c0d501ae0f446f753cb8f761e029dac219039529a61d48a68a70f53d40f381ed038d4de62d882590bb5376e0688ddaa677072c0e381252ac931fe63f8ce6a647440c1488e9aa61300d40ce8bfca5d70eb43bb52b183ce49ea762c3a91d8a4c4a602c2ab05bd299e5338c04a15342a472295ed1c0549561a89254a2b309348ac529f85a20f6265ac7210e3e32d2863c09901360e8249cd1291272431a7bdc09d1ef54a2e0fa839ca4e30e9c1c65261875a0ea45e1525587520e32543c19f150d48fe2b78540a45f0c6418f8660a06316bc2ed8057206148b611c92b09fdb00bca644f7b881200d27aecfed1ef638340bb8f5ca42b045c0b14feda39a38ac0be8feca39b05c40b98e4aa38f192415851bf9d46451c14a910aa35b0c9c14351a186561a928cac6e72a0d3b362798ecc98ff32ec1d38c7ea3270ea41ed51599dfa54d49894a4b8712292a8a8d16523061ccc8c3514fa0364db4a83514d833614fa83fc4f319e53f0636d95bb29ed3ac67588fc09ba7374c83f4c198752306289cc03b00f138b67168e572bb242ea899d1a1237d447e126833305b90a8e12682a2a227093498950b7825e1b421e7c0d1019e0f3a850c44708aa3a72818c5af0cca4d342ed4e2da06238b24a1c0171285424602f962a997b32f48cf507f99160ecc618438f875249ac99d838ea0630a6c1478e68a0233a9c805d149052a443a7edd1c1006a050c2744fc78a9a28927d4c0b509053ac675890309e8b45948a383d721312a161d38a849d6305cc7584a0d941a4a2a716d0f72bb23a22641c0550299309e64183b3184d374e1d683a9184537066258c99237a332a6d4c19b0a8535c640988d29ad7049c09486d0999b0dec38a4a5994b243dc14c8e88997b07a40e24c7984e649025f4c125038d2f9e5d782731ad52ece05481c6950f135429f4a59852e0a847344a259b52566a472c3bb28a51cfe33a91ec88f3219423c824709f61d8410c85a103421cfc0e386c311c9271e18f874e8b93094c848447990ca11e460885c912fb25f45f3852314b925f6285850f14b117264be85c919ea148c55d45c98b9218ac291937914e117262d385c9186525f6285850f15411cee77c8d1b0a1e2ac223cc86508f225f460b89c709f6091c543872d0e5628948f9873b0d9e53f2543ca870e761b3c3618d7b173311cc3974a25848e06845cc927b0d9e53f42c78a249733091c8ac82110b352a1e27d82470b32232c6c581a1173249ea4bec47910ca13ec1238f430eba25f454386c70d9213a46668d70950f091c27d956c92fb25f44328a8717e525f61238f4312fa133423a8d7a92fb11e4608886517d225f4123875d09f62eca5f4c2470eba13ec69c8bb38e760d3436487130c3a4dd24bec97d157613fc54f4a87950e297427f8a58950f14642818be692fb14642818cf49217374c1b04865848e219448582190dae1d8439784cd1765258665e8c2502b62a1a485cbe910ca25f448588af100a25841a68f5918f136d636d86e118f9360632191849aff094c89c4d158c562faa4becd1510c9258600b897d207625826bdc1a10a850db616c836c9a2b091c0d088e7073a42f41d0924f11961584012955a999b08440dd927a97d3219423c8be9138f271c0d088e7119649ea4e3c41d082a271c91791b497d33454123875d199a2fa26b8c47b0b412fa612388650eba2fa268acd7110ca091c2938d15138e31e26b8c4e710c9345668a8d1983420e7268ac865048e149c68a89c71a3231e26a7c0d1019e0f4268ccd1510ca05141238527138e0e5436788f72796150a68ac865048e34542c388e69a2b21945f4c6d708f20684123927b22b208445f44ccd8d9255a2481c5990b42159ca734479848e240c23c4cc58b4e192a63cd1b1270d30a6315862d171d304e10c8bb298130eb41ec4be997d2071a485c9cd0df92196485886497d31cbc23f859e976706849da8542944b0d644c4c1a1259d242e1ac86c30d9e091c0d094fd0a864b3c2c7958692071b3c47cc56329f9219623c8864919706648ac48658e761cfe0d0839d07760ef49168247034242f4927802501ce118c2b0890c8e7730a412381a124f6084496746e3878e06641ce46ad878a464c1cd44c1898212fc0734479848e1d6491681a10ac60e7485e9063078a0094927930901cd091e23c8d8108f21b8c39f82471afe1ab42838d4e8d5b1cfc3718479048e35fc6048c6917663f2a123c865048e1b3c39d424791f211e439f93df0e7e11e43568903048e1c7c0d0839d074a304485b88cb2ae2) (q (ReplayFast.packedGroup 6 0x386a435c0d700560a1c04e8e6f07fe123c04b8de1013238cc04d8e650e620184046811d03ae21ac73a874b1cd60c3c1c481970f861efc426879d08c203bc07886451cce52b4738486b813238cc0eb809d1cde0ffc24784f30abe21ac424845e8763036406b809d01360ec2729c1ad04112d9e273842092472d9c516861d0de2036406b8923294d2d9e7298a2d0136026430e8ff516ce0e7c0c24e539ca618747fa8a2c9ca70dec1df8184919f233c9d289ba9bc7378c72982d91cf537ae37985b321c528465088deb145941161c48eaa9bd7026404e80d901aa18743788deb1fea1c543ae923e9d6b0d2417c4deb8de2177406b809b0056026430e92bb0c2e1b346f583a1030937ae06b802b257639b400c8eb501363a041498deb25c24b6a6f5c09b1d0208bc04c8e3b012e37ac06b80d505aa411415783872b5528469bb8a110c46255275fcebf0bc239b29bbc94f01ae006401582871cda0a4c75ac2631cb52856b1e809b1d02027475a8ebf0c92289c74b8a14a0b319dc82c4365a6ee0d92b27d51f291a120ab26c03300620d6ab0ac5ad2c29592e33593f0a1df1bcc8774ded85fe0c046f6939cac9318ac36f90a2ac8f150cac9853ca147428c4da564585ce0c741d081ed01cd590e39396098c5a5822b20d64105721442b20c035034a2ff2b1fc4630ac214f2b1ec09b013a5122b1dc549112d58e61958660a8df129ca124cc5837a150a537c45b198928de537813f146d50e6253853c84ff08ac148827e95df2d241288aee8ff71b843fd901aa13701e4a37878897ff015ca1c842096bb2d7484d8bfea5734ae45d056378d6e0d82433c83910cd34ae96a8d2aac6b4ea4a7a4fe78cde3f9ab19c2190b3958be3bf8076ac5b077490a562b846e5492846c66b211958a6370940aac4f05ac0178286ac4b18b46a8561f827a2b7ab0eca3d027e2a9a94ac0fd252958661a8961785560e422f5c6eb0bd54c7e887902d06d645a2151d31f05455856ab5861a8cab150c32a853c9fcf094c7f35613ac16186ab07c2b90741438e34686109cbb397422690e2ac170c9c741560984a23f9ab03c6790bb54f9e25693e6ac071334a7f50ff88d624324c8c3b30dc2189c87f8991263152be25684a529654a2e0f7928aa1ff09cca574a17a18a285c73150c5a18a0a5414890d2a18b431414d90feac03016c02e80611c494d96ad2829b26c935fe36d866f1afd2f5e5eb825116a9495e91e84c724ad4dfe1d98353071540fe81f83a0a0a319d415e839f07361b3429c86649e0b12b49bf4cdf99be414478255ff81360c94a114cdf83623c12643c313050130b666f8c87076630b2489c497122557ee1f693b2abf3074c07d87a0abef062c34f84ad0ea157d619282cc902f46f41d38816abe757cc86f9149051e443aaf9d5f3053a0a4c87b55f3a19a0a5c85d55ed8eb64d243a855e9abf2246aaf1c599021e1672aefc75d0a4e1c4a6dbcccf1b6e3572782cf0f03563c12828c1af20a15776aef95dd1779577eaef95e31769579e128824d1795578e30f8bb8abbf189c3168d78abbb360c3118d868f9b18bc6c1420d81da06c44b687cd0419241648280e6ab4b00f4ad255d9807a01e2aebc2f304bd26ce4d9818302ee40a2a76d5d7030653b2aebce5f02f23862aeac295289d574e01c80a2ab9f04740b155cd823a0652ae5d5a7058957260f683972939571e017816cab7711342278fd8ab5301540a35365a6ca0cd2ad2c29b00ed568e2778524ab3b00e403c559b8dc21b7c619559989de2a621c6c3530719564e0f781a6ab2307cc0b7558f80ae00d420c8264a52b0c2c94a89ec8fd33b7476b87e91db534d624682d91a69562e0b88edeaaf70c1419d5577835a01040524b3fa20a0dac8af4b1d967e29041028b1caaeb1d742d0556d8b5a18dc2ed556b847a0c8495d4413912a012406891fe825f540c145812f0825467e8cf956983ca0712ab0c107044951a60b7816d019e51a2aafd4cf08662c6e006801325ed2a2e5458205040628f2545ca8b03fe2c6aaaec31f271247da2f7c6710bdd555602e805f06e913263d6876b09924852aa9c46b0a8555462b1853eaa9b0ca41455537827a574a7f3cfe710b71aa442d4fe79fce1beaa97c13f0a963b0a3bcc7790b15099602b826485af152416b552d826e13a22acc559032a1eec435552b8ce63772a94c46f0a79549602b8f7aa01701ac52c900aaa3701945fe812b0069453e373914eaa33179c2f09172908b0c1c42250538dce414c44d42c185820ad4123550987fe123c030809503ae1e84426845eaa0f19ec1a1479b80b61e6aa81d28705114ede085806303ea4edaa7dc09b0642039aa7ac48f07fe10c2a79c119039e0652122c2c9058a091432f49e18aea07544f0542783be509aa77c65d26f917be2d7866089e317bc2788374a987530c41554ed82ee40028b2d10b06d64592a74d22b29cb571c4a65245874a4912a71c0f500f51dbe7b8837e89e313c43b754d98b6651eaa6ac6e520a61ce2a69c1a10d9e0e72a68c5471fad532636486c703425354a7e54c78a6213a2a61c819296152e609f89788fc31b1c3f0853ca9630d441c654af86a60dc2a52c819071552860b981711c9d526e27989f2a9330d4c1d38370a92722bca43c8592479520ea3d82bd215d51ee33a94e493db0c2c4f6545382e2514a8d1c75b2345) (ReplayFast.packedGroup 6 0xa7c01e94c09eeb0f8476f4f69a44a034c8ff4f65a42241ca719c4951c663baa7a7c3ed1dbd3bde07b807a908f1124319d3f71bb107660e981dd03b23b5476894a91da5154e224849711664e0c21a86331dca154c4238eea9de7225476b4ebf888e3ab23f8c3110fe13ab690b8ee29d03034c19195ee9cff024caa44e7b9db639e6a9d8ed29cdf0744733c1cf19b7336c7684e65851e0a5476b8dd91cab39149fc8ee69c8b38ec721d3051bb138ee07e8315052a38e622489129c6b0a3c16888a89c67123c2448ee51dce02749db4e31a7ee3b52713c497091a124c7718ee71dca103c8f249c18bc20a5c1838d25012602440058edb1da6270413e839706460b3c3f182c9104e19143434d25860e017c97b931725ce08a4117886f059e3b6c3439539248e19141c990bc829317840a48d249a9b05bc76841498002002c0a44cdf8bba07a425480690c1a17e476c8eed060e0a5c0108cdf2976039c77381071bb211544f68d21812a121c9cd4cdf8bf23bb43068ed9052e0c1c2ee83251db6024c11792f7240a3b9c24389eda42e3b924e9ced12ade4e4a445c16b1da1211e29c8ed303ae20062fb8ed08c67003418580fd0912018493c4339861603f42448061088e200431989ed05420a5c14e8dd91db23b5c9de928f1daa3b840e983392a7e003493c4339900218cc4f6829d1dae0a846ec93bd1daa0a5c76c928f1dc2074c07e830b06720b3c244806110824b64437883d13a6024c32284b31db518ce31982a1052e0a746ec8ed91dae4ef49478ed507ae3b82319c5df088e1224319843325b2211a319c447091218cc423c8531a9918ce0098007061603f44008337059e177c22384890f061f74445807b04fa18cc6ec8ed90b7a012c9e08ed705a23b6c259864513a6211c4278d4c9003111c244880110aa353266dd53d1da517de0e6816e8be317dc2f84caf8152072a642cefd2a6a458a63ac51b0a423482616ccdf1ec930ae6168caf074e31d25f2cc6f19b60e9c6554bdf97be30ac1d98c8497bf0eb41d48c1c97a730b41d683a9183d2a5654a8bc517a60ecc5f24a95a4c22f441d38bde950b289c5428a94944f289c53c4dd3a13239140bd8fe498ff374c63f4e1da38631ba6ffc17b0302060c7a74de981e64bea6f2cdff02ea387257acaf505aa0b4477b4af59de60b4c7fc4ab5948e2ad251aca35027204f457a4a3594b604fc51a4de381d656d2692c31505324e6a519ca4f027e28ca665c0f708a6426a64cc49925813066369837d1b990f762a483dc970b4b24a2c8b57802210c2599cb3321be443c1488ea696672ccc14c82931cad2cce85d829f1cd129ae1d081ed073529a6520813d1665296652c9010944f29a45354a1d942e286e83682991c7d285e14f82931c8128562a3854915c9284648e80e6921f3ec44878e11052a3e724e5c131034d243e48782971bf9272650b89cb055a272450b89cb055a3952504c3ad183127966258c99074e332a4efcb571709272e50b829d053e0a4c73349c9852e39424dcc42104cb00cc13249a9803a00cc210498f931e140428989de931f272428389ca92e7470c92e91bc922304e46d14021922200824add0c701412556af489569267025c04d93a6923b036406a809d013248fa487c29905423e42010c0d9005a489401048ed85aa0b4c7c2487b8d921b34308486b8a923f7a1d8d09302ee40821bcc1731f650976376815b2b6506b61a88d24804306b4516802104ba0dea010c02101aa036406580d7120a097430e80d701960d24805895484bb187412e818512020de212ec02101aa036406580d70c3a241404b80290032026c015809923b60efc2a786c90d9a21ec47883b107c20f8c3528fdd028e3dd412e82ad12a2256c4a788ed123a19fc09c8f68855b0a64150829f217106b6435861d131e06b4487809b01321874156837923b60efc1d083e11c4e1b244788a1c855b57040d6c90f10d60ab44dc8933135206b41df89729353025c04d89e492e70064015861d04ba26a494189729267035c06a8379079106b64dc82ad10d658f406c80d701aa025c04d80990c3a0f442a791a11c4e1b2450a8a1d141223c41f1894f1fba0a5c4998de51c6a06b472149b9855a21ac06b802b0c3a4aec06b80d501360264ad7887b0de6153a4d4c097013626666f189991bbe0b446f2499985a60b5472a42ad90d658f404e809701360264508890f1436266451389b923b641344d48e31074e38e473f8de91d5a3a2c71182ad01de542250dc86b01ae00ac30e8a1b0dde38cc2d690849c6724bcb1e80d901ae1a7a50dc86b121e38cc50d8e2781ae21acb1e80d90d4a00ac1438e271d7d38ceb1e80d901ae1a8474b4e318136026474090451c75389e2f18a089423025c04d91db0142279633c82fc931f032c01080d501b2035c482963d0b5a185430b86f30d41248e06b80d501420f2243dc6c910f521ae435890f819600648ff486b9246284406a8029003200ac4358a090bc6263c487816b129e098c4f2815b052638623bec3b30ef9282606b80d90d46035c01582871c4d21ae06b802b050e21ac5048e279cf2177c50d4a098e62035404e80290136178c504898f13ca05ac719890f02b638747138e31061a123c1ff86490d16422ca9f49e58bc62792435c86b0bc6286a719c62f129d21ae01480d501ae00ac143886b02d6)))) (q (q (ReplayFast.packedGroup 6 0x3bb46ec805b039a17742fd86011dde3b8c24b82411da207c40f581f303ca3b847698eeb1daa0c5c399809101e64e2a120cdd9019e038495d82351dae0a6c76e83491bb23b7c14d8edd07da0f841208ed483ef07dc6ec4a4b8746292aaa5ced7053e0a6c29aceed0a6a3b72aa4d2bb1db13f3e0458dd88293052464ccee92ade060c0f28ed48293052464c8ed48293052477681771da23b7c38881eb03e61a6c2974c999c4e016c07081e503c607a40f38ed11da63bac7708c991dbe3b64aa480f501ee3b747e78ee6aa930c5c3998091039a038c3d09233104e13cc344944d9dc647ee2ee91e88293389c07081491db232649db8ed08293178414c8315039a47ec76881e51daa03cc0a4844f08aa3b8c969c43b1dcd47ee18a81cd02ee3b540f181e903ce3b4c7758ee101220dac14092c70fbe03d441192d31db932660bb8ed51dbe017406780e123f603d464c53bd89e610d28fdc1e71dc20c5c0f48eeb0e6612640f18ed30122073407087a1104e4ef43444c99a3f63b72305c0cf01c24aecab582351db63b5c04983110c1632640408dd88c1755ac76d83110126038495d82351dae007414580cf23fe37640a992c11dda125c3008ee28483054c7768dd901e63b840e680cf01c2016c6d08895257655ac1458edf1dae090411f8edb0c0217fc2fd829b0da23b8c7778edd092e42143c195d908923b9ca3f83ef23aa0d1229ac0e3019e03842fd94650d3e0a34a2641539bb20384aa5954902a63bbc6ec80f31dc20734070805b1b424a3476b803d2a9a4aecab580770bba182c3068edb0f064a1c77190852982125477285351dd555260a98eef01c23b7482fcdd905423b841eb830901e6225476b803d26ca0b3c1688edb047a474414682c71dc6177432e94c11dc9054e6ec80f31dc203840a98edd054226ac3fe88950f06569476b41539bb203cc0a98ed303de417c07095492a970a7c77955499dd612649468ed72a134b04a56d56b01263b6a9c9c2e50689054e82f81cd1bb202440a98ee30bbe125c227876d03ef0a1414f82351dad054e0fc8153031e07dc048905f01c637646d08285006608d476b8443053e183c9609287092614d4772505f81c20c4476d823d2575155618a8299090a12a424e84a30d123bac7738ee508aa03dc6908555097932660f381f51daa3264775415d847a3b6c04982351dae3b44a56832709e63bac0fa82290bba368403583771dde125c82f93931dca057477394bd02223b5476e829b25814e4e11e823f064e07d429a90ef0a72153a82fced71da213cc77582290056009400e80e7093e12947738ee502ba3d968ff8dd882bb0ffc030803d270626fc41d815d0ed10dde11e8edb046a3b5c015802520be18341bb8f651dc5417e11e8edb046a3b5c019802b004a417c77184f309de3bac77484ad24221d2c0fa939327aa41b408954ad847a3b6c11a8ed7006600ac01283111dde4fa49088eeb09e63b8c306905ea7d30c4477783051dba0ddc9c94f859f0a1774aa64f8581764fa476e928d1f0a3b5a9f4c305278355ac76d53bd8bba0a2a9dbd5c725754e8677b829f02c34a3476b40098012058207ec5dd01fa3b9c1908edb01260c6c76e83291dde017418195a110f221bc3e5868901ca038439887331dd615bc2b8858d0b0a3b5477483d702f2082a07ec3211db6024c18d8edd06523bbc02e830301fa12343d08799104e1eec34386890c921ccc7728eeb0a723b4caab90b78712065a81cc1dd00ba0dac733883d25f21f7400782829ccf002400590388c0b4bec10543778126183477180610bf63bb407480d3019e034406583771bb2042c08380631dce3b5476e8489060a0b4414e8e6f25cd0dde3068ee30bf63bb4074803d089e0a7c03d877f0f0e0ddc3ff8edd066f0c14168833686ef0444773837709121234771860d1ddd0dde0868ed502223b9c07480d3019e00f42ee80931b424e6c771844906ee3bdc3c287d11cce030c18783111dc23bbc302860b216e3b440bb84f31dd61d2c4a9856f07aa15c410550b782d604b485b4e6780b64b047338878a737034ca17539382223b9c9cd80e9021237640888ee7021a3b549c98ed901a24edc77193a1050d4ede0868ed5021237640bb81d10126016c0888ee701d211244f984f32bb23bac3bf878310f242141888ee1274b20dc77753a18066034c221539b890e1224772951f1dc54e4e049817703a20c3414892c12082122c2468edf1dc23bac777937787c2254a97dc17711154b8618282d126ca4fa49a0527989e6222a930c83923a20a3477185dd0bf610d42278eeca47f19742a151a1a51e3b5a871c5dd0d45018e031810901cd42e6224844d1dce1614774508b870e06a40d3508581260c3c41e4cdf817a03142448487091612347718ee51dd63bbc04e951f27ce337c76e5073860e0c3476e93a11db541b6250874b0b0a15ba826c41123c94116205954aa023034c0454fdf908e018476e80fd053600f403d877f1fbe3b641838e3b1dde12b42538eeb1dca565c66dc1df03b6336a7efc8471dba03f414d803d00f61e2442a87870ffe1dfc41c8fdf0bba402c77784ad094e3bac77294f509e6589c768500b9dba0a6c07e830b051a0cdc7f2c2d11db53f7e24280fd27063b942538eef0aa7154c25e4fb1820e52f46ec8847053600f477b4f91847a08d433d82fe9f0b) (q (ReplayFast.packedGroup 6 0x1f40148303017e0c4c770802301ce0c3476d802f248e0cfc1e440bf9db20c4c770830300fa030c1e983151dde129c77284ab1dc60ffc2568eeb00460c3476d83071dba0c4c77080c7018202fc08a8031003600a41c391b5072e3b4c4dd87bd0f86213423086450c323b5c115876b007a52046ec40c3862a3bbc2538ee509563b8c1ff84ad1dd6008c6a68ee7061a3b6c1838edd06263b8406380c3018202fc1818115005e1cc434982c7059a0b941c383971dae3b4c11589bb0f7a1f0c3b58871007a156c6ec85771c61353618a8eef00fa12848394cf3806610fa2aac5e1062a0a6413e87e310aa209c2aa484f805e01f4445848d0102177402e8cf31a9a3b6411e86011db63bb40498311262e21e4437884f0d0e19247728ebf097135366798081045200ac012807d062a353404980951db63b9418c823709463b5c03180e71bb204341488ed504fa05dc959877f26cd353618a805d091a0204114807d107a4c5c3ee87ef05060dac76f8ee1063a0f841e4838706860b3c15c93411db533ce015802503be07440ee8eeb1daa3b8425489b09933123424b84931dce3b8c772809d1185102e0408da1081601e422484551dc63bb4300843e96ab123418b883c9497017c76d80930efe21e44f6c1d91dc10a1618c8284939f0a54a714085895601f418f8063003202124d5c32b02124d3a4b3c31f2619218e14793f91dad20c6079818300f11fae3f581e103aa3b8476a8f7528bd1fae24b8311012620c43f585e706ed1fae0498311092e018404087a11086112403e87ea9063018404087a11086112403e85dd0fd74ef46a647b1894a07c4772938310762124ab589931db518ce76d82290b370c448e341f18bba07c41bbc8d91db107c68988dd90bba1224040806100fa179c77784ad063e1a7c8fb88370c8a1cc47708009273a039c76d8099045e1fac76940098626019476881dd06d63b7c4b395f11daa0f540bb83b71042208c3d680090f39054e04982d125cd0226a2c843080fb01f43198ee2810303dc07d837680fb020476c81531da207c4770831300fa3b9c0f28ed501f602246ec84490912166c41885e70f623bba418c7d505220a6476b8edf286a3bb23d8c1531da2020476c81f103e6038c07085dd0bc61a8c7768f710c81166e03e8ee702a63b440f28ed503e63bac2bb8ee90b3611142758cf282a701f4773848901023b640e687b11daa03ec41884f31dd607d40f78ee11da6555c189836b01224b140bb8152906301f477387b11daa122407d89f302a51ec603e8ee70912020476c93f703c607a40f38dd91da63bac77080f709e648ca3cbc0e3019e03841a2947f080b4d0c2614149892a0524771407d80fa054e0448dd880fb01f421d8ee2829312642488eef10c63b9203ec07d1dc207b4769809103ce3b5407981f51dd607c476895571062020476c81cd01c21254279842b21223b349108edd061a1e1476d9367050a3b5a03ec07d1dda020476c81cd01c6033c070831302a63b440f581f303ca3b4c7758ed5012203cc0a484051dba1ec44d587cb0f2d26ae0408ed900be0734acb88791dca126424a8eef1dc6218e20784f68f630f54a3f44058292054c76881e51daa03cc0408ed9039a038c067829507ae10143cbd485041510160a481531da2079476a80f303d63b4c04881f31dd6020476c831300be07343e587d110f2513c24a85dd080a3b8a0a4c1531da2079476a80f303d63b4c04881f31dd6020476c831300be07340718da102923264777942f1dc6125443c87f90f2e3b7414a89aa8f2f038c06784c328ca19ec47f415381c6033c0a98c9902ee14d69b48ed482a7020476c836b0626073407180cf01c2368429a879702a605947698ed503de03cc2ae8eeb22aa3b742768ed7292a3ba41798dd48a6b020476c836b0626073407180e10f62488441292a10a6a0a4414a8ed71dba3b7ca4a947f23fa0b941ea8ed51db60edc0798093045e1e9439892e50bba47dc777453581023b641b581cd01c241043b2929901ea3b5c76d8edd050b0b94a4a407d81023b6414c828501e63b540f281e303ce3b447698ee106d614d40a989cf0f62488400292a10f0a01f42ee8c868a6b0a140798ed501c6033c9b48c98850b14d40408ed9053207343198ee30bc6113caaf83131dc220c414292a500fd20c60f381f11daa05dc768463381c650ba305d5a7059914d60408ed9053202f429a8eeb092a182c771453581023b640e681f303ea07a476885351dc1182e24889ec8a6b218c76a44058922547c77243a381f203d41bbc6331da90a160e681f103da07d47689557080a3baa120c0f52b4901f603b807d01ee113c77391eb1dc5054e0f281e31da24ad47694081810203849db40818102054a0fbc601050d054e0fb8eef1da237640a48153048107de07092bb019e00748ff81f702a63b420fbc235047a3b6c11f81f7019e3b540f181e71da60e8c7708edf071257ec76d8ed71dba0be41688b548483038495d8ed503ce3b840f18ed303ee08fc11e8a4b1db5054e6ec81f701e605dc1208eef050a08d411e8ed71db600f403b877f0f0e1ea43ff83771dc2054c418853486ef07340f683772aae058a120cdd9029207dc305408181c24aec067808083ef033c07092bb003a08d40fb91ff1bb20524aa58eee83ef038495d801d019e47fc070828b03ee) (ReplayFast.packedGroup 6 0x3bac773855f87fe13cc2ad84308187002c77189fd1da201f40c786891dde3b740cb87bd010a3b641b58ee101863bac27983a303ae02fc048805d10461e8443887990f76045445d87310abd22ee03e83d3070e26ea061c0290046039c018801b0e963e541e991b501860e82411c9fd1da2021476c87bd06d63b8476e81970d123bbc0c7800b1dc600c400d8023005201f42428495091e039c7758ee50e963e5432e854f87a646d42a747bd9dba065c0428ed900163b8c4fe8ed1004600a403e81931dc21ef424284891c66039ca5e8dd911763b523decedd03263b841d186891dde27f476881d70122002c77180bf022a4be4279827f906e3baa0c9c19707461a2477780851db227f476881d70122002c771805d017e00bc3de879904fe064c4248edb070e0b34322865d1dca0ffc23047bd80163b8c4fe8ed1004600a403e84850912039c773810b297a37642ae8ed4832f1a2477780851db227f476881d7017e045419583251dc23b6c1c487bd032d1a260428ed913fa3b440eb809100163b8c05f85e7092e208c4678edd074639543448dd906d6252c77048cf9046002c77180851db227f476881d7022a0c6418e8edb1dc20e241b589850fb61eec0cb482380163b8c0428ed90bce27f47688115004600a403e882301d202041d183b501ce3b9c76e836b093e126c7708edf1dd63b941f0941d119d208e0058ee3092e021476c85e713fa3b440eb809100ba02fc98b87a12542210c34488231dba399472a80271bb2004c002843702b64afa411c9fd1da2021476c86891dbe0dac770800b1dc6125c0eb80bf012201743cc87bb022a01f41f083c90f830e1c0cb468980163b8c24b89fd1da2075c05f809100ba1e8442193172542021476c85e7022a4b1496382831cca004c1158edd08663b5c03a8611a77e37621dac00b1dc627f47688115004600a403e80e90102039c773849f09363bac4ee8ee4810b0214099c02f0511021601792bd1dc2021477685fb0265064e0058ee313fa3b4404881d7022a02fc97c84ef1dd213cc775805d262e20943cc87bb28b60ed40c98ed507aa06a49ed427f80163b8c4fe8ed10122075c08a80bf25f213bc77484f31dd6017498b88250f321eeca2b838927fa06a4a2d83d527b63b52099c00b1dc63bbc24b89fd1da2075c048805d017e04541dc8edd074655ac3cc8edb0f7642da042c9fd0016063c30e80850652180a042d3df10f618443658134801727f476880310016077ca208eea801727f4768827f010a3b6476f836b1dc2208c6ec87c10d12177402e80bf0062006c011802900fa36844a5800b1dba230c1f08ee707a20f2404087310de646d4518829905223bb476b85f30bf21b4477781331da6024498b886f0d16191430c4a31806200a44fe8ed104fe0dac77080bf0d1217743e088231bb2252c03e8edf00163b741f088c31dce020473f8edb2a763b4c04892f704563b5c7409224801700c48ae80bf07461f0434485dd1046376414a8e7f1db627f4768827f06d63b847778d25001602441ea8e7880170e8c692833b001658143fe494b863a0c8c76e8edb07460a5473f4085904637643e0868904fe27f4768805d005e1804993956b25763bb476e8edb064e0e8c1508ee103ba0214ad083a70ffe55ea411c03100363da2410c9fd1da2008c014807d28a20444770939706d63b623d7c5391dc91a26018843e84ff00c421f943f09523bac4fe8ed1090a077c24e8ee70102045405f84a31dca025497c805d0f42215498b886f254212ac77780d3003617748ff8dd90d123bb43008ed90f4a0a0413f8edb052a3b5c3878edc8d13115425e85510d111a962208eec8c1f183c03d4683852a273c307c00504f510f63d787a4810b10f476e80851db20ee618d8602810b27f476881dd0126017405f836b010a121425484ab0f3a3bac7778823146102164fe8ed106d608bc21e8edd03ba024c02e80bf0062008c014807d23fa1fb4410883d05660ee432287310d063bbc18f808501ce1a946ec810d0bf23b5477681771c624a9a21ec9fd1da20774049805d017e00c48e38ed320e63b9421e8ed906d6183c8fe8821107a0ed4a18848709220f5476a8ee71dd6067c4a5460f890a12a425595a11dd648cc777443da38e3b4c0998131005e3684307843d247f03941435233904a28c221ecda1238e3b4c09881330c1e10f2839d1c71da604cc09880311b42128c91990731db148ce25191c71da627f476881dd0126017405f8115006208bc1b591fd0fda208441e9341076a0ee4199853925323bac3ef85572442276a8fec7dd28321e928e3c9fd1da2077408a819713fa3b440ee809300ba02fc3df879d0f831214a1f47bd8f8220943f787bd0fba08bc1b582af04f60ccc9fe4f65852a3d92839c60f088539561d185e708ba395476b4ebfa9223b7a718c07d052e0a6476e80631bb13756011802900fa03a404080e709423b9a6a6c39d0599183e303860f0da127f603e816e817f0c0c01792bb017d180e01792ba8ab71124060d1311bb102fe18180310036008c014807d1db20c541898307061a3bbc7708edd1db6353477380bf1362039c0318ed51bb203048da83970ab6186476b95450d3e00f41488eeb0aee13540638da10c063b8c22489fc8ab73b641868edb06263b840608397062a3bbc061c4d5247d030676c83071dba))) (q (ReplayFast.packedGroup 6 0x1fc4a9878507aa1f443028571004500a676a8dd91dba00a476c806d1dc20f5c6ec801302ee02f4063905f112a3bb476b85fb26ca0a347f2406d9daa37640148ed9090a01f43a5856f1daa37640bb85851dd220dc30685fb1dc656ecacc402982ee02f406280c7001601f42ae8ee112a60f5401185710c0a20dc3e885dd2ba9008e3a584850add004e194832b1db21574770400b80163b8c0428ed30026125424787af1dd5004e0428ed313fa3b4405f8115004600a403e80c31dd6004c03681331dde064c25680e701fa3b9ca5e93cd02163b5476e8dd902ee13d207ec0fd02ce3b5207ec00b1dc603f476c88470052008c0998eef01863bac9f38edd04464fdc6ec88450bba27f476880bf00ba004c03683b5032650ac0ee88371dc1088e0998eef01fa3b640618eeb004600a40b38ed527ee4f9c6ec82951db9059e03680c31dd60ed4009800b1dc627f4768801b13e6153a099c0c31dd601b41da8013010a3b4c0058ee313fa3b4400d802302663b749e68ee702ce3b544f992011bb1059e03680c31dd604cc76e801313fa3b4407e8ed9076a02fc0058ee30bce1a22099c00b1dc603f476c85e701863bac03683b5002627f476880bf004600a473280c103a23b549fb94bb1bb238ec773406d802603f476c80c31dd6021476989fd1da202fc08a85391dca025403681331dde0cac77081dd271d04ce03680851da6030c77585391dca004c07e8ed900163b8c4fe8ed1017e179c81c939f1dc219241918eda80db039400980c31dd627f47688115017202041d18ee71dba208418f831902ce3bbc76d87ab1092157a009c0fd1db2030c775800b1dc6004c04083a3076a3b9c76e80e510420c7c18c8eef1db6179c3d296230abd004e0058ee313fa3b442778ee901fa3b640618eeb010a3b4c0118029002607440ee8ed51dc24fdc2c4843d1bb23bbc03694bb1dce38ec76e958507ce4092036c58901a203949ea83c1033e088a009c0fd1db2002c771806d1dc2004c18e832306563b7476d8eef012608bc2f38e652829004e14089fd1da203f476c80131dbe01b4770800b1dc6030c77580851da6017405f807d0f324b7c099842f04da09bc76e83e12a760f2476d838726820b3c1a1426f88ba0a54137442f81fa3b640428ed313fa3b4402e80bf005e39fc97b8edb04560e5ca9c953b1dae55fc16783d5252e3b72099c5dd0bce4e92009c06d1dc2030c77581330c063bbc0c984ad0e96438c009406d80163b8c4fe8ed101fa3b6402e80bf022a0dac09986031dde064c41e8799258a1e0c3ee8013085a10bc03687650c1e09be7218ed680db03f476c89fd1da2017408a801b04de1da4036854e802727f476880bf022a4b1402e883d0fba4b6407e8ed900163b8c9638283002608ac2198ed700ea390a301c13301fa3b640618eeb010a3b4c0058ee313fa3b4402e80bf0046179c140883d258e4b643ee8e6505063b74009822b279a10cc76b8ee708921842140c0c31dd602141408ed28267030c77580851da604cc140c0950f5d04ce0998edd01a203f476c89fd1da2017405f801b107a1f741408eef064a3b6c7b292988503002c77180bf0bce3994140413381fa3b640058ee313fa3b4402e80bf063e0c647778edb0bce024c94d87a481fb180c099831b1dba0e8c4fe8ed1064e3b840ee80fc8abf0214769800b1dc614e44c98ee4887b12b43a593d4876b008c014807d01d20204073849f1dcd030e01780c31db24af41da43b9aa764c2c3ad896a876b3b840618ed907723b741d189fd1da2077c017828901fa4aea061c9fd1da2030c1b587c11dc1030e0618edd00163b8c2af8eef0bce10f44fe8ed103be13cc05f8115076a399c97c47c181863b740058ee30abe3bbc2f3843d0a9a01f476f83e107a240cc1c1443d80163b8c4fe8ed1022a0c6418e8edb1dc20dac21e94268f7b3afc7704689a0723b8476f83e12661157e0618edd13fa3b440ef800b1dc613cc0428ed3017e045403e831f1baa064c97c855f06d63b5477083e7021a0f240ce821c83270214769802f0126025476d81931dc9157e0618edd063e37544fe8ed103be002c77184f3017e045496492f902ee562c1b58dd913563b82061c01b0186153e91a8dd8832f179c73280c081870e8c4fe8ed103be002c77184f3010a3b4c05f802f052a03042f385e31dde3bb40618093012a3b6c7728325032719740d282cc818727f476880bf03be3b7c0058ee309e6045496492f902ee55bc1b58ed512563b82060d4cf163610da042c00b1dc627f4768805d017e02440eb80851db21ef476e80c3074617740c98eeb09e612543d08843086e004c97b82950181064e0c98ee100521ef476e8197004601f41d1855f0d123bbc0c7800b1dc600c400d874b0f82123c77294ef0a9d1f063448eef03263b843a587bd1dba065c03e83a313fa3b440eb809100ba02fc08a87990f761f041e941938f7a3b740428ed913fa3b441b581928f7b1a2477780851db227f476881d70122002c77180bf022a008c014807d063e37542af80e700c604340888dd91daa3b9c0bb84891dbe3b349628eeb06d64ddc770455f8d123bbc4fe8ed103ae02440058ee300ba02fc24284a7095a12843d08ee51dd63b9c421855e81871a2477789fd1da2075c048800b1dc6017405f8edd0746208c3d088430186129c25684a11dca) (q (ReplayFast.packedGroup 6 0x30c8988dd901be3b9c22480811fe61d9c77780271db2116c3d884ae81bf02f4061848501ca037c06c8eed2262376403e801728fe4ee424d8eef068a3bac772811b007a3b5c2eb82f31bba190a08dc2cf28fe0ddc76c811b1dae0a1476d86491151046e951811b04ad0dde1ff8377086e20ec96f93272ad618ca1bbc00b00fa49e212bc2cf254608ac3ed825725be16f4321859b1bba0ba476d433b88923bda0f8c33b1dc1037697d8ed4818703749d98eef01863b642f38ee30bba473a06ec0c31db2177406e9465068a3bbc07285e702c347a477140dd817a030c76c833d02c23b9c16785dd1dda44c46ec86410c7a16f406e8ee30bce11240f88eef06ee3b5c1728f751ee247dc0c584a728910dde148822b007a3bdc12b87d70f0d037605e8eed0bba19040618ed902c23b9c03e951f01ba12a41bb84ab1ddd0dde7758ee5090e025404083d52262376402d867d062a40cc7ba8ee10e66078498b8825076e09cc5df40dd80d2037407341618bba01f400b8eef0bce3b8c24e88c301bb00b422140c38bba236205ec0bd0bba0ddc05e802100fa17842f18eef1dc60c7c98140bd9dbe02f406180dd269d030e8988dd900ce3b6414c80691dc601940618ed1001601f4770831301fa077422e904109124bec76f8ee71daa0fb497940bda262376405e8299053e058476c40bd876a3bbc010861d226201f427b84351db21854217939d01ce3b6c05e831d01264b6c77087dd2886389c4f48eea886b13dc1da8eef004244c46ec800b00fa4e5c21c8ee3251a3b5c21a816b018510e6242831b0042002c03e88c3095210e47738eeb0a9e00dc427921c8a9f44c46ec831b004201f44618ee708aa020477b87870f12223442a8635097a1bdc2b885730a623ba227bc4f706ed10d68988dd9089e00f4242800b00fa530403d8ee50efe129441c8eeb24f210d227bc3b51dde00848988dd900fa0c5421780e7017a47a4771849708b910be18a80212262376403e80e5090a10bc22e8ee3118612a42518ee71dd63b9422a8d210aaa076c0f0822f1da63b8476d83972afe08ac76b445d889e1f52217d1311bb227f406143b5804244c46ec807d00520c7c77380e70102115424284ab094e12b47718ee51dd64e0c04a884125b2210c9508789085e1174a60803d1dae56b476c89e925b60ed47708edb0d2655fc1cb83930c3111768988dd905320a7c76c95ad1dad10be03e802100523b9c8988dd9094e3b942558ee32706210c3c492d9012a12b4775848508aa020418f8697076a3b649d091311bb200f40b043b5a2623764005807d053227a403f8ee125f60f4419dc3e71da90bc6a048ee08503504c77742779dba3b5c137c3192725088e185883c84170d14167859a83ef4d6477541939dc6034c76c81f71dae064c7778e3b1f9d07de183806101021214005807d1c8a3bbc25384ad1dca3bac04a83ff0ab6336c41e92d924f210c20c9c307065a129c77284ad1dd6156c04a8081090a039403e90111bb200f47ef879b03aa3b520a9ceef095a3bac0308081090a08d411e8ed71db60c1466d8152830733cc0fb4149801601f4277888a81fb3b440ee89d280db00f418583a3122601ec76c877f00ce4c1c03e830b2a82244c76d94fb1db1005e036810b1bb203f476e8eed1dbe005c0c98ed9052a0c1c76a83a3001601f411185dd02923ba438886430bae3b5c115827d25661dfc97d95a482933bb42fc8ee30bba01b40858dd901fa3b742508edf002e064c76c8295060e3b541d18183041601fc422878702921ffc19d8eeb07aa0f5c4a98ee0844701b40858dd901fa3b7477684a11dbe005c0c98ed9052a3b5411193111dd2060c5264223841619043888ee883270344178406d89423bb403e806d0325059eac68ed280db03f476e83071dda059c76f80171daa0e8c250800b00fa01b47748711098619042c285dd0bf23bac771814903aa49e4060406d9dda3b7c07e8edd02ce022c6ec80171daa0e8c2508183041601fc3c287d10746128403e84c3128a250c2b880e706563b840e9806c82cf128403e81671db20a544318dd8802f128403e93f7021e376400b829503273b640b3c3290bf625d200bc26d1dd2043c1d184a1002e088c76d877f260e064c76c832902cd09b608784a126d1088e9fb8dd90942002c03e84fb041601fc0b5956e84171134a318ee28327002c03e92b325b64a642ee93531da20dac770832b07c61a7c322941e802f4fdc6ec810f094201f404d83252bfe4f1403480171da23b8c13b8ee92ade13bc03f93a929ea02fa0b3c07d00ce17eca7d959f0d3e3b6c76b86452a8104ce20384f681fb368418f8edf022251fc7c4867b0689030e0618ed100420e8c76e80811dce01f403580bd11863b8c22780f31daa03a407e94771dd613cc54c40fd87463b740798f4f1da9030e0798ed507463b740408ee700fa55bc7a792f2817b37641d18edd01023b9c18f831b06323bbc76c8edb0bc20a6496d87e3108602f4771808507fe02fe2388ee4817b02049694085889e54fa036c3d7041500a6088896680473b546ec81770052008c76e87bd017a031c0338ed91dbe03740668da106d6455476b834505e63e2a014c06d00fa00a418f93b880db002c0158019005a02740108ee51dda123c77185f9225d008e0bb80bd018a002c03e80671db2157414a80171dc2) (ReplayFast.packedGroup 6 0x19477785e7092e065c50c92f7258e21e4002815b2c5d01960138ee70012009476c83072262376400b85e325ae02fa013c4230012009476c83072262376414a83a300fa38ec0c9844909123bbc3ea85dd004e3b6c04d832501ce0194768806d11b6016c43c883d0f3650ac3bf87dd000a01fc0ad827a80db07740408ee0804f009476c91311bb2002414a830709120e8c22487d50bba38ec77784230326002c0138ee1065601b40408ed128f2026476981db03ed02060ef827e80db009476c822f012612248988dd90892002418382950746016c005807d10f220f4a15877f0fba01fc13d815b1115009e0128ed9045e024c24491311bb2002418382950746016c005807d03b220f43ee811b04f5009600483a322623764012832906423bbc76d80271dce02f47718449067201b40408eec817b009407284410012009c77391311bb23bb41508455171d01b601e829b00f61e1c3ff8336804f00941908edb06523bbc00483a3226237640138eed054201b476b936b0c9202fa036c0271dda019c00582352a4a08d400491311bb20a8401283211db60ca477780d700ce002c772864900ae00d4203840d1dc6199c2278b8c804f009c9fd8ee2804f02fc01283211db60ca47778649064e3b84072800907460cb48988dd9017a009c76b87e900da0f5c0f88ed4817b44c46ec829b01033b5c013c2352a9d009603380092262376403e80251dce4b3477280811dc6030c0134081804a3b9c033807d093a039c01680211dda1804a464027804a3b9c033807d004e3bac24f80e7093e44c46ec84c321722512013c0251dce00248988dd9001601f4013844f089a005c7748eef01020c2c1ff848f012a0e8c8988dd900b6002c03e883d25b202f493c8436817b0c2c1d191311bb2016ca6687f90efe002c03e85dd2b3e3b5cad280dd06164bf49794027891e02540128ee700ce00241d191311bb2009c00b8eef0616336c3b6879b0bba00f4acf8ed68103077c4454027801244c46ec807d0042039c2508eef0bbe0c2c66d92d6804b00948988dd91dda115400482a1171d009600491311bb2009477180270bba17ec777830b010202f4061c29b1de502f61d191311bb20cec01b8007007a22cc76b88410bae08d43ff93af04c1020624491311bb211241d1877f0f1220e442a8552804f00947718009065a44c46ec807d2b3e3b5c01e829b06761e1c3ff900b050e054c4ba40258c02060a004cedd017a3bb400480251db2180446c4025804a3b9c76e800900d201f41058027091a121c7778ee5063e0274073402784163b7c76e800900d201f40138eef063e4ecc073818507c2476a013cedd0186009c76d830d004a3b9c04091311bb2016c12b8093107a1f743d2820b001201a4005807d01be3b9404e80e7063a046c77040df9dba030c0138edb061a009477380812262376402d8257012620f43ee87a5262e1fbc3d08827045e037c324831d0d160acc1d98ee084af3b7c76e945513d9082e0138edb045e0c348988dd9004a3b9c0408edd0012016c07284850952128c2558eeb1dca3bbc66d80df81264c5c3f7820a804f44c46ec8027052209da013c0251dce020476e800900d2030c03e80df273a009c24284a9094612ac76b8eeb1dca3bbc115809525460c54950828525ed037e0128ee701023b740048069018602f477691311bb2016c03e8edb01260c3496d87dd2542095c06f80e7090a12a498b8eeb050b17dc5118ed081bf3b6c04e894f01be3b9212bcedb012602048988dd900b60c7c18e8eef1dc227b45aa40df8be617e43338eef0c922542013c26f1db9009676e8009093a009c26195071dbe3d0c1be400980120094013c47b01bd00961da8009017e3b8c05e8009002e3bbc24b8027018644c46ec83ff004a03cc76a81f1086620ec96f834906860c641678edb045e166a0f8d1311bb2113426185931dd1009604a80bd0012005c77783151dc6125c8988dd900b63afc1a4834306320b3c4f68edb262e192411793ba8013009c77180c300fa3b9c0048ee5050a3b6c04d939d272e3b6401280651da244c46ec81f1137e0c4c12b41f183a207740f842859dc6030c8988dd91dce00247728377076e3b641868285100226fa1dbc02700fa019c18d890486ef00247728ee31dce0ddc1dad32b1db10dde06191311bb24e0c41d92df045e0c344df93b31dde27b42cd831d26bd00267718ee7091244c46ec8081004e016c005807d013a4e5c76c8009004a3b6c1a493b3063a3bbc77089ed210a1f744c2811b86d6222a012c07d2be24e72004c02700fa02749cb8ed91dc6122404080c32262376402d811b1dde0c7c073802500ca3b441428edb0cba53bc1668731077e00247704285891244c46ec808100b63b7c1f08ee113da0dac84287dd0f49046e24491311bb2112404080c300b6002c03e831502360a4476b8edf07da0f8476a8ee103a609bc76d8a4b210a4b64219800725f601e212bcf751dc1046e8988dd9010238e2013c0e5004e0d148988dd902360bcc76b82911db23e44993411b81ca0d2406fcda104ad009e0618ee3226237646d080df1dce009ca3293b3094e3b949c188430f120cec01e8ed705e6095a013c4851dc644c46ec80c301be3b9c04084490ece3fcc0728da11dde009c76c811b1dca129477587eb1db63e841a482579f123b7a08dc4851dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1244001400b8002001477180c513fa3b4400480e901a6034406591311bb201f4088810d19323b9c76a8eef0916121c00581771dd63b9476c840f1dbe4ddc77090411c6250dc776400b800a3b8c245848d1dd63bbc306944a800b27f476880092262122424b84951dce52f4001ceef00463baa000c00f00023b6400189fd1da2002407480d12262376495d828b251e3b5c14d829f1dba3bb4088810d0c023b9c76a8ee302ba27ca001c00f13fa3b448988dd9000605dc76f938d1da9000e4fe8ed1000a0374004800501821dfc98389fd1da2075c769800f00023b6400180691dba03a406891311bb2002c03e80251db6004c8d04025ab1a0854a9d4013845a4b82002c00f00023b64001800901d244c46ec805b01be4afa001c00901a2002c03e8da10126024476d8ed3047a0e5cac6953915ee19d465784cb0791000600789fd1da2002407480d122623764005807d0006000476b822b000a1dfc3c293070fa23b7c009806f1dba4b8476d802507aa0f8c76a81d11bd24b040d4809102cd00968988dd900fa000476b822b001203a4068800f000600143bf92b304f6004c983806f1dba4b8476d827d13fa3b4403d953b28ea075c769401393fa3b440008ed70456000c002877f256609ec76f800f001203a48988dd900b605dc05e8ed510f20f8c03d400580023b5c8988dd9007a000c4fe8ed1001203a4069807702ee3b54a5e833b002500060018009019a002c00080810efe00143f187dd2542210c0128093012a3b6cb158ee4804b44c46ec800913fa3b440bb8ed5297a03a402d883d1446019477594431dc61124a14833a800b000c00489fd1da244c46ec800102ee3b54a5e80810efe015c002810d1dba003c76f83e32ade03a413e827b0bba02f40ad9333004a3bb477189c1050100168988dd900120334065800b0452001401a833b080e3b8a040c00f226237644fe8ed100023b7c0bb8ed507c6000c00480e900b63684959807b10f202f40eb81df04f64a647698eeb04523b6ca9c839705da50841e7400180060024074806f1dba030c1ea800128361e1a000c003001203a48988dd900ee03040008080818701bc76e8003001e27f476880092262376403d808103be07447758ed5297a03043bf92b301863b8c71d89531ddd030e004800301a60334065800b00ae101c01a822923f609f2060c00913fa3b440e88ed5297a077c77580e92262376403f8847018502060378edd000627f4768800901d2034c8988dd900b621e441e92bf21221dfc3ee800500fe09f4216944c80df000c0078edf07c201ec034c9fd1da200240868ed503a2044477380e901a644c46ec805b10f21dfc034807e8007003c4fe8ed1001203a406991311bb2016c14a8edd1dbe044408683e11dce3b540bb81d100f621e441e877f25b201bc0038003258a09cc459801280f7024c0488e7a80df002407480d32262376403c80698892004a007c9fd1da2002407480d32262376402d8ee103ba01a476e8111021a3b9c76a817700de3b641b5904105324554776800f1dad01be4fe8ed12262376400480691dba043476a8ee1251a3b5ca8491311bb24a3476b803d001223644fe8ed1021a3b540bb81111dce0774074805b053e4c9cab58eed047e3b6c2ff90850f06102a034d1311bb201a414d829501823b5c11a8ed880d3002407491311bb2016c4fe8ed11dc2077403d883d0fba1eb443c87cb0efe034c0348ed906d64104963868301021774037833b02c101a68988dd900d2037e01e8ed7046a002406892ba80d327f47688ee103ba44c46ec805b001203a403d88790efe0344005807d257e4bec76a94bd112a01a476b407b801203340058093012a3b6c772807b2c563b5a060c00901a244c46ec82952a9101ee4fe8ed11dc244c46ec829b295a3b641b5893c80d344c46ec829b001203a4069807b1f6201a2040c9fd1da2077400480e92262376402d800b00fa3b9ca5e81111daa3b7499683d728b63b4c8458de880d33b8c22a86a4804f08d4822400f804e21e441e92c50efe1f74001800f00f20a0c224944c804f024c3878eda804b002407491311bb2016c06080811dce1124a158001067500260138ee3001200942548cdb1dd500960138013a85e3b8a004c0271dc6101c0138ee3244a004c0138ee32262376400480251db20a541d184ab09463bbc7728095087e17740348d251dc103760e88ed480d3004c00480251db20c1c8988dd9052a0e8c005807d02364b1a009c01301ba3baa009c009004a3b6418383a32262376414a89fd002603f477080271dc601a403e848b093212447738eef1dca0cac966401393fa3b4424280271dc601a400491311bb201f47138eef01ba3bac24584911dce3b9496680130a69037601380c3a8863b8a05ec00b00fa055c4454065801601f40ac888a804f009c7738065001601f47378ed502d63b440ef92051dd50196005807d02d60192040c5e70bc6005c7774065804e3b9c00480251db20c1c8988dd9052a0e8c03e8ed100ca17740408eef002e1284227845d25ae12547728eeb0046163405e82f1052a0dac64387df256648843bf89db0006273a05ec4ef0a723ba40e493dc810344c46ec8009004a3b6476880271dce0c1c14a83a31226125c0cb844d09e63ba4775806d8b0a480a032ced10012009476c83072262376414a83a300b6) (q (ReplayFast.packedGroup 6 0x36c2414a3184a23f8c3119114944f11ac0014a1f881a186a50dc6230b8d27060c789c0942f1904436457d900a15f2506c3a7269527f628f90e093e748bca3f49ed8dc258c24f4cf7f2455277628b86fe93b7282464849d38d1a52ca4e8c6dd0c4e1bea2bec873105608142be926e939f43748a3828f221515f6922857c9383530c1ed49bf964204e454949bb9c0a05ec7ab49b382f237d24d5ca47156a04e459b49938d2252ca220c2510881263602b93ce930b252c5874975abba46124a5c94b16460ecc57f496781d63d824a9d5e3043a1672100c4990616075410092e692a31524ade4185830a2b7a4a7c3a70719252e1d483a7161925167be94a11fe1250e1a88251104524ae2a5813f2b6d244e69f85471ae9242e0fe81ac920b325409f8b12861f0c4c18790f491df1f0c6698b4103fa2b1a46dcac91526080c52248cf9ae6287c5a748c394762c5c1028b28914b092445248bb8356464a459cb471a5e3fa46c148a997be2f92453c3b30e7122361d9889a9117476c92943b5839e0ed231ac10f0c691ebea0387ae90e307d483648678dca41a2431c66d18090ab615690c4909f03b4abb44798b7a11e20dcc54b0371213614a9594908f123c824461182221842422c7612c652106088946690771d2c782482581d65672033c1ab29e500b603394fa803300b400c44358eb210d222cc23708b1208e335936080b31b7402c48218cda4dd2400c66b26f51ffe33788ee8fdf05d48e64019803237ba3f5c56d20c51fa62a58fee8fc71d844e847dfa42e10ec24143b581da394a13cc1d72b9d09c6279805f04e20ed41398279257d09c642194590f1209c403b47db85a6574a3cfc1ed2ab50fa61f4872e8cbb0c9432e94da8f1b03bc3c641e183c21e7a3ebc145028616423eac32705151f0e3e181ff040a2c7a3e1cfab15211f0637f87bd915e21f445882f087bb080c1ee47b1874e1c3a3d7d1d3048d1e6e40983708f0f1b3c36391910a6e48da3bec8af10320e32219c75b08651db62a8877c8ed34c6c2c54767846e57d23b2c6f11d2e56bc9e4902a8e67151c825470f86a62422357c52709d11a963b0953102c11a2e33d92848d134cec18046838daa250231ac4a100d118ce43786868c33361c33f8d8a87630ec474d46118942130a0b2c0eb007201dc3bf87a91072023c02d81df092a10ac27992bf0022059413c84368c1f183c073856d2bd9183e2b586931e2918362d985b705991816332865f064a1a8a301ca0d208633ac554850d1a2517e6273842e8bef01545b3442388462bd477a45f3821a0892159c15b056516ae1df859b8d1a24ba2bad07d200e05dc73445678baa18f2219c4330ea1157e37093248abb1c841a988a28aa7229c3948881101a154a2adc66f04a6155643e88050aa758dc2e2454f8b461aa47d386608a6b02f4365955289ef1484a7b44e1827a2fba257c1a107a5117e0e8820888bb04e409e8b1888830d44485443d88d6195221cc5fb2a9910d637985670d2e1d32219c75b07f20fdc9f3874e885f01547b584208847027c57a8ff705b2404a208c0f1007226349c1440f813e0b4c49c440d88224892201c1d10805102e017803320b210821e7ca69027e04e455643b78a9636521dac49509e610da1d1c4950aea13ac21888670a490dde37987508677503c3a84339874e0ecc661433780a6013c0e442f191421abc2e142ed8cea3772159c139030e4d144bc42858c4218a45da42838aca4532140c6732a3909fe01982c505960c9413a422384a2088c1b3427d8a265382130c02f0036098213dc675057a0bfa13bc27704f6286c13e8577217d09f686182991cc109ee50b829f052639d42bb8e7084ef09dc83d90f30aee43b213bc27704f60a448438577224d09ee72785771d9d09deae8912084af0efc99c42239ec6171a105d169226e0e2483341f78cf60c020f8c031003e051a0ecc13d02722cd20cbc09d00ce0ca47fe4193813a1294ac1401380263cc478f82d11e55061609c8b4e83071cb41fb4167a04e3edc0b98ea082c31d84a80402780ce009a0aec9b31ba5056636d951509f6428a0abc34f2809054e2a5813f2bd613820a4c2dd27d60d8208dd2192275044e1b984ed113503f60ad850f1f81037e155937e81bb0eb477e40cd8ce61bcc363955329fe066ca57856e818f0d3ca9b88af239103160fa856e818719d415e86648183105405fc0350b760b0c05ec46b28d9020620a803480fb03340879525090501ee339867b048d01be33d8fa880d30cacac44065829642a2012c0f90445008e5138a85075a0ecc53d4017891603c40ca87c30f7e21343c8845f000e0292009c013225a0b54869401385b20b4c865400f83161a8c2538664801703cca4d400982060b9cac0400588ca000e33994b28003002c76c89fd1da200040048003251a3b5c9f493c08007002c76c91311bb2001400080091dba044c18580031dde3b8c00b8f85017d002e76f800106263b8418385ab1db900160008009021a3b741848ee1060a3b6c1858eef060e3b6406389fd1da244c46ec80031dc600143bf9261029213cc774843d1dd50016004810d1dba000c771800106123b841838ed91f624682001c001060a3b6c1858eef060e474476c400180120334000800319be52f2001c0012262002c004811300063b940028eac800727f476891310926) (ReplayFast.packedGroup 6 0x2d417f405986a201623e0c63d1fe91c962d9868d0ccd02fe20a841d017d187e39287230c3e1f0261bc2bd215e030a060c9c3083a0302534d4d31af5003638e800d1a2120de41b83972aa520de339846b017a198c2d988368f0f53fc87f86cb0c691cf6256856e8c1f389ca8a400d8c1e00343ab87868c6b11ac05e95c90a810036006860e80c71a344a385ef242e5852006c00d00c60bc62d78280801b003403186710daa1d04397400d80c616bc14089c300c639d4006963d0b5e1b54178873d29fe02f420f86cf05863242178c6350ea1018e03182f101920bc4031852914d22ca62d9868d050129a6aee86391bad19664e18c872a5200d231ac6c729fd162e2b186cb0d8a14f432c8a1c80c7018c3ac85631d2a0df4aee86391b9d15f648690030cae241a178c41d14d2106c38f8a9f0c6a545427d80631cea162c17887570dde15f409c8b2b034232f447342f18e3e18d4a8a84fb05e1162e38f86352a2a13ec29382f199ea3434178858a94d339d426688f7082a02fe4e19553034a02fa461c3990a851f0e4f386d085e31c7c68187250e4622bc458887d19d60bc231ac4e70c6915f603187250e3e1acc65f8a9f0afa33f231ac9c3099a1b5c73a80550f8606844738f011f7e10241ab86348f87133473a88c3164e018c3e1846b14d11f0e110871f153e33d467e87c30a1236e2593c6ef0a4e1512461c137099a018c73a87250e462c9c90b88c30ac61d6447c95510fd654f44a984fb06fe371c6e58dad09e6368c67c48c393862c9c47b84cd0dae39d42988055081246d446181a111ce18d47df48c38a62194c03182211b72230c98e8db316522582593c4cd1cea35ec534c543034a56a24f3c9c327dd1f0e3e18cfc8c6b270c5fe83a10e92569a2a2c9c30ac6266c31a8a1c801b018c1be8a691cea0f1c1d287250e46151427d8d0f233a20cc40683d907b607e44f38d071b9600342948efb1fa605ac6d68b2709e6371c90b91e509a614f2593cc33164e52e4674400d9b96075407c8e75078e018c3598fd30d3653ac0b5953b242e36b46e18dc7186e0c1424a92730019341e53483a50e4a1c8c8ce883307b6018c2b18b36986f372ca7584f3242e371a4f3ce750d663d64af245459b9215142b186528a8b372473a83c71b9633dc27684eb1b5a371ca9e89e7242e1512534c0631981292e34694d8943b158caa340639d32158c3ad860f00c61e1e369940680c739d41df860f00c61d6c29886531bae1e1c338863923f2383a3c3cd932451194e5348a4a8c1f1c7c68540639cea0efc031871f0eb61bcc3a7868d1a15018e74c8e750f0e1c7c75686d30dde540cac8806319ea341c5c68c37153e09cc0ad8daa80c7270c3ad861d12760efc8ed852b250a24bc377856d0ad61a5417686710ca6183c12f8f01171e3afcac28063143a33fc59681ff15413afe1fd810713913ab63ad871f2bba342c36a86710e5d3a6673a87e18fc2464274ac68d12d53a0633991e129fd39fe2b187590b3915f62be83629cf719d43974e798a62545273ac721191d160e93a85828d6f270c48394fd0572321a1c5c6f306ee1d341d2867d07161adc3264e6f8c7a24ea733c1e3037608726cbc10d1b2d399626394f88bcf45bc88585e7230d39863b092dc87eb0e041fa4e558702468a729c6d50cf247b2722d42d1f5d390e14890049c77287483d8e4f0522421a71cd10105223a62719c679250938c61a790369bab0e9c94f91bc8ed3141c3b449ed869e27b20fbc0b503ed02e605c80788ef314043bc854b1ba9389e2c495e49c0b45948144df589ce320a6f7c6f10e2d2cfe59f902e9bd316cc3468efe9bb30a0436594fe9bab140491e4dd3853639ca5d9c2151765374616183a09b4319d415e9505073e1b0c36681f50e5e1d0ca3d487ba69210ca30bc6cd0d921b3c30b92c310f5367e32186169b2b197c33283252b9535f636f858b26520f7c14d8fc29a4b433438890d09a4356449808f709a273f441b186b30d723a52680d36d06e916c62d882350bb5002e8c49173092a45cc84e9181205a002c7534cf38c92450a675cd7d1b15337e04c8d9e99b71f346e64cd3891a4a523e6c7cd198730a46828b858c622ed23e6cd0f0f9a2ef2249c48d0932124c8d5479585a23c6a25dc3c91e2a0f4a044c795097500365c2800d011132ee04780951e1532661998c168f2b1e540534c918da2321e26a84d3006930d60248262980b51fc0728a7a97cb264c30246358eb21e4c2ce86350b312f7e06184a728f52dbe027826296cf148c2858abc92172b7c0c28cb719c6242c6c84b558e3a1c8465d4b419ac635442a88d84966f33045968b29840633fa591c4e702950ac6117830d05612c7e03393cb15452c6e33a85bb057619821bcc3791d352c6615e93a6962f152c09f8dd092e325c46b648fb813623ea58ac4ed04f1272e0f6839513952c3e61a8c5d085a31324c2c0cf01c6130a4a5c98512962c5250dc5a504a2286a4d0c9a10df12bfe1df839a95eb094c7864ab5a3165464887497583b204fc522463f8c7e25d2476c8ed00012ab62b0854095531d3c9f38750954700ec079817d00ed2a661a19144950b015c9e1483d81260c1441e4a7b8222130a534d1331a0214245514a4d96de2ddc2898b6a8c3318646c8498b8eb6262a525d133157e33e428f8d4a948f1b2436686129477))) (q (ReplayFast.packedGroup 6 0x2cb243dcfe3171d16ae266955084eb1a3413a4135826a107401a427584ea48946f5456981a6038c10e425780b21b5c470875b0e5e21ec1df91db14da2e344c58e3f04ae24bc73788f9063e16ac2b482469c7f0164470887b1caa2e363ad86d704321eba5bcc8fb0e9d29b6470887b00b21b5c3ad8a6d0a4e1eba47cc98b077e476c47c81c703323b2254fc1a1073d29b643d88e11caa238410c853091f30efc17a82ef131606f41cf487b91c2016447c952b19fa21ec73792071276028430e825f2a2a021c98e8beb153e29b412694ed16f21d6c10a820f07c64ce4a2280e6971753b45bccab320f205ec7f04ab3a9da38fa54fcb8b153e2de243dc05909ce21ea554d4a307f12a7e5c68a9d86a2208243dc8e100b21b5c3ad872f10f612040e5487b80b2133447088f90dde46c443d875b07ce2aa243dc05911c223e48d882150dae1d6c397848103922acc20e920b0dde33f4a0b887b0e220f8c497933919be0ca44e48b8e94db2a74536964b153d21ee2b5887a95671bbc767921b29d523e602c84cd00b2238447c8ee90dae1d6c3978eef1dd61bcc8fc931d0a62194caee91cf234a11ec8238ab30e924d1a559cab320fe46da775c0590dae238447c814505b6505c7758eef1fba050c774875b0e5e06a42988653082a11d401a92872b4e53ac2b59225268e3afc3a580e91de6164477f4ef3abba18e48d7912523723d2c87893912279248e4918ebe9ddf016436b88e111f2527c3ad872f1ddb11d42a14eeb80b2238436b875b09021cba774c6d70eb61cbc773c2190ac63bec23994ea991b0e040b048f98dae1d6c3978e7909024ed2470cc8d00b21b5c47088f91dcb1d5c3d74c8d80b23b8447cc8e100b2323447c824708d63c02646ccc111c201646878aa111f233fc290820518723f2c3708249191a3cfa771d01b12f2092409b8eda91f3133447c48e199823b8c68288e10eae016436b8c8f154233fc10291d317d6094c989880510564cfc5c74ee391c20164770c527232d3b7e1d3820526421c3a506c35114193b767de881a9db754cc80481f6991b0cb40fb48e191c20dfc32985311867190c3e6918496b354f48cf4a1fac9a1032470c56311c1258636586cf143d23863ac88e106ee1d4caee863928260dfc8b4918922e62584816816f263a54f410881c492c325842798c8d074e30ca4e1c2d916b1238602c8759070a190c36b872f11c20f240688327063a022c52c8b8e934f269c6d993ab01cd238606a80e101c607b40f389a708fe071a435c13f207915a642288e10ad22c023f0c5630fc10b5e16b928910d523ee4e188fa99bf270c66f487b938621ea643c9c3190d2aa64e18aa88faf270c3eb479f93861e7a352c9c30d4910ce4e184328327270c0c9440b9386102a4d3c9c3134d16464e185909db3270c9664ed79386411276ac9c32a4900a64e1802880d3270c034408193860202769c9c32c8934ae4e18d2a9da3270cb204a1193862842767c9c32bd93b364e1958e8a23270c2884ec993864b5275fc9c326913ab64e194109d33270ca114e7593864f9a726c9c32611389e4e18f7a91cb270c4724e0f93863f6a260c9c30981375e4e191b497fb270c5fe4dcf938641622cbc9c30b2d25964e189649b97270c9ce4dc9938656126e3c9c32ab5370e4e195729363270c4d84db99386532a6d9c9c329cd36b64e194ba99f3270c9084b2f93865142595c9c327992c064e193b881cf270c0734035938600d24e2c9c323810166678805919ee2cb409f854b098e137c430880d12f230e2481c1fd07bd016602c89030eae1b4c30d8d04924f279ca3d490399ee240c06484c7138a343c4938cfe938b151c67f49279e46470c61c49039a0a240c67b8cf91b56003426389c50a962cbc59585010b4e249c5804dab8cd6342a6d1c66f17d533e6339875915eb1cbc3608aad8ac653fa4e2cd0f0dbe140400694d69207270c682875900b2186c36186bd218e1b8c35684c10a5e23864e187591205186e8e9940708f116fe90b861a80b30164678440583fa04e4470405980b216fc4e28c8f19fe151c20249c593362ab22dfc5bf191e01643ab86d323a6341467f8beb0cde151c0068af48b7f016437785630f260e943ab86d3191e33048e98beb22b22e3a2ccc15b19ed1576a4e8540880b33dc4718aa080b3016468742db8cf648a202ccd05191e003467880590ac633fc7648cf70a8e30e436f84c706a61014ad885bf05b5101636f94930df1016602c8cf11a0a323c0068c39080a33fc76485472ae219a43358d0b24521b04a7f4405938630e41a9875b138a1f8c67c8d031a1216642d284bf2bda4d2420286c70ea62facaa894ff0cfa063cae28d0a80b333c402c856319ee131c36f87cd19fe151c7648f230df10166acd87cd19e2323c682855d19fe151c764800d29c219a43358d0b08d653fc4e984c500b234226c9c3d905520cb4171455d997a330461c89cd238622bc40c894f237a063c15495510a6a131468585a70ab934360068a028b33158c3ac852f0b31341e33e8a6e9a07270c37984352bd933f633d8ddc955b270c377856314523dc43f183c32bda130490d8aad11d6527267cc9c30d7a1b042b1963f0fc64d243c94cf584a216941a7905d1c990b3616695f506461d3a675c2a90cc133a609e8aa0997f1d5c36991d2997b140467b4c918cf6) (q (ReplayFast.packedGroup 6 0x389c0374efd8a6242625f8c5491405275e53b8c21188e04f47b3497594c622645f841d992ea076455849bf937e25e213ec2470e3e1b843128f311dfa09f43368ee913ae2f726d7cd3f1b5e2ac27f4c6e112d13f960b7953d263a55a27f1d04702de4c74a3481e51fb23b2c0be90b4818f031c66349d7874e275a5a1cb21040a2d0a5a2d3f516a1248e5a2898715991f6e1df89228d6f24a435b440b81d61f6a015c02b0815272e36489ca9a8b1d8492d4cbb89ca3512264c091197509c624a827082271b940894121824213227f0c05b257d01f6055807c84fb151c13e4ccd8eba3332769c0971da515660ed85588ecb18dc3b241578dc2055a207c32d081d102e00e840a802f076c00b40c191ee03027efc50b2c913f6e8ed951a9e1b1c847864fd18ce240c2768d1db1da114468ed85109f9f0e9c5ed4821869e20827e0ca7302722c224b0c6c712c13efe064918493971b3c4e595509f7b57d430a4fb198c2151c6234efd998e311c69c8bf31dfa32527d5c173208d359e69985471acd3ea605581ca9f2b3e546b04fa79882151c62d4bc995e215245e44fa187661c3a6e1c3c7078a370a5f4c21917d24ed27cccac30a9228fa7cac54916893e46588854919413e2e39682fa9f0b068493d40c7818e333a7bfd62517493df60b7930103ca0fe25b6c6e116d93dee7bd8c6a8a8b1bcc2a24f7b9a5e2b3c0638d509eeb31842898c4695b32d344c38ad89ed3316c2a48b089ecb50cc1fd4c27984e2dd27b1cc6b0c5a2dd27b0c1252b513bfe62a850f14ed38fe2838ba49937127c25084ba98eb30b451f4c6998d22cd42a48d2698d3151c2a58b4298bf1b7c3708c4e984f189c63949e5992a27941d48c2698bb0d3c610474383da1d0a523c6cf0d923a0c5234c518dc21b746334c2b834630ac2a086cf251530ae0d1854297a72f4c61546178d86185a315c6dd0c55310e62e85131885311663a8e3e9797317c2a38c44972b3bfc61f85491605078624c81e095cf2b9c5e5866b17992b9e336866f18d129fe64d850f14fd28565738a15172918ae36f86e118a11896315862492cb067472681c907420714054859507d640944b24f598a9604fc8354cbd8dae47b2470c6f711c1262e4c58aa08c5718ac65e86f70836238232ac6552a29272e2b189cb0f252e1620d8bb48c5732f420d862b17093d5e08282fc9e9f4284750844f22d93cfe8b7844f1d453be6a5288d09a471b6c39b4cbd998616b465e8d2319e2330c2d68cbd0c3a348c2d69607049230e477c8fca9a471874b0382490c62348c7e58b74997b32f46788cbd0c622e72782c6d50cee4fd265ecf051e7e32f2782ccc31e7e30e45f58f051e9709347e54f3f8a2e18c46618f058c3a2dd47828fca9e63091c6b68cd518c2300c77e8ca29e571d6ca784f23849a2e3a782c2491e093c6e36a8f0b8cee47b2782c67720553c06401880f24812b9e2a5854715cd3bfe2a590609dfb0aac4b94ef58dc20d3c09e851b1de136be4bc919502e236ba779d25d01bd3bbe29185171555013e027805303953bae2d695af080e4582774cad90cda29926a2c1291905348e28b8b9c9a2f2eb42a38b9c8c4b18945c786271a111896318862517712e86a47859e972715942cf45018a022e4c2838d168a03144c2808d450c4e2e8268bcd230c4e2e525c9cd170c4e2e4a76dcb1d03fa080c5624e558d9a3952737c0210c3a373e20b8dce9cab48b42ed4e3f9586144c5554c258e423092122c2450cc5195626686549bd7033c92c4da38dae13343684d079a0e00d2686d48711a1184e203915c8adf15bc0f785428b6b185430984a90b692dbe17d8b6f05f9341e02a84e8994f2a1c9674c81a62654d499e4c3b895a34aa0dac1b50739309638f8ca691c31f3461c805911c222bc4028d05069e0d841288b8e971b0e048c2460f8c1e239a59bd36b237929b605a81c69223056c1a983b3122224221c6c3b323964bd41c6889a9413056ca6a491190222444829438d8a9a0e324edc8331db524462a68819071b0e340c7869a908b1d8498a46a5843224fc352884491c31bec98c86e1187516fe6d18d0488071a3c34880e6867316fc19c8c24807b00f420143398b7e0ce464044a38d1e405425194b28b7f276c1d38a09187516ae2df94b28b370bf411d8b6e8597569c165443d8a924c9212bc67d05564ffa02ccc3904ae2cb4550805919fe0b5e67b82b383fe142415940599a0a10f402c82d711c22a8461c86ef0a4e577c737861d171e4fc42d5859b1a15238616b825700b21b5c68289111a1e2cb42a48cff0fc20b6c4708beb09f640ec61c45ab99ee0e941df8c8f0e1e204440c838d031e16aa488c43d04ae343c5968aa11222262e2878cf68fd757dc3a7443d85ae1d6c5c6805885af0b5c8cb843d05ae095c3f582211a0a2cb46878b3719fe2a842908a6d1b4636ac52595dd0c7242d23f5c257087a0b5c3ac87eb0ac6254a21ec2d704ae0164006898b191e341467f8aa1165a15241a8813924ca1334a8a843d1b55262e16b805911c31d6426695152aa2158c7cc42d7998201644c58757171a149c12b84fb001a238459b82d719fd2e3633492849317262c2984a6d99fe152468787cd1a19262e4708d0500b21d646878cf7154247240fe88af1172223c41983db074a158c2668aad29d61d4c6838d0a91f31bcc2cb48e184ae) (ReplayFast.packedGroup 6 0x23a64748ada93b3362c3358d82931f27c44ec898f1cc93c3e2988f0e945328a434f4f659eca016281ccca319aa49c46304f45818a3d12818c6650cbe1a54abe500fa2b6403a531c287235a298a659c7210e3e32ca133d1dd04ce1d3a817d3012b221d42815c56d22993d460bb8f509f0723b47c14c438b460b12556c4ad0c09253e654866f17b91b764a78fbd237918d636e86e11885162e2b1858b155a18d47984ca18a8e328280acca30a8e3252804c54d29d5156608e85589f7b0aa40c785349e9f105c01a424594760344809824495ef2bdc7de42838506039a1e8c39b14d60f42211c42302e62662239c8ff0b0a11cc29e4945a012305a46fc9451e9e3842357c52711be1aba569c9b52c422b4a4c9c5b3132655f43324fad834211be269846f0a8538260728fac92e338242a389709c1334fc7048d3894a7157c529427f8b7209fc234501381a2034c351479b8dce1cdc3cd88d2858b19cca3682c50cbd281676d8a8e931f263c4ec8a0509fa27c2234c46928d9404693e853ea01b0fcc0e3500b9d4e42740bb902ca00b401453250098cde360a802c66f159d400e17c83010cea182a192c9e706493fbe33983249f9f190c3e6853286f30de48104fbf88d25122228c45112593eae9ca8a7a9ecb18e456545338a663efa765cfd91f563b2a7afc31b1d0525164a2817d02ee3d7a255c4ab1e293d3ea508e2e9e2f3afc7b24dd39c5e0dac73b4d4b9a964612509ca131ba53c3e2f1918496c355ac21c85ee8ca72d8473445e38bc6194a71bccfd0c8537be71b8d0a957f1d7c6f745e3a2662afa0bdd10b02f6401a2efc5df0bc2178c8ba45dfa20a177c8884dd3a2de42cc7514b61a20a11248844325801e1982162c3250589220e4418a4896bf2d7cb088e5f052a43425afd0fd1ba643025adce5f21d211248724ae180aa1082441cb5f16c22b844418b5a9c8b3c3c14a8e449e1f3e6c0b9900c9dff436422490da9dfb03ac0798f0e9373175c4dc4cf3a1763c8416a90f488a333cc14a845099e744a4679914a9dc73b8c73884451cd93b8e2268453222d3a7e739911908924472748c62b29c11ff606880e1043d1f7607a8307066a1ff43c187dd288d39f601d80390001352eaf08ea695973d3c73e4abf9596147c2828abe95972b2c2868d4a9427284c75084451d39284e2268a129cfb3a9c8c0844922e5220e2a5813b110626d271bce371a2135f607292f09aab07d49d180c498e32b4c638815b1aa9353691393d8973f0ff41fc93b1063a525a5a2ce4f1d22392a285c5230a162ae2575cdb300a12b760fb8c910632182a56cc1f705c601bc11b8a871da922ee92a88bb24552a46625854b16192a262a58b0894c70ca43a74a4dac122932529d075188129166da86fa94872bac09f8b9a8f7b1ef437d46b58136025cae144df8d6a137a4ebc0451cd126fe7a6864726fd25d609b82491fed17ae2d4867f0bd5248e20f803492072fd489d8b9e91df03446a6460f8dee1902228ce9f1d52192473e43ab808a5204180415f8756057c1b943df874e253c0d59628854f158c78b40c7818e3bfc063873b0dc2189437d88af100a40d2063c0c718ee031c31286e10df222bc40282a714a60f7c89d8a6287bf031c1538a9108a2290c31286e10df222bc40283df29722aba1efc6d7018e0a9c5488a5308a2189437086f9115a203c45788051fde09f41d6892315ba19e49fa86250dc21be445788050dee0e0c06382a71522294c228827d124619e480d8249117220cc477822107bd114631286e10df222e441988af100a3b8a153c2a7018e189437086f9115e201456c42a788a20a9c31286e10df222e441988ad101e22bc40c8805018e2264481860f12ea44ec5cd4903a03618944818fef22763f3a481cb611baa2dfa307c6250dc21be4457880512f204dc228860f048d114631286e10df222bc40282a7117220cc77142a7818e338213ec2512035031e0638a7704fa031c617862516ea2f3c37f88b9106622d43f38333267e0934153817d08a109f631289bf04fa031c37f88b9106622dc3db8b0b16ea07f4481813908a20a6c0c6427d937e031c312827d0dfe22dc3db8b7513ae311c0d0813d016a31540e381f91afa063213ec41b0c4a031c5ba827d18d526fe0638c2e84fb169c335825102a9031e13e80c71512189437086f9115e2014522841b29722ac213ec0c7137e189437086f9115e201413e898722762be20dbc9ff036e24da4dfc0c71512189477e86e10df222bc40289bf04fa19e436a88ad101e261c7f783ad16893bf637b83830dc21be44578805137e088477e8ffd83fa2d0a13ec98715d9031e06386250dc21be4457880514aa09f489d8a6484fb1b8437c88b9106622bc402827c9fdf1b8480d8777051e477a13ecee31525031e7f786250dc21be44578805018e09f26d7c33317f509f644c8b9d22762fca063c0c704fa3fbc54486d50cf24fd431286e10df222b440788af100a22646d740c79fde031a7fbd5331fe707dc6cb8c9084fb3fbc31286e10df222e441988af100a031c771827c9fdf106c544ca891fde3fc63128acf0dc21be44578805130e2d1a7f7ca89159e189454486f7070635440ad86431fca40b2544c6251fd128e60458045010e4d5a22eca3908ba2a227b3c289003a48d21efc3df065a0a3c17d956b20f93cc636387929c4f)))) (q (q (ReplayFast.packedGroup 6 0xaf413d80b3015a11a404b8dd70a2229ac6e1869308ca198a0fdcfe70182031c2c586a7120a2f220aac0c1018e1c9c0aa8c2e832327345858c5d20ce58c20aacb0b0b1611ac63089cd18aa1fa41018507188e402443a41218182031c090815503221fec12481b30ee9064609081550dc2030437d88ad101e0d3caaa8fe7117220cc8e588af100a031c3fd827d049206cc0c88be112de255c6048f3b0402246a0d9c2bd023e09ec23480970166375c2888e091da506467f38af882ab31f406081211fce2c2c61780c7263222bc45c880510662f3c833836306ce0d3412486a8824303040638155059e06cc370834f0ff627b437d8251115e22b445c88192396203c419851b02420f7c65c86e12aaa302479d891b12ae490407c8307093207ec4d292e682431b8437d88af115a203c4f687fb049609546448ce5103223f43908805130e0d3c37086450766413c9bf889f23be0dcc2d182b10322228c09087ec8a37030437086fb117220cc45788190ff60944063864512962c841ed83d901f22cdc58941b3948a06cc5858c2115f631f20d9c0c1185d055606080c702aa1bec45788b910fa201440c88331fce2a5428d8be107b627b47f385bd0dba253c57981b30b861aca28dcbd115e22f1445d8bc282b30b0c28841558db61b840ac40bf899a02fa060cc29018215fc33581550dae1b7c28d867b2452208c3708c65161a1524353482392d215fa36fc1550dae4d0c28d455f8dbe1b8442d8bc68a3715fc7f4857f1fce16f451280591fbe2f1a0aac57f0a3605542d3866b0e3e208c3708e01142a157a411c66b0e3e1bdc61f8a4d160505567f485a70cd61c7c5ca906d160e144c52181548a37208c3f0857f0182146c58685a70dc219ac2de8aef23b1146e0608fe90a3529365268bf0904715fc4118fe90cd61c7c53c960916d529e62a5906c8a372a4428d48238afe3fa457e83511046290e1288ae28aff030453c857f0dae19ec9148c7d0ff609445df457f94f215fc63b86e10ff63f241288a428aff15fc3ad88f3139a41aa2bfc0c116c215fc6ba8d3f0fd22d422bfc67b0afe47b436186bf0d212d860608d3f1b6a2d4409f8ec091e70efc4794a799fce2f3c9c087fa8b8713342359647005e310c2e14a3b9fce3052512c0c10eeb05643ba87fa90b7094c337885a8a37312c1a5851b14f105667f38bd081834c644578a3b144a19ec3358805018235fc36b91ed16c2427c0ac4b6196c231826bfd319147622bc335871d1afe31a444b4d7f944a19ec6d391ec818328ec33580c11c0d2d862a48d989477030498c88af100a31dc13e8bba944b35fc98c88af100a4172482c46b018630dc36587868d230af4a6f8bdf2a862392060c673263222b48e588af1032201436d846b01821a4426694eb2aa615340c7926b144a0e9433e94830cc60aa4a6e8c2104fa2e02348c0c10d224c6445788051476241413e8a14920b28ec2359319115e21644028f750d96030c82791c5120a2d827bad319115a472c45788190db6554ca7f818f0a9a227c9358a25074a19f4a418ca316261fa464a4a3b972a2c2c6238f750695030634880c10b663f1c266905081831a443399319115e21f43988a3b0d96168caa9905120ae030439385c281834c64456838d0b7a36644a781a50181415e7f38bcea0a341446349319115e201438e908f20d1414698c88af0e3a2e548478bce8d231a4433991ed210a369e37b8381029607646d346918d2216cc33991ed0d823f1e14094ff0cfa3f1a827d319115e20647a6937f0cfa0aa4aac46918ce61cc48f686bf14750f4615e94d90d220f4262ec35118b915562aa88ae97eb472c407811295f722bc45c87bd900a206441988ba8d53537c82b811e8d4f1ef435486a7209d2276402855b20b91ace6cc86b317ea04fc57d46b3913a1a9c35996309db71b5ca0344698b7211a2138c1df04e12e863b08ba0826b105409a476d8dca1db2090c05d0241078618b81e0906f0f5476d4659925219623c3c8370f0d3b4e0818ed294a7294c50148f3857a41444794b69869e0d445b44283927e58fc1414e078db62bb47038b4ca10b1b5c39f4d159a2a302a2acc4990ab127ee28b89faa0ff0934866474d8eb21d34a55859ea0f70da48238e5aa0f31b543975075990e067c80850738eb64a124b2cdd71c1e00d42738964a0df1bdc2d546ab870242a21a5c13f0d560d2c37c506d827e2272835c1d91d8141a65f994b915f1419e09c8a76a0c7164c84e5061a1ba3a8c14d91468a472e3c5ba8aed0a46055a760d6311f920d446104b678116041c1fe4b6192f20d8c7608c4693172d9c4c5408981e202222d5cb610b56190219ccdb7067210b45e9505fa1ae440c147913e947711ac14086052026128451d460f8c1e21b282ecaf9179e261c53250598a1241ba825d32321ad3ad659992012be514eea3f853b00dd300e9eb8c02993332645de49338196035c1a4893294cf026c04b80cb01ae3ad2474c8e914cd17be34685eea093128424f87529ba7374c759504786d239b41478e8c9933326467145ab8b5e19c4379868d0b55411692680e68d271a5434980e6a087056c623504186a6585a81ed5a705993c3e3ad83c1288929fe2908a7e96db1b7c5b64e6588d6554c2a086cb0e820a0253ec6cb0cbd1486290850714f92b6e1c18f0e93e319c41448b610b61) (q (ReplayFast.packedGroup 6 0x35dc2a38d408cb3105420e8e0e8c3f33242a38cd68c23343443345c7899a4042192c67329fe11ac19245b9857605622d1c09b012e0bf2251c4a304e90e4e9f1963f01cd0bde2108ae1133d080e4028819040500f600580c70ce6030437b85bd05ee00f405a893307260f5c3218c29183247d4a9981c7009e04944f389f30c3d0f5e235806e807b00f461483d68a3702d4a9986a9038d0f5e7f3897c807b002c37b803d070616e201ec0c10016031c01e839305ee16f40a285951db62ffa0a2c0b50a3500f617b800b01821bdc2de83830b4605142dc86f704be0e0c1a18571018e06a4470864321be45242e380831d4e0a6c4ef9063053600f41eb902d260245a22e3c41d246a2b2c90b8415239e457400145a38dee002c1c185a30b731bdc2de8643185246122d1c6f70a5d157e15d8c908ab7100c002451b8bf2072a1e9c6730906197ca3680ab11f509fe7d6827e864b2ab432f42f7801603042de82f707a63d8c899832487a70bdc8998144872702d43398ff3192207dca9981c7056e0aeca3f8125069227d424142f780161bdc2de864315b50ac615882f6864b3f2c4ba85e885ef1484365851a856319cc11bc23723c2148211bc1a11cc905665438658801730a400541458c5a16f47b1903b16c50486363963e80e315ac9f6400b85ee1b5c038867b23da030417b86d700e20b6c33d80b5024222bc43e800b041e085420a841d23660514a03948f05c607dc15b824901ce171c49084650b46128432f414590fa26d440c80c105ee1b5c038867b016a05140e4818f291e0b8c0fb82a9046e537401a819d1961051609b814302b200d2005c0c105ee1b5c03882db024222bc43e80b51fba54cc0a281c7026e050ca9e841509ca26d401a868b02b2279c15d8b1b05c6550c648946d094e18448fb83ef23fe08e429c85f1244a002a0acc805297e0944915824919220ae45bf4071818201c410c82b105ee1b5c192847900f6132c8ed83930b7210740ac43938432146a192c0c100e2086415882f70dae16f41c9940707e21bdc29891331b0101c637b80710ec20bdc06086d70c360ac41e9407181820bdc0a28fdd00e20c9423c841502b105160a2899e864b0bdc06086f70b7a0c94339827f0ab6072c2af85b308ee000c332915d122e1a9c3638d9e8d4f1bdca63455f8182156c0e2899f03960ac417b86d7064a19cc7ee86f70dea11dc2af84cd1b29157e0cf89e68ab70c9433982f701823f7436b8143028a279c2ad84e508d603346ca455b864a0bdc0608fdd028a050c4f386d70562133437b86f50ce611ac6ca4393824222bc456887d239626d42ad8c0117b62fe45e688a7147501c617b80c100e202fc23c407180e20ac417b80c11fba1bdc6be92911aaa39e43eb843d064b1bdc17b8e79056236d439e86f9115e21f409b89b50d6501c617b80c11fba0ac437b86f500e211e403d83bb0726267c0e2930b033a0c921c9c6d7028605144f38fef05860e4c4e287c280e30ac46be8d5500e250946ec407181820e941588db50e7a1be436f85bd182201c2158c2f7018241cc77386a70562030417b855f0dc61bcc17b80c10dae1d6c30d82b10d4e157c3718edb0e7a1bfc457887d20e619a437b85bd2c4226d456991f90a6231c47f146e38dae1d6c76d861b0e7a1bfc457888f0dee1d3c33e8e79099a04dc0dd86b314de150a353c0c10562085417b86d70eb6186c0508ebf0d2e0bdc36b80c10eb63b6c30d82b10e7a0f8c37b85bd0c7f14c431f42b185621bdc35342b181820bdc3ad8edb0dae186c839873d0dc60f0405086690dee0e041fe83450156072c26681370286051415888f9069a09445b68ef08e7b1bdc53f8f77153a23a2371c2f70dae030437f88af10fa41cc3ad861b074a19a4b1086df915e2064402855b04062f6232ac67b296a1d6c92491d5016a071c36f865507f51b7e140874b29fd1ab63ad83bf0dc61ab48c88c3b0e9d0646171819103ed1ace2ad89e917b51a5e2b5869712d51aa60928c828d4f1d6c9a346559be21d443a781ef063e2c0429c84828b831bdc2e04121a6321bfc37d86e10241187e17181f7046e53122e1c1f503da329a17bc6f705ee17062de83811f9d15fe0558ae10395155623288e48a4311ac6bd451b88d60a0487f8c2b0e7910f6339846b05020f7c201860487bf11ac0cd854085ef0bdc060843d0ac60f7a21ec7610ce62bd21efc93f04321d8447587e31a0612fc78b42f78dee16f417b87610c860f7c8e942f78b7a0bdc47085171fce2fca1efc3811b990bde06082190ec21bdc1ef886505ed0f7e06087610dee19cca0391e107a61e1c3618d1887a71d8410c82f787022e7a166c1f507a60c8c19595588563155437f4255806637da125c2191cfd080e91588d5296105660ac8e4c83f70bdc99d4191846e0b320aac46b0ca90486632850718b102fe47b80be818330a406080c7024206440aa87fb0492080437086fb113a22ba0c8c1550dc21bec45b8877115e20643fd89ed0322048406080c70ce6162c23589d303f6080c1ef8ca3193e32b421e85070c3d080e644895119a907ee063858b103209441a786e10e46170445184c529fe554c2a6818f20722e1c1ef852119dd06460aa86e10182031c32286fb1fce1fec4578251049620643708b21162646f41d3962925de1dda0aac121032205540fd42018ce6) (ReplayFast.packedGroup 6 0x34687867723da33fc20d8cf119d234a2151c00d1a1e4c6445788b9106622b44078805171e545c61c413b854604ec20d8d0486e33c4c91542a3987233c409f800d1a1e1cec2f4425d8b5e107c15e947b01863efc2888dd728de1a441e8413b835200340608d0e801b097467f8aa1001a33041028370801b04ec1518d11030e3414369875f001a2cb430d8c8f0d5e200c1c68c38801b33f4550813904ba33fc2a481871a0a00345f585bf1fa904ee55082a31a22097467f859919e20f5c596813b126233da1ebccf104ba33fc55087331982081428a85470b32061c682800d270a160c6d585bf09620f5a399c25d19fe151c55081871a0a1b4c006875f2a56186c6d5813d2b6e323a357c18710f634121b8c2a31a22097467f859906e20f6a12ec25d165a30e41a785991542261c401880f121233da12ec6d3030e34143ae861b191e33dc61c83530b32061c6828b8f1542097413e4599830e34141518d110da630e41d683b31982323c3af861b0d5e342c0c38d05187216645f5834f165a30f409c8aa08d5f0a8c6888c39075a54ac66045998b322cb41518d1118720eb46608b8f030e3414128875f001a1abc6d58b170d1633c2357c2a31a2230e41d682ed198116661518d1118720e941d98c8f153e061c68282a31a2230e45c7827d1012220412883b3191e0af44ac8d0a830f061c55043758de2229a1b8c82923961ce467b4187830e33fc1ba8c8f0546344461c83710b320eb4660875f14fd16661a782a31a22282467b437198720a8c688818719fe33c49218cf685af1b9c1b88d711135061e3ae841b19e20b5c67b82a31a2230e4281813d069e056ca9b87b51022061c484919503f20e941fc8cc086eb0b5c1518d1106a20dd43ae8c3919ee0ecc4848811100a54dc4bc8cf1026e1aba1baccff06a20a8c6888c3919ee0ca61d98a0885af33dc16b8d090546344461c86e71542056c1948beb171e0d3c1398d0122750ca661c8aa102b60b5c68482a31a221b9c1a7832906ea09cc5c743298cf20b5c1518d1118721b4c3bd88d7065237bc4338f3b19fe47b4660432985da0dea16bcc390de218dc2d682d710da295c67b8eeb04d22a845f58d0b05463444373834f02b60dd44088805103254dc4c380df19e22cb464795df048d0b5e16b8679117e16b431b86f122c222540728329244a3a5a16bc6f10c6e16b43b2840711464582151c05918720d3c5c78aa10e662fac89d8803101e0a8c5458d0885470a8c6608599191e1bbc61c80590e662a843ab83bf0e9e3c3c346888b0fc2068467f82d716591cce3ab86d312810a8e61c8059154a2fac399861d0c6e34245c7827305451cce5c7893b09f62a945f58a9d19e230e4548913b19fe202c3998cf6954b1b4c3ab894100b12a761ea8a9c854744ec19982a2953b30e42cc8c8f0eae016455091970a4e33fc53fccf705662cb49428e330ce2091a44cc80510b229fa2cccc3900b22a7431b8d09171e1d5c55086eb04e60d4402c88991006203c2cc4a9d971e0d441c386ef0eae01643698c3915422264401880f19ee1bb4484815b074a0dd499c826904e620f4ad78d08951709cc37585998b320dd244cc899151633c2548c3d518721bbc02c913b049a0ccc66688090c3a18dc3f391bb1a112a2e8898e3317d529fe1b186b92111218e199886291472254072942e90c7093443193eb22251b7e4518cd889a32d6c72e8453088a396a267c6df159d009e26786c70d9618dc8b084d10d9e1b5c389872d004e55b212cc25b04b200d253cce7d00f10a8674d9103053245a214bca7905423af414b8e6c85430a8414a911a94f3455c746829921f1173e2e788c8866b03e416c93d103fa0cd241bcb1d106e07fc6684a6f851e3a2a535cb4303fe3ff466a4a658e5a0d0c99a8dcb05fd295e31b9606949b2e5c5f74a49848e0b22522c097013a120a479c75b11e5287e624854718c51486a8286cd0185098e02b826287a719cc235852121fe30ac36086cb23e60f4a41eca1f244903be077883c9487052c7b94a3b8f5220e4279849516ae10aa4baca3b1486295a1b4c97506d22914147904709de386a522ce5b09de38621b4c36905360a54b0d49b383ce07a47b847ef9eba37fc4d987ef02fe385a4d9cdff136637e2521c33314c928ee1998a9292eb25d42778ff91c86387a514ca8b156d227615b82fe881b1034826889c944b3e8c7428173202d28565d28daf199d1c9639292171bd127d6045923501a252da4f9c0e5271126ee75889bb030205d471149e98116020c083957493cf17cc070933093bf243c4ef89e702ea060470f82971c35279e7228e73052e3a4a4efcecb02ea060471749c5a5620e72142c9c5050a18bc6bc49c5850a2ee24cfd02527b125f618e892e92eb411c86749718faa553449749519ef239240b98fea929f50bc8b7494b954a2b5c2168ac09267072c0e481e32ac123b625086a291d312b495548bba20a125488648a78c6e1c52451cbb50666302a44ec4a90b3d21f6514903290eb36e418047758eea0fe2432d379006a096c6e7485b9df21cda411c67123d90bc633e82f112e11fb616a912a8faf235c39c41958a9206523c3cd730eef151c69e4775a7320fda39ec1fb20051bd666a8547198d1b8e12993808003000447682d91f3d1b7e129825114911ace39683fc8d531584231855c8d4f))) (q (ReplayFast.packedGroup 6 0x1abc89d81c326fe2ec42a3890287170bc41668a270cfa0cdc005827f1f4e14ec6b342cd866e1894066838b179624d47e5824d05990e2e13f8c69019a0b3c3578337202a244c7d88ef326310d4e19b800b29e2182a13fc2f118d2033416786af066e1c9c795827f0c4a028400583f11f4e14b4370835305563adc3ad86971e1e2064447838b072215b40c7904484ff1d6c795827f0ce611ac21e8e812492478432f86651b5223ea178c2f11a2d14ee63480cd059e1abc1f883b3066e348c29d88d10a5a206406f42f185e20cdcb21860a85e331a406682cf0d5e40547958913066e03341788d690c4e4c64457880522250bc6795891305e20cdc2a38b890abf160468d4337866e497c3c34337866e182a296cd610a8e34b219bc3371bba1e1a21ec2150afd0cde06682cf18d21abc339901503220334190c35114a10b365d585471735070e5be854716f5064669c85471ad90336601867b18d20cdc0c8846b056201bc190891d0a5a128406686c10e561afca7f8da917ca0b3469540cd88d601bc1588321123a14b425086b70cf61cbc2af80bd0c0a0aec06681c306b63b5a0e1c67b08d62f9403780b503ee070c8068b2b0879157e36686c50b76196c76b8c908a5b02d435b846b0cf60a0458d86630d961b3435f86c5056e554c2af8ed720050c8633d865505b652d410a820f0d7e1a4c1404191980619ec19b8c6906420b6c3ad94b50d821b0c35e807120561ab4764819086430cdc6348c03005a1c041908d6700161a9a190c91d0e020cdc190800b0f0d132e0c98dad00dd0c8619b8c69180600b438087651f4e189436d8c450df222bc456881923961ccc1f881a114da31a4601950f03420cdc10a93510642153444d83a5073e29a415a819287e332846494321866e31a41078215180619ec380853f0a821b048f084630a5a523c26583f101ce381419082e28e6719ec1d988cd0a9a4dfc44f82a9031e0b8c536853f0d82523a380cc0319fa0cda30fc1c905523db22dfc1a1057a16fa19bc3370e021ddc30f470198061d9c39396091a2d187e19b8c030ece00f4634861f143e1c0450f861f0ece1ccc63482b10342543c6b78a6d026e20040fc8979049220140fb882b1e811d9e63481650c151d9669885471ac91cce31287868e031c0438cc3a70b311c0664b854719490cde19b8c028d6f067c26a95528d5f0ac4123433798d232fc48e8337197e1aba19bc165034229b47f989c504aa0cdc6eb45b98cea0c04a0680af0b711abe63486f5202a1abc2a385151ae91abe28a8d3e8c1734bc2a38d628ab707dc3b382e28a771b9c1d9873711a220649bf8fbd113d146e2d780bd057627e420f8c8688cb1bc429743b98de21c4a1d8c86b152e04e4592439395ca04e4527425b9f1e38441488f9c847b29ac46d4225906e28120b2c6d523a60894a998a6d024a026412d82252a6629b40928099072607dc18c822514da54cc092816508ca00b436a81a10a76182a0b2c2252a6629b40928465013200b405a86d50d8e1b2420f851b0ab607dc6e783190e02520420b8035057208f40cd855f0a72487c32088f90be20ee4063816b18fe0df463d904b0762459c59f8f3320423a6c0b291028abf01bc595853c8ab70894a998a6d024a02641c9451b844a54cc53681250132096e1c98c90844b096c1128465037604a4aa94465882e107cb1e82590abe00d212dc417016a0724112963d033e1192112c417044a19e436a91f5016a19e42418225083e291412d84a5005a27cc56c425b842e084433c86d50e5e163c54386b704b237b2112c02d016a1b5440a825b27e6105c20f851b26f22194643819f150e40ac0e487450be6089409388ef05c5096e20b881504b6119228dc02d0bae3fca232c02d04b23fca12dc02d204a4f4c543402d805a175c12d4393882e096212dc1f70836146c33c86d5291d00b61c9802d016a19e49bc841710ca096c00d841b1bce41e472683eb0a350e4e04e80cb01b224fc1c9425b882e219412d9533024a29b212dc20f016a105c4328be904b64de436a82db20e90e4e261806e805b1b5416d80b50cf216bca03963d0726106cb03802d2676523c10a820f05c60adc0738465124223b44a34393883e58f41c9953314da04942eb8c9105763d3a1c9c6790daa523c2eb81f6805b58f42d780b50cf21b5420b841b2c0e4ceca478215041e0b8c1c9855b005a48c22dfcda1120d16662cc81372456200c40292f51056364ca1e4599816a54cc0e481f9138114561d480b50a2a20ac402881924563cd4a584515a3264cf40fc832d14da07dc0c788a489bf217c26f44038daa208a1c9c88708050da61b48b5e85fb162c2b1867b0eb21b0435e853f143a1d440f6832b072613040568ae91df6043417e44238c86336a210c4e30841000621180011f05144600e947287af3b8c74f43d198f6002c635438d842a039a004c00903950a8e8758bb7049a303209dc1f51b8d01663788718801b00346878625001a343c1e88c8f00b20924989880d1172566c37d405987a2323c00682a31a220e34660805902762cb4687851107ae106c7828cf119fe4714a6886ff026e276c45c4511a626203445c89cd0df50f5e7918bea87a30e341518d1100b204ec596800d1a1e3c1415880c6871b0a8c6888f2b00b10a8e0068d0f11c2003468782a319824c6445788590daa) (q (ReplayFast.packedGroup 6 0x161c4c6812914da054401a40ef805a06a404f80871cd203bc83e81bb2212060408586530e5a1f7a0ddc1bb20b603bc83e80871cd200b46df81db0bca442a0edc09901d606a42b88017014e10ec882844d104a1e043c292e90fa208244f081d3221a440c24f879f165e43d420590f6837703bc04f818f038d042e2cf94430ca503be04381a9005a06ec108821920b6042c00b81d701de16342c9910d22162c543d587bb2b9903be73480eb00b6023c88481e503b6122424380ef2209079673480eb0f16559a0edc1d7002e1ea43dc8879256a558c18183af070e0f24881401183a2117c27780110f95058e41280eb28e1004641c87a9086200440b1418181f6005c412878125d2559a0bdc34f1e0225e2016c17b005a180c885417b805a14aa094c129024e101c6df838a82a31e143c880f300b6024400b80a7217600ac427824102663c8487b911108fa11dc1a2849306061e72016c017005a4424273910b02f62a6c0a89105080e00b488484e7221615cca20910c82f7029c22993631cd10546273910b005a4424082c4450019029627584ef221a4d748034039889a00e2042c08b1cd100e6b1a8824805b135c053802d20fa139c885808308e239a4883803923ce441201cc017014e11341ff83a324064432016c471240a139429e401783b641f41328e690802076c83e80a7002e44242c9802d130a087a016c1db20fa005c8848593020a3c841328e69007203ac05381a9133e130c0728485093a126c2509105220e444405283ff0f1e1e2c96c8835010a11848878645125a29240168e36823b10ec8824105820a275a00bc017008a39a400b810583b641f40538dbf020a3e4c0b98180820b070424091ef03ca2c8c0bd40179e42076c83e801703c6416c8988411200e39a40bd81731f26139c08e81e72206041406a833500ba03c40a581a9041e27dc6cb90f4802f104480381db20fa005c885817b02ea39a49768f92802f0414208900700ba3c8407881db20fa029c6df91311cd205cc7c9805528c2440c0a8821d0be6399c0d485890b2a416c397910d023a122c00b89f7220e43d4204865706320ba45fe82c882a3076c83e81050822401c8988e6902e63e4ca3084e700aa0fcc0b0815087e704140ed907d07e610448038dbf014e44c473481731f26518488181dd00ba3c84078821f035206ec397905b023a14b4886848b002e27dc88390f50cae0c641748a488a5b03c404780a72886441424489f721ea23ec88883170fb2559a208c1db27ca41f2082c1db20fa029c0458e690802076c83e810503034f948034105820a06a479080a7011639a401c90f701e2076c83e81731f2601540dd905b03ae06048878a5908aa3bdc3c092e927a2102c05190bb21ea0b3c9a6418189ce3c840c08e6900b643dc0478133131a444485d8e2d1a6906067348f210962441432981810bee18f420485dd0822441a0c0d0f71e42175c2ea90bb1c5a0c044e14105814e022c7348105221605ec0c08f93024656a2082c0a7011639a4082845980ea0032082c1db20fa029c9ee910d09161164887808b1cd2016c87b8f2101e2023c258852d0ca604cc888830b0a7615c408287728a77087c11081cd07aa334a296c03901e24dbc77b4459814e022c734843d88aa0032200d10b02f606049a88f92871717f421f418d8f6a063219ac48d0916444473a910c860b029c8ff41db83b60b7e1328e6884ff01147904265814e022a0edc06b03f205f47c9931d0ae904160ed81048387121c88340a7814e0032085d351200d04160ef82f081df485c88340a7a736029c8988652814f03a46df8111020a043c08590f71e4241f4734808f0072016c0e1911104fe029c120807912ce42ec16f83f1109a46fc077910504ca116497490f508e20c14883848f0f3103be0e19111022243dc0858e69020a3c8413f80a712ce04cc42640a7838644440858e69021e41f40828f21022243dc07487810f064ba400682df066a3e4c053843b1cd2016c01c91051176113c02a80ef221e43d41c5840121750e2e2eb838b0d39029e7348039288644142278055221e100405390bb059e0b4c2eb869d21e90fc622b844d221e04cc88242df83aa0b7c886910b072311341a9d44322090cde6f18401059e0b4c85d865d21e90cd63c092e912d90b7e0ea81d3221a21c4881427f821639a4087907d019e09fa0e1c11121ee0c2c0858e6900b604147908039011e043c83e80e90876441424b81c322161134418877f066e21e20e1c43b220a125c08890f70616042c734805b020a3c8401c808f021e41f407480cf06a627bc3cc878325d20cd41328fe11546070c2ba4265807221342eb82df04ca0e2e16780a6866b023c734805b10f21fe43cc92e9007243dc71690bb066a3f821a9c10f20fa0cde0e781d105e3416ca9e900685bf17dc4b68f9284ff15d40be81c3a5523e4a0c8c5b1278d033606681c30321033663480cd059e070c1239014838703341678c690d5e070c13f9014838703341678c690d5e3ec40e190150dea182c36e881b24a24072166c6d31dc909fe68b85af03860334393824d222620243fa80bd05520b7c19986f48323345c0c881c3019a218c37a41c384fe0bc463480cd059e1abc19b86f706a61cb4166846b0d6e16cc3328993055236d41c58e6f01921be4457880510323ec463480cd059e) (ReplayFast.packedGroup 6 0x184004907d012a005c329844d221609b4888804d221a077c21580150f561ecc11488491086118421b8645125a1a0496480f501d643dc79082e723310136004920520f900b67349007220a002483e84f3221a00b49028652805b001c7c9803b013e441c882848f002e00b488480f726de01e2016d105013e441c00b847d108e3c8442587831049004641f884324421e2405c9214801300240528f210022016c4eb401180220024884857701f6027c883849103aa02543b9804d00ce184c888830b005a43da033c009014a3c8403380450ca5019e3c18009221203ec0038f93002e099489c8e68809b002400891090aee03ec04f910710a64832016c3030012029479080a71b7e0c5c188910321ea0b9c24083e9068d002600881d5000e3e4c00b802d0012401c03394530f5a48843e7878500da0c0c05d820707aa020c734804d154501b60088009200e019c0038f93022e027c883849103aa025400b92c909ea03cc87b94811cd1019e279811c801310ec882808300ce416c0fc8009013e441c0418e6901e6016c008849103aa02543cc806b9092211a004c12b03d6026400380a70606039c250911106160c5c18890f7220643d4004958c80cf39a407980071f26016c016809f220e004424881d5012a005c58f80670f7e1ee43ce87cb0606081c1ea804d866251fc87b402d800e3e4c0d8847d1e41004604f9107221a00442478352802301b48868011005a01dc884402d80d64444036910b00220fc4042401180d64444077910303a601b4885910d013e441c04a80071f26029c0088e69007603cc41881230f021e1418792e90fa223ec026802d1e4215e4085401180d644440779103221a029c6df80f101da0224184830f21ee23ec3cb80071f2644340359111014e03bc88180f101da022418788fb03de416c0d581f3200e01b48858017221215e4008835281db44340308352811301ac88880ef2206074c04f9107012a029c3cc887925d21f2c02692b71e4101360e980071f26005c0d880a5135a013410382cf21ee0f54420406b81de440c0e9806d2216027c8838095000e3e4c18b806b1e4200fc07680a501120214091c05b02450226036910b221a02241c88e68811301ac79080a5000e3e4c07680ef22060c5c0e9910d013e441c04a9443220a01843cc92e927f202244d6406b80da443403580770215048e949883080d703bc881831700da442c8869443220a0184035810b88fa4422035c09f220e025407d85792bf2215403540f181da09fa077c0ef010a03bc036910b01e2113408e40f181e6001c7c9803b221a07d405380ef093e371c87a806d221620c43c092e908fa3c840d880a308160b3c87b831d292903be036910b000e3e4c00b91090af203bc734803b199503be052827e80ef442c222835280db4434a21807700da029413f865280db4434053806c80ef001c7c9801704ca39a401d80f300f21e0497480ef08fa01da077d10d2212510c8828017000e3e4c1328e69007603cc03c878910aa027c883848f097102960038f93036200e204fc0071f26005c23b8f21242e44142389109007203c40d881af20fa416c9fb8e690ca629e43bf94a9200e28ec29c910c813b499c29f4089859e42ec16c90f7013e33cc18c80a7068901fe16c829d06161e3201cc0071f26022401c8017000e3e4c01f910922160b7c22981628073442407880071f2600fc00b91311cd2559c0b1878f0ca611543d38407221e050426b8039131a4894294807f272a33f44f94089822e0464178407f9cd242ec00b90f71c5a0db203bc96d1e41013607c93ac8073029c04584070ae244240038f93002e39a401d80f7244a121401c910f08aa426a01cd109080e485c88392250952443404a915d2222121407291cf0bba39a407b80071f2600ec02d8571002e029c6df898d03c24834881885310a21e0c97480771c5a013401c8f20809b001c7c9808912da0b3ca45907c807312045d08348805b001c7c9801703e607a40f7900720fa416c0d5845e800f03bc8858017000e441403f910908fa3c840169107025239a40528038805b01fc8848007220a03bc88580831cd21134077807f2212020c734804d08fa3c84003910500aa442c00b88250efe1e143d487d110d200b426b814f02460494803905b09de09e2016c0ef221600b42b880172b46149480384eb26a2443429c809c80ff001c03f409da0b60ed483e407fa20a03bc8858445014a33da003c055014e001c8ff8e68800f001c21d9108800f001c790801701de442c22988250f1221543c287d10f024ba4075802d0ae212dc245848d090e443488891070a72027419b905b21ee0ed419a907c800f03bc885804d002e029c891847d08ee44248838487025239a407b84530216214c42887831092576403c807f2176001c97182eb08c22964099845082530154182410b88fa4424077910b005a15c407b845300d503be273814b009b03bc790847d009902160418e68809b03bc79081c120fa06fc82d81cf035200b42b88017221203ec10487d310aa01348828489010e194c25e404d814e02140778f21038241f40df905b039e00b42b880170352442407d82090fa62154026806b88ee070c25b404d80d6101c0778f21038241f40df905b039e00b42b880170352442407d82090fa2013404b810b08aa114c887910b09ce))))) (q (q (q (ReplayFast.packedGroup 6 0x100c5da41bf869e40dc5d241b5837e06d45da41bf8cd20d020dac669001637745de41ad832e2bb41ea81bf035a2e747708bbf100e2dd20d6c1bf15da07f40da8b81035a00045df41b5838220ac0da41c195da21644bf8ba4836b2bb40fe83db074a2e942a5897f206e21841a687c9036906fe5d681bb95da2dd40cdc2b31749065e2918bbc82f32dd45768ba5130e202c42f897f2a462e720a6cba5029a2e740bc895711a6204c0ad9194829b2e940a684c70a0613e20a6c1790a9a05340fe8aed03f20eb41ea8731174a056c03b8a8706f640844c483ca82f315340a681fd15da2e944738911170105365d283ad029a2eb4284855102d3282435c84f8829b0eb41ea8731174a056c0a68179170205a42a6856520a60d347c24179a32649b43d84169829a0f5439894fd0342239c367927b073a08442e1414d974a0eb41ea8aed12362554415882d0a9a2164458881312fe47243878b9d177a2e04293869b0eba068c4a9412197ce318a088c3e30faa3904739817f02f237f40b48e1a821f1f5400341079dfe395a044c68d0de6005c04440a792ea2952035c4cd1dd9019e6c883a919c500767b0952280031d642b180010dae561ca7540018002019c29785448003019c2a28759014e158c1538e95164e266c21a86990242039c088814d0de601ac6dc81071396043c690837b0da613ec34c8ff506ea18742fd85f109a61084840801d23a638b44418a55058e00020a6c99b00ce0a9c34c812109823bea088c10d02223bea090c0670eb226cc5c9856306ee07b42a086d3173101a65a58621168d019e090858b00d23bec73f84bf029a019c34f8a1c824301a473f8efb0242053636386bd08e504862b187590ea2029c09081ed03420cea090c75900d2019c2b18751014e1d342be943b00ce01a477d85630a823b6403480670ac60f7c3a6410f964e052a080cb3109b901a678280a71336158c3ac80691ee21e4c3a986c70a7a5544a9e81e302021a4c0cb876f2bba043c31d931e821f031c63d410180d2158c3c986c70a7a547c7b88f05014e043c083837f1ec901a67828121014e158c03480d101a6085c080943b029a162c43e414d8eb2053450e8df10cf6029c036414d814e1a7c58c806c80d3079c053899b0ac60534034832b094e0f24486821c829b079c7828121014e287436395512a7608741718563014e40cc0364121814e266c09089f31361048608685630eb21e4c3a986c7063e14f4253899b0ac6337c0348f312aa1029e4cd85630eb21f8405381210432084c756855d0f261af4ac34121814e04842b18759029a1d4c3f187da829b158c3f185630242029c3ed8f7107ea3bec090831f2929029e2b187e10eb2039406980e3029a3bec24d90490942029c2ae414d81c61f8410c86a88243266c0e081bf0ac61f844cd88eb033606ec1e081211d9239840a686ef070105362b1814d133623ac0df819b03760f043ac87e10242269c7648e6113c608641c087590da62c9c39e414d8496266c2b188eb037e066c0dd83c10eb21f8409089a71d9239844f18219150e1b0436384cd0e7e20f40fd852f029a1d3417c8711003a2bda090c121193507063f082fd05b506fe3ac91d52aa106ee3ac884520923b220d7c56b094e53aa0d5c693124d06062d3940282ef12a425541638c6e0ee20a8d56b251e0bea0a7d3e526020fea099c3b1079e10b4b0e412b9c8e05c4712412980ae176a091c24d21b104761498de082173c7c79282911be503ee99b845e81ef177c55a40f59b0e2e9c2168b9081e3579c5a9825316e103be20a8d0681db152c1a540eb86023e2c05982b9006902ee2d98cea817307d425740a789761b1c14140898eb61b543468f0f1d2a1bcc04440a5856a0eec1cf409f8cee1b540b286af23da031a04ec273000d022633885ef295e245c4b095ca80c34e540304085816a187c64840798c5e592a03bd53d2b220272036c25f00da302c1c2807680db01e403686e3010a1fec5e7408580da3f9c03cc06d04be34541be8f6300ee18b481d8a550a1e3dfa03bc3430dbe41fc5da406d8686326412f82a3070a4332035cdb300cf158c50e832b0f2501863ad83451d7e271a02dc2151f5101365b4836280730a2c3798e82805b3fec72b817720e1005e3ad88dc802b1cb455486b28023033499240078022101c912915d239e002483e93e5002212a488682651cd210ec88480f7222212142ee80071f2600ec02d809f220e025400b900703be00b400a90f7061607847a98fe122061cc452c8e2d1afa4c2c2eb8057291100b61328e6901ee444404f9107012a43d449683110c66288a00ad111002212a488682651cd203dc2ee805b001241f404f9107012a00540f09102802b0394a3e4011801241f49f29105001241f405390070022005427984ef221a442c9ee81a9008a3c840418038802b027c8839105002a01ac3d54015813e441c882900707fe123c00880071f26045c030800920fa025400b80a71b7e10ac13c962d221a416c88192d12176010c00a846110961dac114822d21ea14dca9d832326160e5ca9c83e707d61d2480182ef0e5d0056053809919f2002483e809f1b7e191449685372a764c2c1cb83eb0e9240f2008d007220a027c88380071f26005c734803b005a005400894f4802b00b40038f931cd200ec8038117013e441c88283ff091e) (q (ReplayFast.packedGroup 6 0x44498e804d0ebe1b4c0778127030e134423d8f8906d24aec0f7c0d126b5061e36991cf0de217f43894079aa2a04443af94f12a5601340c381ef001a14342828ac300f22b1a0f7c187026e1d7c0888fe529e254ac898804d0d16097c00681ef1c26133a0f7cc1120023d240ad880911022b3c31785ca830f04dc3af94f12a5644c40268111030e1a2c12f95e71cbe0d9c4048881001a01d45398a750c5e4a020a3c24d04a2302a088c04d19ee08a40f7814702221d7c37887130c6e0a5413e825f04a244c46fd8213157909f6088875f0de21c4c30e81ef0da639ec62a964b1ab107be088875f0de21c4c31b8d50828f04443af86f10e2618dc6a8812302221d7c37887130c6e04dc55e861d19ee0a5402a814704fa049c65d88c7010e4c743698251297e3d1c70c8ab30fca33f46b585fd07c60fb41528bc70bea0dac0f7427d8de21b4c03a8cfd1ad616cc175422980ea2af2109c139167107c614689810faa0e6a0bfc5d70c7904fe51b8139027a2c0a097c4d1076104468e78111052a29c40978979101222244408d570dd609cc1098cf70c52286c55c813f12e227c456085eb157504fe8988a7119ee04fc0bf8dfd089a3e5a0bfc3a503e201547958147158204941d98bfd150504fe7cd841b029504be14a8111147a04dc09f9515154d044667b8d57052a01d409782df04e644c409b8cf7024604440bf828d13020a24455828b11b20bc41cd802f045203840d3816d137658046ee82fd1d7238ac13e8a251cbe38f4213811701260b440218771055d0bf609b81751bca420c70a8e1905a20e2433d8bd482ff39cc0bf81751c824f9470d42df82722c12097ccf700ea355c314829502460b7c898812f0a220a241818273160a313428f81ff05fa392c3da83ed100a366c5af43038a22052c67b8e771ce6583428f8e5108364ae2097c0750c521b4c7068e110a3e1c1c62682731bfa0a2c09787fd0fdd0b7e67b80751aae18a4181830505be2f1a182c2ed18a60c241b3880911024a04182430984a20c167298c4e860733dc03a8d570c5209cc1a7836504a20c0c3af86831aa10c0e1a78cf70c5201d41398365049a2fea17ec1ff13f90ac62ec825e852b0ac43af82950e261bc46ab429599ee1874a958a39032e377433d867704be0bac03a82fd0a3e397c128829485fb31346a3964b1a850bae5388a5d1572208455d40b9800202e2158ccfd056108c68e78230856317743af82b10d8e1c4ca78863c856333dc0918abd00ea18a417582fd05620b7a17ec4e919ee18a42ee86d3178e2fb41398519027a3f647cd87072a050bae67b8abd00ea18a409b8bfb05bf09341b388090fce0a941398c54859309cc53b42b1826e04f4175425789fe00320c3ca770a123182091c18719fa048a0c3c2df0591048e1588abf0ebe48246358bcf0bae061c8e7804d04ae048a158c2c90562013450d825120a90b961fb82e507350bc621f91e9006648fa164c2c9157e35a43af9209157e18f42eb82f11aae303c5dc800d0a0a093486e42f18ebe1a0c3af9209157e18f2164c75f0592482455f81ea85932afc69b86a5157e355c6398b4b0a9638c456a42b185620b2455f8ad5027a34da175c4e91a350ba6a408b6685930b2416fc75f157e0134139800705af1f5446c83f685930ac4153c2a7188d0ac63af87170d8e54b2153c13d14ed0a8e310800c852b09345fb4283967a152c68f427f899a11dc2a1427da03e05cc749427581b2164447442658536436212bcc73085a3152125c31f12f909064e4804c84472464750421d869e49a41d695fd051e0b5a10bd3131945085620b825484270d3c9b8897884231b8445886250df508262d2827d04a2188c7b741fb84a20d9c11184df101507d609e839283df2d7c83d844d1cd629bc72c41ed9c5a01320f5c41b0c79066e3378f0c809b2dd4026819b15d905e6026817883772dd45de814d829a06ec09b8bad1c7e17a2026c1bb026e05345d681eb17022dd452a804d1012200c4068893101e22e48f18bbd141a2e1ca958bbb03da0e941d98bbf197e3cac4978b6304ae2ed20f6ca550e1e2e920f5c1bb026e05345d6807b03d61ebc94286d3173a03347eb8bbc83d706ec09b814d175a07ac5c381ed177a0b345df8b7512f2200c8e590fb174907ae3ad8bbf029a01ec6ee8bbd175a295427b88af100a06ec09b81ea837705340f781bb2a1e1aba0cdc14d03362eb20ddc14d175a06ec52a4179970e29540bc8aec83e7106c03641ef970205345d68b7503da2ef45d281ef170e3b7c52a41ef837e106c5da8b75174a0d4436b814d175a1d7c52a8329177e0b6c9428b63064250020f6c1bf007a2e120dfca5516ea053406681bf1739066e0cd8a5483d725e45ba41e5800a09d20f0c6c112c1077e3709222813f073c04f4191887206420edc6751139074e2d68a56839f0f4c15840058d1e00120e1c0cd131d07064858b4e836b0a543ee41ad80ae26e20afc6ed02bd05e609c81ac829b00045df8179170e2dd40a68a5482f305e40e08bbc82f305e429381b5173905e60bc81979a8a1b4caed417994aa065c0bc813702962dd44bc8803101e0d3c5d28909074a07c4000801d177e01541d98bfd170106d65d281c1177a06d43b0800d09fe295409e8cfd29e22d8c42e8bb4838327343b081c117761894a78896917690706a958bbd0016) (ReplayFast.packedGroup 6 0x244942863b2bae437a049c001021a07e43ad86f30016024c6278b7118ce2c247b487690a0e189c076854d18821d4c34d81af063e337a049cd5f175209cc62d40919892587ca728366811f315c04e8ba6810b04dc042408d8902071c0e581251be901be037893d012a0534037c08f145e025412c806f115e265414789d1143216cc04688d110563cec06e867d28f625ba047c28f04b2025403788af13a228640468a4b12de05244ca408d934a024c04a8259132a46f4108881a80df0244124808f00de0a3c12c83d5040206ca037c091049201bc0468819100a025447e899d12ee40d48e14091813e0244047409f9032201447e81b680df01bc047c08d012a023c0e9809f0c4a06e20e9c08f03a60abc4b141d3812a189404681b993ba0032047c41b011e25bc1298a0e811f106c3f9808f012606e4170866f141d06e64028294836f406c4bb408d903223f44d2809104b2025404683d50dee07ca0bcc41d1bad0246482828e811b22b48e5808d01220a3c4828819012a00f4148406f851e09641ea846b120a074c05a81f700de076ca3f4091811a0594147890503d102360468090813f1fcc12c808f0126258c16e8333129102463f98259011e283c0488963049e2522048ca0f0fe6023c04987ff012220643e2828f011e23f40dc895f039e247a046c8190f8a0254048808f02f21fcc12c808f0126023488f8948811b025442c808d001a000428b80cd247a27aa046ca2f012a0a3c20b841f0b5e206412c83d5011a06dc4fc8dd70d8e027a14ad01b12b90a3e04a825907aa031a04fc095013e368c4f589370ef2275212cc09504b201344e686fb0c62003212cc9b704b20a3a0e9c8190f8a024404788fd03a50a4647e89a2851f02540058a0e84b322bc40287c5012a265412c896f2276053212cc091011e059420d8937037227520f4c81911fa1f14048808f124a06e420d899c83a706e4492417992c623f40dc895f013e247a04ac295136e05e404a896e82f3074c14a817883a7093419981d3011e024c16e81e903fa052447a41e98fea20bc99f4149869e023c0498333049a052204ac095145e0a3c5154095852a02544db41d383d224da04ac095120a26941d481e9126e101448a4095812a28820dbc09101262694a8889b6812b02540db88fd134902560db80950126207444995130ca228644d28a0f1456024404986792ada09246e241b7852a26dc515867b1e86074c26a84d3036d074e39881d304b228ac33d8f4306b20694945901084b328ac33d8f4304b2033420a81b684b302540498a21036e193c20b8a0e83a728ac33d8f431fa614f423381b7945607a40468095012624dc4ff8a21036e15243e3864f1126283c328825903a507a65158295054a0a440f486ae85230a3c0488093052228bc4db89a5071e1b944f54291851e27fc517855113d50a3e3ab829083d302d4046828f034213240d081c700f60b3423181e927a606840e3950d150e14fcab286cf060226c41ce428f8da60acc3ab828e856702d4048808f012626dc1598f03270e3c1c51783a9134907a60e3869b03d2171a16fd505057a0d641cf83c70355074e0e98a18856727fc0488093034226dc51789a52a220ea44f5881f0fad0abe1268948854b1fdc7a1429594561d7c148c6d3051f1fdc397427d84fa11dc76a827a84fb0af433a8c370a421d0c33141598dee01b2027cb1b0b72013c0ac426b80161bdc16785bd00d908c67d2901902e63a22114ca130019086e807895083ff166c17d41ada6aa0c020cdc0351bae583a0cbcdc9038d061e67690771dd1058e4ec8165231d04be5398ad114c21c7408d412395aa188c567411d96ba133c0ff826a822323941ce410b821604446ef82991e31044614f811c80f337f41498dfa803b33f400e847b1bb900760cd819702c601e4091875f0222061c02686d32a1616842a6821b27ee47c4097801d00d504be0a581ad025e260a0d6c25104d6133caf389af1499066e03c819b2886542a0cdc079097e50ba0cbc19700f1061e9f295910b39058e78d807882473c6c12f407999fa066c0c38079009a04443af8603035a048c0b182291f1a04fc1e783b1085a09cc87282f1218108a61268a351f5e0a6c1478e0d1ece3e6a0b1c163045209ac26795e705662d72114c1d91f19048e03c8187033633f40d681230c0603341f6948104521874118863726e605bc3f79005099e3e346dd8553132d08c60c38cfd00f2180c0cd81ad2902013446c800d272a3eac8f484d107ae09341488a351c1908a63af87130de252040068fab046106b609186d304be19dc7c488bf0ebe097c0b1843f11564c147f6816d009a06b414b890f13be04ca109d56b11b20bea0cdccfd00f2497c08886d30ebe1ebca958187019a0134109822904fa2a0c989880b10be0a54263819b14be13f426c419b9506066c56742959556296c1908aae84fb013403c925f0ebe04440c386d30f5e3f94109822904be04f4693850920864002114c24d04a21384267421384be084c3018f8c842709341288b5d17ae53a45f7418780f2497c21740efaaca474c7f64079883601e4a8a851102224c748988415009a231c0c380ef19fa2e2c12695e71c262faa077c0792a2a231c3af80ef0d16133a077c00d0a2203ba0c3c04d0222048c1f687fd244e4aec912836881df23dc26681232262))) (q (ReplayFast.packedGroup 6 0x32a462e815f181619d4089415f8dee057a089cc6b19b2031cabc86db0c8a35e42d981ab042250f41b889731036207c40c881311ae20ac8ef81df0e6e49fc08983db060e05d408b849903e5084632282a90cc219f47628e350f3506ae36d91771902205cafe8499045a1fc20a4c1490daa1b4c211419d828e01320ccc4490019057e167806c82931b4c1c04129856e48bc9d340b18dca0ecc931406f875a0d3c26383631006202c4028bf510be20ac26d83db0a960eb4408882b11a24904484815f07b2255c79d831501f2155c03740af819a08444504099a1a6520473140918a560072031c26f015e000403180990122183c12480b10252328c7e5829515f904a60008063012202c430782491f960d446138eba8163183c124821681231bdc00085af012219c4b1e86d500c60334058944920de21b409484090492375c31586d1098a032437e88af10b213645c481488163018c15e86710b5e1bdc3078641049d018e04880af00c609ba057c001013203340608c45055d02ae1ab8dd08133026404d809104de004437b806d0156004437b806d0b5609ba055c6710b5e1b5443681291caa3f449a6903e813709bc00885be812f025c05480af05be06740cc81aa813300042e082c904de0244339846b16521adc6288c450dfa22dc43b82cd0a9a15ac05580990cbe198c36586cd0d7e026c3e180b12b7102662b5856d0d2a039c47d80990a6902ae2e08c4508d619cc06686f70156120c258857b11c2577469389fb1a850b362358673125253fc6ec83df09a61a5434980ab09063a6417b42c98dee09bc2d7867102ca11ac5949031142d085e28086350df622bc40282170a264c4c64a426b97e609ac69742138a2e084a159ca610cda2b32157c6f7116509be00880c682931fec62340918002024400880c70d8a1b1c140874729fd02463778d3d04de1bbc3798d87055e033436c8c7b1ab60d3c26381490122362c38f85a90d76217c26d94c91b4902463778c7b009a1bcc6c389f1013a0df41df809082931bbc6ad8149196d09be13786ef1b0509be15986ef177a1bbc3798d8705921ac431182510b4a1b1416684c72c9609bc69d867d05010b363778d5a859333d4391820885671bbc63d42af8dde0322152c63d0baa3772051c93901461e5479642958fd2306a148cbf315f20a3e28b80ec8143002c37b8ff107a1027e8548c74812b2a0c60e898716210046795800100160a3c0088c5f012a15b42b5875b0cf61a2ca5a8df1188a3b2437e88af100a01c412493e1060202b475f8b78812b3cac000800b012901c69898fcb183900463ad8e81051e00443ad82db12521b0435e80710a7e1d4478a8ebf067e550c2ad8ae880230a3c7958011013e01c405086250eb60a443348ae71be227b4767813700b50a46147800b1e56309431280010eb60a549428290852b027c23a853c813f0a3c795800b184a1894000875b23c219a414a4011851e002c7958c250c4a000460882950a7e063c29e845b013e19f40088f0f0c56262c37c94e1115e3da47ca8f911032223c8208c070c95027e0058f2b00020a3c61286250eb61d4c4b58c5f13160e9474886f91ed21df47c8401180023cac0058625051e309460882950eb6004404f4295899a0a460668a5280230a3c1e1853f2a4e3cac608800b00020a3c61286250dee317c73c8010813f0ddc3a8869f0d8e027a147c3bf23b61bdc1c0828e812b02545da428f812210ca142c6f71719089e1138fda84e318dc3788ccc84df09cc374834f203620244018889101e13c212cc44d0019093e094934c84271474693406f80de4ab2105c06f04e100960378024840f01bc7f0420180de4aba0f9c06f09e907a603792ca83b701bc51141d380de1e820e8c06f262d06e603792f8818b12b43a580c4836f22ac10941b587661ce427e8d0c83670dd4396956c835f3ae43888ebc829f149c00e414991c62b7a091c13d1131048616982d92191028e49c840f05aa4332023c06f03a2045ca2992c90f561eb497487cf01460cbc1034037835a30d2004c75f11e224043628009006e0ff446c833f000e0484a3493bf23fe581c023804d0526048c8388ffb02e23e1a092c285001904860268ff5120223c43628009006e1d7c1fe833f067a3df409088d9000e0a647108d5718e6056c56a412191b2001c2f0804d16660a6413782f3001e3aa201bc9010ebe4fdc16b81210da64fdc01b82f3291d00de3af890105ae2ccc026400980121d7c48082d7024a0bb40a44009a7ee1d7c7be902d059e0f541fe909d067e0744004804523fe3ce401b80471f7605c4214400992021d7c1fe88d9213a00247be812520160b2402641499fea062c8e780f6824b049419f8ea70ebe240416b88f10d923df48168ad502e6402c7dd83e7263e2dcc599826f05ca527c1058c1e824b3a9c3af890105ae001c16783d514b245245b98ba3036a056c0a7902c8243296402640dd8c82581a04fc56b28721d4a04acc6b1ac6354460585071e950246377838101221d6c35e93f2812731741b0409181221d6c37982d707f21bbc31d95dd27ca4c7a048c0010eb61bcc37786d90d7a1b240488d190e5e19a431d8093001633ec5b88c67183a189c4d085330d1603c2049cd8718da2ddc5188c22812300043ad86f305ae001c1fb83f90dde024c6c3812118da2ddc62b862304a2) (q (ReplayFast.packedGroup 6 0x30c216dc00b175d0b660058bc085af002c5f142d5801635ca166c00b19cd0b2e0058d908593002c65b42c78016308a162c00b17050aee0058ba6856f002c5b242af80162dda153c00b1a790a560058e5313b10a46005847929e2360a0b1c00b02c50a3e0058c7a850b002c60b41298eb61faa007c6750b762c6c15d8129001d00de02293bf006d0a06607833319b909fe32181e483bf19ec0318c91057210540ef427dab7e299a103c0f3040d079e0f389b110e903f607e801c84f74e546be818284df520c15e86750cc6550c2aa426ba8d62422134c8970e523c34415881f1ba9097604b827a849f06b418080571192389a0efc41d12c902be00681df159602bc29842438bea17fc02f423b981611045ee41f583ea28ca119c67b02b101a6034800c810b4c4c9158249010905260a4915281df052407741ff829207fa01cc149007108b60a4840c842f05242fe421382923d7a108c14915b9080e0a48a4683e7052416541cf8292186a0dfc14905b5061e0a4940682eb05243d7415f82920fa20acc14927e9055e0a490ee82a30524b094139829208ca089c1492b9503b60a4960a818f0524a8140bd829235aa058c14925fd02be0a488fe814305242cb409f82923e2204dc14923d902560a4928680ef052474140718292569a035c1490475018e0a4872e80bf0524368404f95fe3c3c163403d90e641645a7401182722cea005c98b0016004412489cd1f960a9c7e140258fbe12748cd400b8836002a008c00b08360094005801102ca1894006803d019a091c109826f196a061c501403d82923c2c06340258016106c0318db50c4a1bec00585af0836018c05e8011039e0a0433e82a90c4a22bc40c8025007a100c693855f1a7d00f603189e5079a3702012c8af10b2002c2d7841b00c621b405e846b002205940e782c5048600942628917001a145c26c80cd0806018c1e588af100a1bdc1a1837d18ba06fc8b18a9520bd00960a482810be20c92008c00d00161894008841b007a018c6da86fb115a472c457873b100a106c031963d0c4a013c5a8851b0049013e312834f100a106c031963d0cee03b469f860f00be2e7464a916304ba2fca01ecc47051e2c2a008c00b083600340088517007a54bc585403d8016003400885170c4a1bfc4578859007a033491e800d0a2e03b459c403d8c4a145c37f88af100a031c7298025809a44ec1484011809a311c0a4800b0c4a003413784170cee107c008871f0dc21bec4578819100a031c69f913b17e6394c1d580af137e325476883e907ca054471640119a72189428b80ed1699002e01e800b19b231ac008800b0dee031c370804f004a33ec37e8973115a0aa4407949904d21c941c1863e804b01ac0058011004a32a404d8c0a80d7002c0af404f800200460058159001600440128c6a802331ac00580c70b7e004400581131b0900466da800b018e1bec45788ad1172472c4198011281607e42df83d9065a013c1018caa809f226c1e6854d0cfa013a008cf7b0016031c33a9285074a22a4a6f835706b209f2005c00d042e01ac005801100e231bc5688ef51a6501c60a4800b1dde004403888af100a025438e86db00ee29cc53085e9026e4014a6b80cd0ec20864a0395e50c4a2b340ba8a8080ef002c777800b002201c44578805012a06a4456880f2396206403b85710432027c620834f0bd202c409b95e51925027e09e822c812b265c0f9897915123b0a03bc011001601c445780cd024609aa035c00b042e00440358cfb00e222bc4028077245617a460e86af014101de266813709d21bdc035853080e353dc70e406b8016055c04f88af100a3f1409b800b02ae027c4578805099a13a407e8095002201ac7e083b304222d22035c4cd09d203f40ab809f115e002c006850b00d601dc0c7807081fb05248f682190119027e005800d0a1600446da86fc80ef201440c94b1012901c626684e92c7e004429f827f0c4a15349ea81cb119a3c445a4406b8292133420e84e92c7e002c0ab8077001a142c008929123fe01c429f827f00d64f540e583e5013d01c66da818f0dfa22bc402881900e252c41ae8cab1506307407e8c9c82af002c006850b029247b42668c130292004400584cd2c7e1d8437b8157045a04dc274958729d615349ea887f074a4d1a116c6f70bd20f420abcc6f1692055c568421783fa002c37b8cfb0f9a190c2988284842304e456841fd82924d0a0f9c9791881077e6a58f3f0896115c74e41dba2e60a6474e4075801a01d41bd81d5947238820e9c51f001906ae642804c80bf4c6445788191e9a017c9bf4175a63222bc40c8f0911aa5862058c6e707662234058889f0e6e15641b9414d841e3c9a060c3a70b0502ee0a491d280bf19f405d4025804a030466c402580be177437b863b0182354401280630dee017cabc84150bba003421f842d01f30df48b9405f818235e406386730dee00943798643094500960608d85198600941d680c70dc21bec1e68d9d115a22e4407883307b20c2c24c83ad0c8a246c0ea80f90d0e209c43781d303b6017c1b74025835603041d685dd018e1b8437b95dd029a1b7c5058b470df60f346ce899104e619d445a88ad0d0a32a4a0588892396203c15e81d503fa009463c836f0a9e1eb40ba41ab8bba1b8437b95dd25d505d61aa842b0bd9044e39888a9018e) (ReplayFast.packedGroup 6 0x57c1cd839d0572069449140ad860203ac05681a509aa039c2318542807b0bcc029871d05c20b7c335963b007a0ca206cc675057a537c0af940c8137014c04d40d785be0c140c040ab848a3a72054c0e500ee09d204dc2e505960b8414788070651025e185837080db01b403dc07b003101b6028809b00d9014639680530ce60a4200cc1a1012e014406580d501ae036400c809b14210146054813700a202ac23795530d9e13541ce83a1006a0c8c5754051815204dc031805300a224342a1858f0d9e071c1ce83a1247204ec08180ff1076014c259809b012e014c0f08309062206ec71c90d480a302a409b806300a6050c29f88cb0b1e01440a683a108ce375a0a6d24f08ce371c5fe4143815204dc02986cf074242f415f8db308ee071a09bc09b012e038c2b0853f0d9e49ea054c063012e014c1238137015211b44868543095a29f209bc2c107420e7c36696388153014c123846f015602a40288e4d1bae00d41d08a871bd604ea054c763014b083c1c6409780a6056411b824680db014c036407d851e0c847ff4053834202d40e48a6d014a08cc33d80a9078e0f141df819700a6475c0ef814301ce48ec03e4053832e02d40e4813714da029405480bb0e8a19ec11983c502ca002c04b866b0e3e070c0f380530299065e53680a9014a0efc119902481532a7c05491db056a0b9c0db819b014a06842b58196836f1b2468c419b814a1d440cd875481532a7c15a82a923b6025c0528165001606dc0d0839d0d9e0d34364853f0a861d3c2b5856d08b61cb40738f3d0152224418081c924a20d7a0dbc1a10336059400580970cd6169c54f82a90cfa19344489251073a0d3403182ef1eb5066e052874103420e74367853e812f02940b282cf03520b7c33a8a4b04ba0af404b95dd036e18ec58c88f306fa001c89b8f39061a08bc99793bf1d4d0536543853f09a6066a052c22d034219ec05a81750ec640342d180b5029a068453680a51766132c0738463121908e622c804c83c3068436783a1073a0c8c12384b30002158435081e0845b02ec05a81a1039229b42c78cbb0a7d086639882038592019c2cc82e4805707f4aee8325001600ac18c85a50b920a120e2cf1b033f0e041a941619c4240a412c902281bf3b7406f402b80560d1c0ec40b983324362015c13700561d8410c93b50b3e11fc04d402b826e08640e293b50ec200ac068810301724632015c137043207149da802b02c254f402286ab0651058610c93b50ec20bd41ab8a39043224fc67c81fd0ec20f84388870901360ac412087d501da0c9c10186cb045a3a3a015c13706ae08640e281fd276a1d840b083fb2a7a0cb41a2831b063e026c0228c8d0e221c242da81a1289614dc0cf804d00560d6c03c8239066a2b521adc5d304bd08e63888585013217442674099813243b40cc90e680570d1c02f835b047200aa1abc6a5003a0e021aac4591cad0d4e0ce864304be1f3486f42f587fa018c08182f500290d1e1a98137068e4ed4730816103fa4a721a9c14f07010d2e1a590a521620adc724434b8696066416c8e4e8697391c21e90aa868f053c0c2412b887a0b6409543418b4e0c84a014171a04e05c484b40278a7a150c09895928043008401384190c3a0644378861d244a3bac0728076804f138c01341918de256bc74b85ad0c2e0644396917b00bd04864cc82b702410cee30e833b024a1bc4aef8985099a11c423d853d0c121d5c942433b88361f3219bc251001505a62848551075a05a2092c41b02490a8e19b82a3053e2dc219bcb730532319a19ac29f00990cce0cc9180866314bc2328714865f11ac2a0400d884e0032195c42500190b66223800c85a312d4006407380e6003215bc44f00190a7e314800c853318bc006424588a6003203fc50d0019013e216800c802f005c0274041808201fa0e0c4fd0a8e18420aad0c70d2102fe2988658802f1a343798016815f0a640aa8673013602fc002829f285e44c420d83850c8602ba0aac29f02aa062e20d800a82ab0554442880d030a25e414741558b7a0b7c3e689b482430adc0908f2905a23cba090c1210fd902fe14c8001065602fc14f800d03820c9414c82f3085a13348e7818b0ce60554a7f846b0b0a09120c5c30903160b62195c41b053d02fe14f841b053200040068325017e473c184818b05b210b417940bf817e0a7a0e0c299038207f48e7800d04660c94179842d120a0c240c5838322e90b6631c95dd2351070614f82990cf632f400081c0853f0a9c2a582e085330b842a482d48527425438890a680f338ec46f807902fa05c470c82931c3501e603c829f1ea1041e12f800d0bf244c485484cf020d096e12f8e3b04b604746fd82991f010b4e04a8a62858f01ac13142c586a20d3c16342b7a1923c7416990ce85570adc15582c48577180471642af855e0b64162876d0575002e0058d82807b002c01e401180160042047c00b011d0ca60058ade80cf002c03340f5801603d2192c00b1b0d0c8600590ea8387002c0e1431d801632ca18cc00b12890c5e0058b548623002c64c41c180160702187c00b119d0c2e0058da4830b002c0c2430980161862183c00b18fd0c160058d8e8607002c8c742fd8016276217bc00b14590bce0058d5a85db002c62b42eb8016322a172c00b19c50b860058b4e85bf002c6c542dd8016)))) (q (q (ReplayFast.packedGroup 6 0x435c14d913e801f00f48b9400b887a45b2002c00703b62964602803c800700ac001819f0022001428a807a800b01b40078005059a0864036800505d60d4400782cd199e002c16b825306520d84401880f1f420b72008c06d0591000e0cf87cd0032019c0088005001e026c01a80af001601ec1a886390006423416f4003899a16cc001846b0db2009c02f40678032003c002806680230014007809b00220b2200cc00f000a026c1644011803200441d4807b801e0b2a008c005001e026c00283cb06fa45a2007c00f064a01f400786392bba067c8e780bb0eb214c42f191a4801f1bcc008819f001e09fc16f400f8c8a00d400784cd058e084200cc00505c90046057800f0c86079417e831d1142494416481852455003e007827f064a18e4aee91cf05e6001402780f8801f0b7c38f82fd06520064057800f05da0044925400f801e0064194807f00f608cc0cf407b800a14c4052400f870a001600281bf010a0b7c181871f1e56002c0078479015e0d02007c00f000a1bcc042875b037e099c16f825f033a1f3432190cb0556021416f807b0015021600281bf001e07940448642800b00d400287610d160714002407b85921f344a1401f80a2064a002c035003e01ec007841b0016001416f82cb05920a14147832101bd01ee03d80af006a19ec3458165236602d405f85310bc606b41f78c3280f7003c01a807b0056001417e407b806a062c007803500f60016002808480f7007c18b88a105be169c85682510125007e007803500f602bc04b867b236602b400f82490836002c17e80d6815b16cc15e815508d205e204bc07b015e00d4165804d050a0a3c38e811b08360c62049c2af05b50216266846b0ade580a007c02b001d01f602782f28057106c01a400fabba18ec00781bf00560c9400581bf06320824147402b833a097c07a91cf21cd003e165800f015e1c7401583252bba18ec03e800b0b4a0bcc16a804d0aa20cdc7e68669239e013c8739173234e00dc04f80512b3e0a5a007c02b064a577431d807d001600d403d82f7009a0b244a182df016a003c05f407d801616940ce825f063236f42e28fcd110a02bc406807b012501460709276806b032403e801900a20b5406682a7006a1c74460885f05e60c2c4a6407d85920a9c03e82e10e4200d4495407d85921c8402880cd006a1ca4406881f010a014403e800b0592033401a83211e1901f601a82c900a203340b287210e522034056405180a21d8405d81c480a3014418582a7015e00d4689405180fa0066028801880fb01f418382c5012e0b940d58284812f080c03ec2c90e4200d4172828f012e02cc005871900f902ce14782e502ca0a143908268812f000406640038ce611ac2d980030cca19f4154885a806b00d4005866b05be0c6405c81fd054e02cc17b8727012e0a3a05cc035063202cc165809b04320b8416482a702a6095c179409788d60b2c17982d5036a0b2404d826f018630dc36580c50a7900d604b803505e6058c15382d5051e0c2c6d84097806a0b7c33682f3050a058c14a82e101720b2400082cb00ce1b9406587370c8e025a065c2e511a21ef446b40b98466026a01ac2a705e600d405c40c981660b2a01ac5af2c7a1c9c334800108d60b2c4a3866504ae105c20f86e50cfa0aa491e885723964bd401a873481730bcc15385af2c7a1c9c33482d5019211ac4a386650cfa0aa420b841f247a070442b82cb25ea274c19286e9009e495c01ac54d065e14f40c784d529ba00d416182c881670bcc1538001019a0ca4718828e815b0a14889804c814b08841879098802b053c00a801d19fa3eac3af87110de20ff46a6920504da4f6494281751e2a09ea02dd227285d005600a805b003a053c27180a5043e4f740f1853e814b007427180a52886485c29e40a99cae3fec0b98f86814b00742738637029e1c44054801509c61d7c94280a5039254f4334861d19fa05d412f80ad016602e472b40b3809a093411d40ad84be059c26790da814b11dc6624015803a016c388875f1bba1a2c00a405b803a139c00e8711029e1d7c02d80d3019e03440658775014a0fe202dc75f00b600743888f7d029e1bc406986370152138ca1780ed015a0e5402f85b704c607b419f810d020d016e06986f1029e00743888637015250bc27180cf0166232467e805b01b202b408381312732090c0f640d9819e05ba059c0d3285e033c06880cb02d602b40d380a5195e041a056c0d3285e138c065869b018a054436685b7026902a600e87110ebe0ba2050cb451c920414723408f882a107467e867b0c6e1bc40318f430d6a1c3438584cd09d2023c01a8127119244c410b824303da3014114408f805e01c403580a119222802029cb6f046a3e2a01ec03d056e0b64750403d86663a9a00fc09b003e0ef40d1839f057a0b7c071937d0552033c08886cd0d921b3c02980af0a8614fc22d803d0c9e002a01ec0dd2886585200fc09b003e0cf41dd82b5007a0bea00fc01f03fa026a01ec3810305007e04d803d015a00f4366809b011e3b245ef801e811f047c00fc417007a0d6436486cf013619ec056801f08ce150c29e8399261e0bec04f8ec9042602a42548325061218ecaee91a9009e023a056c0bb0cf60d643678dd701d602cc76482ff08c6230a01ec09b0596036416a803d001619e420b8683015a) (q (ReplayFast.packedGroup 6 0x16e385800280af149c001404b801208f2023c0092506000a021c5d717fd00fe0048cce806f00dc12f4027804e45f401f804322d900fe8e78003007e009c8be8067241e0164026806114723a8412c916d0c02001c111808f17fd00fe0018009004e00fc84b80470de21c5c3ae823c808f011c8e7916c808f009c8be804384b244c4750403f8012000c013917d044215a43ae87170de247a48b6825927ee3a82013c02700ce016a013c52b0006002402b804322da149c26b806b1f6e13ec03391311d4200ec01381f9204a08846ed81a9008e013c5628a8f007e419408c81410f461ea43dc804b204e075c95a9563032a0302025c00916b20882023c009044206a46ed90251f6e00ec26b8067007e419408c81410f461ea413c8b59204d00fe0d484d700ce54f40de8cdf204e3cdc074811712f5009e001800900ae010c8b6852700ce425c01381a91452013c11240278006019c2938057008645b484b803f004e1c2c0468062807f0024514804f1481009e0018057008645b4293806b1f6e019c7fa803d008a012c04593f724023cdc0748deb212e451401f81b122fe1a6c24a80272a7a013c023902680af000c004852700d601c402b916d007a01149fb8933047a425a038c0030012138c378852700d613ec03386372262013403082c71d4209f486d8223053609440039145151a2b0c99a89e713e60c6c1ee80e7195e28fa035c4e7000601a47b5806b0de21c543ae852a80d710fc8b6806b00d337d403485f880d7021c01e406980061c142e680bc80cf019c9fb8087246a022c7db801b019e05ac0b8406784723a82030c009014e2a6202dc00300121d7402d914501760d0a02dc009014e000c3ae80ba8043002422c80211d4d00d6004837a803b013c6ae40158012076401a4009800633f40018015009a007427d800903b2016c0308af9049a04042638b3880c3000c026801d09f63d641db834f049a2f3a02dc003001200540ec804d003a13ec59a8ab1188e261c22c880b0f6e06240ad8d1a80531f0400140178aa235a200ac0030012024407e80028027380c0cc8fb48013000c0338003029e004c0f78003001200743888015002610ec0c8825f0c2e256c898870909c601dc30a806900520902009c003002e005400e80090e221c24009816d02de00bc07080e3257650bca5340138006005c00a801d00121c4438484e30026053c03092270ffa016c03b94a680c3000c00b8015003a002438887090026053c026803989ce138c01c8057a42e510ca754039800644c430b81910696017c12f811d0b6600e402b829921ce398c0cc90ec80af3e64159812e8073116446f821b025637ea00bc003002a007400491310e221c2427384e30026053c26b875f1e1e40bc01c80571dd601ac30b8157002e01c44ad83ed0272027c030834b009a040c12d807908ea042cb2381151c1501c6898824080d7000c00e80090e1205dca1740158006007427180090e12005403580570ebe0b4c898871100e2090202bc057029101c6001801d00121c2400a83e1013e092c339812880d706fc00ac003002a019e3af868a802b00549b98003003a138c0048709002a0354388913101c20a2c03340698006053c4c2406784823fb40358ecc802b000c004801d22621c4438484e30836097c033847b013e0052033c003003a004c27184e700121c2438891cf0836097c0339131029e031c038821f0696013408e89c904b6042c19681b100d20262038c0030012007438484e30e2244c48e780c70026139c0b7841b04be019c0a783d51bd601c4462834b009a01e413b825b041a042a038c0030012007438484e30e2244c400a4067a262036c081801580ce0132004c00300e2377400a8567001101c60388015800600544804071800601c4009814f0676106c6a6863d04be427408e90de80e3000c8988071002a0a92038c003120201b601e91cf00f5019e06389c88087485ca2594ea8027000c6ee80030ebe53c4001804300fa00740368a390e12019c33484e72362138c0a7875f058e061c0ba80bb090210740f981c900e204c402f804d1392181c00981210532484a009c013047501c620a80810b2202548b0404388f6000c00e806d0e12138c03380c700fa01c402180850bb201fa042c00300e2010c00e806d0e12138c03380c700fa0b1c03fc2ad009901f6001806d003a0fb404640718006007403683e30119010e001801d00da1c242718067239e28e47f284e7029e13ec3af94f12c02031c03e808500fe01c473b8e111c5e374c7638eb304c6045c587848903ba0c4c73182d10372010c115832b04010216b00807d00fe39dc7088e2f1ba63b1c7598e87022e2c3c24481dd06260b440e881b92542013c3d2407f85460b647388eaf06d638a203ec003035e38947368eab06d60a8a03dc00b1d3901b600180671202473c51c806d08f6002e01e800b22e501b67538e9d067600f2033c003002a159a01ac221047a290a010c03500420334033845903a60cd469b8cdd040a04f4091818c80cf000c30e920f0a56008600180350c3a3fd419a8067053200845a08cd91b0a087463540218042000a033c0031fea362466e8d5702d231ca01ac00319aa18747fa8d751a9231841a783ad02b609ac14e914e8057000c37886371dd5009e5628ad70aa2355a00cd04b002226a499340119d36) (ReplayFast.packedGroup 6 0x23400b828d11b20a2c455828905c6034407280110066130c22180bf017a0a7c0518481001e016c03140178006005c05d80b502ca19ec02d8b33000a0954b27401780e229640bf8e2c8027003404f802901aa036c038804d0bae38b2006c087008a00249fb81ca801344c40048001001a021400990a9009a005c06a828d0faa23644558289002208fc1cd8022802f105421f804d03d60012004c00d001244c4001802b0122005c27182c6802f01340018e2d166601c402d80ba801327d4006801300120132009c4e7000500260068001010a42a420d80130c02005c0048026802f000c02d80cd01760052009c00d00020214854841b2ad60244035872d00260334029801584be133c05390cc8027003420d809100d61cb400680472ad60004001808509c600e410981fe801b0054000c0030ae2025c0008057002e052c00680cb0662004c7aa805d0032013453b80431f0e09440408ab9155601bc56840198006015c00b814b001a004c7aa8097066218740658001003200740018057012e2ffc7c380bb01e100760ad803f075a01346a98d1f050607ea00cc0130006015c00b814b00023ecc00f80ad0115004e0018057002e0762006d1cf0006015c00b800d027e0f3c00c8013003e04cc8af801d021d007e0018057002e052c000806506f202b407a40138006015c00b800d027e0f3c0098007003b09cc0fa4013808a0a3420989bd01460be451a400da262000c02b8017029600647d98001015a03d47b980c923d23ed47aa80131c0642a401380f31296161423e8fb91cfa13cc01f8d5714e205ec006820a8033473c000800300ae005c00c814b1eaa44c47018fb50026009c2c2859308fa3ee48548f731dfa13cc24a894b007e29c40f4817a803326ac09f83ad0189005e51c800300ae025c0268019014a005c00e833103e202bc52c401d814a000c02b809709f6010c2ea80bb039e02bc07480c10462133a00cc04d0352006400185930b0a000404685710876005c85480231d3640848b38fb322be424c039811709e603ec45e401980020234026800300ae009c00b801d0086007c07e8019018e008c06980750152056caf3401f800202348e7801f1d3a040474d401f8002023422c81990046457a00ec00300ae025c198806c802f000c02b8d1d012e17e4034805501de032c1448eb48007005c00e8002802f005c038401d804a007c8f5801700e2012406b9591009a058400e804f006e13bc025404f804a01242c680d72b22057400b8071003e47ac05391408093005c038801f009200dc025804f02060132025c01701d900de01b91468093005c0128071003e47ac02480ed22810126012801f23d645c48b7809700ce1b1c27690232a7a14fa012c017004a024403380710095009601391310155005e898801f002e025c012809b002d007e0488067012e014406e80cd0092009c00f942f011d012606e804880a30244033804b812e000a01bc10504b2009c0418e88804b1a0c31e4003a262000c00bc0170156009a00bc01723d6180c20d81250c7a45cc12c8ea68007005c059809100b20264033872d009a012c0138985004a182400180368097026402c808f00060aea01bc47d060200dc74e8265228100de12c8ea51d1213ac07640038006097a00bc01700b2014401b80270106012c026400380062ffa025d1bf150a418201bc09100ce1cb404c8059009a00dc02591bf0c0245ba01bd147008a00dc86e83010dc603a2028c0170122019c06e80cd004e007c024c109277e0114075401f8096253a00ed1bf1156418200bc0b3002e460c6f58051020e02248c3804d00fa44d400e8061003e45e403d86491b1900760598017230637ac0288089020e461c026807d226a007400f9179009208743248c7680fb0a3404e4049928e01ec14691bf139e0124503401f816637ac252801f1e8901ee33186670e5a1b14033401d8166005c8c18deb00a202240839187009a01ec33f807d08d619cc0458663051a46fa00bc0b3003a355c00b8d88803b0cd48c2801d009a02cc21c9013017202768df92d1139d00762a6809d22de179c00e87d522a10076059801c813b153405982f123d203248a8804d013a31f2083c0512a4102ae02591cf015645ba050c08b1d39012e08281991d45010602080a3017a44fa020c0a3017a435c8b4916b00823cca004c04b0011023e12281051d39002630e80a1048a0664083400580120012001c08f0005041e149800281430284001410380120a0203ac00900e90406004833881ff002411340fd8006002413840f98366000a07ac00928b903b60048a14814f002405340eb80122992074c0090dbd039e004899e81bf00244f340dd801227ca06dccbf00050366004933480b3016400140d793d2000a06ac9710005034e0048ff6819b002460240cb86ea000a064c0091c11031e0048db6818b002422e40c39a42000a060cd25000502fe0048bd28047002401140bd80122a5205cc0092ab902ce9038002815f0024a8340ad8012353a052cf430005027e7fa800281371c6c0014099a41e000a04bc75d00050256382800281271c0c00140918de2000a046c009079502260048348810b0024110408180122a3203fc009152501f60048ce080f7002466e40798c6e000a03bc009185d01c6004834280d71c5400140678e2e000a030c00919c9))) (q (ReplayFast.packedGroup 4 0x5b4018801b005e05bc07080030186003407f812d2602038c933809300be001c306953d263a4f947f285ad0b661a8400780970e5a033c0058607000a0022007c0310036000401780e101fe033c9339373016e044c1308c2d0081001e000816d0062006c017816f01c2000c061800d01fe024c98080e3025a07349f2931d00160a1c35180b1000d0036000816d025a00c4017816f039a038c07093e526024c74061953d001601ac04882870d46110c1ce8007800e03dc05f916b1d363ecc8af90930542125c18a803b02fa081a005d4690001002601e800b0141001653d8f57098500060268001000a00340048a390022032c0078ac8802300040048003002201c406f81448023004400080050012004c12f801516ba0d52009c67b016a093a008c001000a00340488009019a07bc04180e70022004c33d80b503ee1a2426682c68027097c00a8b5d0059004603c80f9112a2962002c00900060004008804d0a56106c00991310cf602d494280170fbe016c0024017802201340008009000614ac20d80132ad62a14648401380e2097c00a8147040a116483893f71cad004603b8009007e013403f815b08b20752007c00300b628e4010400d8026013400680090002000c007817503e2016c599800514b2085406e8442801f0024000800d0006) (q (ReplayFast.packedGroup 1 0x5bc0b6800500060004933812d012a017c00580d90b9e07b2002c00102da00c40b780e3025a038400180c324ce0034049805f000e16cc35092310002) (ReplayFast.packedGroup 0 0x350002499c0b7816d01c200bc09680050006090c14340038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40155 : (runProg 6 (evenMask 217) (s40155,get4 s40155 0) p40155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h84 h90 h91 h94 h98 h100 h102 h107 h109 h110 h120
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40155 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7211,(R u1 Z4 1)⟩,⟨Z772,(R (R Z4664 u56 56) u120 120),Z772,Z772⟩,⟨(R u1 Z1674 1),Z5294,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2649,Z6737,Z2649,Z2649⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3780,Z7418,(R (R Z188 u76 76) u84 84)⟩,⟨Z942,(R Z4820 u76 76),Z942,Z942⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5509 u100 100),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2838,Z6822,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),(R Z4012 u76 76),Z7587,(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),(R (R Z4954 u91 91) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,(R Z5691 u100 100),Z2245,Z2245⟩,⟨Z3102,Z6919,Z3102,Z3102⟩⟩,⟨⟨Z561,(R (R Z4334 u91 91) u107 107),(R Z7761 u28 28),Z561⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2479 u64 64),Z5859,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,(R Z7248 u28 28),(R u65 Z24 65)⟩,⟨(R Z807 u76 76),(R (R Z4711 u56 56) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2669,(R Z6754 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z261,Z3833,Z7454,Z261⟩,⟨Z989,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z989,Z989⟩,⟨(R u71 Z2013 71),Z5566,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2875 u120 120),(R Z6843 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4056,Z7625,(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,Z5768,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4388 u107 107),Z7825,(R u109 Z635 109)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5158 u84 84) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2506 u110 110),Z6030,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3390,(R Z7108 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7284,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z4746 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5467 u91 91),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6780,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),Z3874,Z7497,(R u7 Z312 7)⟩,⟨Z1064,(R (R Z4875 u76 76) u107 107),Z1064,Z1064⟩,⟨(R u102 Z2071 102),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2952 121),Z6872,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R Z4138 u84 84),(R Z7690 u28 28),Z462⟩,⟨(R Z1229 u84 84),Z5038,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5788,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3245,Z7018,Z3245,Z3245⟩⟩,⟨⟨Z689,(R Z4494 u100 100),Z689,Z689⟩,⟨Z1588,(R Z5192 u84 84),Z1588,Z1588⟩,⟨Z2567,Z6422,Z2567,Z2567⟩,⟨Z3447,Z7141,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,Z7346,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R Z4778 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1897 u45 45),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2767 u125 125),Z6803,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3927 u100 100),Z7532,(R u71 Z330 71)⟩,⟨(R Z1101 u30 30),(R Z4904 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z5647 u56 56) u120 120),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4206 u100 100),(R Z7735 u28 28),Z514⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5069 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2429 109),Z5839,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u126 Z3306 126),Z7055,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4598 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R (R Z5244 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2620,Z6718,Z2620,Z2620⟩,⟨Z3505,Z7188,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z7220,(R u1 Z12 1)⟩,⟨Z780,Z4676,Z780,Z780⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5299,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2656,Z6742,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3789,Z7427,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4828 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5518 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),(R Z6829 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4024 u76 76),(R Z7592 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z4960 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2249,Z2249⟩,⟨Z3107,Z6925,Z3107,Z3107⟩⟩,⟨⟨(R Z570 u28 28),(R Z4346 u91 91),(R Z7766 u28 28),(R Z570 u28 28)⟩,⟨Z1461,(R (R Z5128 u84 84) u100 100),Z1461,Z1461⟩,⟨Z2487,(R (R Z5867 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3359,Z7088,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7253 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4722 u56 56) u120 120),Z811,Z811⟩,⟨Z1770,(R Z5436 u91 91),Z1770,Z1770⟩,⟨Z2676,Z6759,Z2676,Z2676⟩⟩,⟨⟨Z287,Z3840,Z7471,Z287⟩,⟨Z1023,(R Z4861 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z6847 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4076 u100 100),(R Z7633 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z4995 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5772,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6975,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z652,Z4416,Z7832,Z652⟩,⟨Z1557,(R Z5172 u84 84),Z1557,Z1557⟩,⟨(R u57 Z2518 57),Z6151,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,Z7121,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,Z7290,(R u65 Z64 65)⟩,⟨Z864,(R (R Z4751 u76 76) u84 84),Z864,Z864⟩,⟨Z1825,(R Z5471 u91 91),Z1825,Z1825⟩,⟨Z2735,Z6788,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z3878,Z7505,(R u7 Z317 7)⟩,⟨Z1073,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1073,Z1073⟩,⟨(R u57 Z2097 57),Z5615,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),Z6878,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4151 u84 84),(R Z7695 u28 28),(R Z488 u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5046,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3256,Z7031,Z3256,Z3256⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4556 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1600 u91 91),(R Z5215 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z6555 u28 28),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3458,Z7155,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,Z7377,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4799 u76 76) u91 91),Z917,Z917⟩,⟨(R u102 Z1903 102),(R Z5495 u91 91),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z334,(R Z3976 u76 76),Z7557,Z334⟩,⟨Z1106,(R Z4915 u84 84),Z1106,Z1106⟩,⟨(R Z2185 u110 110),(R (R Z5663 u100 100) u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3032 57),Z6897,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4220 u107 107),(R Z7739 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1355,(R (R Z5088 u84 84) u91 91),Z1355,Z1355⟩,⟨Z2437,(R (R Z5844 u56 56) u120 120),Z2437,Z2437⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1641,(R Z5251 u100 100),Z1641,Z1641⟩,⟨Z2633,Z6722,Z2633,Z2633⟩,⟨Z3517,Z7195,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z7225,(R u1 Z16 1)⟩,⟨Z788,(R (R Z4684 u56 56) u120 120),Z788,Z788⟩,⟨(R u65 Z1700 65),(R (R Z5307 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6746,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z7441,(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z4834 u76 76),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z5531 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6834,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R Z4036 u76 76),(R Z7596 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z4973,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2253,Z2253⟩,⟨Z3117,Z6937,Z3117,Z3117⟩⟩,⟨⟨Z602,(R Z4356 u91 91),Z7778,Z602⟩,⟨(R Z1472 u30 30),(R (R Z5136 u84 84) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,(R (R Z5872 u56 56) u120 120),Z2497,Z2497⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7261,(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R (R Z4728 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z5441 u91 91),Z1787,Z1787⟩,⟨Z2686,Z6763,Z2686,Z2686⟩⟩,⟨⟨(R u102 Z291 102),Z3860,Z7481,(R u102 Z291 102)⟩,⟨Z1046,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1046,Z1046⟩,⟨Z2030,(R (R Z5581 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z6852,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4088 u107 107),(R Z7646 u28 28),(R u65 Z430 65)⟩,⟨Z1187,Z5015,Z1187,Z1187⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5777,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨Z663,Z4446,Z7843,Z663⟩,⟨Z1565,(R Z5177 u84 84),Z1565,Z1565⟩,⟨(R u121 Z2542 121),Z6218,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3428,Z7126,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3690,(R Z7297 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u26 Z879 26),(R (R Z4761 u76 76) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1835,(R (R Z5476 u91 91) u107 107),Z1835,Z1835⟩,⟨Z2745,Z6793,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z321 71),Z3882,Z7518,(R u71 Z321 71)⟩,⟨Z1077,(R Z4893 u76 76),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5633,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6884,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4176 u84 84),Z7713,(R (R Z492 u76 76) u90 90)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5055 u56 56) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2407,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2407,Z2407⟩,⟨(R Z3260 u125 125),Z7039,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4576,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u91 91),(R Z5221 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u98 Z2592 98),Z6638,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3472,Z7164,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z159,Z3757,(R Z7401 u28 28),Z159⟩,⟨Z922,(R (R (R Z4804 u76 76) u91 91) u107 107),Z922,Z922⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z5499 u91 91),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u126 Z2803 126),Z6813,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3984 u76 76),Z7562,(R u7 Z338 7)⟩,⟨Z1114,(R Z4922 u91 91),Z1114,Z1114⟩,⟨Z2204,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2204,Z2204⟩,⟨(R u121 Z3046 121),Z6901,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R (R Z4244 u56 56) u120 120),(R Z7751 u28 28),Z547⟩,⟨(R Z1363 u28 28),(R (R Z5096 u84 84) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,⟨Z3325,Z7071,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R Z4616 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,Z5273,Z1651,Z1651⟩,⟨Z2640,Z6727,Z2640,Z2640⟩,⟨Z3525,Z7200,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7238 u28 28),(R u65 Z20 65)⟩,⟨Z800,(R (R Z4699 u56 56) u120 120),Z800,Z800⟩,⟨(R u98 Z1746 98),(R (R Z5419 u91 91) u100 100),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2664,Z6750,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R Z7449 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R (R (R Z4840 u76 76) u100 100) u107 107),Z980,Z980⟩,⟨(R u7 Z1997 7),Z5550,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z6838,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4046 u76 76),Z7614,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4981,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,(R Z5757 u107 107),Z2257,Z2257⟩,⟨Z3121,Z6946,Z3121,Z3121⟩⟩,⟨⟨Z628,(R Z4364 u91 91),Z7820,Z628⟩,⟨Z1490,(R Z5152 u84 84),Z1490,Z1490⟩,⟨(R Z2501 u110 110),(R Z5990 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3384,Z7102,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7275,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4738 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1803,Z1803⟩,⟨(R (R Z2713 u100 100) u120 120),Z6770,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3864,Z7490,(R u7 Z304 7)⟩,⟨Z1054,(R (R Z4870 u76 76) u107 107),Z1054,Z1054⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5585 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4112 u56 56) u120 120),Z7667,(R u26 Z452 26)⟩,⟨(R Z1206 u56 56),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u109 Z2336 109),(R (R Z5783 u56 56) u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3234 u64 64),(R Z6999 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4464,Z7851,(R Z677 u30 30)⟩,⟨Z1579,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1579,Z1579⟩,⟨(R u121 Z2550 121),Z6335,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3441,(R Z7134 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7313,Z88⟩,⟨Z897,(R (R Z4772 u76 76) u100 100),Z897,Z897⟩,⟨(R Z1844 u34 34),(R (R Z5480 u91 91) u107 107),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2757,Z6797,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R Z3895 u76 76),(R Z7524 u28 28),(R u71 Z326 71)⟩,⟨Z1088,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1088,Z1088⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R Z5640 u56 56) u120 120),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z500,(R Z4186 u84 84),Z7723,Z500⟩,⟨(R u121 Z1280 121),(R (R Z5061 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u45 45),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u126 Z3293 126),Z7046,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4584,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5230,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z6713,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3498,Z7168,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z163,Z3763,Z7407,Z163⟩,⟨Z935,(R (R Z4812 u76 76) u91 91),Z935,Z935⟩,⟨(R u102 Z1960 102),(R Z5504 u91 91),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2816 126),Z6817,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3996 u76 76),Z7581,(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R (R Z4934 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,(R (R Z5678 u100 100) u107 107),Z2212,Z2212⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6907 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z553,(R Z4316 u91 91),(R Z7755 u28 28),Z553⟩,⟨Z1367,(R (R Z5103 u84 84) u100 100),Z1367,Z1367⟩,⟨Z2472,(R (R Z5854 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R Z1655 u94 94),(R Z5281 u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2645,Z6733,Z2645,Z2645⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7213,(R u1 Z5 1)⟩,⟨Z774,Z4666,Z774,Z774⟩,⟨(R u1 Z1675 1),(R (R Z5295 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,(R Z6738 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3782,Z7419,(R (R Z189 u76 76) u100 100)⟩,⟨Z943,(R (R (R Z4823 u56 56) u76 76) u120 120),Z943,Z943⟩,⟨(R (R u102 Z1974 102) u110 110),Z5511,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2839,Z6824,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4014 u76 76) u107 107),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1129,(R Z4956 u91 91),Z1129,Z1129⟩,⟨Z2246,(R Z5694 u100 100),Z2246,Z2246⟩,⟨Z3103,Z6920,Z3103,Z3103⟩⟩,⟨⟨Z564,(R (R Z4336 u91 91) u107 107),(R Z7763 u28 28),Z564⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5113 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2480 u64 64),(R (R Z5860 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R Z7250 u28 28),(R u65 Z25 65)⟩,⟨Z808,(R (R Z4712 u56 56) u120 120),Z808,Z808⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨Z2670,Z6755,Z2670,Z2670⟩⟩,⟨⟨Z268,Z3835,Z7459,Z268⟩,⟨(R Z992 u28 28),(R (R Z4847 u76 76) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2876 u120 120),(R Z6844 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4064 u91 91),Z7627,(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z4990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,Z5769,Z2262,Z2262⟩,⟨(R u62 Z3181 62),Z6964,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u109 Z641 109),Z4399,Z7827,(R u109 Z641 109)⟩,⟨(R Z1499 u125 125),(R (R Z5160 u84 84) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z6074,Z2507,Z2507⟩,⟨Z3412,Z7114,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7285,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4747 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R Z5468 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6782,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,Z7498,(R u7 Z314 7)⟩,⟨Z1067,(R Z4883 u76 76),Z1067,Z1067⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5597 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2953 121),Z6874,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R (R Z4142 u84 84) u100 100),(R Z7691 u28 28),Z473⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5039 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5796 u107 107),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3246,Z7019,Z3246,Z3246⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1589,(R Z5208 u91 91),Z1589,Z1589⟩,⟨(R (R Z2581 u34 34) u58 58),(R Z6455 u28 28),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3449,Z7152,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R Z7355 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4780 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z5492 u91 91),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨(R Z2769 u125 125),Z6804,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3939 u107 107),Z7547,(R u71 Z331 71)⟩,⟨(R Z1102 u30 30),(R (R Z4906 u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u98 Z2164 98),(R (R Z5650 u56 56) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3029 57),Z6894,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,Z4215,(R Z7736 u28 28),Z515⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2430 109),(R (R Z5840 u56 56) u120 120),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R Z3315 u120 120),Z7056,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4600 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,Z5245,Z1638,Z1638⟩,⟨Z2623,Z6719,Z2623,Z2623⟩,⟨Z3506,Z7189,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,Z7222,(R u1 Z13 1)⟩,⟨Z783,(R (R Z4681 u56 56) u120 120),Z783,Z783⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5300 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2657,Z6743,Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3795,Z7432,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4829 u76 76) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),Z5519,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,Z6830,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),(R Z4026 u76 76),(R Z7593 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2250,Z2250⟩,⟨Z3114,Z6926,Z3114,Z3114⟩⟩,⟨⟨(R Z571 u28 28),(R Z4348 u91 91),(R Z7768 u28 28),(R Z571 u28 28)⟩,⟨(R Z1469 u30 30),(R (R Z5132 u84 84) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2488,(R (R Z5869 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7254 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z4723 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5437 u91 91),Z1771,Z1771⟩,⟨Z2680,Z6760,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z288 102),Z3854,Z7472,(R u102 Z288 102)⟩,⟨Z1032,(R Z4862 u76 76),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z5576,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z6849,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4082,Z7636,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z4998 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5774,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3200 126),Z6980,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z653,(R Z4422 u100 100),Z7834,Z653⟩,⟨Z1559,(R Z5174 u84 84),Z1559,Z1559⟩,⟨(R u57 Z2524 57),Z6183,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3424,Z7122,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3665,Z7293,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u26 Z873 26),(R (R Z4754 u76 76) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1826,(R Z5472 u91 91),Z1826,Z1826⟩,⟨Z2740,Z6789,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z318 71),Z3879,Z7510,(R u71 Z318 71)⟩,⟨Z1074,(R Z4887 u76 76),Z1074,Z1074⟩,⟨(R u57 Z2099 57),Z5616,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4154 u84 84) u107 107),(R Z7696 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5048 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),(R Z5800 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3257,Z7032,Z3257,Z3257⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4564,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1601 u91 91),(R Z5216 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2586 u34 34) u58 58),(R Z6559 u28 28),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3469,Z7156,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3752,Z7378,Z141⟩,⟨Z918,(R (R Z4800 u76 76) u91 91),Z918,Z918⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u62 Z2777 62),Z6809,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3978 u76 76) u84 84),Z7558,(R u7 Z335 7)⟩,⟨Z1108,(R Z4917 u84 84),Z1108,Z1108⟩,⟨Z2194,(R Z5665 u100 100),Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4236,(R Z7740 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,(R (R Z5092 u84 84) u91 91),Z1358,Z1358⟩,⟨(R u109 Z2441 109),Z5845,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1642,Z1642⟩,⟨Z2635,Z6724,Z2635,Z2635⟩,⟨Z3519,Z7197,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,Z7227,(R u1 Z17 1)⟩,⟨Z794,Z4686,Z794,Z794⟩,⟨(R u65 Z1701 65),Z5308,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6747,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R Z7444 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R (R (R Z4835 u56 56) u76 76) u120 120),Z974,Z974⟩,⟨(R u7 Z1993 7),Z5545,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,Z6835,Z2865,Z2865⟩⟩,⟨⟨Z386,(R (R (R Z4038 u56 56) u76 76) u120 120),Z7598,Z386⟩,⟨(R u7 Z1146 7),(R (R Z4976 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z5754 u107 107),Z2254,Z2254⟩,⟨Z3118,Z6939,Z3118,Z3118⟩⟩,⟨⟨Z620,(R (R (R Z4358 u56 56) u91 91) u120 120),Z7780,Z620⟩,⟨Z1484,(R (R Z5148 u84 84) u107 107),Z1484,Z1484⟩,⟨Z2498,Z5939,Z2498,Z2498⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7272,(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R (R Z4733 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1788,Z1788⟩,⟨(R Z2689 u56 56),Z6766,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u102 Z292 102),Z3861,Z7483,(R u102 Z292 102)⟩,⟨Z1049,(R Z4866 u76 76),Z1049,Z1049⟩,⟨Z2035,Z5582,Z2035,Z2035⟩,⟨(R u57 Z2944 57),Z6854,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4104,(R Z7647 u28 28),(R u65 Z431 65)⟩,⟨Z1193,Z5016,Z1193,Z1193⟩,⟨(R (R Z2294 u76 76) u100 100),Z5778,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3231,(R Z6992 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z665,Z4450,Z7844,Z665⟩,⟨Z1566,(R Z5179 u84 84),Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6219,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3430,(R Z7128 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7298,(R u65 Z69 65)⟩,⟨(R u26 Z882 26),(R (R Z4764 u76 76) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1836,(R (R Z5477 u91 91) u107 107),Z1836,Z1836⟩,⟨Z2748,Z6794,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),Z3883,Z7520,(R u71 Z322 71)⟩,⟨Z1079,(R Z4894 u76 76),Z1079,Z1079⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5634,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R (R (R Z4178 u56 56) u84 84) u120 120),Z7714,Z493⟩,⟨(R u57 Z1248 57),(R (R Z5058 u84 84) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2408,(R Z5806 u107 107),Z2408,Z2408⟩,⟨(R Z3261 u125 125),Z7041,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4578 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u91 91),Z5222,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2593,Z6674,Z2593,Z2593⟩,⟨Z3475,Z7165,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z160,Z3759,Z7402,Z160⟩,⟨Z926,(R (R Z4807 u76 76) u91 91),Z926,Z926⟩,⟨(R u102 Z1953 102),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6814,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3990 u76 76) u91 91),Z7564,(R u7 Z339 7)⟩,⟨Z1115,Z4923,Z1115,Z1115⟩,⟨Z2207,(R (R Z5673 u100 100) u107 107),Z2207,Z2207⟩,⟨(R u121 Z3055 121),Z6903,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4248,(R Z7752 u28 28),Z548⟩,⟨(R Z1364 u28 28),(R (R Z5097 u84 84) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2459,(R (R Z5850 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3326,(R Z7072 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4618 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R (R Z5274 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2642,Z6729,Z2642,Z2642⟩,⟨Z3528,Z7201,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7241,(R u65 Z21 65)⟩,⟨Z804,(R (R Z4700 u56 56) u120 120),Z804,Z804⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z5421 u91 91),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2665,Z6751,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R Z7450 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R (R Z4842 u76 76) u100 100),Z982,Z982⟩,⟨(R u71 Z2007 71),(R Z5552 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2872 u120 120),(R Z6839 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4048 u76 76),Z7616,(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),(R Z4982 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2258,Z2258⟩,⟨Z3123,(R Z6949 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u109 Z629 109),(R Z4376 u100 100),Z7821,(R u109 Z629 109)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5153 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2502 u110 110),Z6002,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3385,Z7103,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7276,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4739 u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5453 u91 91) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6772,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R Z7491 u28 28),(R u7 Z305 7)⟩,⟨Z1056,(R (R Z4872 u76 76) u107 107),Z1056,Z1056⟩,⟨(R (R Z2054 u38 38) u56 56),Z5586,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6866,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z453,(R (R Z4130 u84 84) u91 91),Z7668,Z453⟩,⟨(R Z1207 u56 56),(R Z5027 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u109 Z2339 109),Z5784,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3235 u64 64),Z7002,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z679,(R (R Z4478 u100 100) u107 107),Z679,Z679⟩,⟨Z1581,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1581,Z1581⟩,⟨(R u121 Z2551 121),Z6387,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3443,(R Z7135 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R Z7322 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4774 u76 76),Z909,Z909⟩,⟨Z1871,(R Z5488 u91 91),Z1871,Z1871⟩,⟨Z2758,Z6799,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R Z3903 u84 84),(R Z7526 u28 28),(R u71 Z327 71)⟩,⟨Z1095,(R Z4899 u76 76),Z1095,Z1095⟩,⟨(R Z2159 u58 58),Z5642,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,(R Z4188 u84 84),Z7725,Z503⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5063 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2425 u45 45),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u126 Z3294 126),Z7048,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4588,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5231,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6714,Z2608,Z2608⟩,⟨Z3500,Z7170,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z164,Z3775,Z7409,Z164⟩,⟨Z938,(R Z4813 u76 76),Z938,Z938⟩,⟨(R u102 (R u98 Z1962 98) 102),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6818,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3998 u76 76),Z7583,(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z4936,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,(R Z5687 u100 100),Z2242,Z2242⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6910,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4318 u91 91),(R Z7757 u28 28),Z555⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5105 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2475 u64 64),Z5856,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3339,Z7078,Z3339,Z3339⟩⟩,⟨⟨Z761,Z4658,Z761,Z761⟩,⟨(R Z1656 u94 94),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2646,Z6734,Z2646,Z2646⟩,⟨Z3546,(R Z7205 u28 28),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7216,(R u1 Z6 1)⟩,⟨Z777,Z4668,Z777,Z777⟩,⟨(R Z1680 u34 34),Z5296,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2652,Z6739,Z2652,Z2652⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3783,Z7420,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4825 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,Z5515,Z1977,Z1977⟩,⟨Z2842,Z6825,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4016 u76 76) u107 107),(R Z7590 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z4957 u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2247,Z2247⟩,⟨Z3105,(R Z6922 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z567 u28 28),(R Z4342 u91 91),(R Z7764 u28 28),(R Z567 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5121 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2485,(R (R Z5861 u56 56) u120 120),Z2485,Z2485⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R Z7251 u28 28),(R u65 Z26 65)⟩,⟨(R Z809 u76 76),Z4714,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1767,(R (R Z5431 u91 91) u100 100),Z1767,Z1767⟩,⟨Z2674,Z6757,Z2674,Z2674⟩⟩,⟨⟨(R Z269 u38 38),Z3837,Z7469,(R Z269 u38 38)⟩,⟨(R Z994 u28 28),(R (R Z4848 u76 76) u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2018 71),Z5570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,(R Z6845 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),Z4067,Z7628,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z4992 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2264,Z5770,Z2264,Z2264⟩,⟨(R u62 Z3182 62),Z6969,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4411 u56 56) u120 120),Z7828,(R u109 Z644 109)⟩,⟨Z1553,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6075,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3413,(R Z7118 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z7287,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z5469 u91 91),Z1823,Z1823⟩,⟨Z2719,(R Z6783 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z3876,Z7499,(R u7 Z315 7)⟩,⟨Z1070,(R Z4884 u76 76),Z1070,Z1070⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6875,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R (R Z4144 u84 84) u100 100),(R Z7692 u28 28),Z484⟩,⟨(R (R Z1231 u84 84) u120 120),Z5043,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5797 u107 107),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3247,Z7020,Z3247,Z3247⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1594,(R Z5209 u91 91),Z1594,Z1594⟩,⟨(R Z2582 u58 58),(R Z6542 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R Z7357 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1900 102),(R Z5493 u91 91),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2770 u125 125),Z6806,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z3947,Z7548,(R u71 Z332 71)⟩,⟨Z1103,(R Z4911 u84 84),Z1103,Z1103⟩,⟨(R u98 Z2171 98),(R (R Z5651 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3030 57),Z6895,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,Z4216,(R Z7737 u28 28),Z518⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5071 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u109 Z2431 109),Z5841,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R Z4604 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,Z5246,Z1639,Z1639⟩,⟨Z2629,Z6720,Z2629,Z2629⟩,⟨Z3509,(R Z7192 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z7223,(R u1 Z14 1)⟩,⟨Z784,(R (R Z4682 u56 56) u120 120),Z784,Z784⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5301,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2658,Z6744,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3799,Z7437,Z194⟩,⟨(R Z969 u91 91),(R Z4832 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2862,Z6832,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),(R Z4030 u76 76),(R Z7594 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z4965 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2251,(R Z5703 u100 100),Z2251,Z2251⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨(R Z572 u28 28),(R Z4350 u91 91),Z7776,(R Z572 u28 28)⟩,⟨(R Z1470 u30 30),(R (R Z5134 u84 84) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2489,(R (R Z5870 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7255 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z4724 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R Z5438 u91 91),Z1773,Z1773⟩,⟨Z2681,Z6761,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z289 102),Z3858,Z7474,(R u102 Z289 102)⟩,⟨Z1038,(R Z4863 u76 76),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R (R Z5578 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z6850,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4084,Z7641,(R u65 Z427 65)⟩,⟨Z1182,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1182,Z1182⟩,⟨(R (R Z2291 u76 76) u107 107),Z5775,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),(R Z6982 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z4434 u107 107),Z7837,Z654⟩,⟨Z1560,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z6195 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3425,Z7123,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7294,(R u65 Z66 65)⟩,⟨(R u26 Z875 26),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1827,(R (R Z5474 u91 91) u107 107),Z1827,Z1827⟩,⟨Z2741,Z6790,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R Z7512 u28 28),(R u71 Z319 71)⟩,⟨Z1075,(R Z4890 u76 76),Z1075,Z1075⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5618 u107 107),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2962 121),Z6880,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4162 u84 84),Z7698,(R (R Z490 u76 76) u90 90)⟩,⟨Z1235,(R (R Z5051 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2401,(R Z5801 u107 107),Z2401,Z2401⟩,⟨(R Z3258 u125 125),Z7037,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z705,Z4568,Z705,Z705⟩,⟨(R Z1602 u91 91),(R Z5218 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u98 Z2589 98),(R Z6562 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z155,Z3754,Z7398,Z155⟩,⟨Z919,(R (R (R Z4801 u76 76) u91 91) u100 100),Z919,Z919⟩,⟨(R u109 Z1911 109),(R Z5497 u91 91),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u62 Z2781 62),Z6811,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3980 u76 76) u84 84),Z7559,(R u7 Z336 7)⟩,⟨Z1109,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1109,Z1109⟩,⟨Z2196,(R Z5667 u100 100),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z6899,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4240,(R Z7749 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1361,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1361,Z1361⟩,⟨(R u109 Z2443 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3322,Z7069,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z5268 u107 107),Z1649,Z1649⟩,⟨Z2637,Z6725,Z2637,Z2637⟩,⟨Z3521,Z7198,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7228 u28 28),(R u1 Z18 1)⟩,⟨Z798,Z4696,Z798,Z798⟩,⟨(R u102 (R u98 Z1743 98) 102),Z5309,(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨Z2662,Z6748,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R Z7446 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z4837 u76 76),Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z6836,Z2866,Z2866⟩⟩,⟨⟨Z387,(R (R (R Z4039 u56 56) u76 76) u120 120),Z7612,Z387⟩,⟨(R u7 Z1148 7),Z4978,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,(R Z5755 u107 107),Z2255,Z2255⟩,⟨Z3119,Z6941,Z3119,Z3119⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7787,(R Z621 u45 45)⟩,⟨Z1485,(R Z5150 u84 84),Z1485,Z1485⟩,⟨Z2499,Z5959,Z2499,Z2499⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7273,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4734 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5447 u91 91) u100 100),Z1790,Z1790⟩,⟨(R Z2691 u56 56),Z6768,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u102 Z293 102),Z3862,Z7484,(R u102 Z293 102)⟩,⟨Z1051,(R Z4867 u76 76),Z1051,Z1051⟩,⟨Z2048,Z5583,Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z6863,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4108,(R Z7648 u28 28),Z436⟩,⟨Z1203,(R (R Z5018 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2332 109),Z5779,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R Z3232 u64 64),(R Z6994 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4458 u56 56) u120 120),Z7845,(R Z675 u30 30)⟩,⟨Z1574,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6266,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3433,(R Z7130 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3696,Z7300,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u26 Z884 26),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1837,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1837,Z1837⟩,⟨Z2749,Z6795,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z324 71),Z3885,Z7521,(R u71 Z324 71)⟩,⟨Z1082,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1082,Z1082⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5635 u56 56) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z496,(R (R (R Z4180 u56 56) u84 84) u120 120),Z7715,Z496⟩,⟨(R u57 Z1251 57),(R Z5059 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2411,(R Z5807 u107 107),Z2411,Z2411⟩,⟨(R Z3263 u125 125),(R Z7043 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4579 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5226 u107 107),Z1606,Z1606⟩,⟨(R u98 Z2598 98),Z6675,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3489,Z7166,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7404,Z161⟩,⟨Z928,(R (R Z4809 u76 76) u91 91),Z928,Z928⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z5502 u91 91),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u126 Z2807 126),Z6815,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3991 u76 76) u91 91),(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨Z1118,Z4927,Z1118,Z1118⟩,⟨Z2209,(R (R Z5676 u100 100) u107 107),Z2209,Z2209⟩,⟨(R (R Z3069 u91 91) u107 107),Z6905,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z550,Z4252,(R Z7753 u28 28),Z550⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,(R (R Z5851 u56 56) u120 120),Z2461,Z2461⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),(R Z4620 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),Z5276,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2643,Z6731,Z2643,Z2643⟩,⟨Z3531,Z7202,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7243,(R u65 Z22 65)⟩,⟨(R Z805 u76 76),Z4704,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z5425 u91 91),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2666,Z6752,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R Z7451 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R (R Z4843 u76 76) u100 100),Z983,Z983⟩,⟨(R u71 Z2010 71),(R Z5553 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2873 u120 120),(R Z6841 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4052 u84 84),Z7623,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z4986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R Z5759 u107 107),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6952,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z631,Z4383,Z7823,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2503 u110 110),Z6010,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3386,Z7105,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7278,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z4742 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),(R (R Z5464 u91 91) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6775,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,Z7494,(R u7 Z306 7)⟩,⟨Z1058,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1058,Z1058⟩,⟨(R Z2055 u56 56),(R (R Z5589 u100 100) u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2949 121),Z6867,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4131 u84 84) u91 91),Z7683,(R u26 Z456 26)⟩,⟨Z1210,(R Z5028 u107 107),Z1210,Z1210⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5786 u56 56) u120 120),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3242,Z7016,Z3242,Z3242⟩⟩,⟨⟨Z680,(R Z4486 u100 100),Z680,Z680⟩,⟨Z1582,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨Z2560,Z6395,Z2560,Z2560⟩,⟨Z3445,Z7138,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,Z7325,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1883,(R Z5489 u91 91),Z1883,Z1883⟩,⟨Z2761,Z6801,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R Z3915 u91 91),(R Z7527 u28 28),(R u71 Z328 71)⟩,⟨(R Z1097 u30 30),(R Z4900 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2160 u34 34) u58 58),(R (R Z5644 u56 56) u120 120),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z506,(R Z4195 u91 91),Z7727,Z506⟩,⟨(R u26 Z1296 26),(R Z5066 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2426,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2426,Z2426⟩,⟨(R u126 Z3302 126),Z7049,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4594 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5232 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z6716,Z2613,Z2613⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z165,Z3776,(R Z7413 u28 28),Z165⟩,⟨Z940,(R (R Z4817 u76 76) u107 107),Z940,Z940⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z2825,(R Z6819 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4002 u76 76) u100 100),Z7584,(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),(R Z4952 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2243,(R Z5689 u100 100),Z2243,Z2243⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6912,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4322 u91 91) u100 100),(R Z7759 u28 28),Z557⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5108 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2477 u64 64),(R (R Z5857 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3341,Z7080,Z3341,Z3341⟩⟩,⟨⟨Z770,(R (R Z4662 u56 56) u120 120),Z770,Z770⟩,⟨(R Z1658 u94 94),(R Z5283 u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2647,Z6735,Z2647,Z2647⟩,⟨Z3547,Z7208,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨Z779,Z4670,Z779,Z779⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5298,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2655,Z6741,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3784,Z7421,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R (R Z4826 u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z5516,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z6827,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4022 u76 76),(R Z7591 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4959 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R Z5698 u100 100),Z2248,Z2248⟩,⟨Z3106,Z6923,Z3106,Z3106⟩⟩,⟨⟨(R Z569 u28 28),(R Z4344 u91 91),(R Z7765 u28 28),(R Z569 u28 28)⟩,⟨Z1447,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨Z2486,(R (R Z5866 u56 56) u120 120),Z2486,Z2486⟩,⟨Z3357,(R Z7085 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7252 u28 28),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),Z4716,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1768,(R Z5433 u91 91),Z1768,Z1768⟩,⟨Z2675,Z6758,Z2675,Z2675⟩⟩,⟨⟨(R Z270 u38 38),Z3839,Z7470,(R Z270 u38 38)⟩,⟨(R Z996 u28 28),(R (R Z4859 u76 76) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),Z5573,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R Z6846 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4068,Z7630,(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R (R Z5771 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u62 Z3191 62),(R Z6972 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z646,(R (R Z4412 u56 56) u120 120),Z7830,Z646⟩,⟨Z1554,(R (R Z5163 u84 84) u107 107),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,Z7119,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z7288,(R u65 Z63 65)⟩,⟨Z859,(R Z4750 u76 76),Z859,Z859⟩,⟨Z1824,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1824,Z1824⟩,⟨Z2723,Z6786,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R Z7502 u28 28),(R u7 Z316 7)⟩,⟨Z1072,(R Z4885 u76 76),Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R (R Z5614 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6876,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4150 u84 84),(R Z7693 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1232 u120 120),(R (R Z5044 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2360 62),(R Z5798 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3254,Z7027,Z3254,Z3254⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4506 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1595,(R (R Z5213 u91 91) u107 107),Z1595,Z1595⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6543 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3455,Z7154,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,(R Z7360 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4782 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 (R u102 Z1902 102) 109),(R Z5494 u91 91),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨(R Z2771 u125 125),Z6807,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3974 u76 76),Z7550,(R u71 Z333 71)⟩,⟨Z1105,(R Z4914 u84 84),Z1105,Z1105⟩,⟨(R u98 Z2177 98),Z5652,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3031 57),Z6896,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,(R Z4218 u107 107),(R Z7738 u28 28),Z519⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5072 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,⟨Z3318,Z7059,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),(R Z4608 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R (R Z5249 u100 100) u107 107),Z1640,Z1640⟩,⟨Z2632,(R Z6721 u28 28),Z2632,Z2632⟩,⟨Z3512,Z7193,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,Z7224,(R u1 Z15 1)⟩,⟨Z787,(R (R Z4683 u56 56) u120 120),Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R Z5304 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6745,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,Z7439,(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z4833 u76 76),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6833,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R Z4032 u76 76),(R Z7595 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z4966,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2252,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2252,Z2252⟩,⟨Z3116,(R Z6936 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z599,(R Z4352 u91 91),Z7777,Z599⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2490,Z5871,Z2490,Z2490⟩,⟨Z3375,Z7093,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7258,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4727 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1779,Z1779⟩,⟨Z2682,Z6762,Z2682,Z2682⟩⟩,⟨⟨Z290,Z3859,Z7479,Z290⟩,⟨Z1044,(R Z4864 u76 76),Z1044,Z1044⟩,⟨Z2024,Z5580,Z2024,Z2024⟩,⟨(R u57 Z2942 57),Z6851,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4086 u107 107),(R Z7643 u28 28),(R u65 Z428 65)⟩,⟨Z1184,(R Z5000 u100 100),Z1184,Z1184⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5776 u56 56) u120 120),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6985,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z657,Z4442,Z7838,Z657⟩,⟨Z1564,(R Z5176 u84 84),Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z6206,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3427,Z7124,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,Z7295,(R u65 Z67 65)⟩,⟨Z877,(R (R Z4758 u76 76) u84 84),Z877,Z877⟩,⟨Z1828,(R (R Z5475 u91 91) u107 107),Z1828,Z1828⟩,⟨Z2744,Z6791,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z320 71),Z3881,Z7515,(R u71 Z320 71)⟩,⟨Z1076,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6881,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4172 u84 84),Z7712,(R Z491 u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5054 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2406,(R Z5803 u107 107),Z2406,Z2406⟩,⟨(R Z3259 u125 125),Z7038,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1603,Z1603⟩,⟨Z2590,(R Z6563 u28 28),Z2590,Z2590⟩,⟨Z3471,Z7163,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z156,Z3756,Z7399,Z156⟩,⟨Z921,(R (R Z4803 u76 76) u91 91),Z921,Z921⟩,⟨(R u109 Z1914 109),(R Z5498 u91 91),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u62 Z2790 62),Z6812,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3982 u76 76),Z7561,(R u7 Z337 7)⟩,⟨Z1112,(R Z4920 u84 84),Z1112,Z1112⟩,⟨Z2198,(R Z5668 u100 100),Z2198,Z2198⟩,⟨(R u121 Z3045 121),Z6900,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4243 u56 56) u120 120),(R Z7750 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1362 u28 28),(R (R Z5095 u84 84) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2452 u107 107),Z5848,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3323,Z7070,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R Z4614 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,Z5271,Z1650,Z1650⟩,⟨Z2639,Z6726,Z2639,Z2639⟩,⟨Z3524,Z7199,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7234,(R u65 Z19 65)⟩,⟨Z799,(R (R Z4698 u56 56) u120 120),Z799,Z799⟩,⟨(R u102 (R u98 Z1744 98) 102),(R (R Z5310 u56 56) u120 120),(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨Z2663,Z6749,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R Z7448 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,(R (R Z4839 u76 76) u100 100),Z977,Z977⟩,⟨(R u7 Z1996 7),Z5549,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z6837,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R Z4042 u76 76),Z7613,(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z4979 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z5756 u107 107),Z2256,Z2256⟩,⟨Z3120,Z6943,Z3120,Z3120⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7819,(R Z625 u45 45)⟩,⟨Z1487,(R Z5151 u84 84),Z1487,Z1487⟩,⟨Z2500,Z5962,Z2500,Z2500⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3627,Z7274,Z35⟩,⟨(R u65 Z843 65),(R (R Z4736 u76 76) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5450 u91 91) u100 100),Z1791,Z1791⟩,⟨Z2694,(R Z6769 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z294,Z3863,Z7486,Z294⟩,⟨Z1053,(R (R Z4869 u76 76) u107 107),Z1053,Z1053⟩,⟨(R Z2052 u38 38),(R (R Z5584 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2946 57),Z6864,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R Z4111 u56 56) u120 120),(R Z7650 u28 28),Z440⟩,⟨(R Z1205 u56 56),Z5020,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2334 109),(R (R Z5780 u56 56) u120 120),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3233 u64 64),(R Z6996 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4459 u56 56) u120 120),Z7849,(R Z676 u30 30)⟩,⟨Z1578,(R Z5181 u84 84),Z1578,Z1578⟩,⟨(R u121 Z2548 121),Z6322,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3437,(R Z7132 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3707,Z7305,(R u98 (R u65 Z71 65) 98)⟩,⟨Z887,(R Z4771 u76 76),Z887,Z887⟩,⟨Z1838,(R (R Z5479 u91 91) u107 107),Z1838,Z1838⟩,⟨Z2755,(R Z6796 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R Z7522 u28 28),(R u71 Z325 71)⟩,⟨Z1083,(R Z4897 u76 76),Z1083,Z1083⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z499,(R Z4182 u84 84),Z7716,Z499⟩,⟨(R u121 Z1279 121),(R Z5060 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2418,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2418,Z2418⟩,⟨(R u126 Z3291 126),Z7044,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4580 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5229,Z1614,Z1614⟩,⟨(R u98 Z2602 98),Z6695,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3495,Z7167,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3762,Z7406,Z162⟩,⟨Z932,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z932,Z932⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6816,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3992 u76 76) u91 91),(R Z7578 u28 28),(R u7 Z341 7)⟩,⟨Z1121,Z4931,Z1121,Z1121⟩,⟨Z2210,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2210,Z2210⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨Z551,(R Z4315 u91 91),(R Z7754 u28 28),Z551⟩,⟨(R Z1366 u28 28),(R (R Z5100 u84 84) u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2463,Z5852,Z2463,Z2463⟩,⟨Z3333,Z7075,Z3333,Z3333⟩⟩,⟨⟨Z754,Z4650,Z754,Z754⟩,⟨(R Z1654 u94 94),(R Z5279 u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2644,Z6732,Z2644,Z2644⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7244,(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R (R Z4710 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z5426 u91 91),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2668,Z6753,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3830,(R Z7452 u28 28),Z247⟩,⟨Z986,(R (R Z4845 u76 76) u100 100),Z986,Z986⟩,⟨(R u71 Z2012 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2874 u120 120),(R Z6842 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4055,Z7624,(R u1 Z401 1)⟩,⟨(R u71 Z1165 71),Z4987,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2260,(R Z5760 u107 107),Z2260,Z2260⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6957,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),Z4384,Z7824,(R u109 Z632 109)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5156 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2504 u110 110),Z6014,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7283,(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4745 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5466 u91 91),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6779,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z309 7),Z3873,Z7496,(R u7 Z309 7)⟩,⟨Z1060,(R (R Z4874 u76 76) u107 107),Z1060,Z1060⟩,⟨(R u102 Z2058 102),(R Z5594 u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4136 u84 84),(R Z7688 u28 28),(R u26 Z459 26)⟩,⟨Z1222,Z5037,Z1222,Z1222⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5787 u56 56) u120 120),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3243,Z7017,Z3243,Z3243⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z683,Z683⟩,⟨Z1583,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1583,Z1583⟩,⟨Z2561,(R Z6410 u28 28),Z2561,Z2561⟩,⟨Z3446,Z7140,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R Z7333 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4777 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5490 u91 91),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2766 u125 125),Z6802,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z3923,(R Z7529 u28 28),(R u71 Z329 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5646,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,Z4199,(R Z7734 u28 28),Z512⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5067 u84 84),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R Z2427 u45 45),Z5838,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u126 Z3303 126),Z7051,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4596 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5234,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6717,Z2619,Z2619⟩,⟨Z3503,Z7181,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z166,Z3778,Z7416,Z166⟩,⟨Z941,(R Z4819 u76 76),Z941,Z941⟩,⟨(R u102 Z1966 102),(R Z5508 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2836,Z6820,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R Z4010 u76 76),Z7586,(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),(R Z4953 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2244,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2244,Z2244⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6913,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,(R Z4332 u91 91),(R Z7760 u28 28),Z559⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5111 u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2478 u64 64),Z5858,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3351,Z7081,Z3351,Z3351⟩⟩,⟨⟨Z771,(R (R Z4663 u56 56) u120 120),Z771,Z771⟩,⟨(R u1 Z1672 1),Z5292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,Z6736,Z2648,Z2648⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40155 ok40155)
