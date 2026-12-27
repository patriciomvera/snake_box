import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085067) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 1026937269984608340) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 8559964871516177481748) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 125353386082390) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 125359358771296) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 828752501456273430) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 774704904928591900) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 868404) (lf 1581121) (lf 1581121)) (node (lf 140752589619408) (lf 6124994647185017716744) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522881) (lf 127555697704992) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 94564040146984) (lf 2214846491) (lf 2214846491)) (node (lf 13356277897) (lf 116561118134336) (lf 13356277897) (lf 13356277897)) (node (lf 136355080093924) (lf 828743704692031500) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342703) (lf 891813893100847152) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1204359) (lf 7113965575) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1026915279751790636) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 125358553464916) (lf 15101206733) (lf 15101206733)) (node (lf 136905775325369) (lf 7305649324896429572116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046280383705464964) (lf 1138778) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 105560230330420) (lf 105564995961004) (lf 105564995961004)) (node (lf 50033349713947) (lf 15301853284) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7305703369191469744150) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 954848888547098652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 1117004865827602486) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1044909887320227848) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125))) (node (node (lf 4362346525) (lf 6040240168) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874766020804) (lf 1026926276613275712) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906676909) (lf 7969669056758351577100) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 999906881764573252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 6040240139) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 954857684774584364) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 1026943867054456918) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105589) (lf 855785094202769428) (lf 2105589) (lf 2105589))) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 1035944469373550644) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 134702523645972) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 8560289131788860375062) (lf 3408169) (lf 3408169))) (node (node (lf 5972959255) (lf 8265096193911231774748) (lf 5972959255) (lf 5972959255)) (node (lf 55531042021381) (lf 123151745499190) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 828759099599880230) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 1026932871938015272) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1008918473160179788) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 828752500785184780) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235426332) (lf 1071978769453793374) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 319495) (lf 105562176995392) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 94565114265644) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 1026943867054456922) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3187075) (lf 7969903248337021779988) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 136348502573176) (lf 5436088337) (lf 5436088337)) (node (lf 104465551409306) (lf 7114276916) (lf 104465551409306) (lf 104465551409306)) (node (lf 14966964382) (lf 8559919828922833928200) (lf 14966964382) (lf 14966964382)) (node (lf 3424565) (lf 101166210138144) (lf 3424565) (lf 3424565))) (node (node (lf 711654513434574986) (lf 8412724189696705167388) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 126450951569462) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 8191237149027105013768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 8560145025396877279270) (lf 3506533) (lf 3506533))) (node (node (lf 94569074278532) (lf 8456421416) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027697804) (lf 9150593979034708475980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 936849886958714892) (lf 1859795) (lf 1859795)) (node (lf 9060139048) (lf 8781650087062056714310) (lf 9060139048) (lf 9060139048))))) (node (node (node (node (lf 155659) (lf 3624304651) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 918828887084269612) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1117009263874195540) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 1106006) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 5771804724) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 15033253984) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 8191093041535610290198) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 864776894657495068) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 1032244) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 7969669054559328321544) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 999917870841004064) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 11543085096) (lf 2080595991) (lf 2080595991)) (node (lf 15638143175) (lf 105560230510656) (lf 15638143175) (lf 15638143175)) (node (lf 109412288176133265261609034) (lf 7453151215494289850380) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424627) (lf 1071957878195994672) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 1138740) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 94566456148012) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322190992) (lf 14227947604) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 8191093040436098662420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 385035) (lf 1026943869403299936) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 112155958018100) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 15436071014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 891813891356016662) (lf 3293467) (lf 3293467))) (node (node (lf 5838725143) (lf 7822284264148849655836) (lf 5838725143) (lf 5838725143)) (node (lf 6644392003) (lf 1026937269984591926) (lf 6644392003) (lf 6644392003)) (node (lf 107598678058756990325784612) (lf 828752500516749320) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260753) (lf 855785095276511268) (lf 3260753) (lf 3260753))) (node (node (lf 6510092321) (lf 442408) (lf 6510092321) (lf 6510092321)) (node (lf 1044953874766020744) (lf 105561572851776) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826438324327) (lf 6272586616372495335436) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441021) (lf 999907981276201030) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 126453166161974) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1035953265466703958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 936849887495585812) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 15436177510) (lf 1695903) (lf 1695903)) (node (lf 1573049) (lf 116556688949300) (lf 1573049) (lf 1573049)) (node (lf 53332690001951) (lf 999917872384557144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 101165404782618) (lf 3244331) (lf 3244331))) (node (node (lf 5972860937) (lf 116558702215196) (lf 5972860937) (lf 5972860937)) (node (lf 14295802051) (lf 737334) (lf 14295802051) (lf 14295802051)) (node (lf 56631493189671) (lf 8191120055436793167880) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 8560081975002093977638) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 112158642372648) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1117004865827684428) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (node (lf 954848891969896476) (lf 8560181067388035842110) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1368199) (lf 13690830859) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 123153758814298) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 8560289130689348747284) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 864776894657396764) (lf 14026940557) (lf 14026940557)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 6051198663690790535176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 909820588183601184) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 1008892086894460956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8456585270) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3228009) (lf 8191246172719034187814) (lf 3228009) (lf 3228009))) (node (node (lf 1026915284114751620) (lf 8456454184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 8191246158425383026700) (lf 991349) (lf 991349)) (node (lf 123154362794024) (lf 8191327260602071187536) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 548899) (lf 116557561364532) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 1008900880973856812) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 116555346821204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 765693303332274196) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 8456421387) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 7113982004) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930389) (lf 15033417824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 7231871356900223533078) (lf 3293455) (lf 3293455))) (node (node (lf 5704687637) (lf 85767947190300) (lf 5704687637) (lf 5704687637)) (node (lf 106115557171377) (lf 954875276826345526) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 6493947543058389352456) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 6494001601647080685604) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 112155286732840) (lf 6375596055) (lf 6375596055)) (node (lf 14027366537) (lf 1026926274868363328) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 8191327243009885143088) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 105562176487478) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 14228111444) (lf 5704933443) (lf 5704933443)) (node (lf 9445854496202495295672) (lf 7969741118750436147220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187979) (lf 15033171975) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 112157300195380) (lf 3691405347) (lf 3691405347)) (node (lf 6241869901) (lf 16644030584) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 999900282413105174) (lf 3440925) (lf 3440925))) (node (node (lf 86871553228934) (lf 918820091930968092) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 116556688949302) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 8191093033839028895752) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 1044936279626416164) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 954868679756480552) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 954875277229064268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 747674506507845644) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359103) (lf 972888582535184458) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 1138742) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1008900880974135340) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974708232082422267924) (lf 15435874390) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 1071957876316946452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1140957193) (lf 1138794) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 126450683002932) (lf 16644571321) (lf 16644571321)) (node (lf 69825364418639) (lf 6051162634893771505672) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 8781650062872800903194) (lf 3522861) (lf 3522861))) (node (node (lf 1261056276323024904) (lf 1026906483659030556) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125908377182403) (lf 1035951066443415606) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643239) (lf 8191147077034557440008) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225))) (node (node (lf 29140078338083) (lf 1026937269984591912) (lf 29140078338083) (lf 29140078338083)) (node (lf 100344827939109294114947084) (lf 1035940071327088716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091)) (node (lf 1035913685531148316) (lf 8781695118660283990078) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 9740061023700435124228) (lf 116554273030155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1008900882987483180) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 15435874394) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 101165136347158) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 1026906483658653724) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 1117015860944044084) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600452128) (lf 7010429355525432049672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244351) (lf 936845484885409824) (lf 3244351) (lf 3244351))) (node (node (lf 10478164982626875768844) (lf 136349911810076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504384708614) (lf 7822338327135587500096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 8560289124092278980616) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441003) (lf 8560289140584953397286) (lf 3441003) (lf 3441003))) (node (node (lf 56628003282983) (lf 125351439925288) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 13691076684) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 675621310113693716) (lf 2040053) (lf 2040053)) (node (lf 1105960) (lf 8560289168072744091736) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1204357) (lf 9328836660) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 94566456131628) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513262256791076880) (lf 8412724220483030745172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1693419988130267224) (lf 1071938082556870676) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112711552835717) (lf 125353654517850) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 918839882200645684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52233044189267) (lf 15301689444) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293463) (lf 8191102048734865047574) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670533) (lf 10469408796) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231151800) (lf 1026932871938015286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 101164196823048) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7969741127546529169444) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 426024) (lf 12819095703) (lf 12819095703)) (node (lf 15638143185) (lf 8412724209487914467392) (lf 15638143185) (lf 15638143185)) (node (lf 7315693645) (lf 6124994649384040972300) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 999903583229689918) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 116557292929078) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 918828889097732140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 126450683035734) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 7674611227969055965204) (lf 1007725) (lf 1007725))) (node (node (lf 1695889) (lf 1117015860944044043) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703204) (lf 116554004594740) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321693) (lf 666609718516678668) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 8191210135125922136086) (lf 3227943) (lf 3227943))) (node (node (lf 2214780949) (lf 112160655638556) (lf 2214780949) (lf 2214780949)) (node (lf 1613893) (lf 7114244150) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 7305658325498614562824) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539285) (lf 8191291207615796346916) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 105560230330408) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 116561923440716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902830) (lf 891789696731185164) (lf 16040902830) (lf 16040902830)) (node (lf 3473791) (lf 999917876880851032) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1116987273641639980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 8456585302) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018049) (lf 7969876226739257507860) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 16643981323) (lf 2214731785) (lf 2214731785)) (node (lf 104466222563498) (lf 8456421428) (lf 104466222563498) (lf 104466222563498)) (node (lf 123160269275294) (lf 7305541231908302716936) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 972867685371379744) (lf 3309873) (lf 3309873))) (node (node (lf 85232590831888008332066826) (lf 1026906483659063324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 123153758814262) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526567) (lf 972878683709308936) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 1044936279760633894) (lf 3375461) (lf 3375461))) (node (node (lf 29140078338053) (lf 6040502312) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912724033677) (lf 112158642487372) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 8191147079233580695564) (lf 2023669) (lf 2023669)) (node (lf 1116978478823964700) (lf 8191264204709729747014) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 352267) (lf 116557293273172) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 16643981402) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1044917583901622294) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 1117018059967332404) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 8191020976244990836744) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 108863999754272) (lf 3375425) (lf 3375425))) (node (node (lf 103364630364300) (lf 864785690750451752) (lf 103364630364300) (lf 103364630364300)) (node (lf 1035941177349128326) (lf 112163071557696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 6051198665889813790732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162479) (lf 7969903260431649685546) (lf 3162479) (lf 3162479))) (node (node (lf 88859811084653856798556166) (lf 126452293746728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 13691240524) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 828744804740546580) (lf 8523817079) (lf 8523817079)) (lf 9329164328))))) (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 1032232) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040730831) (lf 1035944469373567060) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 6051225691885624573972) (lf 8523800663) (lf 8523800663))) (node (node (lf 1663115) (lf 126452897726550) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 11543756844) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 9150612004428334268512) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 7453223278585886048278) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 35738356162593) (lf 136347495776308) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 972888576092618784) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1008900880973791272) (lf 2214846487) (lf 2214846487)) (node (lf 14564335815) (lf 9150539929242110165056) (lf 14564335815) (lf 14564335815)) (node (lf 61030076801099) (lf 7010429357724455305228) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 972878686393663536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 7113965579) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 94565113970732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027432081) (lf 9150611997831264501844) (lf 14027432081) (lf 14027432081)) (node (lf 141303956185305) (lf 7453223277486374420500) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7527046286980976582794) (lf 136348770959450) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 12885426228) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 15435907174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 7674638250666331865110) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747780) (lf 1008892084880850972) (lf 116558702747780) (lf 116558702747780)) (node (lf 4765294659) (lf 112158642372662) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 6125057697579801018376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 7305703376888051138596) (lf 3178833) (lf 3178833))) (node (node (lf 6509830173) (lf 125351036895272) (lf 6509830173) (lf 6509830173)) (node (lf 972891882010476680) (lf 126456722931776) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906480301) (lf 8191029985643268849676) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 1044942878038360132) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483200005) (lf 123154362794038) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 954857685043019820) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 15033172054) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 882806691967041556) (lf 2105581) (lf 2105581))) (node (node (lf 1433735) (lf 126453166194790) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 116555346772020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 101165002874900) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 738675003700281370) (lf 3457321) (lf 3457321))) (node (node (lf 5972877321) (lf 8412670146501176623132) (lf 5972877321) (lf 5972877321)) (node (lf 11953868503918561476612) (lf 125351037190198) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616135) (lf 8781397851398063046664) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 7305703377987562766374) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 112157300195368) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1026932871938097228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 7453223273088327909388) (lf 1007735) (lf 1007735)) (node (lf 85770967089180) (lf 1071984267011932264) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 581639) (lf 105561572507659) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 11543461932) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 123152416637018) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 7969930269934786052116) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 774704900767809564) (lf 5436219409) (lf 5436219409)) (node (lf 1581245) (lf 737332) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 972868784883023904) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 15435874358) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 7453376393276635529224) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 8781505954281794551846) (lf 3539301) (lf 3539301))) (node (node (lf 125355869642914) (lf 125351037190184) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062962225558880396) (lf 1008918475173527628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 999900281742016524) (lf 1859763) (lf 1859763)) (node (lf 105562176487464) (lf 8191291228506517274698) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 286731) (lf 105562176487476) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 954857684640104492) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 1008922871206723668) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 8781343814799604269076) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 1138774) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 6040240180) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1117015860944126048) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 918820090991247388) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691421881) (lf 136347898544180) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806307) (lf 8191029983444245594120) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 1044953867785797664) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 94566456066088) (lf 4228112411) (lf 4228112411)) (node (lf 14564253833) (lf 12885606464) (lf 14564253833) (lf 14564253833)) (node (lf 109412288176133265261609002) (lf 7674512144379207122956) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506547) (lf 8191237171017337569328) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597579) (lf 136348502523956) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 8412580083304722071596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1117009263874359380) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 8560027921910960783380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 385031) (lf 1035951068658057312) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 112156226453556) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 16643981418) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326235) (lf 909828289865531414) (lf 3326235) (lf 3326235))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 13356277955) (lf 116555346772022) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 7305649318299359805448) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293521) (lf 891813892295540772) (lf 3293521) (lf 3293521))) (node (node (lf 53330676293649) (lf 136347495350312) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044953874766004360) (lf 136352327729216) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61030076833839) (lf 828747003226963980) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 1044943977549987910) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 9060565046) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 125351439925334) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 972878684514615316) (lf 1941693) (lf 1941693))) (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 6040502324) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701903) (lf 5460866824533992112136) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 5972959241) (lf 9150539909450900865052) (lf 5972959241) (lf 5972959241)) (node (lf 15369543875) (lf 136347495645238) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 8781442903887011250214) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 116554004594728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 112158642454604) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7453232280287582666764) (lf 1007715) (lf 1007715)) (node (lf 954848892238331932) (lf 8781541996272953114686) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 65427317923927) (lf 125351439925338) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326211) (lf 828747003898052630) (lf 3326211) (lf 3326211))) (node (node (lf 11879456905) (lf 918820090991149084) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 1035951066443415604) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 6124985639985762959368) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 999892582073188384) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 16643981366) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 8191291192222633558024) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 8191291208715307974694) (lf 3309929) (lf 3309929))) (node (node (lf 125355869642884) (lf 1026943867054456872) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 1026932873683042380) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 7969903243938975268876) (lf 958565) (lf 958565)) (node (lf 126453166161960) (lf 8560262142076933308496) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771788295) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1026915279751774252) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 14227816532) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164312) (lf 101165002129428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112711552868493) (lf 123151745499143) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 442420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711885013) (lf 1117015861346893920) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 1008892084880834588) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197695665) (lf 112155958018102) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 738665108095631368) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 5771788328) (lf 10671579287) (lf 10671579287)) (node (lf 15638143173) (lf 1035933474257322048) (lf 15638143173) (lf 15638143173)) (node (lf 7315742821) (lf 8781316788803793485836) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 882809992917844030) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 112155286749191) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 918828887755554860) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1117009264277127252) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 8191102047635353419796) (lf 1040507) (lf 1040507))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 13690830900) (lf 3691405331) (lf 3691405331)) (node (lf 6241869853) (lf 747672312786239496) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089))) (node (node (lf 86871553228934) (lf 8265060165114212745244) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 6040502326) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 8560027915313891016712) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 1071957877390688292) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 105558888153128) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538449985582) (lf 765688905285763084) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3383707) (lf 972891881070067792) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 136348502523958) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1026915279752052780) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 126452293746774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 7969849205141493235732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731789) (lf 136348502524010) (lf 2214731789) (lf 2214731789)) (node (lf 12819341483) (lf 7114244148) (lf 12819341483) (lf 12819341483)) (node (lf 69825364418591) (lf 6124949611188743929864) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178801) (lf 747687700647411744) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323008520) (lf 1035913683047989276) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14295867589) (lf 123152416636982) (lf 14295867589) (lf 14295867589)) (node (lf 131407277777063) (lf 8560081958509419560968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 936849888703545382) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 116555346772008) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939107644646129676) (lf 112157300310092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 7969759128750899150860) (lf 811059) (lf 811059)) (node (lf 10469212167) (lf 8191246189211708604484) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 79174032212100) (lf 1035944471588290644) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 868442) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 891795194289324054) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 1035913683047612444) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211743) (lf 123153758814260) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944727638820388896) (lf 7305577260705321746440) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 972874282441244704) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 10470015004) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 918839882871832640) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500738601) (lf 5534689831825006821388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457387) (lf 8781650069469870669862) (lf 3457387) (lf 3457387))) (node (node (lf 56628540153895) (lf 15301640232) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1117004865827848268) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 6051207677487115059220) (lf 2007269) (lf 2007269)) (node (lf 327691) (lf 8781650096957661364312) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1335429) (lf 6040223755) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 918828887084285996) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448525) (lf 1008922871877861460) (lf 14027448525) (lf 14027448525)) (node (lf 141303956300009) (lf 6125057704176870785044) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 112711552966797) (lf 7114276875) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 1008911876090232884) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189259) (lf 1117018059967381604) (lf 52233044189259) (lf 52233044189259)) (node (lf 3408153) (lf 6494019608349008805910) (lf 3408153) (lf 3408153))) (node (node (lf 85771907383428) (lf 1116978477548339228) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151792) (lf 1035940071326974006) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139264581) (lf 936823494652723208) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 8191102056431446442020) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 8456142888) (lf 14966579351) (lf 14966579351)) (node (lf 14564335753) (lf 8486511185782886891584) (lf 14564335753) (lf 14564335753)) (node (lf 7315693613) (lf 6272568601973985820684) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 909834889216999492) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 116553870131211) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 116562394103954) (lf 7114276950) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007709) (lf 828759098391920660) (lf 1007709) (lf 1007709))) (node (node (lf 1302667) (lf 15301640199) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703188) (lf 116554273030196) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820749) (lf 1103463281961631756) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711))) (node (node (lf 1543675913) (lf 9150503880653881835548) (lf 1543675913) (lf 1543675913)) (node (lf 55530505150531) (lf 704566) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 7674593206973476683784) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359063) (lf 8560226089090658467876) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532298) (lf 9150539935839179931724) (lf 113263389532298) (lf 113263389532298)) (node (lf 131407076245678) (lf 909804095509102604) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 1044953873154637912) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 1035933476472012864) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 94566456410156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 16643981398) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 7969885233938512265236) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 16644137080) (lf 3288473609) (lf 3288473609)) (node (lf 104466222563482) (lf 123151745499188) (lf 104466222563482) (lf 104466222563482)) (node (lf 15034212510) (lf 7453115184498247565320) (lf 15034212510) (lf 15034212510)) (node (lf 3326257) (lf 999889283538255904) (lf 3326257) (lf 3326257))) (node (node (lf 10404368998033136959498) (lf 10469720092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295801989) (lf 125351439925302) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 999900281473581064) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 1071957877524906022) (lf 3391845) (lf 3391845))) (node (node (lf 55528894341157) (lf 123151745466408) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 8412724216084984234060) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 8560081960708442816524) (lf 2023651) (lf 2023651)) (node (lf 85770362912779) (lf 8781560015069509140550) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 614411) (lf 6040502279) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 11543593004) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 1032282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 6125057705276382412822) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 125352782102580) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062288) (lf 8559955857719852957704) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408193) (lf 114361557975072) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 918828887084204072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14027382981) (lf 918839885556187200) (lf 14027382981) (lf 14027382981)) (node (lf 15638257893) (lf 6124985642184786214924) (lf 15638257893) (lf 15638257893)) (node (lf 3244399) (lf 8191291210914331230250) (lf 3244399) (lf 3244399))) (node (node (lf 88859811120685952419553286) (lf 868392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 1117004866230616140) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7305586274501646270484) (lf 8121147495) (lf 8121147495)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 286725) (lf 1116987274916986924) (lf 286725) (lf 286725)) (node (lf 126455515504774) (lf 94561624293420) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198023) (lf 116555346788436) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 6125012668180596998164) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 126453166162006) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1116987274044571692) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 126458870415456) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 7674584207470803320854) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 774704906270769180) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 8456585268) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 999910174259494944) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 1026915279751708712) (lf 4228128799) (lf 4228128799)) (node (lf 15638077639) (lf 105559156768832) (lf 15638077639) (lf 15638077639)) (node (lf 61030076604459) (lf 7231790286609372577804) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 999900284157935664) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597575) (lf 1105972) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 11543167020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 126458065109076) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 7674584206371291693076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7527046286980775231620) (lf 9060728922) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 105561572507700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 126452293779558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 7969786155846221561878) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 1026906483658768412) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 116554273030198) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 6272631650169745866760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211601) (lf 7969786163542802956324) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293661) (lf 126450682740776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044949476048404616) (lf 1035933475868033088) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307430383788) (lf 6051225687487578062860) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391869) (lf 1071964475802632260) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 125353386082358) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 8412670155297269645356) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076869) (lf 1117015860944044118) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105533) (lf 891813891221798932) (lf 2105533) (lf 2105533))) (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 14227767348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 134702523662358) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 747682203089240090) (lf 3522857) (lf 3522857))) (node (node (lf 2214764553) (lf 8486457122796149047324) (lf 2214764553) (lf 2214764553)) (node (lf 11953940561512599404548) (lf 126450683035702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616103) (lf 6494019600652427411464) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 7969786164642314584102) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 13690830888) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1035940071327055948) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7969732107153134878732) (lf 974947) (lf 974947)) (node (lf 85771235524636) (lf 7969885257028256448574) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1122439) (lf 112159514869836) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1116987273641672748) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 15033172058) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 8191327227616722354196) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 85765396955164) (lf 9731940489) (lf 9731940489)) (node (lf 1548461) (lf 136347495645236) (lf 1548461) (lf 1548461)) (node (lf 53332690018385) (lf 5682263782215928414216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 999890383049900064) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 868406) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 8191246156226359771144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 8191237165519779430438) (lf 3359079) (lf 3359079))) (node (node (lf 1026915284114751620) (lf 7114276904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027648652) (lf 1026932872340865100) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 1044936278015803404) (lf 1728691) (lf 1728691)) (node (lf 116557292929064) (lf 8191327257303536304202) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 548875) (lf 112159514787892) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 94563771777068) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 1026937269984641108) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 738671705165398036) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 136348502523990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 123151745204276) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967257) (lf 123153758896224) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 6494001593950499291158) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 954848888547082268) (lf 3557007381) (lf 3557007381)) (node (lf 106115691389105) (lf 1008911876090232886) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 8559964864919107715080) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1044957166320730144) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 3624304680) (lf 6375596059) (lf 6375596059)) (node (lf 15637995657) (lf 1116998268757917760) (lf 15637995657) (lf 15637995657)) (node (lf 109412288167125515646877738) (lf 7969660049559096819724) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539315) (lf 8191246178216592326704) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335443) (lf 136348770959412) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 864785693569187884) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 116556689129556) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 6494001592850987663380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647215) (lf 123154362876000) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 1032298) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 936849887629803542) (lf 3375389) (lf 3375389))) (node (node (lf 47832447049751) (lf 7822338307344378200092) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624713411) (lf 14227767350) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 7674584199774221926408) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 972878685588357156) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919820304) (lf 8456159272) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 12885934144) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 7453178237092054122508) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 1071965575314260038) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 1105974) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 954857687458938924) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 15301640278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864851644) (lf 999900282278887444) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 7600842271574581133446) (lf 126452897923174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 123151745466420) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 5682227753418909384712) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440941) (lf 7453250302382673575962) (lf 3440941) (lf 3440941))) (node (node (lf 1261056276323024916) (lf 85767947468828) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111747289283) (lf 8456454198) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 7305703361494888349704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 116554273030184) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 1008918473160212556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007699) (lf 8191102043237306908684) (lf 1007699) (lf 1007699)) (node (lf 85770967367708) (lf 8191327250706466537534) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1122313) (lf 116557292945492) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 15301640282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 738672804677025814) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 954848888546983964) (lf 14026940553) (lf 14026940553)) (node (lf 12684992669) (lf 123152416636980) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 6493920521460625080328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 882802288551657504) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875817996) (lf 126454307012636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 1032246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 8560226073697495678984) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 8560226090190170095654) (lf 3359083) (lf 3359083))) (node (node (lf 30239321546787) (lf 1035951066443415592) (lf 30239321546787) (lf 30239321546787)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 8191327223218675843084) (lf 958549) (lf 958549)) (node (lf 9329000488) (lf 8560289163674697580624) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 1106053) (lf 9060401204) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 94565113954348) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 1117009263874228308) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 972858889278324756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 125353386082394) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 136347495350324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 126459138850916) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 7674593214670058078230) (lf 3227927) (lf 3227927))) (node (node (lf 46732801122309) (lf 1026906483658752028) (lf 46732801122309) (lf 46732801122309)) (node (lf 869299194305118384) (lf 112156226453558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 747672307484590088) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 14564237449) (lf 12885639232) (lf 14564237449) (lf 14564237449)) (node (lf 7315742797) (lf 675616912067182604) (lf 7315742797) (lf 7315742797)) (node (lf 3424633) (lf 891817192172601406) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 112155286749195) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 918828888023990316) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 123151745499222) (lf 5839151171) (lf 5839151171)) (node (lf 1007723) (lf 8560036929110215540756) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1117004865827602484) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 134702523547656) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407))) (node (node (lf 10134634630) (lf 8412634117704157593628) (lf 10134634630) (lf 10134634630)) (node (lf 14161633475) (lf 123151745466422) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 6494001586253917896712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 7969849213937586257956) (lf 3473749) (lf 3473749))) (node (node (lf 6644080675) (lf 1008911876090232872) (lf 6644080675) (lf 6644080675)) (node (lf 113813212455107) (lf 8412670172889455689804) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 792710503452639244) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408255) (lf 999913478834339920) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 136348770959414) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 94565114232876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400518164) (lf 868438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 7453367392674450538516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288473613) (lf 136348770959466) (lf 3288473613) (lf 3288473613)) (node (lf 12819194011) (lf 704564) (lf 12819194011) (lf 12819194011)) (node (lf 105784551419033653416149022) (lf 6272523563778688778248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 792723697592205344) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 10469687324) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 15033172022) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288167) (lf 855785093397463048) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 972878685722574886) (lf 3490145) (lf 3490145))) (node (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114897932) (lf 13690945612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 7453277316283856453644) (lf 679987) (lf 679987)) (node (lf 10469212171) (lf 8191327254005001420868) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 125355869110316) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 136347495776346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 972859988789952534) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 10469310492) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 125351439925300) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 1044931877552914464) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 94561490010152) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 8486421113790339317824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760168) (lf 5682263784414951669772) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3506539) (lf 7969786166841337839658) (lf 3506539) (lf 3506539))) (node (node (lf 56628540203047) (lf 125352782102568) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 112158642618444) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 6124994653782087483412) (lf 2007253) (lf 2007253)) (node (lf 1138728) (lf 8781695136252470034526) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1597573) (lf 1597573)) (node (lf 10920940888539839889416) (lf 94563771793452) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123709085573325) (lf 123159530176596) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456473) (lf 6493992585651732906004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6346382602072256233604) (lf 1106010) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 125352782151780) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 828759098526138390) (lf 3490073) (lf 3490073))) (node (node (lf 116558702747794) (lf 85770363109404) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231119024) (lf 112157300195382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139264549) (lf 972852292208558088) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667))) (node (node (lf 14966841503) (lf 112155286749224) (lf 14966841503) (lf 14966841503)) (node (lf 15638077577) (lf 123158187999296) (lf 15638077577) (lf 15638077577)) (node (lf 7315497005) (lf 6493929530858903093260) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 936856486981271620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 9060401206) (lf 1409392645) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 9150503889449974857772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 737366) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7969786154746709934100) (lf 893021) (lf 893021))) (node (node (lf 1433739) (lf 15301927012) (lf 1433739) (lf 1433739)) (node (lf 11363716796102272647188) (lf 1008922871206674484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820701) (lf 666609718919331852) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 7969903249436533407766) (lf 3309863) (lf 3309863))) (node (node (lf 5972877333) (lf 954848888681562140) (lf 5972877333) (lf 5972877333)) (node (lf 55531042021443) (lf 136347495612470) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 7969741112153366380552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408215) (lf 8191327236412815376420) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 112156226453544) (lf 12013838499) (lf 12013838499)) (node (lf 112163810721930) (lf 954875279644983372) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040706222) (lf 972854491231813644) (lf 16040706222) (lf 16040706222)) (node (lf 3539327) (lf 1071975470918910040) (lf 3539327) (lf 3539327)))) (node (node (node (lf 73735) (lf 12885426187) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 1008900880974168108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307415701) (lf 1032278) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303889002688) (lf 8560181044298291658772) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5435957257) (lf 1106046) (lf 5435957257) (lf 5435957257)) (node (lf 104466222497946) (lf 125351037190196) (lf 104466222497946) (lf 104466222497946)) (node (lf 123160269275294) (lf 7969624018563054534664) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 1044925280483049504) (lf 3375413) (lf 3375413))) (node (node (lf 10671595675) (lf 1116978477548650524) (lf 10671595675) (lf 10671595675)) (node (lf 15369543813) (lf 15301640246) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 1044936277747367944) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 7305766428382346068006) (lf 3424613) (lf 3424613))) (node (node (lf 125905692565667) (lf 125351037157416) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697860) (lf 8486511192379956658252) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 882806691430170636) (lf 2023635) (lf 2023635)) (node (lf 9060122664) (lf 8191327255104513048646) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 1155211) (lf 6040502283) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 136347898544218) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 6272631657866327261206) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 774704903854850076) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893667069982) (lf 15435874356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140752589668568) (lf 675614713043927048) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 118759604551712) (lf 3440961) (lf 3440961))) (node (node (lf 103364630315148) (lf 954857684640038952) (lf 103364630315148) (lf 103364630315148)) (node (lf 14564253893) (lf 954868679890862144) (lf 14564253893) (lf 14564253893)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103)) (node (lf 3285391) (lf 8560289142783976652842) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 136347495776296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 116554273046612) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7674521155976508391444) (lf 8121147479) (lf 8121147479)) (lf 94565113888775))))) (node (node (node (node (node (lf 548869) (lf 9060139060) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 864785690750517292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 14227783764) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 6272586620770541846548) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 7114244107) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 116553870131252) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1035951068054077536) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 7969732112650693017622) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 85765531271196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 16643981364) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 7305586267904576503816) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 1044949469739221024) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 1035922479140667432) (lf 6375612447) (lf 6375612447)) (node (lf 14027382921) (lf 1008911876090413120) (lf 14027382921) (lf 14027382921)) (node (lf 58830516477995) (lf 7305577262904345001996) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 1044936280431722544) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 425995) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1116987273641377836) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 1035944470984310868) (lf 15101206673) (lf 15101206673)) (node (lf 136904835801273) (lf 7969732111551181389844) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253969) (lf 8456454155) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 954875276826345524) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357895706) (lf 136354877866086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 8191147084731138834454) (lf 3277083) (lf 3277083))) (node (node (lf 5838659603) (lf 10469425180) (lf 5838659603) (lf 5838659603)) (node (lf 5033746499) (lf 1008922871206674486) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 6493992579054663139336) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244369) (lf 8560081973902582349860) (lf 3244369) (lf 3244369))) (node (node (lf 6509830161) (lf 7113981992) (lf 6509830161) (lf 6509830161)) (node (lf 1044953874094915720) (lf 12885770304) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 972886383511928902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 126452897726518) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 954857686116761644) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076821) (lf 123153758814294) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 909828289731313684) (lf 2007277) (lf 2007277))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1117009263874179124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 16443179040) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 765696601867157530) (lf 3195179) (lf 3195179))) (node (node (lf 5972959253) (lf 954848890023739420) (lf 5972959253) (lf 5972959253)) (node (lf 11953940565910645915652) (lf 7114276918) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273252903) (lf 7305676339897124077576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 8191147093527231856678) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 1117004865827602472) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688581) (lf 13690912844) (lf 51132458688581) (lf 51132458688581)) (node (lf 974931) (lf 6494001588452941152268) (lf 974931) (lf 974931)) (node (lf 918820095219302428) (lf 8191246185913173721150) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1237127) (lf 112156226453515) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 94566456442924) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070629994644) (lf 1117015860944044122) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260675) (lf 8781623037976501747732) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 85765531172892) (lf 11879456909) (lf 11879456909)) (node (lf 1548445) (lf 8456454196) (lf 1548445) (lf 1548445)) (node (lf 53332690018337) (lf 666607513789169672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 1044926379994693664) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 136347495776310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 8560181037701221892104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 7969885243834116915238) (lf 3457383) (lf 3457383))) (node (node (lf 125355399856260) (lf 737320) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7453340366678639755276) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 9060401192) (lf 8560289160376162697290) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 286739) (lf 116557292929076) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 94564040212524) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 1035944469373599828) (lf 16040845519) (lf 16040845519)) (node (lf 16645021926) (lf 747678904554356756) (lf 16645021926) (lf 16645021926))) (node (node (lf 81000834017453136398098442) (lf 9060728918) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622121) (lf 125351036895284) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272277) (lf 136354475212896) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 5704491029) (lf 85767678754844) (lf 5704491029) (lf 5704491029)) (node (lf 141300197744825) (lf 12885426230) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181459523) (lf 693629111553441800) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 1071978764487606304) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 105557411659816) (lf 4228112407) (lf 4228112407)) (node (lf 15638077637) (lf 105561572687936) (lf 15638077637) (lf 15638077637)) (node (lf 109412288176132714901618730) (lf 8191020978444014092300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3252619) (lf 8191291214212866113584) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 9060728884) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 136353669906516) (lf 6107603027) (lf 6107603027)) (node (lf 9187586568371679461560) (lf 828753600833699860) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81605370723245044590002182) (lf 123154631311456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 1026932871938015284) (lf 3557187603) (lf 3557187603)) (node (lf 6241869909) (lf 136347898544234) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 972878684648833046) (lf 3391773) (lf 3391773))) (node (node (lf 84023517546408279781031942) (lf 918820091662532636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 1117009263874179126) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 7969732104954111623176) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375445) (lf 999900283352629284) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 918839882200645672) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 954875276960628812) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 738667307118886924) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539325) (lf 936859785516154954) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 442379) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 94564040491052) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 125352782102614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 1044936278552674324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 868363) (lf 1187857) (lf 1187857)) (node (lf 2031801) (lf 125351037157428) (lf 2031801) (lf 2031801)) (node (lf 69825364451415) (lf 630578716770140168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 936849887898239002) (lf 3457325) (lf 3457325))) (node (node (lf 1261056275651919880) (lf 1008892084881113116) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907840311491) (lf 1026943867054456886) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 7969786148149640167432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 891813892429758502) (lf 3375457) (lf 3375457))) (node (node (lf 55528088969251) (lf 1008922871206674472) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939109294114947140) (lf 1026932871938129996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 8560036924712169029644) (lf 1007667) (lf 1007667)) (node (lf 1026906486276390940) (lf 8560262132181328658494) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 2751537157) (lf 116554004594699) (lf 2751537157) (lf 2751537157)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 125352782102618) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 747680004065984534) (lf 3416479) (lf 3416479))) (node (node (lf 14027202705) (lf 1008892084880736284) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 15033172020) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 828743704423596040) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 891809487940616224) (lf 3522871) (lf 3522871))) (node (node (lf 10478164980977407000588) (lf 10469851164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736546106338197510) (lf 136347898544182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 8191327221019652587528) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391851) (lf 8191327237512327004198) (lf 3391851) (lf 3391851))) (node (node (lf 56627600613411) (lf 15033172008) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 5682272796012252938260) (lf 958517) (lf 958517)) (node (lf 327687) (lf 8781650092559614853200) (lf 327687) (lf 327687))))) (node (node (node (node (lf 1138821) (lf 5771788299) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 11543150636) (lf 57727649128485) (lf 57727649128485)) (node (lf 1513254010252525584) (lf 116556688998484) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1693419988264583256) (lf 1044916484389994516) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112710479093893) (lf 125351037190155) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 8456159284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 1035953267077333092) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 1035913683047710748) (lf 117108525670547) (lf 117108525670547)) (node (lf 9445602264933595545776) (lf 1008918473160097846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 792708304429383688) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 7113965608) (lf 14966579355) (lf 14966579355)) (node (lf 15637979273) (lf 105561572720704) (lf 15637979273) (lf 15637979273)) (node (lf 7315742765) (lf 6051207673089068548108) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 972881985465417790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 112159514787894) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 8412634126500250615852) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 125351037190230) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 7453250299084138692628) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 1117015860944044039) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 112158642372660) (lf 1466515) (lf 1466515)) (node (lf 6510321741) (lf 891787500862357512) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 7969849206241004863510) (lf 3211559) (lf 3211559))) (node (node (lf 10604437638) (lf 918820093004709916) (lf 10604437638) (lf 10604437638)) (node (lf 15235375299) (lf 125351037157430) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229124) (lf 828753600028393480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 7969885242734605287460) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 1026926274868150312) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 954875278302806092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 101164465258508) (lf 16040902862) (lf 16040902862)) (node (lf 3441023) (lf 1044949475108126800) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 9060728886) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 11543429164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 136347495776342) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 12013887643) (lf 136347495612468) (lf 12013887643) (lf 12013887643)) (node (lf 15034212558) (lf 6493884492663606050824) (lf 15034212558) (lf 15034212558)) (node (lf 3260721) (lf 101166075904032) (lf 3260721) (lf 3260721))) (node (node (lf 10404098780955983101962) (lf 1008892084881145884) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13758931077) (lf 1117015860944044086) (lf 13758931077) (lf 13758931077)) (node (lf 128108608413863) (lf 936849886690279432) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 116556688949288) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082885) (lf 1117004865827717196) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 7969786150348663422988) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 10470121500) (lf 7674755370644922777670) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 221195) (lf 14228217940) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1026915281496997932) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 8456585306) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3383707) (lf 999881586956828694) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 15301640244) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345441489) (lf 7969660047360073564168) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 107764488110112) (lf 3350935) (lf 3350935))) (node (node (lf 103364630364308) (lf 94561624227880) (lf 103364630364308) (lf 103364630364308)) (node (lf 15503843527) (lf 918839884214009920) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598311464) (lf 666609712812425228) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3539307) (lf 972878685991010346) (lf 3539307) (lf 3539307))) (node (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 136353133035596) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 6272568606372032331796) (lf 2023543) (lf 2023543)) (lf 9060728872)))) (node (node (node (node (lf 1138823) (lf 126452897726516) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331913224) (lf 94564040228908) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15101206735) (lf 9150593983432754987092) (lf 15101206735) (lf 15101206735)) (node (lf 136905775456441) (lf 828752501322055700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7526974222789667537028) (lf 737291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 136354743648356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 7231916392896497319958) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 918820090991263772) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620096901296) (lf 13690830902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 55531981545509) (lf 999873890375434248) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457357) (lf 7969759141945038684196) (lf 3457357) (lf 3457357))) (node (node (lf 2214830097) (lf 116553870131240) (lf 2214830097) (lf 2214830097)) (node (lf 15638143113) (lf 125357211287616) (lf 15638143113) (lf 15638143113)) (node (lf 15906676941) (lf 828744804203675660) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 972885284000301124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 9060433974) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 918828890439909420) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 136347495645270) (lf 51132995625029) (lf 51132995625029)) (node (lf 1711434936395595868) (lf 8560081965106489327636) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 1387172460461588500) (lf 1026937269984591924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241755165) (lf 675621316220600340) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 8191327228716233981974) (lf 3326247) (lf 3326247))) (node (node (lf 2214780937) (lf 954848888949997596) (lf 2214780937) (lf 2214780937)) (node (lf 55531042086981) (lf 8456421430) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 8191102041038283653128) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 8560289139485441769508) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 1008918473160097832) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 112156226535500) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 999876089398689804) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060139019) (lf 1044957171689521246) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 188423) (lf 1116998269764829248) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 1026915279752085548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098997070630109380) (lf 136347898544214) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162371) (lf 7674755343157132083220) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 1032203) (lf 3288604689) (lf 3288604689)) (node (lf 103366039781530) (lf 126450683035700) (lf 103366039781530) (lf 103366039781530)) (node (lf 123160269275294) (lf 8190984947447971807240) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 792724797103849504) (lf 3391797) (lf 3391797))) (node (node (lf 10537361555) (lf 85770363420700) (lf 10537361555) (lf 10537361555)) (node (lf 125908377247941) (lf 125352782102582) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1071957875511640072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 7969849215037097885734) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565637) (lf 704552) (lf 125905692565637) (lf 125905692565637)) (node (lf 936861435992506508) (lf 123158993305676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 909828289194442764) (lf 2023603) (lf 2023603)) (node (lf 9328558120) (lf 8560289158177139441734) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1269899) (lf 123154362794070) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 94566456573996) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 8486529217773582450784) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 126452293746740) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668560) (lf 6051207670890045292552) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 122058139484192) (lf 3473729) (lf 3473729))) (node (node (lf 1302559) (lf 94563771711528) (lf 1302559) (lf 1302559)) (node (lf 15637995717) (lf 954868680159297600) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 6493920523659648335884) (lf 16712016101) (lf 16712016101)) (node (lf 3309935) (lf 855785096081817648) (lf 3309935) (lf 3309935))) (node (node (lf 95668720124038) (lf 8456585256) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 1008922871206690900) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447)) (lf 94565113888779))))))
set_option maxRecDepth 524288 in
private def p29003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118a22fc5f508bd11962fa84648c5717c4315462f8be218ba316c5f10c59058603f8160840f01a4103513b8b3e1932856c067215944e603b80f302ca055a367c7830d9d3de62d182e904ad1bd60a38f788527099c06f830305251bc605b85be86f301ac1bc46958d2a1bc218ec74d0de90c5618e8645062944de2638a4e8e3b1bdc38e46a18f3e1a8289ac25d01ce0a9a899c02f06cd44c60eb9012a25f0a1c85a41e583720792896c0b501721382347c04b20891286250849d202902be34780aea15f011c03290aea25710cc80d512981de449e20080cc80e7008c00d80728cdb19b4046507f80f242f2344c0af20fe1a2233cc70d0cf14496351870ea14709ac851512381de448238dc7a10e354486040827701990eee04183baa23f017405786890f3e19e40388005220944760739118877f020c1df511b93ee27ec2d48a02a23301a413c80cca22f02e406582a2a22b100427051138c164052888c0b9054d443e1f4805d064e0dba886c2830b791a4e34980aea21702d406382a2a2131a240575107815e1a243cf867900e144160f581f88f0f1e9c3c385d6a20702bc344879f0e461052880c0c9018e16f287fc5410b8143f61818298a1f713a420c46f38efa1bca858c013015e42c433150f98e46106287bc067033604ca354c18b00ee1aa2384c78f0e1143d60dd825a826b019c09a47178dee1c5a879c30d054d1aa617e81570dea1d34354466d8cda02ba345c68b015d4086057841920421a22878c611059d43be25684330986129284ec069213943ae06390ea844701e411150dd8bd24372876c291061143ae05a82a6a087019402490428d971cb437b86868d0b1b2c3a68684a1d3039c125829ea17701f4073824b2175439e3ca86fc928f0434088894683ff09e40ff50e58c2a438e31f87930f4e1e92361c7830d85438605a80c1217d437e03380f70269185e2f4842f091612bc30b46738ce61cda84ec27921391d4e3a984eea1bb17e430a50db83c2092c0be50d98f6a1d163d387448f2b1e5c3ca46918d2202ba86bc7410eae1eea398c7a70e6143562f781390575195630184c70ca919be337863ea1a7100c2de47b18f661ec484250d188060332098c067033204c235cc78f0d71433e0cc81368cf71e3c33d413780ce04da85ec05f015e42f409750cd8bde0ae484186148cff1e8433f50cba1420a5280ac5d70c7e40543c250c98cee1952861c5e90cee421285dc05101391b1e35b86bd8f421b1a35ac061218519b6344879f0cf919a638b80af0cda1a4a330c6b50d7a198433486790e2a42ea346c68d015d42ee85d8070a18f02bc1b7868d0e231e3c38850c58d7a1d3438a50c3836e07e2860c32708e20dd285fc04900e51a563c78694a17b1a543c7868c8db319a436c50bb800e0dba85cc1d7142d42de14290b580d207fa353c77d0d4d42ce0eb8c40a15742ac35a46a38f421a8a386c79f0e1942c63d0868aa15f039403950ad81ee04c234bc6970efa1aea855c79f0cf140be041902ea15319a435e50a78f6a1dbe3d3876ea14b09ec07382a283d71af405786690d21078e0f1801b03d5428e0db81f6a14302bc369879f0d11427e0348285213b06e40ff509b80d20a140dc8200a13317e43299097a012184a84ac01d00620782849c6010ca619de3d886770f471e8c31f46ef8bea0d4c22f46758cea1bba848c1c3038a179a847c1f31d2d42362f884930afa18a230bc44f0e6e185c339c6730f35422e2fa864ca11312e40d184eea10f02441f250858bf241d2841c7930dbf1e9c36f46718f2a19c437e8304a1030a2c182507f8cc21c8c20b50778196137a278c63f09e241dc3d25031a06200ca83ec6050ca941ee0d483068df31be4374c7b30dd141e639890778f4e1d4283ac6330ca91b8637083070ce21bf2839c7b10f661b72838c2bb206718fc81986e0a0df17a430b506d82560b12835c2ad03e60b0a3c4c7890bad1cce3cb87328e871d0c3d986ac8d3b19cc34e50698e5e419e3d98742a0cb19c437682c4a0c7175c3a387970f114186397873b8f661cea82fc2db05ba0ad4115505d8d62416e3cb86e0a0b30724141822aa0af182c2419055825611d2829c27f045541462cf835f07b9413e309904d89da1d4e3ca87970ea5412e2f9845ea093181417a82c2837b06f40dd82dea08f0b6c16f808103760a04115504580ca410e0758072876f0cbc1db50418106101419783be8c63195c318503f823600b40f3503d85ca0b7a81dc0b50172136281cc2e90c991c4e389877d0d2d40de05f80c5006540d631f875d20671e5c3d45031837a06fc2f3502f880e0efa816c06b0c5218341bc502b881e0332814c60d0c5d409e0328072a04b125431850238be218c2810c79f0e453fee13e85be876f020c20283b689b7020c1968ffa89af136c06484d69ff70f5c1fe83b68cdf1ea433886e10f4a19bc3c98ffaa03f0bb4326501d85d6193280dc4b10c6e0ebc2ca90198946405e31f8743202b1ecc3d150138bd2185429390118f261d6e3d3875aa01f18dc25883af0951403625684a4a01703f40828176a0131e44803c7b30f6140162f485fd090a185a801d003183a11f462150038902121c60350018bd217fc30b4fff886e10e40194ffd8bd23fee30b85c905713fe62cb89fa840f070413f82069fef12b431b84c30866128a309c5e90c25) (ReplayFast.packedGroup 6 0xebc7d85219817a02c415151a1a3421e2a90bd1b9089948563ce8614a42709e4904521180a60282849c6330b2e16a484941c7838e07242f3520f8c8a190415a85e703920b7a906c7450ea213ba905c07904c61a42904c1b90401481e26f9205816a10a2901c0ef085148061fa83270a960dd28ffc54b06e53c167828fe509d23c0a782c4e509d63c128fec6010ca51ec63d88790a3f7404430a51f98a0e14aa8fbc3c5078636128fad0e3200147ce6c681431ae547c686c84a480271c7400951ef859218b2044c23101111a1602a811e811302243428222a3db157410051eb831203d40ab51e98eaa1ea28f3c081050203328f2c3db0851478e0d98233044547861fc854306dd477e0c980ff026547762e286508553093c07380a085430aa405b82a08dfb416c37e51db813605f28eccb0723af26642b98af6a39f473c18f51d5881e3fea8e9c72f23a3401c32851cfa25214028e6c5050a4d472e216847b089d1d963b2875882471964326411d8246006408e51c986a6119a8e3c45f238b178429b51c385020bfa8e0c40f0b7d46fe07480a0a37b18a42ed8538a3770ab437382b8a3731cdc3d451b78b2646128dac7310eb614942e8844c8957133c25551b386b2119a8d8c65b09f146be15682f5058946b63c687730b1946ae1af853ca34711f48d1844ea3530bbc16d51a78672117a825c3592095469628a8032894f131425351a38e6e1e6c83751a18e66113a8cfc5f920dd467620b834523371c1c39251998f2641ba8cbc5f32275465608c8464a32714542898032a30312e48c0519185ca19328bcc4af22f1439e873830682df044c0b7518f88fa460a8c6c7730f19462e31f85c320dd46268718612a30f06ec115518580f601e48bd5183a1c641ba8c0c07700ea06940b6517fa1de45f63a3879520dd45ee283858ca2f310bc254517780c21c5438890a90d1a002c0fc517580f60fd43ab5173803207828b8c053013d45be1dd83bf065a0f928b6c05503cd45ae33f870ea2d30dbc33c80708e27017c23883f30e2604ba8b3c26706060bf28b2c26706061a4418e82fc8b77100c2dd51638b460f8a8b0c5430b61457e13d82a2a2bb035c02083cb01193f8e20084de9fb30c3417f4fd79fb20fb41fb8fd69fb33f8c1f58fd8a2b70ccc19885e6a15742ac0fc51598efa1d1c2515157885e128a8aac0ef054d454e1f68756a2a300b408d514f8622193237cc6f906094536098914b8032409a894c27b033a44a2815c19d20554526191836ca28f07e48a2c01106dd450e2079108a183102c1bc502b851240aa068c03701a243028a0c3cb011544fe076902684a70ae436f86fb0609094612982510c990c3e187864ca27b11c40975109851216fa882c1bd03c143f61958378a1f719ec03850e18cd61b72864c04b204d43162a390c386460dba12cc3ff06f1095612c864b04a918961878624a183022434282248c4b189416550bf87de105a84cc2c320fb1ba436e503f8092409a816c7a90eaa13b2812c0f721c204ca806d0c506dd19b603a866c8f67018488247af8c6643223d6c0e3082d198603186608f570fb487d47a784ce43f21f9c3f321811e9631990c28f4317c4816479f80aa40fa3cbc05503c11e3e31990988f1318cc83e47838be24092038c05d00e1163e31a858e8b1b18d42c6458b8c6a162a2c4c6350b1112ae31b84aa894f18dc25344a38c6e128a294c5eb0a5114ae2f5852a82af01dc0ab41f780c207da046c0750119089603c822482b301dc0ac415b80ee056a1b8c06306e10dbe031836e811301d404443b380f60eca1b6c06306d90dd6031837486e7018c1b941fd80c207f20fcc06103f107ee03081fa825f017c09743b180f60ec2045c0750115023e03a808e857b17bc15e42bb8bde0aea15fc5ef057d11462f6845088ab17b422a44538bda114a227c5ed089d0ae62f782b88c2b17a430a46518c661942254c6370951129631b84a48f0318dc80646198bd21862226c5ed0899194e31986528a5b17ac29645258bd61492293c5eb0a4d1dfe03390be8efb1e5c3c4473f8f2e1cfa376c7970dd91d763cb875c8ef31e9c3d246af8f4e1aba332c78f0cc91da63c787688eaf1e7c884465f8f3e197a38cc79f0ef11c0e3cf87188e031c0c38046e78e061b9a368c7030da11b1638186c48d3f1c0c34f47558eae1d523a4c7570e911d063ab87408e6f1d5c39b47218eae1c823b9c7830ee51d9e3c187668e3f1e0c38f475f8f061d7a335c7b30cd51db63d9876c8ecb1ecc3b246f78dee1e02396c6f70e591c2e37b870a8e9b1d343bf476b8e9a1daa3a5c77d0e951ace3be86b28cc71e8433147078f421c1a31fc7af0c7d1ea63d6863e8f4b1e9431f478d8f5618fa3c5c7a90c7d175e3c685d68f0b1e2c2eb466b8f0a175a009c66b0025199e33380128ccb199400946638cc6004a32fc65f0025428e03090a2a273060489c41ff80d207fa877c63721dd19563198654a11b1834846505981024162829c08120a518c62f88630a05317c481440a580fa0292050c07d014114e62f985388773020c1dc43bd81060ef2101c069040508060348200840b01a4102422b810208aa314c5f10c5111862fa8460813f01f404f409d80fa0272051c07d014504ce03381328a6f17cc29b453f8be614fa29dc5f30a7514f62f9853c88cf17d423344638bea)) (q (ReplayFast.packedGroup 6 0x19426f8d1e8fc3008400a811f00ce01940118ce31a0633fc3e1831121b5016e033806500b634323eec021002a047c033821300b638040a28e7883e31fa43f087e70fba1f9202dc021002a047c035806503e2016c72e813b1acd07c603480651c6a04ec6a0405ba542008400a811f00ca008c02d929b03ce07c467d87bf827234820f8c13b041638aa02dc3eb2542008400a811f00ca016c95f8807025604a409387bf1072211c08881f103de0dac67d80dd00de42c2439c81d08f218ac2fb860d25764abc7b988730a8e3efa439c84710e622ac44184b5085a04ac78b4d658b42193240ec74f082601ac03283a90afe1fc46b2881d002a008c0f392cd04164b126b2c81d00ca4aec6b748bd85821f82440c42d0899207640e87f09087050c0a58e6e903b20743a7841300d6019442183a90c3e4aca421c6590c523594421481d8e9e104c0358065002a008c40e83a9117a15fc0f392bd1101207640e8483102922f6209806b00ca0ea42bf88bca57b075c05980c3054e019c03292bd1a4e050c73f52bd80d6019c032820f19fe4af46954253855a094a7a1c46f1cf53c5678a82151e85231687082b8903f21340f988c4900f201c0f9881ea5a308241058d4ea59f48ec15c52c580ce0194454ce871a5e04fc76c4881802a008c0f392cd258a220424187e9103a075c45452cd80d2019c0328d3d25973a5c09f8ee2a58b01a403380652589210e2bf8881002a008c0f3806900ce120c42187e9103a22a409581d71cf5220600a802303ce01a403380650fce205444081d7258b348c0a18e7a9acb15f496292be8e9f4aec3a7806900ce005401188891a16359475f8f6f2542084c1058ff11e7a15fc0f34d658e9e22246b28d0b00ce052c73b52c98c1a4b1e2be8628a58b120c961c843115607cc3f44d658e9e22240a18d0b80d6019c0328d6f1a1611bc6b252c180ca06a468f52bf910620f40f987e6a57b11bc44452bb818a030426f52b380ce4acc95d8143029639c295dd2b300ce3abc09f8efca5674acc0338065257335640a08d04a56b4a6495a8cef00ce019495bc1391a094ad603392992567019468c5299a53204fc0a28df8a533384c09d8e709fbf07f434b812e9ed304fc77f4ec18fd206a43f1474f8182031426f92b500ce3da43a792b3108e493c441474f8182031426f92b51ed2124c7b9806500ce3f7c6858ec10426188406080c509be4ad424984790fce1fa43f2874f0fbb1f747f0c4b525313f7e31080c1018a137c95a8f69092611e40328021002a3f7c3a7811f025633e4436811110293f7e7b9813b00420054950811f042639a27b9c06900ce019401080151a7e3a6409d811f1c653da606280c300d601a42a085bf1fbe3dc47b485431ee53f7e95b8fdf0a8a3f8295bc5470a963fd295ac62707323ed28e8cfa90a963f023a7c06b00d2210c41c883d10ae211c25a86030ace13b42d391d10e9d4ace06280c300d601a430692b18b7a159a957c06b1f514ab617a8789060a1ef638087bc9aa708246a952ab85da476a954c6df05754a9e43f81a910b14a96171831aa54701a40328e171c1e084c67350619c7e33b41098e2c9e2f11d4830844c9a5b3c5c1098d2ca5431f9c09587e0a53f083c1058f20a53b168429f4d6d841635b294dc06b00d214442b24def821a37ba94cc42d252e418482b52978222472a94ad027003642d28b3c18522cd4a4e13287b28cc319840fc52918bc217940e5528f85ca0b6a946c1b1251709cc0fc528988be047a87dd0fb0e4d4a1e12082a28de302e43785285865a0ee2941d09121694a0604e8e2185ce19320adc49f02b50226131808881eb062407a812e928709ac0fe480f8bfa17fc59d451b8bd61b74373866b0f3a146c30947c98f92043408889428f9324540878abe8f87203c3e181110f91203e087810d101d1d0e7108e2708de37ca0b6c74302d949fe171864ca4fb17ec30950398cb640e212cc3a704b20eaa93dc4930ddd49e62e982bca4ef141c29252758b8e172491352738bf2184a221c5d1088614aa938c64b02f205dc02780a0a4ab144492a43d58b3a021c3c6871f07a913de32183e509ee117a937c4ad098a128a936c2ed0b46026c12d526b86960d740195133803244ca934c2f5060d499e02980a4a4cb10ac80a52638c1a498632c862aa4bf042415e525d8f16416c15c50aba15601c292dc72f0e7611d292cc4c3249d495e25e810f245949562bd8536a4a718242869014a4a30754296524f82563ac2926c0bd249700a485a5249a3d213ba923c4210a011e163c287370899491625d9182a4870ebc7fb4e099c2638240b38d80a4830aec373879d20dd48fe03e808104b609542d09220a47b123c22f523b8ebe1b8a91cc2ad021a0aea91bc2ad057548d670681671af136ce28385269b5302046d48db302ce05a47084db39b5201f40408d7d02ca36ca919c2eb1c0d48c61d784a2a45f1224408c42f089d1f2e084817a8f8b1f14087810d10211f163e281110f9537be6f78d7302ce37c2836c60b20d948b6216847f089d48ae25e860b025611fc087847520c2113a914c3af0b19489e227922585763b1e37387389c0f01f403f81789b5301f4040807f1b523b1c0b58e06a44702f405882a6a443005c01481e691a323442cb8802a0cb41943db52158dce485290fc4c50949487683e82c4a437) (ReplayFast.packedGroup 6 0x7240dd8538a2fb17e4243917d26654c5698a87b6a6c30d5492a535f88fa2b529aed06f26b71e4c97ac6df0e624bd29acc5d5089d489e23c9226a6af073419c853ca6ab1d3c30c53538dc248da985c63326154d463c98614a69318cc9a4534f8f2618629a6cff718b94d2e2bc8511268935062bc8d40a37346e42295349a02e4cca9a3cc77185a2da462c84c31fc14d16306855ea687416c15f53418dba0ae299fd02707454cf62d48c84a67716a46125339898a131c5fe53378b522bf299ac5670f254cce217926ea0d310bc8349178a663401c32a5069a0d21132997c2ef19994cb62628ccca26315cc89851a3885a468a995c01d03cd17662ec864c824717c409153298f6241ba993c1bb0a7915862be8560a64b1084991c49509f1468e08991a2a6430d5429e51a38bfa468a98fc35707c921ce4399000a63b1ce43739236a6372c1432a8ad2a6331dcc3dc8652a1cf439c800531783be14f2720ce411ca2193c72653158f2a4372989c971022630ba988d05b05754c3e2f485ed158d4c360e682bea6171de43c990dca12f151c84b530988f6315a8d6c63523594c1e3c98612a60b1154981cec7057d4c062f592f2a5ff17bc97952fd834a2eaa97dc1bb03cd4bce31a859325e54be670a8e6309d2399297bcafd0b522c2297ac44f0baa0aea358c7950d614bce28391aca5e318cc977c5f923054bb68718618a5d717e42ff8a96a5d349cc8008a96a5cf18cc31a8b04a5cb10b492952e38902460a970caf70b262c021eac4bf07a919a61fb86688113035404452df81c60a62903c401240d1c4e0c88712a2c30fe48b050598bc64162945c59325154a5e25a9296a52b09e494a522f895e48ba0adc18d02b5479607491e4a3ff0fe48ff514181ae4502915c42d245512ae21984aa894f12b425347ab81c21eaa3d3c0df0f4d0fce03183f2a5bb070c101516987d245a2810c19720414b6e0cb8160a3f3164c8fc51ed850e47b296cc2f50f11472e25a91caa29b03ac8a647838cae1e0a96bc32d08c94b0e2a5829ea31b190c9615185919e209c2f791850c6a1644400878d00ea01e4367823d03a61fca8c2c6350b22168445f918d23094b5616a831aa5a7076c11e52cd8ce64012962c109057d4b0e24784f88e3f06e485a43d18f1a1c7c1e852c1822248b295ec64308be177431652bb88be177431452b584f20812957c56f03aa166c360c21d239a1d6c36052a7805a00640f3505985b60b841729058a54306e4101529b8bc61592949c0db053d19861918370814703a4051429f853e19824a1c1b7128524c62578930a5170cfc8fc5251a4a232642cc8bf0a4a316542c98be6926312f425d8930a3d303ac15351e385be08fc823519b89d6106284bc5f9212e19428b4c32507860ec2829c2ff05c60b7a78ac1c120a539de78a820f1ced453e02285230689408620384dc8e0f1c1c81088f703ae23fa810c1d303aa2452383c8e311e2076c47245b983320bfa2dbc5b7019616e2133c26701c64082340c3cb0082035c1f583230d02452438787110e0e1c9c1a1848908291a061e5804101ae11fc241834323361052334c07700c611a40c68669229119b619183eb079601048ae866d0d0204a4388836ca1d3166429250db855a4052804c54b25153dce257842f08993c5e328900920dd21fe0d8887e89e747a427944d989ea1362760c1e10a7939de1058f229acf14dc6a9c5e108c9350628885369a3f1e6430c43138626453a687c6e7057d33ce2fe906e99e3185484182ba99cb06dc3d94ccf84d6478a35ac26b0d6933363d890dc915707443d9487f84124a4a408c4af102121ce3c986df246d216e15f81f30dc61b0c10e484d8a0e164c29348398a2214e20d5c1ab0f65207e6a98d40903b141429245678dbe0afa2b1c5670bb6158a3f4c1831ae51f962fc86508fc7168c04d83e48f870c9c1d8474f8f26114636f82b8849309246738ccb02ce3392124c249199e05a4687424982d6059466640b383b6166c296405b80b6207405986270afa21340348067049221643f1885b025607cc747424980d2019c12492a7035204ac9618e8e849301a40338ee11ce204ac95f40b3903a124c12487c3016604ec09f881d08f21d3c209806b00ca008400a83a506721fa4228811f25461f92228c42d08a2201e39887510fe11fa60108015023e4a8c3f447f1896a13ba3e1c0b3049204ec09f881d08f21d3c209806b00ca21fc24983a510da0ce425a84ef20f2115214fc011000a45a2124c0b30182016c40e80c500ce092426f8e76849301a40338021002a0514249811f1c0237d41098ec08167016c059881d018601a40338065004200543f88d0d1a0233f4249811f1d82338c108820d0f86340c67f829f049243a40be47f180b62134095885910fe4aec96047e18b3649423eec06700ca4ad20f8c4ad0f5d016e40e849300b607c42be881f0fe107c640e805b0c4e07c4034806700420054747813b023e38ba0f8c06900ca34da02dc81d00420054249811f03e2016c3ee806900ce1f846fa81451cdd1f8609f813b25451f7603480650042005408f806719d6340409c8d1480b72074249865900d601943a78413074a0ce443981f10c421f7402d821103e208340108015023e01ac03280230fc2201c6768cf319d20c342a381e719e24a6c1608846900f1f8409c80c50182))) (q (q (ReplayFast.packedGroup 6 0x517609581e31d114a06940835f065a0ef2940c3ad19124a04a388c730bde2fc453d859d18b331642198c54a5034a0422f849319554dd639f8746a503167c01285f50106178421b853d0a6e0efc05c83fd07ca014404e8fff25020b9c0de817308ce188c6554625991218949ba539d8bf24e7262cc6370f521d247fb926f18b14c46232845f021211e498854439932166c53d537598e618dc256848d0bde4dd29c4c5fd27614dd664c8a7b26ea166c871433786be11942cf80250bc6145419b945b077e03e406483fd28ba0582312cc890c4a0ef4a388335066e0cb4993c46508be042423c93270b224c4698885c30b9e4902993c53d264e14da312c59f06be18941df8335066e119422f853d0a6e042423c9327839a15ac99a462586be167c1fe83e5076a02e401285f501061894232845f0212013c23c94432502027408b8173241e00ca312c35f0b3e0ff41f280cb01724c9c64480250bea020c2f085e50a7a14dc02892811ffe19140de82d923be18949c45477a1ba114680987930ba61142a3ac5c9259d51ce027809ca75b0ab41af859f235614dc0e6856b27594cd699a8618a8e312dc2568bd2a8df166c853546d8866128aa24c1db28914e36262938ca8d712dc2568bcea8d30bd432a546783b6075c4c15353821a06849a95465898e5092a31ca6527b62d2aa30c4c5281d429e0ed943695d71814a304967899e1314622495d92ba319c259896692bb12b425c895c95bf18f4a2f90a715d612b456f546185ea1ebaa2fcae7095a2bcaa2ec083270e00cc19683e502e61192a2dc2df05b65166140822aa8af2b742568ae8a62317a49884be38bd247d45af4bd997c612b425b8bd8a8ab0ab49205453969e12b45a14c698bd2460a5f1cbe3096231a2a28c5df05b5314e2fd85fd18a5513e83784650f26042495451898bd24622a26c15528970bbc16e54498f1650f682d875d057a50f42955447a022184aa22c109246d4c469d8878b0b924c42a21c5db0bee46ac83781cd266951060e989eaa87f4fc48fc543d867204242325355855a4d52a1dc4bf11dd2ab6a1d8aad097e244aa1dc4b70972242a48acaaf097e2452a1cc4c50e8e1edc25391a9a10a05548d454378bde46ea853c5a9279e429c8fe4bbd982e12c45de5435a0b64f62993d327045550ce2ef8564964f2c942568b26a86317bc3bc542fa85e12b42598940a85f302c25c893e8ce319c430a542d8b2a5092a15cff71811094e17a8252a3f7164c8fd9276a85310cc60454279fee2ae2a12d3cf214e503aa11c59b0ef15086257942092f3076c0eb8978a82b12f4a0a5421867e41a29cfd39f0c25507e25784bb179d507685a8568a837044422753278a2a4c9a337d4190bda31dc5828a7f195e323431b859b03b6121c33754078dce501aa0cc4af096a318aa0bc33f242d505625784b512ad504e25784bb17b150462cb87a8a81f16a43008650a81b10bc90b5199855a1e1c8cc540b867e46d2a04c1d52025110e2219014a80f172415c5405895e12ec25a8bcca7c704449ae4be598ee327453f8be50c6e4f8aa01c487169d4e960ed93a4a803058417f82dca7ff074c4e8529581d64a529fec22122f54fee9128454a7f30ab438382b8a7ef075c4c553f5898e19429f9c1d313a54dbe15686090cd5469629f853906c64692840c2ef210130669b78c18a7e348ec15f53ef8ae6275a9f6c5e3208d4fae38090eca7d34c748e552178bda485a9f3c1db27434e8480053e583b61d3e156874f20dd112e83787930eb61b7c8fc844b057d4f8e2cd9032a7c31cdc96053dfa44a4b029eec12b0e721a7c0a653db83b64f6615682b8a7af11248fc4d0f9a1e18fa9eac2e302454f4e23e848718814f460ed82bea793164c9e453cf8a1a16a42c453cd8b2e165450451bba37618fa5f2ca7f17ca2da29e5c6e705792f960ed937694732f942cd859914712f96539859d17c94f262cb8595146d0f4e3d4872107a54f1e243893382264d72496c933278e24b425b8940a78f12e425f8bb2926712ec25a84bd12654f16028809ea7870ab470c53c18ec21d8c3738737277a0af29aed27526b94efe24386350bda460a9a9c2f526a54ef62ea8452a77703a404f4517866e145a9dcd2372107420c3094e19839a0ae2705ce0b1c32059c6c953b783ae47329dac3fd07714ece37286e70e6e18fc2e68452a76317bc8c14807898e201c8e5499795ea15cc4cb53af874201341d453ad8e9e43729d5cb2505ea305a9d4c42f26a14e9e30187aea74b18d42838593274740d429353a1855a1d3a082c335020a40dc1df52ff904e4bfc45f43d787ae0ff422f8437077d4e7e3c987451fed4e762fe8c58a737020c7ff845f08c20cb49ccc11700651e3e99b878ea72f17fc59f5395899e128a9c9c603099e1eba9c8c3bf07fa0f929c7c0c905fd4e362638c36a7171d44844538998e6315492c8b64a70f0d848ca538585d2048a8d3c479234d2be62f485eb15f14e0e17a90e6a70323749bfc8b3098e22229bec5fd25c54dee017801d023d49f693e8afea6f3042415d5377855a0af29bad00116c94dce21180cca6d3044415d4025804a4da29b8c5f10cae19329b7c4811801185e0888616a2f7164c8bd49ff8ae627fa9b6c60505ea194a9b5c15d02f14da606283bea6a318d428685fb0f0e4d429b3c42d18794d9639b8760a6c7) (ReplayFast.packedGroup 6 0x9626e802505ce167c1f188d1264e12b431b859f20a2104c2f782e70f5213cc3aa93ad098628cc0918c5e946706a45c748d1812e01f419a859f05ce31f4452942c89bb0d6465684dd17b2123462e8635271113762cf802507c6234465686350bde1e2c3ca8a330bfa1372519c88f012e01f42cf848d261a14dc2b593972311234604b807d0b3e123425688a5261a46ac29b8b4d039a15ac9aa489d98b216542cb8a3a837b0d6424e8025262222749e181bd0c4731cc2cb8a62837b16442f982e70c9a471c08c88d10c7a131402d930d0a6e14f431181e108be0ad40de81bb085605540b982d9094a0f8c177874918b21eec2ca85970caa28ca9e1ccab0b2e2a029cdd39b0b2a165c51e539b94fa16745f9489da7364c4424e889d0c6617bc5ea8c7318f212dc31f87a3187a1b9c80384c7281e31c428885790a764f0c5a4489d804a167c1f1809700fa0cd42cf82e7113a31e4a16d30d238e46ac0b99104a7374c4424e8025098a12b431985ef05ce18fc3d187a90dce401c8338755275a50b4971940f075e2fdc5f685110af22f1c29d90ef039a05549cd542d895a18cc2f7878b0e7e50b2a25c5790c5d50b62628c550866415c5b253ad85ce167c82883e3082613b4993c47908be119c2f085e502e6411c8d55311893a00949889327275a509662c859517a94eb62c893ad07c54c9e31e8591264d4fb62cb8a24a62312749f693110bde2f5425b8c3d09024bc2988c4c5095a18cc2f782e70c7e1e8c3d286e720ce0bbc256931126f217949b08780a7db009424e859f07c64fb49d6c09700fa227498693ad16914fb62cf84ad264f0b9c26285f909ba1e4c3c886df0e8a401c83a82ef26f21e040aa82db0bca178c9935379885617549bc53cf898e2e1224ec49d19214e6e823939985560ae29b0c15505b5127624e8c6488af177422b8628a61b178428a85132732119224ec359093940860e982b8893b32248108025093a43542f7930ca69b055480753439c3214ea986c63317be0ebc25887a31886419c9ca449d8bde167c1f1833521aa1272768c53727da14fa24ec633191e350462185b7267a32142679425281e1ed43bc849d1da205cc8e3c46708ca188c8e25021a1aa0d6481050d58b2e29b282fc42b08bd408681085f90b3e137431985ef0f261e443b78779200e417c28893ad16a9417e99e8c850fca126c9e750218c6617bc81084b117bd408631f92f126164c4437384790ad61784233853b02124c3226ed06f0c2a11e42b591c6804b0b9c0418025080e408426e8bd1818e067482f46258b3e4d8219ac5f30b3e3882012c625075a410486a8335004a4d341dd840926962a0c53184c5147650b453c4025866a435401282e7075a2f445428a67145217fca2583bd006200749cd8479268641baa25ca67075a167c1af83370a6e15ac30a93438f261d147fb8a5a97a30cd486a862514c60b9c5408a25075a17bc97193430b2a28ea19ad0d520820b9c31286350bde0eb42cb8335269a0eec204934b17a22f643d1906725ad2f4631a92e317a212dc3c68773279e31c25e8cbbf28ca2f429a6c2e70be6167c1af83370c9a14dc31183d708be119c1f2817328f54b8e256944a866b189486a859705ce18d42f783ad269a523431f87a30dce419c19a8ff718fa2d342ff92e2866b523c1de8335065a11940849237167d523e173859f06be0cdc29e81cd27b22cfaa46c4ad17b231f4a468b4ca69b165c17386350bde0eb49a6878d0c7e1e2c3b986e70f2a4f3ca258b4918f231c4156934321ba144415c83bd0ad60734196853aa89718d43d190670f1a1dcc26284a724de05542e885c70b1a1ebc110944aa69b0b9c25b84ad2699522e0849240a69b2d2463c934317a94b5e9a68c7aa1ab29b4312859721aa18d42f7863f0dce0b9c5aa82ad29164b5a9bcd37908c9522e156859f06be0cdc70c853ca1ab1894a4590d4a91b17fc2cf835f066e0ab429b853d0ad60734866548b85ce319464884b117be167c0918c8f16aa4d0e9d683378bc20cda86aca6d26864352a44c15509514b5e15d83bd02120cd496b539588664e5286ac6350bde165c31f86750dce1c046488b9d16aa0ab430282f5058a435418353438b2e0eb4a4446cda6861b32a44c5f318ca32442588bdf0b3e0d7c710865d1a823214a129349899e310a63bc6330c6e31da3e5c5ef0f161e3482d86cf057a08f404287ca926f04240bb4625875a189449b9443269232224feca7d16ce27f4a3ec1d327b150362ff93b0928f18dca064937a8fa189464489470bde30a449b8c5929110f4604383d0928f3224a3e86250b3e522c6148cad291a32ac9ea896f128e2e9c0d28c55100f11ec403548d985218f4243894726b9522e644862528fa30a425a85ef2913251c65686330f161ccc8e58c5496c317ec2ff8b60a90f0ab45b25485839a1444a40c56b0a7551f63128c8928fa521462c9480a69317bc9a4548599120b9c2f9859f0c9a30a4a4286591955521665683ad18e62e9c26293330e921eeca41d2d916c952062f783ad269351fc6148c73269232b2a3ec62528fa3222a3fc4b5095a3042a3ec3ad185231cc8be8caca8f717842f28335208e0ef42cf853ca503131c8444c5997e2167453d4937897212dc49b46258c4a4a046448c5918e551e60d1924898b3510c2f783ad095a3162a38c6df0e79)) (q (ReplayFast.packedGroup 6 0x2ac62568c1293fb1de44fe4a91803600b4a5149fd995a1ed44fe8a6f96ca4b645d34a338afe04524fec4c518e520d608893de8e4332443908c89004a30742f78c6517be10bc9a4901a8e43324441a88b906c6045441a85ef0e42322431a82e70b3e43543bc87b5294e15e4882933d0a7a0d3ca1682ef23fa321245cc59f05ce0d5476848358e42501464485ef176643543d4874902aa3194648842f26921292390d4ab2809137620383b8879f18d43bc411589ba00945d88115261e2ac41e78ae5004a2aec9738b3115950f3e0128115079e2b1c26e8ab515e24c3c2178b03291e406a1e7c4dd022a009498783cf25ce00945d88721106a4b9c5588487116f47d4549483595622a9c1d787a90e92509a390cab125ce00945d88ac3090e11ae8fa8a90879f00945d88abd15624b9c5988acc83b30444917411589ba045463c91c7273617bc0128bb10f521c8441a842f13fa28cc0ec846b075e406c27283cf08924e42287c2ad20e111ae2f7939b0f16416c51e8b21055a40844e341d9804a2ec48e3883513fa28cc21785ef27361e2c82d87a90e92058c5f088b9116e29bc80d8b5727b20ab40ec81d120e23114235850e94674c2464549fd906a10bc0128bb10bde471c9cd87a90e6e251c227810913fa28cc2f791c727361ea43a4842f0672307c3c5905b2316494c5f78b61201d2fbe5f785110af64d0a8c5c42f2315307e156920f269a2c82519c5ef273600945d891c70f521d245b0949e93fb00945d885ef238e4e6c3c5905b13f920d60128bb1238e17bc9cd87a90e92307c6158bbb075e50aa08ac4dd022a20d2518c1b30cca1b241114835804a2ec4a1288351462121c5198635281a4ec42fe8b32946750942f78b4714c20ab462c86e714660ae2333c5ef18ee50343334ffd8c8614fa519c1d313c928c60128c12906b2ecc0128c0b0bde2cc461a465f89164f8a08ac4dd146228cc243842f0c6e17bc0128bb1231e1ea43c5940d128e1cdc3a4905b0f2a0ce422781090216045432f883516c305549074835890e10bc807906f0c323ff4a428b609067144429d465f8672121c17385191436197c0aa94a71ffa520430c465f906620d42439179064a0d14382865f03a23ff28c7c63726ad28ce5198616966317f48c74a31a97650140128a310c6e17bc5d893f3075e52f45268b31055a1e2c82d82b903a6275a9f9c6370bde291c59582ad0f16416c9f982b8a97b17bc17392e2a97700945dc54b983520c22287c63720361df4807818d0a1e52de0798156a80b009460e4bb1a80a2ec2a40c1cd290152d631a940ca6af16449e685ff26ad4f369e6859d0b2a288a9abc42f0bde0ab483787930dbe1cc43c382b91ee6140c9ab53cd963a165c50d4667a5e22d320abc1570d4e199a826d04d20dd28c6518859d0b2a291a518cbb70b2e28c2558d3cd15622852a59c42f0f01527e5f0949f18ce403c6454c63885e403a5d9c6370c6a318a5d8cbb3096e12b45d84bb3976612c460554b1a94e411c29c517d875e45f263bc63518ed52be62c86e70572173c2e49182a43f10bc90f53558a2a144c9aa54ad9852165c52443638b3e007404b836317b152ae2578c64a9530ab42ff82c2a94f178c28a945aa85b0b9c16d82dd293a0ad4a1654a581860bfaa51c11f241d52861488304a93f319c2178c1e97a302ec5e844dd86aa137290bc42d242d527603f801f275941a62579068a6c700b408f4feba6c650b2785cfeb1e1613a47f8549ba6220b62a4ac4c71fc150b6a16935489bb167c01286251d822f6404b860f09ba008408f82cf0fb913762cf8bd9292a01f404b84dd26a952662fc8c52a92f131c2628c3ca92b0b9c2f085e5087614f40af90469d8300c400e85131d8100961ac8024a92717a43bc549195ca12045654ad395a62a4419b843320ad523e2618ad6866f2b842618ad2837b2b5457192591525009619b802508f2117c2f0857f037a190c29b4025866e00942b58493037a523622f864323890096012833715de51ec26b84930afe3fc2a3dd47b15ce130c56c547b898e13145655465913a2acc5718b0109e62c22a16c0c304554bb656a8655161149f62468aee866f0cdc0128b0725ce22742f48aef285a1de43c9900515a92b7e56f8998a41f0b9c0bb4adf8ae22bf23c7c5e925d90cde173859f0f1e0cdc29b853f0bc6144c56f4337866a1e3c93e845f0c4a04642cf82e707320f741f2833702e6183c8d5920f03c149f62cf82e70bc2179421b91ab15bf411c0b98bd88f1f167c01282e708ce119423c842b0bc2179421b8625235614dc8238bd90ad60e640aa809707ba0eb408281bb05b20bbc5808b0715be49f43c7879315ce1d142544ab18b3a2ac293ed27324f950b625b84ad15554eb616d82dd01024c429c8d1c70bde4e44838539780fe020416e53918baa0ab48c5535585ce4c44019932782be516a988c2b5056e00ca838c5ef20e14c3631b87a320ce43bc2548b73075e2e2295dc15502ed471e31b863518e9462e5a58b3d16422d9c8c4c4c3203531663ce918a97b34e441f14b23895a31e2519c5fd0bfe2cd2468c7a320ce403a012c4d7004913ce1d792e289bb17cc15a85150bcd06f6249857f257500960de8025093b32b42cb8a82804b06f424e8359004a2f6463d85ef195a317431b87a320ce1e2c39f84c31fee10cc1d790571645) (ReplayFast.packedGroup 6 0x2efc51a8aab098e076c21d8b148e7f12b45e584c30e7d278639f8b3293b3131c22c89e113b11e0626284ad05b20b7c17781550f5e171c3c04b7ba1de513432a4b2796f62e3c5cb8b9317510246012809106af510c2cb859314e90246048815518ee00941ab8b27271a2e7c6368c4d21de1d243dd92d916b92c9e6278c6f21de12b43a487a90bde2bea3bbc3390a550d5e04881550eee0d5c22c8a2f14ae298c87784ad0352120c90643578eee17ac048815506ae2c9c256949715c6076c21d8b48964f31dc3bc87a30f6a419ca4b92d9164e43bc59d4b27987a1cfe0d4848324910d5e1ab8b8b172a10cc87787470e7e415c5874777812217ac0aa841b18ee1e8c8338c7b21de31723b9c6030c0a2cda33bc1db0f95188e25a8b2688b3131489b443ba5b241cc9ec423d8c0618145444091812217942ef82b704790d5e26293ce847b483c11e86ef023e007404b835717b2190c8f7441b895a31ea11ec2e709262d12048c09124f6188a0e4d319037b141c2c54091a41e0b9ca2d8031005a10ec22c845b0bba042416d82ef05be088463b802520d2024420d83dd07be164432180850c5242342b581c9037a17bc11e938d0cee1b362568c6c8cef17bc3d785c920e108f65d08a7718de31144fa41bd89ae2b3ca3d81bd090633220e4cc770bd606f411e8a830d9a1ed43ad81c914c212b43bc41c99d8236ca0dec5b709ae51ec33b8b09266e3fbc78784eb1fe5024690782e728b600c4016843b08b2177422d810905b60bbc16f81c91e2a08840118025012244340cc856102f202140de8af70bde1ddc9c68773095a405c9d38c4c8ee72e443b98b428eef2e845af8773855a307a0decfeb0bd631dc0de867718e612b43d18c5526622f9233bcc7715c24c6c2568676837b135c0de46cd8caa295a11ec1db0d9a08f20dec507059218bc2b587730b1606f43bb85a913ee2d8c3dcc1d71cc11dde3bb8a2914b64964533477783b608f47818db28ee71dc43bb875d0e0236cc3b9907b12f11dce3b987b925d941a6018801b20820efc1eb80b9267d405ea21859714e93fae2c994429e071b443b14ab1896a2ac2768c4b5095a3032760c1d713113af69bc87869cc34f6491d8db29c3318dc31a8a60988b12b44f04c3983e64aba60fd07b0dfa0aea608c6df0d35303e80b90ee97eb07cc2a74a33a1de1d24519462385ce188a5f7c41b26e502461df91e70122108c1ef4bd383b649725d9c1d313e12ec60ed8a628e6b0ebc19f8f7320d21cd40aa877327fa0b7a5d7c33f242d2e4e2199188970b0ab4219911294734f2451c4b5796ae39825bfd3650a592dc631a85ed206a4a2a5abcebd02723c0a5a2c17702f2013c08f4b1d82224c12588cad9152e51ec82b49bd855a26f2548c42d24b528ce31a941093fb17f48bf4363820604d20d5d3751fed04562f492f0804b00940d58aee804b06ac012835506c6167c08a82e70afe3b4429b807f26aa27a6a3d805a93c306a49f5863e804b06ac0128ac505ce17b4a3243bb880e0eea390c3fd0775188e548945a88e7006c9b141ab804a04540d58659066a2ec4519872108e6227463b85ef0f461cec3118b451821188e63b85ef0f161ccc3d1873b0cb231cc5b886290bee4d1ca4389fc88e731dc3118025022a06ac32c833517621c842f782e70b2a1e8c31f900720ce1cec3738b8508e60ebc7fb933314b62784a3e8b3e88e72c4423d842d13d2180c263865108e6503c2d38369269631c2588cb33149e51f44ec4623804a04540d58659066a2ec451987210cb20cd463b862317ea2edc58e8bd30c0a0ab444e89fd898a10bc2f782e7202a1ebc3d1850305de419c90f815528a227f2311c659066a227463b85ef0f46401c5bf8c770bde196419a889d0f161ccc31f86e70f461cec30686290c4611e45ab8b10970b30c42798c1296ff2fe45ea946117d92c465d78a6f16212dd6029817a96e311e45a28b57885e506a5a2cb2b180a29be21984c320ad26f60889225245d188e51a8b1527b2074c4de41d19692298c1568b56835731dc51987210bde0454012862303a21504288860d0c4a22745d8863f0dce06ac53789e9969a299c9ec81d313d129be2a085110c1a06ac2f78c77113a1ea43a48bf911730ebc96b41ab98ee227445c85ef0ef21ed437d86eb1692298c44f8b95055a06aca1b48b98bde22743d487490ef21ed41738a6f25c605541d789fd177107463118c770e42009445c8bb103a230c463d889d085e32a42f78b45055a2db25a2d25316d907462f78c77113a00945d887a30eda1de43da82e7168a31c430085a90a1a194c2c582ef04420b740aa81d096c349ac29b4b45a5c613141d7940f16ea4b6458d48b994660b9c2cf8363117201fc0ae83551d8214dc7f585e326aa529416c41d18bde1ea43a487790f6a29bc5b081d1055a2d145c992e517092d1617a936d0caa16a461c41d1968a2ccc263940e83574db496c904924d2074c0e885af0b5a13340d54b619486303c5bf93ab212529be971921f098a0ebc5b892d91621188e51986230e4127f62f7878b0e6618fc37382e7085e27f4321862908f224dc22749fda96214e41558e188c470094a3f8c770bde188c44e89fc8c47009445c815516c251fca56849d0c46131490f90d914dd2d86a3f8c770f521d246148c73243e32b25abd02113cd2bc616f91c305b5)))) (q (q (q (ReplayFast.packedGroup 6 0x1234368833d004a0d5c57185ad0eee251e53093e5168d1dde28391311302141c31a8776867b1b4419e8ae3118a18cc4a3947f14c22ddc5a349fd885a2dca4a3c5930bf2141c89888c5128e12d44e649478b2617ac97848c58902121c5fe48ab8902121c52047cb8a0e1dde5a481db0b3617ac462842b0eed1e06a488b8e8eef076c2ff82ad05721b8c373875f0f3a14ac8d3906e8ee74b3c8fc475d8bd6076c3c5875d20b60afc15c81090ba61ddc232473383b60ab43b947038672119a368c6d10122311439981550e051cce2568637182e17ac3c0873303b629642198ad88f03305c2e88507169a315a399c4ad0c6e305c2f5878b286a22aa381c0910da231142568637182e17ac17382df04421ccc283870303b6289c5c28a588e67305c53e87cb16cd1c0e62284ad0c6e024460b85eb0f16416c38193d9144d1c0e2f5878b20b62e22368c09118f11a860d4812b1ce119f62c98a328cdf12044fe45ad8bfa17fc599458b8ae6280a279ca67085e13c62f48a1916e628a2221c57328110cf606a85e9012231dc569833d0cde164c31f878d0dce1d7c22189471611110e5338ba115cd0cf656985e9149a30b456493ef274903560488025193e0244647809101aa2a0211dc2ad0c0a1df206acc0f01aa0aac25a8091182e17ac8e38bd31889035660784b50122305c2f591c705ce1ccc06a8c75098a1de43d187b520ce487c0aa82db16ce0bbc3c440d58a0e024460b8733096a17ac8e382e702c631140ed863f0f461e3427986e720ce1d7c06a82210f022d2c156860508860af206ac1db0bd612d43c6875f23f20d0419e87a30eda419c31f86e70da2141c979858b25a608ec2d680d5011619f434386a10e061cb41d88417098a487c2789139057d31160488b068e6712d42f591c7161631f43c581d98e6607625b8cb0b27b62dba279c4b50bd613cc5b881db15c9305e2cd859314f9303e0488c2e97cb00946404bcba81a2b3a5d4c091193d2e862f5859b03b64f449eb94ae972f1b2c20a4947890e12d42f594af0ef2251c291934e971f166c2f58b8f1727076ca574b8fa5ce47d45454b89960e4f6c5b54b7b8ebe347a4cfc573133d1e1607182692195146e2f582ad0cd61e1428d87910572148c3094b778b3650325b9c5ff23312d368e385eb15b2141c6078c7495b31e2c3d48ad90e9243bc5a5444b895a4972223c44b088a111ca1f4b278bd622da49bc155126d28ce30990111b6522ae5b38a27167a28cc5a547418e82415a26ac8ab14d90246048802509aa3202575c2bb28e211d23a5c20b029d13560488aeb191102be057874b09a9231615688c4962b180c21984cf23e241d2588c3af27292bae04888b893c70b9c0169326917322e453649e198ca12bc60e48b98a0e18d4455c5eb16aa31945778c4303b60ab421987738c1643849ec46518c160ab487044a1a67a324220dc2ad26d10bee0ed88b88123024432c85f1004a106c63b8aeb271a2bdc2f782fb18d6312c5ad84ad08662c444f042fb85ce0094048841b15d62bdc9c684d718ee19642f88b1124fe276417d84ad28a630dc52f812b03c6278c0e98e8885f717bc3b9938d0ef21e2c3d784a1230a1bac3da905b186e297c5a1940f0ca20ab417c82fb090604ac2d6924905720b1c0d381d31155128617392e30ef21ed4328858309423132575cc77189e31bc64e8a7715f62d7c21984c3095a165c2f789e18ef219de39e90568837009404889e10836135c33b84ad187a19dc2568b490cee12b45d884c705ce2764a2e46778c6617ac32c85f124fe16443c5905b162a2bac33b8a5527b62ce233bc4c50bd618cc3d190670ef21ed439e82e7086643bc7fb8b7b02aa128411085d30cee415c5114b158c6617ac2f8865924fe16443c5905b05ce141c58a92e30942295c9ed8b3a962b18cc2f585f10cb249fc2c8878b20b6298c9ed8b48962316447104aeb968e4f6c53047cb83b60ab43e5441b93c2024432c85f124fe164420d8c770bd61de43c5873d16222bac21984c320ae2db2575ca5b15d62cfa588ca67169a2bae0ed943495b30ab4305877c95a712d42568c16945b130c62e49e1804a27845168aa1895a2b8a516c6330bd60b9c1ab87790f461cf48338a2d15a62b82516c6330bd6141c5718ad50866128493749e18bd64b9c56c8b050b262b9ca2f84330ef21cf458849d9a3be04d401682b728b522e69fb8a188e7f47742c54091804a024439f946b147231dc5cf88b913b24e344f08a2d0bde2bda516c2e70ef213cc3da92d916b5278651c8bc3155e180c2f787af05ea2c624eccbeb193a313c57d8433098617bc80d48b998de30dc9c6860315ba17bc3d782f516851cfe012809113b212b42f58a3918ee0b9c516873f1172131427987790f6a520a45cc4ad0bd631dc3d19067117229fc9218a5a917312b42f58c770f46419c31f86e711722c140ed93d916d11cfe51c8a2d095a1cfc26285eb18ee28e43bc87b525b22c7a250c4ad0f46419c3bc87b50c06195487789e109411cfe2f58c770e7d28b62f58c7705ce2c9c5758aa109e628b2550c4ad0bd60b9c27987790c7e1e8c5508b890f6a1b9c83381db0caa43bc177815527320b6a575c4c5095a17ac5bb8b730a0e180c21987af261a40544f0c2ef02aa0aac16d49d9804a024463b8b9518f62c5425b85eb1472276457589e0962b) (ReplayFast.packedGroup 6 0x8842c640d5867a19dc1ab8341059632ac8e385eb01aa1794155846108be1d3c084833918f250fc83884b109310356012833d05ce19dc1ab8341059632ac8e385eb0e9e31e406a82cd13b23cb4823815d083a1384065840f080e461c39a441d89f63ee420e846702fa03a4908441d9e5a042408c82bf03d21b9c018863f077a126c7d842cb804a1ccc4f183c109c60b2c3ae865109c204cc06580b907ce1074207840705fe0a947cb8f831d5e3bf47d88fb31f7a09d40c780df00be01ec881475d804a108427d47338bca1bba1a0c677004a195c3998025067a195c17393710cee16942fa834109fa05742c1474f95ae2b9458584cf15ae2b948958ab48b1b0eb42c6473f816e02d417f40d58bd612640ed8a5914ca03545424341804a0b9c5788bd106811cd61668eaf1f7a3ec47bb858516ce04ac62b47338bbe47ba24cc499147919de19e848f0049162628385888c472c0453d93e716c90f6e26783da8baf10bc9b345ad96e62892235c12b1d5d111e13d82fe867b0d5c19e85eb101e31dc2358623088e16b42eb8c728c47285c53185d7895e4ec2223cc770bd616b40ed8447276116b663b8ae3095e460a235c80f14922b140ed874f1659112e60984b117710f6e219905486830f6c0bc433d86820cf422543db8c9a0f6c27f444b982e0aac8e38b0708d6112c2838caa889717ac22582b7095e1e2c80a905b0b0e2dc4542444b987e10b4225446ba38e30245258c2b165e3054219846a867b142419e44d58cae12548f7449983aa271a212c1db0bd61814a1b93db08760ab437384990bad0d062d68a39067a471c1738c2f09aa0d0415b91c70bd6188c39a84248c472fec3118bc881ab12c406a45ad8a1216b2328c2e702ba2f42311c4af01a916b665891c7182e17ac1738c2f18f212bc06a8c5a8b0f180c3028b3c89e71834279458389c21074280450989e20092279c657092a4b1a278c657092a491a26ac4d5095e12c45dd44d5982a12ec5eb446b8a0e17ac399444b8bd62d2c3289462884b30aca0b8bf2868330fc5d78bd6867b0b9c01285a526e10ade217942881e7109420e80cc81ab133c5a6402581aa2f9406a8091004a03cc64d82b70902312a15bc025012203540798c9b14e62d6c57a8bb3274103ce19e84ad08d60aac2f280f301aa009461b8ed128d6515c44c88950b5a12049c382b726210cf6012846b06ae0aac07980d5091a17a431a8341067a112c2fc938d20de10cc31a87930f221d143b78787200e3fdc2c385830e7d11ae23580d5004a1b32235c02506ae03cc06a848d0c6a0b9c1a0844b0bfa130c2198ae70679112e5e58b36868318d452f85971686503456e433d8c6a29dc2cb8be2866f17a4a0692f116bd0ade1a6944e83170ab4279940c82af17a49be40f3804a2ea406ac091067a179415a82b701aa03cc5768c8b14d62d4c0ed8157115e22b49d0847908c213c422f415781aa03cc5768a6b0b362d4c60d8c8d0c66506485340f39172035619e82b7056a1794048844b01aa03cc23c846108be046424688d511a61352079c44b01e6055c0c584ad168e4f9c530418b867a112c0798157055600941ab85eb18b21b9c15c81db1c322c9a0abc0f301aa112c19e85e50122305c53e91c718ea12b43ae40f3889617ac0488b03142a166c58292e715c212b497740d581aa123406a844b273a17ac0b180f3031631dc19b8a6114fe1ffc3fe8a47144610bc2628b7320de142428587930f221cc43a290071ee6113c90f90850682042c0ab433798ee166c8538b6908d62d1a0c5c4b516564f9452340f3867a0354225939d055617ac0128163104620845828a1515864b9c2cd84b515c20cdc217899725d21e4c3c887310e8a1e1c8da9007089e487c284850b0682421407981578316055a279c47916f61182278c11909ab0d24019444b89aa164c19e82ab0bca19dc22584f30c46123428385930c6a17ac27885f9226228945b9843312fd13c652d843309e1188e5278a6709021dda279c5070b2618d43c084ad0b5a1f2a225c677067a135428385930c6a0aac2f5844b115613cc2fc913112ee25fc4fe897c89e713cc526444b8b2618d42f581db089616b446286228f0317aca24467789aa1e0455086768f03283c5068481146519de26a80910f0212344c044d58a0e18d419e82ab0bd6024433b8a2714b2299430584d48cef02442f5833d055618d428380d50bca19dc2c981db287a2c8c3c54677952a2b5c3058ae509ab130c21987870ced0cf619e84d51911234631a84b111a12dee084907096ef51d429344d58a0e18d419e84d4969b10cc3d493930e920bbc9b084a48a3717fc28d4a55899e2b6250ec33920bd1b461a684648ccf180c09592d921ae11d219ec6d1091a0cf2235c4ad0bd6199a19eca1d08d60cf4368802514a92c9ea068a2294ab12b431b8b2714aa0d5c9c44b278bd6166c5c94ae795b241ba50ec46b067a1b442c984ad143a164c5734a1d8c6e4e24a068a1c95cf17ac5c94ad98f261e443a2900723521292520d2bb21dd110e2838593088511ae368848d067a1b442f58a41142a166c256863708d52b4e2fc932894830cf44c086d09467283450284c3086640043c8873b20ad26062c984ad0c6e2c9a4a3cb7b0a4d199e2cd92f08c47164c0ed874f0c46199a3bbc5f9128e17e4319850722621f2c4c0433d8da2)) (q (ReplayFast.packedGroup 6 0x137c033806b02564e04758406b88f222cc06280c109be215c2fe806b00d2131c44c8fa91eae169c4f488470ad21444281884b108a164c89889a880b716b42a4888d00b6008400a8493023d016e2a4888d102a16b402d8111092621b202dc549111a205444780c3116601a43e6805b1c5e49842be92be80b715242d6888d0d42189c02d87e68f9b20f41568859107e307a02dc2c900b622cc0628065254613a40d1813f19ea1f34175812323ca05f2350c549111a16b403480671bea37e43138b4b0fcd15264598549105e20aa2a4c6a10b5a030c459806b00d2019c2f787dd0c160ab409587f700b6131c2498879085a044494b8df9197e37ec6fa872f0c4e19ac28185490aca23323fbc7dd0256031406084df1166019c47082cf1d611f7642988b316ce016a350c5ad1166008400a811f0d42124c47046a180b6235a32ac60320ca19522d6c8dd018a030426f937f1112342c03385ad1d7e04fc78440c381864e0402d40c381862df4061888d0b5b120c45940c38b5a1f7440580c300b61fdc42988b300ce1a823fbc7dd0186016c44640c38b5a1f7440588b30186030403580691062223430682ff16ce220c44782f50fee3e5c7e28f5f0c3e151c7e747f78042005424987f68d430b34350483190621f7447088b2906316b43ee880b1166131c42b8067035204ac73886211ce9202e459885f00b6218426388588fbb16b445e880b0c2217dc41882cd055a522c3ee48bd8bee22cc837879d0e0218442d6806900ce01940d4907b06120b3468c8ee11ce2083c45e48a5896e1de20fac1f50a9d20fe42c82f510791aa67588f691ab519be17382da8b5b22cc2d693810cde223c4528433200a1e4439d905710ad19be5c180c50182137c9c088b30b5a222430883010bee401456988990f2209d439d86a907b619ba354c06716f620fa337d0050f361d5484487910e7610cc3378475024e1aa25c1c5ad16fb12344594b7b859e493a5b8c113246d118ea228462969b123456149e98a96425a2d6c8b30b5a27a4415482f80b6131c41745ad969a235c4598021002a016c2d687f78c42047c3ee45ad96ce18340348021002a16b443692bf023e12240888e308b5b01a403384c716e216b4466908f0fed2d36459806b00d2019c46b805b0c1a2d9c2498889098e2dc446687f703e62d3474b4b7180d601a4263847108da23343fb81f31ecd238647084c711192d9e41e84c710ad2d6e81a90e88f7f04ec3df4b4b80ce01945a58e00969b11a47494b4b8426338a5a3c7930e62220259ec5a11aa614f2595c26925bd2c9e04d91628b13164c2c441bd8b2606f227fc65b09fd2c8ea0a942e9617164c93b4b058b3e46aa52dc5a114b52be62f78af88cdb017c3364b038bde436a57ac18522c92bb62a5900d20112b9e2f5942295cb0a7414d80cc95c312c43c54ad7891e13f2561c10d24812a86655859517ed2a567258d5902763aba3d8c7b124e52a16262878887c701f404183e294fb17742ef810694d70b9c05d80bd05fe5272050c0e501410d4628983510a6d299e175817c94cb1654530c4b702ad296e28a81dd0a7129660be817901f21a12526c03302be4eb2525c4c7205928f626084fc94674a6468c92b719dd289e1a8843708c9288e3278f28942b01fc04082de941f19140be49fd9f263e843278fa4865b020c19649e3833a0b6a4ecc9d91eea375c1198f2493b3276411782351ba527666e282311e3d271e0209140932f00b48b9432d865a00ca4c0c9811c2a33dc09f8dfe930325fc68481451ce925fe09c813b1a3908962c2822492cf259c61f84c718cd1b8637082b891a735647c1820f1ea9231630291ae91733e5c7dc864f1f7922de9ec907d235d1f2e3e58d29253e3c4a457c1030bcd22b62f493a8904717a49a847cb90461f2a455c8ab1e8e086c69f48ab8422084c6a848998bf23c5a3f2d3390fc922567aa8f2d04163562411c215041234da2d6c87908f6223a284c5ad0a1120866ae88079f0e083c7ac47ff9ffe00cc08b846087c3026c1f047fd9f2e3e0c1818efc8fcb2ffc2678c0a8f973d0494f8d4a8f6f015c08f46ed8dda1eda3c0c0fb01fa179a2c3c5f90b0d1dde08888068e6b1cd47a082131a951d7625893928e9f185486e8c528e6b084410d8d368e6717a423e92448ca34c543f24623a8262ef2284c509170516b624586228b071ccc2d6433d81aa0cf401284790cb613f432885828e6711f461e467788160ea224dc48b0935188e2428b7c8b5b12145fe43b5876a0f82284c47f17190ed68b783b5205d0cf606a8509067916962b989888a1311e40128499084b122c212449b890a3012212c485180d0cf61ab8509150232ac8e38b0718f232c45b58507084a2eaa06ac02505ce0cf42fa80d50cb6193424d85a48b1b182c21983af0962133c1ed937509450d061d493af204d03561a0867701aa0cf42f5802518ee163431184990a0e203c83787930eb616b4230846708560ce45b991f903b628922d6c6230c220424166875b0dbe16b419c834923f20ef40ed8fb114c60ebc51d45ad9f3e148c15f458d867a035433b834118ee0d5c31185070bd618644a3879303b61d6c93b833908be10ac2d6434196020d5c06a85eb0c6a0d0424dc677067a009424cc35308421bbc21b85010c860f7481784fa883b076ca3b4341916e2b8c2588ab28597) (ReplayFast.packedGroup 6 0x15823e7c8850f9d201e17080bf0056236c27983788ff30b8c50a47f58b46407a3f6c5df0bc6157a2e0c60b02564872170c2e10b82236a3f5c0811c2204fc6fb47dfa46a380a3e0cdaf1d8605a470645c18f82170416447c1803e02ec05f80b1017a2ebc2e0856b017a02c415388070fe9170600f80bb017e02c405e856b175e01f40138017010200a403f8cd505c6414c2ef883724c20c342e08e0702361b1c0f0882d0fda1fe43f587df0f8216a40868e0a905b084c10d82191e211b1e03e8017010200a412a86c703cd20361768e068fa305a46d842e18ad6353c170921905c22124040807f0ad61f4466c903d061a354c2ef926111951f4691182e190920b82363c07d0102168443242e1901a0b8436380bf017a02ec03e807f05fe44246a982e31186350c3f58e0704221f4466b8d1102ce345a406c2e1017a00a42b590b5017a02ec040807f106e414a402c07d01021f6646087d919a208bc66b47d9846208cc69342e18d8e15ac42488c905c202f4040807f05ba20343258d5085c31b1c46a863510aa02f4040802900fe15ac465820119660b8416e8cd9105a178c32582e7100a14e43ec85971146073425991ba996732dc2a38cb291931b1c4248d631192354e05e80bf0b8200a41008d5b1aa5358e05f80bd0b7a4d2a6adc5471a85354638f88389a9f02c400f80bb017e02f45d785bd0ac52196172825a906f177c94d480d8ac6020403f82e120b250ca3e3c017004e046c05d813300fa01fc41b88650f8e20340958dee8f9f01f403f81750106388c72a85230f9e3622442c07d23ee2212692c07d010235f46bc822f1afd2f466bc85231b092216041807d07be02047128e391b162f4472b46c78d8e21260588017204d1b1e69286c70176009c00b80291a86151c42481330fd6079c442812b041a33fa6a1c0bd017e16fc05e80290402350c2a188c8910b151c4424d259a4a236a6a3c71106dd351638b8bca9a4b15ac30680bf017a49349584cd5810201fc66a4cd9810201fc17282dc99ab0b8c16e43f387e644940ad48c199aa349411a8d448d8f1b1c4604ccf854e0952363c541017a00a485a8d39002e353c0408d47041a333c36386b4999f02046a3807d199e3362460cd51118215bc3fa4d539ad2151469c4d518fd602f400b8029040234e41068d4f83ce34aa461c0811a8e020c6b18d690b0a23549a588c29a67167c8d24d1f8926472268ec59f0a6d346e1af8d531609342e31a8595097e1de23dcc5930f7133dea238b0a99eb18f4615c5731855338e93d8353086e2f62664c2e525aa096a65fc5a106ca4c5a64dc0e7013d323628a81dd16090f5e2d0835f01361f8c59383d717b20e641a84c8b8d1e0c7a63ac59908a1252e4a58abe98df17fc90a93d898d7265457481d51421319ea33944114d1314e85989da987f174c15c494b83aa282a382c59b187d0d1e38283468e1b1c3438243d9874e0ea462983d922e1246e4a581111235315e2b98c4c98a703a407283a896e7038c5b94bf58c122fd2627c4bd20e131162fa901e987f076c2284c2d845240f2615c1d708a1306e2d08538982f0d7c22f49e3832e278a40fcc17103e34ca60bcc17041e082c7934c179e3a08547a44c0f81b6303a60ac26f04d6098c7a54c0f81be038c68d41ad89d206b2605c64b02f1302601880290046006c173949a97ff06e48b6441d8bf2166c20e40a18bfa130c8274047808e02825f2c05708bd2a3e219923093ef2f944fb8a8e97e7167c29f4be582d62a3a5f1c16b02ca369a5e9c3f925852f4611983c914752f2e0c280e10d252ef65de8f311f0e08247ac4bbd977a085c1068f40977b3c841088f128f7b1ef49344bbb8cae12443144bb39af638140b38e0e95db36146bd8d8707f206c41918aec951f36dc0b28daa93ef05a476447fb93ee1fec50049f7976627dc4f94a05940a2a3c0e98a20940b075c0ea8a0493ef15b44fb4bb38ae215cc64a47fb993e15bc65347cf8f9e1fec1198da8975f492c0664ba9841e373a36bc1ad0d661b5a5d0d2b9029604fc7574b939726052c09f8ea497272e8468145499726052c2a44ba18282353a5c9cd2f028233fa5c7c78102352e361758178971300b409a4b85880e4a125c1c14119c52df673484711cb92dee0cd813696ef123c2804b7384d242845954b67827236025a5c3910a011c2e3858686968f012c0f381e10b4214da569c6570a01258e49188ef03e6258a4f4c1c104fe42d2470c71f009602dc81348dd8c1a235e10280c7026d2336024811e917b10141978378916f45dc1b788b3801a00443d9488f843233aa446c27d22223fea444c5970b6113b61fd83ef09d9220e143820490f30444954486d891612f4634445188a217145bb445188a21852430c11310bf12f49ae46738ce633ca42cc5ef16e5105e1f4841690af042423048539ffe117a425c5e9097e4c2a423c47d168e467a403c06d0e6a201a07fc067275a03fc01948458c0a22da41fc54b0a8a3eaa41ec265252520c64fd882f8b2a2712415c60520ca1e22412c2270049205602e91069017424410147f78786453a3f3c3790062080a3eec3eb08de45223e6c0ed00ca067489346a1810209fc06645ad81fe4b6a2b4c1912279152609f8e8681873b1c8e5405b80b62092035c3590b42495202dc0c30b5a016c444806b21e2016a035c0c50182))) (q (q (ReplayFast.packedGroup 6 0x4fc6b948898266040445748299aee03ac3e6c13f19951ebe8a18d928f5b11c41e947a587de362a3c2cd770ef70e2c3b5c1411b191da603280eb019909b603c826d0d191c7e132826b1afe448c6be429786de151c6c8418d8322063414b4073837235e40e280728e3335f46bc8d7f04aa08bc38c41c5838a07046be81cd01d635fc12a822f071a0e046c8853b17a21c6610b89848db70c8c6c24689873e363206ec0dd00e116ce07184188b630e7c6c845758e3e35e217bc07919c90a660c18181052f23246b940db899a0e746c8827307f2152c26e85b10ef616d436a80ed00ca0a2c45b829902fe0bdc6c182971b1e10048f380da89bb08441078d911996099c1ce8d8a84cf152c1fc80e303ca36442ba8ccb073e36346bb88370e4e1c441b7837304ce11a426e8d8e8b63152c1fc87110d720dbc00890088aeb038c139820f17a5036e6bf8d7d04d615d466580db17a515d66bf8d7d04d606dc2a581f90d721b5435f839d1b2215d46c187a71aed15d638b854b07f215d46c7839b1b1a11a41b945758aea13746bb45758a8e084403c83f90aea133606f8d76852f09941088545052e07e435f872d0e2e0fec2bb85b5099a134c20c83731b1616b61c38d86852f1514108801f04ca01840d7800b000a06dc6be8281045608b416a82951aea1b5433d807119960a5c6c783fb031a15d214bc2810f9a362c1f782970f0915de2a282110aea01e403b8d7d05aa35d22bac26500c21ecc86581af036e08b4a2c8d7c800715144148003001642aa26ec183030235cc264cd750b5a0b9c0be43d3826635ca14bc189118635ca133c3271b120c8c6c28007001a09a407183eb00c61a4c344872d0dee0f0420c82670b6216cc2a0854b1af60a5c5c28d8e852f038c20c826909ca193c6c68d83072a0a146659209102a08546bc4267896e0c9c1918cb9197a16541e941e584d2038c1f580630db607945958211042e35ec6bc909f1aee360c0c2829723c20c84006832704ce1a246c484e90782137214bc6db03ca2cac10b8d791aee08446bd909f1b0606140718269052e08b41f580630e221a3403c871883cb079410882171af635e484f8d770606360a0f2c6db0a8609a407183eb00c632e465e829503ca0dbc38a87110ed61d3439385750aee45842da88890f5a106425b8ae70f461ed43b691b70d1a0bdc266908483cb09a407186db052a150c1f58063001a07941b987150e221dac3a687270d1a15dc2da88890f5a106417b84cd096e1e920f2c00d04d2038c36d82950a860fac0318cb903ca1c9c3bd868d0f5a10642da8889096e132430182f70f5d07961918d850022001c13480e30db60a5411685430cf61ae43b4807103f215d46658d7b0a3201340f28d79045e1c6678a8d7c8db7150c13480e307d61b5436986db0e221c6439691e106e616d43d6841906420c9c26383c11b12137626e8d8e9193477c6ba48c382fe04da451c8a31b222306106868f1af1228e1c68d87072e361403c827300c2152c1fc83231aee45346c1839d06de35146c546d78a960c8c1fc837485270a4c18181850dad1bf6a5086fd2041222e27584e51db522162cd8599147d21ae2458c1890cb27dc704485f9dfa34640a18e70901b050c0a4814b1be108ce172880c846308c4119822f1b3908c66cb82311cfd215642a88fb022223da42ac10d021e282a428c8511cbe0f246c5485187960f0c6c4484981ba43ec20b483787d6466a416c05906cd048602781208e370f0c20b858507671c9438d83b2882f0f0c20b482984e6084c88f4821881a0de240fc81f1e623d641058d5c903f207c109820d1a51207e78982191a6d203681e819505b1201e4a28111122d2016402880719ae084466948078426086c6e348059bb62ea467047358e6a2082401ced30426344a3f5c219041a34523e7c7cf0352068c47447cf936a06844774091a0c2024467d820f1c690246048821119d51f1e40f87cf105a1f1c40f87cf105a349a3ebc98f12f226da3e7c81f042e08641068d348f8f084469147c585d604723dec113277a41c2399c59511a11b1e1bd85368bc7147480a45618bfa1cca1efc1cd1a1d055e25b863502ad0a96216847d089d08de0898c4e803f007c414407f8b3e01fa0f4c359238a48f203fc35f07c5007e00f856100fe007c2f181e9046d01fe03e807f021205d41ef41e9914202f4058807d002e0204014807f096612c43eb886b181605d44068b8d07c6200c152835f08ba07a44ec4237803e228431b82370dce1e748008850846f02f40588027002e020403f82bf0576073415585c90ff20b7c81e82a505ce200c634811b046e34922f1c07d004e005c03f811f10ee05d4245811110be1f5a2b0c48511150f7e08687d685c3123c8d940bf8f7a4b6200fc8db05c202fc015801f06f102ee03e80810c86191412e40918426086c716401f85c202fc00f808300fa00ac0138017010200a403f856b0122196493182e30f42423416f93ad07060df408f85e3061a0f7c0ba87c70d8e1f140f0853b0f9d024604880bb017a00ac0138017010229aca0082e51005024604880bf017a16f2048c22d100e0b8405e80b10ad602441528561045a02fc05d802b004e005c014864b0c8a1e84846838b06fa048409987c524aa07a44028d250fd608cc1188e1c8ac3183405e8081005201fc16f85e3216a) (ReplayFast.packedGroup 6 0x2ac1314071815635cc0108027000644a40778d8322320b046bd400580e200140fb45bd830635da1d9c0ab1ae61e140e042d38d2e250a14bc769038109c613c80a8838307046654029841e00a2135c26701b6362a130c0030422084c6bf8769199502b601080270006033c14f80cd0806362a055c003026d00e6130802d216a00e2054c02d216900e61308d7b04e6364c2de8d7b04e6364c2048d89081a361c193840f1b1e00841d98d8b04d635f41328d7f04e2360c05680ab015203c40178019004e4c4416a82d31aea127c0ad86a50d561c4438e91691b0a478c6bc81b10cca00e46658397052d0ece1398d930006100c38f437187de104c6c4885106e2161419283b281eb09cc238854b01e919861f782750d19193e1fc854b06dd16b66c385ad0a82150c2a58d911af60e7c9098d8d1af2193c3d545ad9b0e0c8c1f5836f0e221c9c3d544f59b0a361c19183eb00c6020c14f8003080e16b46c98d7709ea019407587692232448413d8d7b1afa360c2a581851a8e09b227ac4f51aed16b66bb8003080e09f43b484f5999604fc5bd8d7286e30a7c2098d8910a20fa420a4269851208fe07590f2844b09f4868419f84de08920ccc00304c209a43b48d7e82ff42a44a1400386e2362c0bf83ed1b1e000c3b58cca8007000c6c384f506e2362c0bf83ed1b1e066c2d68d7282ff35dc0bf8ccb033e360c0cc823f1ae5067e0bf8ccb1aee000c6c3823f1ae60e2c0cd819f1b1d08fe001877b1b0d05fe6bb817f00ee35d40c988ae82ff0dc46c5829f047e19a46bd817f0cc236441098829223d19860018d8707121b6a14fc0e11aed08fe2a080031b0e0dc46c58661199635dc1c68381071636446c28d8d09d60a7c0018d87117a0dc46c586691af601840bf80c71b12214419284150e4e1c8c38487570fee09ac1328d791afa35fc0dd823f045519863308669105235ea330c5410db6000c6c386691af605fc1c4837d1b223614109803b102a0a7e03d86f680070dc46c586691af601840bf80c9018e0fac3308d730332064c0cd8d831aea363c6bb827100ee038434687111182332c41084691b1a000c6c990ff053e0dbc10983231b220e4c6c240039182000c66548218cd235ec3308d730332360c138817f032635d403b83711b1635dc070806107d61a3438880c9018e2082460c3711b160fac3308d73032635d403b817f0cd235ec0308d7701c206646c182710d1a1c440cd8d8f0192031c3e68d8d08d220861b991ff0a8216fc6c9466186e2362c1f586691af601840bf85ad1b1a35dc070866108e2363c0ce81971b0635d413880770d1a1c4409f87dd99961f361cf83951b2243146c2466186e2362c6bb80e107d619a46bd806102fe1f346c181951aea01dc33087dd0d1a1c441b947dd8cd235ec064827304d6364c8868d7c8cc335dc09f8ccb0b5a363433486611af51f361b88d8b1aee0fac070813f199616b46c686691af609c400586618a8e16c22d6c1411aed0dc63348d7b0fba332c4108d9106e235fc4608d770f9a36342d681411ae516b61b88d7f0fba332c33088211b2219a46bd81990d1e360c6bc8271036216b40fc47cd8fba0e6c66546618d7e1c5c4108d910fba332c3348d7b07360e1c1c88d8d1b0e36142a3866108d211bc4658d8e86e320846c887dd199635dc3348d7b02fe084413280df07360e1c1c88d8d1b0e36142a38323116e1f341fb86bf1b1e1c5c0cd837108de35ca2d6c5470b59232e0cd8d7290431f741ce8cca8fbb1f746c883990db51f763ee80d91aed1f7641086691af6084c0bf87dd1b0e151c45b882984e2360c0cc826290431dac6c783f71b0e1f761c186da8f9b02b43348d7b0a8e0fdc0fd8d8f033606746b982c11b051dae0cd82628def22f46c446698cd2031c37b4669818e42d405a801b204e35dc3e68d72833f02d406386db1996409c00d819f216a35ea0cfcd8d0db6332c6bb81411ae6064c6ba807702ea02d4813804b1af201340bf8271036219a46c88bd1041a1dac3d9819f11e220cc479476b8db6332c05a8d8d204e35dc0a08d73032635d413886691b22007406485410a8e0de46c346698296332c1cb8d85071a0e746c38d8b01c219a2001c0030db736340a58d76800735dc063813f1ae6000c37b8d7a80071dac0018d91027e35cc1c48d8701b205fc02e81991b0609d40c98d7500ee1a3438887dd07261b6c1b747dd8a960e246c340039aee052c0018d8c8ed70fec3b58d8f033647ca001c76b018e000c6bd81c10dee35ca3b5c3f907de361c1c18d8a8007084c139817f1aee0364001455d847e0a8a131cd73038304fc6bb4029a04e332a011c1c11afa00c4014802304de364c131902b1b1e11c46c3855d1041098e13188291afd1d362038d8e8def2e2485a464f808a0c8c1f580630e4e1c443ee914906de35cc23485411b1e081c0cd8d7d00f206cc33280f1026516d616090a30d7e1c5c237866089eb0e2c6c6427f8a821bdc6c5827f1afa09e46bf82871b26017c130920b0e9a16d406580c70c9e363c26f84f50ed635da37bc27f1afa01e413c8d7f050e364c02f82610196031c07183ef0d261bdc2da864f001f13846c7400b831e017c16080090d1a42f435c800f03f90026004800b1fbd232614282671af5230e130827904f635ec6c181b7058203d60fe869701e90a561178294915f)) (q (ReplayFast.packedGroup 6 0xcac1998b4680c3002c0388d91003e06646bb8065000603ac8908769223235f413d8d7b00f206dc4518d8300c235cc0c283870582362c0fe829f0d721982005c0711b22007c001800b1af601cc6bf80eb223101ce0058d7b00e635dc85b8d83030a0c0c1c38d8b07de362c3f987ef16e5002e6bb829900e2364400f81991aee002c6bf84cd01521e9c6c182630aed02a603080711b22007c03280050daa1b4c35c917503f24a346c481af1af20cbc0258032801701c46c8801f0332019400180eb22421da46be827b1b0602a4160800a81531ad435d86f305fa0c0435a86b70d7a06dc0ad40a784ca0fac2a385b30e4e1c4435c914680e335dc0558d7302821a22037c40904fa1da201ccd77030e06042648d8e805335dc00284e921ee363a013c3eb218500466bb83eb081e363c27485b2801f361c6bd826500c60a7c1f380050006099c6c98409081e36246c7807b064e063434687110f5a0db2005c0ab1ae500260778224800b00bc1d98d87000a0f9c13540059aee002c0028d93031200246c78027015235ec1d98d87015635cc02f8039030604fc3468ccb02821c4414b4005815635cc00c80051afe35dc09f9045199500161d98d87015235ec2a580091b1e002c0138005015635cc01c84dd0b7a0042005c005015235ec1d98d87015635cc01c8029001e364c2a5800b1b0609ec1408d7f1afa137446486b51b161afc38b92010dae362426d8d848053032c00280a91af600246c783b31b0e02ac6b980f1014e0a7c2668d8b1afe01c413e8277025e364c6be86990a9605fa007c005015235ec0558d73007203c414482831b0635f40c782c120fd00160048d8f0766361c0558d73000611bc6c68005053e009c6c580cb09b100160558d730b7a02b40558d73015235ec0148d81000a360c1d98d8708de36340048d8f001e35d402f80390d161af403780f503da041c6bf830d05aa35f40adc223045a0a82083c20f0422056a07ac0a91af6003c6ba803905ee0b546be406f8a82152c3d740298012363c01480f51b26062420790ff032100161d98d87015635cc2378d8d015235ec02f8039058203d46c981890d1a1a2c388867b0d7206442a3836b1b2201bc002810680df02a46bd83b31b0e02ac6b9805f01e207bc331806f0fb906460558d730072017c34686b90e2202a46bd83b30d46361a083c39f199503d60548d7b0766361c0558d7300be00e42a580ad0d1a1c4435c86a2815b00246c7802f00f640bc6c44029805e032c014807b01e900a60568d7f016e02a46bd80ab1ae6017c01c80190d1a1ae40838d93050635f401490a2820f0ecc6c380390a9613740fd40ad815235ec1d98d87015635cc02f803904fa09dc6c98d7d0a9601e40f58942815302a408382791afe13340558d73050a360c0c7827e804f00840138003019e0a7c06684011b15002601680091af642dc6c180091af609c46bf84cd015635cc0c8802d040609fc85a4009815635cc00482c105a6360a004c1c11afe0ecc6c380ad1b26152c13480ab1ae60644238803901e2157c00490bc85a707046bf83b31b0e02b46c9854b04d2000c7ec8d8084d30ecc6c380ab1ae603c413b827b1afa360c16082d30ad102b60c480ad1aed0626017807b03123622056c1c11afe09f405680ab1ae606441d98d8708e200e407890bd027e2d9c1608ccb04d2360a0e0c0ab1ae606441d98d8700be00e426681f7199635dc0e0869302821c5c14bc7cd1b19070603c8d7d001e35d41d98d87015635cc07882d51b060b042b4869522cd062620483be802345dc4598374801f003c6c18027052e35fc1f98021000613340c480111b2605540178019221a07020adc5b11995003e14b8d7f001e35ec0558d730582056a14bc0111b2602ac6b98027000609f40568297031300446c980ab1ae6062403b83b31b0e017c01c83e70812103c3498d891b1e1c5c193847106d90706988905282b70fcc266815b0766361c0558d730042009c00183e707d603346c580ed03810fce26680111b26003c6bd80ab1ae60ecc6c3802f01960a246c182c102b609ae1f880f5877e3622008c00f1af602ac6b981890766361c01c854b07f2004407a8d7f099a09ac36d8ccb05821a5c6c140f58022032c1d98d87001e35ec2a580ab1ae6000c13b827b1afa360c0db88c3058203d423786db1b1e363414f84d91b1500461d98d87001e35ec2a580ab1ae603c4010802700060044067829f019a362c20083fd1b1e0fcc6c440118766361c1fc800f1af6152c0558d73031201dc02f80390d221a4c85487170db61bdc6bf84dd2012004409583748def02ac6b9800f1af61b6c6c082c11b060ecc6c383f9031200e403b805f0d261c5c2a5802f061a47a466582a722aa02e46c583bf221e362236dc3b31b0e0fe40558d73031200e403b805f0d261c5c34890a9001e35ec2a586a3a28a07f22afc3b31b0e02ac6b980f10042009c00180cf053e03346c5840107fa363c3898d88801f003c083c02d0405003e0838d910aa6003a0adc0ab1ae601dc02f8af51aed003e1d98d871b260fe40558d73031201dc02f803901e200bc016800304e235fc26690b50d16032c35183bf1b12056c007410781560ecc0aa856b020e0a1c054410794fa1fb42af85e1020d1a5e13d82811afe35f4266820f05ed19a605587851ae5098e1c387a483ef) (q (ReplayFast.packedGroup 6 0xf721d8c28504090dde3fa802486eb0bbc83643738402484c28a853886e31d4c679436f875643f41d4436d8afa498a1b5c1a909121fc2081c0f7020611821a1c65b05d6473c09743338976502a197c5e926150c8619c92548253168c8c841278252049c85842f78be63592169c48508d50a8e25e810f259a0a9214fcca70b5232aa14cc50d0b52153a0c2c187030a1ec211ac1d303aa2bda118c2350462366a14bc4bf20650a5609582c683db04ac0f6428993d2081414282d8850f12e4a3c4283a7e24732140cee11d1e04fc69b427f821a143a13ec5ed234109ee2ff82778bd24392138c1d702a109b602083430e16022a0a8c5ef0f1a18fc3af86e702a109ae2cd81db0eb61b7c0a8cc3f0a4d017602f805d02a109a6246919e84cf11ec0534265827e050466e4263821a044449442618aa6220a11fc35517e508d604282311cfa08d474d422f900e043c0868ac0844b196c93f41fd819248120fdc179009e05da0fcc5370a262f620b0c0f902c107de02793ba83df013c04f41ed821a0534608923683d7259c64941e583ca07ac68b820b1dbd07ae10a82091a29079676a8d13041e3b4a0e2c75b0dbe49e429341c18382071440181e509d234b20f2cf1b042634c20e2c7eb0432083469f84e91a7507060e08edd1e7e13a479d41c1838207141058ee709d23dc20e2cd2109d235c20e0cd6d1ed906de19f90e88367172c809419f8b8e170c25e91a083330bb40bb4191805e007408d418f831e043c0888918831f25240868ac4831b063449f810d157506360878111122106264b8810d160d060e21083e482ff3194a4b8c7a82b732142628ca882b32a540ac8df9029234120acc143027a33ba097c65b05d60c62083cba110bd03d61568ac281bb168429e40db8bba412a056c43314a902ae819947c815315cc4ed40a7885a0cfc25d844c80e30ab443c8793200901be0ce84de80c3168c01240398b460f82014c11d1465008e73581671b3d0046175831a800f0fb406b83c5093e056435586a70e3a1a0c1d880070115003e0709152801b00ec06e400b80762122002c9e9213a0972001c00303ee332a001c0390a82003400180a91afd000e00680390a8219a46c3800b1b2601c46c8801f00ca0014001800f1b16100c1c880cd1b0a0a1c14182891af635f46c1839b042236342da83d2801f003401c85410cd2361c0058d9300e2364400f806500060fac0078287019a10240088d890e4e0c9c6a3400d80e2364405b80eb1afe00a46bd800d042e15d2006c0390016364c0148d7b0ab615640018cbb001a22246b9400d805235ec0758d7f01da362c3348d8707d6033c01c854100c635dc0328005030601842d987270e561c8c38886d906de009c1b987a7001a0c9c6c28d830eae36240268023065901860768d8b017235dc00184e309d2137c6c740298cd2361c0388d9101da362c1f580eb1afe033c05c80b70072150400f8d7704c2099401480a6807319a46c380711b22007c6bb80611af6151c01c80b70172033c07580ed04c235fc6c580a704ca0fac014c0290fd222da01cc6691b0e01c46c880611af6151c0058d93003e35dc0328003001e01bc6bf400f9af619a40058d9300e2364400f8065000600e40668403001e362a01cc0711b2208443348d870a8e002c6c98d7705060a246be8d8300721ad2054c6691b0e002c6c980711b22007c6bb8065000601be004827d00de362c0668d89053e0fac20783271b1e0dbc27487110e4e10548fb8073809a409a030c00b1106364a01cc6b90daa1e9a005c0711b22007c0328005001615042a285431af6361c1038d7d070e362c14f83ef007235e402581b900660c84195832f1b0a1c6c6c4403980e2364400585431b0e15146bd8541007202dc0e28200807301c46c8800b0a82150c6c383871b160fbc14f85451af6081c6be826f003e35dc0018381071636146c684eb08320dc439584050db244646bf82170529002e0388d91001600e46c5839100c235ec0398d79041a2bb2039c0391b16002c6c383f907223614191836f0e2a42a40308d7b04e602a407680db1afe01cc6be86b5114636046b982c11b0609ec11f40a981da01c46c881fb128608441068d7d1afe35e4039c2770ab9018603082071afa01c46c892b5254235fc12a8d79042e08bc4c340618016361c1fc80710072362c1c88d8506460dbc38880630b4e35dc00280030ac601840998d73213a27a484f81831afe35f46c184cd04d901862d380710016158c01c8d8b072220cc4f480711b2200e46c5839117a235e40058d8707f23614191836f0e1e1af4076801f000635f438c81b3223209e41fe8d89054608b40cf4039807236340058d8700e236440f28d7f053e35dc1ca8d85004e16b43888d8f0e4e13d4030403980e6231c0058d8700e2364414f83f900c6007c6bb88370e4e1cb4388836f06e60c9c234846f1b12363c6b98039080e066434940738016361c0388d9103ca35fc075829f07f2169c00f8d770006158c88c80731b0a0e546c688370e4e1c441b78373064e11a43a68d8880e7002c6c385a700e2158c6c8801f000607946bf80eb22320a7c6bb80270b5a1c446c78727080e018620b8d888017002c1bb800b07fe362c6bb840b1b1e13a4642838b09f5002e0388d91003e0194002800b00c235fc10882171af635e402581b90066) (ReplayFast.packedGroup 6 0x26e44d789b1152a26ca579c9ef13aa101447a4aed8a76178422f4ac795da2b1a2bbc5a10aed2b1e56389d495db2bac2b88c25096a3212575c9ef096a2752572cff913112b1e4f78999278e23d21f9c0b7019610a2187ccad0b2a2fe2185c30b061d0d9600c8365158e007e2b583510be6007c29b85e10bb60fca570c0b906dd2b1e00f856b0a7e14e41b2885e952b18d42b04a8f890a122c6004a6ba4ce011c1d54a55891612146014a4d86921ffa50ac4b718d127e62cc88a493ef131c826456d8ada27d42b88c968adb15b42b989f8939f0d6c1d5804908cd099e3988266815302a44e785731831273e4e58481139d02a69e9847d090e02a24edd0af07492766756813f1aad269612b86b904b5261e5f284608cbf12ec32f43f387e611924bfd35f090a2ae24b4c4bd0cbd067e087819e928b0d6c8ca4943891a12146214933897a468a494c6330c6a327248dc2ed122f026c0bc4655825619520f8c4c503e123ee09584cf105523be0898cf0868748cc1a184dc895317d480e416d82da12a20f6c1a3090607b2474c12b1d65236e410846091ab3eac6f28fbf1f6e3acc02d8fa291a3119c0be80530551050e2a488d11db2050c73648d18a92344a465d15f0631232646488cb078a0f0c6ee48cb9f360f2c6ef48c99bc23ebc1e48f9c918f3a7474082151a09230e16787e8918348dc45bc109255522ce19c88afa6f221623e0c60b0f81028625680a0836f0bb40db48a3a26a095a444d1df02ed22060ca81768e2b33d41384015802a1c5236bc0150dad0fce00a83f2880700542014577802a15da1a1c0150685002600a800890bf00548c94853802a214a428c0152935212600a8ae489930054264432d802a0cb23ffc0150ffd03ce00a80f2907f00545f74839802a4c4241bc0151a6520a600a9120819b00540664033802a00ca410c0151ffd205698192c0900f0684184480382520cf23fbcb7d1c011e362d1938486670ccc983478183ae1414156936f268105ee176809b164e05ec1d69488836f168c04d825c814f06dc9b280a6824318dc80c40c5802a01f409080331ffe03061a6845e80b711c426d40158f02016c00a84dd018a030427047818f021e3213ec42d04f91fc60e693a08fdb130499747eb9f4e3d542a58fbc8fd3196c175831e8fbf3cf46b7820b1edd1e363c6805a8fbb17cc2d090388fb3043467847cd9c5a33b41058e1c8f1b0b3c959848f0f191f0e0848a328f8304ac1568aea8f63043c0d181f31c1d1ebe0f28b93029605042a482091a011eb61058e8c84631f644ec814304611eae5dd84910bba118200ac2c900291e9e2d08c448f4b04ac73a476b855a20d2363cfd11ec6151c7e546738c6e2b82331c6c71d710dc62408370823f0ab4331406785da026c2d1825e80cb11f433984bd0ed500862cc850516b5005603380650042005408f92b3091e016a3c6c06700ca008400a811f823e28ca3c2c60d0c591e0624a805a8ef73cac789854b1e651dae23e88808ed3085469e47578d8e3ada3a9c05716e91d362fd85ff13491cae2cf835f1acd1c9e1aa8d1c8833106415d85cf0baa46e238fc57f06b2124ca4686288e3b15fc7fe857f0c521c6e2ed853a8e331774249904a8e2b17d43c0845b07e51c4e83e82c68e2314540dc85388e1f319c635470b8e161f7a386c957129e133c4b4470b8f8205ac0b28da48d4351ec3508ada8e133c342758fec868b0f2c0208323004e1c341a246f780ea01ec6d646f395060a445d646cb85ca0b621f4c3af284102361f483c5082a1b2c04646db80f201d403d8dd08d7f1afc4a446d9891e119a36bcfff08c91b564b2949712e51b4e237846d1f191b1e363847108da3f12363cfc708de3f321fcc06307f2431a1a3c757068d06062348ea88047168c0c140079ce239ac7558d9f1d62008c0c080068d7f24c425f8bb88d7b25bc2ca893887df0fac1f783e91fb51aee02581e68d7301440f346b7896e50ea35ad003191e316c23d8c2e8d57320462686a7898e3282351c1431dc512862508c888abf157c49c84b917bd136e26d916b22b914a628281d70a511a8657984cf15991a6617182d88d2f1a5c78384e51e151a5e2738f0a85f70bec4cd869583aa075c50c46939f8620fc7ac468d88320aea14fc29f19611a2e234846d1d691a2604d85a317b11a0e2cd8599147519ee21c811a8a5315bc2944669982e178458246638bfe33c2330c4871021172e2bd88388b8f30a42ca8bb88b7b3cb47c182091ea916d62868bf48b6724ac0868aa28b63165455945ad8b260cba2d3c80f19e115de52d8b608aeb0e1436345699236043c0868ac68abf12dc25f89648abb385c3df8e788ab72d742c98b648133026408d4559991e4bf44b8455392d62bdc6108933193d04c608081308a9f161c3058b6e8a4f259c63e43338b320cca14cc601053113e630193f489eb12c4547433d8a320cf206ac51901a912662478498847718cc11d416f897a05ba1f8c3f10f85137632d84fc89b70fac8a4440f80fa4472204c409221901a603486a0805700ac20744d98cae4c92266c5ed166113261738a4c8393164c0e4446b8bde52ba226c5e918b110662f693b287b7180c1ed423b8bde08ea20bc13d12fd103e00b8a6a880b12f49e3440385c64eb21f9c05520610f86280864307b90f4e248865709f10ece2cf842106aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18448ec862507be2c0456286250b6218d4266427f84fe15ac15280a900ca2ea42478353074241041f043d1926a12fc5c4427f81520a9424780650c2215ac13f87fb03d20b841ac918d032243041d0427f8152203c2b582a5091e01944e78c7707a22bcc13f925101320d5a1e8c48f0bea0b8428880db171d0c8682083dc84ff09fc63442a5854a24c4190830f0226295443942a587a2189435f844d054a25240388954854b0f44312844d054a30a42e38635031e143a152c3d10c220b3c22682ad023a063c5b88cc30dca1cdc1528404889b2cb44b48926880b08dc3128bd287a30f4457982ad0c7a18ec5d9857311ea12f44ea43d195e610142b989fb13aa18d428383d113bd1016610896b02262dc43728737054a31321e8c47d085a146a11fcb5d184201c462640a980ca17a41e8823f080a11340548b010c6a16c48718a9324fa4002054c06507a208fc20280a9089b0d642b586250b3e41444ed83e481530f4411f840506b202a45b0856b089a31dc1ea444d861e02a61e8823f080a01ac44e83590ad620cc0e680a908d510161e8823f080a113457783d1160216c454985ff277e2b12226c3d1047e1014226452196aa121c596444da00624cc1e8823f0bd2203c22693a120de07343c985cb0b222dd43bc444d965a249c58f8b651676044c2ca863504f90f4660b880f1822158c57780f512c908fe30891d918fa30642908af3281a113431a86e703c348e44b740a986b231dc1ea8c4e80cb02a41e883550ad6347428a823f0b3e01940f080a907a2108420243d197520f421efc3df121a12ec48543df897a12fc55343d58bd2178a1e8c0a90ae231dc032889d082617a41ea8a171566246458283d087ab31dc1ac856b07aa31dc1ac85e90ad6123c1708aed02120f7a1eac5e907aa178e31f940d055a1b9c23c8b31057115c60328c77113a17a43d485710bc62b14266c4cd15a9178e44e85e918ee18fc373940d0bc6252423e89548bc72dc4524947d136115c639b8a93165a249c08982a516750cde47884bf1381062e58c84bf124902a630880a9031602a403289ff06ae104c2108353066e158c60c8c1718222bbc9f38c1114d9158e6088b54866f203c2f483d5066e2c245778ad524fa292a19bc5e90c7e1b9c19b82ad27b24de42f143d58bd22d545b68b3b189e292a19bc553066d02a64ff806506ae104c1ea842101510f5635f85e907aa15c450b8ab315ee158c56245718bd218fc37387a90e6e0ab49ec8bb303b6148c48187bd14910f565ae85e9144a267c49383d5163d158e1ea891880cb1cac2b1856b0b4207a4210880f17520192190c8f50ae225b2187cbe513510196187884715aa2b1448c8adf06420192423cc7717a225244aa897311ea211c2b8833924aa25b25e8c5e918d21ea431f8a550e6e1b9c92a85cb067207343de93d916590c3e31e8b610b8e0c3c92a8339108e2f4a5d9cc21046e25aa395c5630e561084308818ba3b2203c4ff925115e6062c5f3896b176612fc13f418b855a17a42b989fb11ea271428384bf03152ece5f3833716b712fc4b54af396ba15cc4d449f7890a2b5213fc48504fe25520c5d265031524b62428b3a8e57158c2108bb28ac727dc2d0856b101e158c1ac806b0a7e2b7c0e6894320de1e4c36f892d258a1caa496c80f18ee2d844a18bd08ac727dc20289f70ad60fcc869856315be24b48018b5b0ae22bca5adcafd16b630fa4fbc9f718fb154c2b98c6b93de316624089de989f2d545c9c481167527de209880f183227fc5c98aef15aa2c2460889f6972715cc2908b93182227ba61fcca3296a2d8a60ccc81189a2bdc4b581ed16b9305e60b89650966319260bc48109722552608c4ad180712e44ad4553891a3202202c625126502a659180a90aa610125f9caef090e2b12202cb7518d217fc4cf8a9316aa10144934bef8bfa17fc59b4b758c6a2d946148b7516012f962b88b6297c7084488d4bd3978e165462a4bb58ae627ba5d9c6bf176a2eca2b1ca5b0a22168485a85750ac502661a985a30dde472421b843901322f625e8c55f18d12ed62428bc715aa197c6034bb3901e49444ff8c688aa7184497085530a4314842c993a116c929c65b88b5493b722f44ed405b9dfe3bec6db8ef71df2016c73849bf86a60f923e8cbb317c61f447624923a83e2ed42588c0c86cb10bc91841e186ca078248fca3f096e29c2475c91f097212fc58b46b78d6e26fc25c88ea87ab0cfc1ea491f923e12dc4914b698c6618d45b4468d855a044c19f868c94d7028c53549ff8c6618d44ff8928933f267c594415f85da057c0bb401f86be007a5e7c4bd02264fea220c44110e52ebe2d1908a97532ea449c84b112b52ea625f84b317a92e865308b3a9727203c634493592b212c449a4b8989662f3a5c2c1d327412df608e800296eb17fca0694550c6a044c4b74b738dba1ba48244a9b8bfe0ab4088848b2481231691b88c502724e0a220c44110b12a6654d84b715310bde17682f6958f03e4605434f869e3472499cadf158e15c46288c25126625b2498c9d50ae2309235fc9310d7d2d9e2d88b0094ab26c42b88a5496c32d6c2b8883096b7328c2ca8bec96630734576401f8ad6167c3958bf3022e007a595c65b20392c165598b01075e2b8a57ac501084e40fa4dcc4bb17a926ce07e87b69363275423e89de935f) (ReplayFast.packedGroup 6 0x48da07ac61105a217fc30987930dbe16cc1908efd1e0217fc30987930dbe16cc28c879d0e0203d41c98399073e0e242ca8ef71df6346477c830900760c8c07183eb23390c860d0883c81eb17fc30987930dbe18d4190923701ea063a190c91912562bba07ac63500d60d6407a850d0bfe17a4486423f8bfe4f6433882092951067e1488a5680e301c40cf801f0bfe184c3c8873b0dd21e4c36f823f16122b541ed8ae2847f106c462407180e2067e28f8321033e1844168800d003e17fc3098791200e1e4c36f823f089a0a8450b8291091e3e0a226c06b0899147e190800d003e17fc30987930dbe08fc4cc442ba7b248dc0e6810908550c860cf800d003e17fc309879d0e021e4c36f86350642147c57781a921da285c1eb85b110da2aca28fc01f0bfe184c3c986df27b248dc0e68109004a10ae1ac8b3c864318d44f7899927b248dc0e681091a3620bc43689c4833f00340cf801f0bfe184c3c986df154608fe91b810905c1067e4dd800d003e17fc30987930dbe2a8ca3e8a2f033e22cc91b93d906be04240e68b3c833f2a8c5ce800d003e17fc30987930dbe18d4a06923727b212dc08481cd1a362de2006c19f001a007c2ff86130f261b7c4b5923915ed067e215801f001a17fc30987930dbe1d6c42688ed0b2618d40abcac5033e2462006c00d02ae08fa006c00d02ae1844168832082af007c2ff86130f261d6c426859302ae0754615842b0c261e4c3b78a1711e22b12215c01f0c220b44215800c887f007c2ff86130f261b7c0f48850885717fc30987930eb62c2c36f863503d2147a0abc01f0bc6275421f8998804f10ac91e400d803e055c1e78c190c220b4400685ff0c261e4c3ad86350b262134615865e801b1f3c7808efd0b020e7c1cc83930712150468c8efb1dee3be40068679004d0f3e2ff86130f261b7c2d94157879e1ee4012801f0bfe184c3ce87010f221ba43c986df02ae32046268af7035204ac15693d9061208241634157803e184c3c9876f0b2630ac33e815691e30ccc33e8ab2879f23c457583cf13a923c600f89f30bc7178c4cc47b9803e17fc30987930eb61b7c47887b9173d217e08c811710bd0cb63f1832d007123b60eb843f247223b232fc5ff0c261e74380861105a2197c7808efd073e346449287070e1e24ae25c878e924b197c492890f132608544034925825639c409a91df219e244e080928e921b1b7c1568ebc91e323c44db8a2b28fa2a72478c84d10b325e43eb81d5140d1ee600f85ff0c261e4c3b787950c6a164c33e8277153221643dc89ae8c2f203c59686171691233e20d8a468b672a8c2d99236918b2b144628c30916f165ca56841b142d1136226936d161122ce2ca8b78887f164c80087910c6a17fc156843f276119f62c9867c915f165458f467d8cfa141c67b81cd06720b2a436c4b704f501c60388b8090b3164c31a85e90bc62a643c54851891e48f436c843702120ef491b8fb115520ebc565465f8342197a2d5cacf247225420fac50d0b5607d2423c82104524a4241ec92b0352259207ac0f512d920de07a896e8a3f2b549d083390a3e22ba3dec5ef1a15153e2fe854e8367170c0d940a1890202820d6c0e103591bde1a788368a27196c280445b88b626ca1a7c513069d1b4603b86f6824f10dc368405f80be049a336c0d70cd90dce13c837283f3167c0fc41b38c7206ca07ac5ff01e9003e0c3800e8527037c149472b8bde4dba0d6c187035903fe9cb80fe8e07083c41e46cda72e2142165c1b705962c9a32fc1a91225178e30c87930dbe1d6c31a850711662c2a2b8c7031615156e2598aaa8a7717fc9dc43678d6a3eea02bc05706cd10fe2f4850723f610fc335451d927a12cc5fe4405895a12e44ac43e1896609ea1eac2111f0508fe11f8af686432d740f48c4c861f123c169c2cf068507a6247810305a505ee19c817a833f17a40cf886c8153190c322825680cb12bc4dc401f83d2007c0328b5516ca156c2468635101e31a42568b4880cb007c0f48065128602a4970925106ae22dc43940a998ee0c3c05483530bfe07a44a1906f0f261b7c00f8c6923ae4e849bc88590a3a1b3464040a998ee07a42ff894318d2007c05484b7080902a600f81e90151007e0f48065061e007c1908b5516ca2c7c59d863514c90c86032830f06b207a44a1801f0ad60c845808aef15aa2acc31a85b114c10c8643993a10212073423285e10a75055e5808aef15aa055c55941e9861e15ac24c880f03d20c841ea8b65163e18d44968c6909622d221eac30f091e07a4081861107c20b3c16941e98c220c3c24c848f0ad60d640f4923d02060b3c2c8843718ee0ef41ea8b65163e24b490d8b4887ab0b4c5e38c3d15aa12c41ea456385a62e2a1e7c5e920022a6c3c98b0125c20f3a038c0711545146e46791b7117d113697b8b0080e301c45c5430f8c220c3c13f8af315364762187c80f061e1894212906f0f261e4436f86e9089a2cb44ea8c07158a4f6409582ad041a0b1a226c44d1536133632f8b1e889b2c0456a85b1152a2aca187c931061e2a6c56f4405938a15cc5f343e198ae277a190c48f0b224944210835306420e82081c10302690f7e8678318854b122c596427f984215cc4ea40a9976a3202032c27f15be09fc05480650c2215ac8ec8511054a17cc24782e101b6273c5c742a584fe)) (q (ReplayFast.packedGroup 6 0x4a02409c9850b3a2702403c81f208a2ef23fec48518b9142628489fa817b020403e80b1017a333a1f8c59f2641096e857868f04b5028e0518500864f39dc69c82091a99004e193801307e11f6695a80108f9f1f440f987ce8fa32fb42cc8c948f9f1ee45ae423f867608fa3dfc72f0dd20b1a010c33f00411ee62cc8b1e8f0b166c2ce8bc28ed326242ce89c4880b12144ee4233880a08ca385cb5d02563132361ccab0b26327a33bc67706dd160603787fc8ac7158c5fb41f79846122464141ef83de07dc05c85808d4b32042cc8bde86cf125c1b342df910a0b7a2e2c5c50b5503d607a83dc8d3b2ca425d8b1889db2ac44f044cb89da132c44c42df97d6167453b422ba8b60584063822b05bd14968c382ff85b20bfc16fc2d9032a0b7a226c525089a33ea33ec38f0a0119e625784bd129919c6065938e8cbf30c499d8c288c2f15142a18f5c85e309ec17845e3993e16645fb456d8ada32c22d9c12b18b516ae2f593a28b1314b48e6833f17d916061bc83a28ae30a7c7e04563867e30ba293cd5d1e0204fc75941eb92ce07ac29384c318bd1576242848d1781112e13c92828493112c124455b9152082c96545258aba051409f8e008a3f33a41048cea8a13164c4f944fb9b4209946de444d8f7e3432225c70b04161f4221fc4bf15cd10ae5e48bfb099e2f5a1f5d09b24260c5a1f0c6590f090f5e1eb85450a8e3eb21ebcf4f0a863d6a1e7cfb71f460f2c6f241ff83fe42dc18d43bf877e4b44697820f1e490efe7a287691e310d1e20084fc86473fd47be85851fcd05fe1918c431922133c0bf4323a92e28b40bf406580ca112a074cbbf096624ba028c0511a3501fe89684fa80a301fc1af859f144e2f6402886d7191a027405c80e9077e41420acc159097e156a184c309097e12c447e430991f212cc51a42f38c6a22bc3c742f1a8062ca2166c9010226291a162c5d108a505ee4088f73021205ea159c50d0b522fd2158c2ad11dd0a8e25b827684df227413b423fa36e16248bd826f146108ce63084b312c1087e25b895683d3165c50b41e18b6209da0acc90b096224420abc91909662b8a096c2f3025a0b1209ec4bf04f503d645e83a2804f0b9401340998c6a141c2928a1d0cd5009e15a822905be08cc0b0400d801a009c04c848516710266006848b090a009c2ff8479003e184460281030c2a1e4c36f8479059a2c0491b8109027a119c0ac83971d65009e0068027125901c62ff863504ed009e01384250019009e0068071090a1234013801f013217fc30a87930dbe087a04cc5ff0c6a007c5288597004a09dc4a784b31869009e00f800d08f2026424281e102c6184416680268133003400f809880e301c4006801f02ae121424585ff157203d449e415782ae003424280710bfe11e400f86150f261b7c0f4821f85c2042491b8ad483d3007c0f0c5ff0c2a1e4c36f86350b56164c8fd833908ce042491b890f07c22b2a0abc00d091a122c03885ff003e055c4a080f51579055e00685ff003e18543c986df02ae026207ac2ad0fb101c600f800d00e203d44bf848b090a17fc30a879d0e021e4437487930dbe0ab49ec9237027a051c16383090412272a07ac00d090a17fc00f86150f261b7c23c80f502ae0b840f08109246e20620f0c35905c248f408c85e110a6077406e415788f246cca22927c81eb0034242801f0c220b340b184790132009e24c92510bfe007c30a87930e8a040c07a8acf1552204c40b8507004e47ec80985d505660ac419c8045067648f4332843715961a941de83af201e47ac75540f58bfe0ab40138c4c8133123424285ff0c2a1e4c36f875b08f249f46209237021215c2038c00d0c221424006848d090a184416680f5170d009e30a87930c6a17a428391fb0f0e0ce4013400d801a2d94038800d003e17fc30987930dbe0784580407180e2007c2ff86130f261b7c0068b0108360264467947d13a5026600f85ff0c261e4c36f800d16024f640e68157246e042468d80710f2a17a444e809928fa29ea0abc071003e17fc30987930dbe003458080d513e251f45394071801a2c0400f85ff0c261e4c36f800d083630a400f85ff0c261e4c36f842b003e17fc30987930dbe01c43c886e9001a055c11f803b05ea32720abc01f0bfe184c3c986df1182003492887950bd202664e1867313c901c60068ba68077075c9ec400d807600345878a93003e26a4512805d8c321e7438087990d860a4487681d3043e051499a403b803e017401d800d152618643ce87010f361a7449389a90342201c0869335042a054a01dc00d0076185c549403b807600340388595013101c601d800d00e202661eb8b1e80e3007c30c8795001a17a43398b488077007c00689a9152600ec5ae405d801a2c3a01dc5070b26075c4a3400d80e2007c2ff86130f261b7c31a8099001a22dc0ab400d801a0a8c04c82a10c220b442478f8303d2067c4ef400d854601c4006801f0c220b441908efd092e184419082d11dfa3c042ff86130f361a7402e879d0e020c2487382f305e21e4c35783cf087a14641ac8399073e0e2477b8efb181e346477c803b07d60c8c1a343cf916a46043ea42a380e2007c1e740f5891e040c2b14099803e003403880f50c220b442ff86130f261b7c04c818f246e2b1448c82a315a902662478359013210fa0abc157031e) (ReplayFast.packedGroup 6 0x196c559811516022b5c56a84c109ea2b8a08ac5f906662b1205dc07115ed02ce0d985c504ed028e03880a30166162c65040b38c6602cc05d8573022a0a9430891d928de2bca08ac5730c22476457989c528de12ec25f827f061e23d205dc0bb02a2154c09e811502b212dc4e04159a33e04f408a8793096e1b7c21f41518d0616743c28aaf16322f6c2408b84817718cc3088a3923b202ec187815113a227042b089dc82a3074c5798a8f274102ee30891d90c6602ec4d18337080a503205dc5e915e625ac5f3829728f902ce2d28a748147028c03885e90166054434186230c6643743c980bb0c66260c4bd886d12ed054603880a30166056416f869502a21c1458441518366247c0a88a1882b301c405180b302b2107455985f9016643743c986df0a0610743c8873b0c660a8c546927d159a0f6c56d415980e2028c05990dd0f261b7c281863302b21c54504415980e2028c05990dd0f261b7c28185f90c660a8c3878451142102ce05985c70c4502ce1e890dd0f261b7c059843f146d02ce86e87930dbe17e431980b30b3a0a8c3878ae927b22d3a09ec70f15d24e845a740b394d212dc33e40a3814601c405986230c220c3c0c540b3827a275c4c589f5139226b44cd833f0b1a48ec059413d8d0618cc86e8793027a056420e899882b325ec4ba897d097650c209ec9c113a212ec41740a386ea056432d86110b360b3c187869500e20b7c09e848f01463704382826a827b06cc4828a29027a28fa2cdc15900e20f4657d8b5f113229da1bac15900e2328454183750fc20f4419f8705156d0f463828ac886eb1d7c3cc86150e0a4baa0acc69d0c220c3c1ba90dd0f2618cc03883d1083a056457343758c220c3c86e87930dbe01c41ba85030b350dd686e87910dd2196c3088a13144228dc1568a390d6e0bac1678a5306ea0c6235bc84b11fd1a7603890dd0f261d6c35b869d083a1f84562833f15651a7686e87930dbe10fc2ce832f087e12ec34e947d157d1ade86e87930dbe1adc2818c2b065e282c25d8a088d6f291451b84bb0cfb28e419740bb883a02ec4ca4623931627d4382899a8b8f27ac4e084b7105d10fe557947d163109ae48e8087156d062e34190dd0f261b7c319818b0b8e09ac4c8843f11c9171e4718975247225da2cdcc2b065e23dc25f8a08831743743c986df065e062c48a923927f116364c589f527b6266a281c59b1026166401d8a08811b035c0464347868e1402266c5e110be1192231c53d072e14e222ec1130d790d967158e3f042a33ea137c3930cf902ee452899080e302ec308807104de0034184830f16d22c7c5d08b54861322bc5b2426f81762cb42668a92817702ec137830882bf1ffc019845d02bd0c262ff801f18ee0bce152883104ed0a964f784b7138909be038826f08f20034878834284df17cc13785a120720032137c01f0bfe184c3c98071001a09bc17586df0c2248dc0848a6702ee011c8ef827b859e28ca137cae315662c24580858d15a902ee13d807104de00943d380bb06b2037606e885f167909ee038800d056209be63b806505e609bc2d08071001a0a94156801f0be62cac2e583090b8e09ea184c487191231944568c8485e709bc1528c77003e17fc30987930b420ab42f482f30672037428185110f0e007c2ff86130f321d9c1b2842f061230c21b2cc7b18e60acc63842f3803e17fc30987930e620bcc3cc876706123dcc63982b30b9631c2184c01f0bfe184c3cc876718520acc2e58c2485e731ec7b98c3084df01c400682a5003e0094137847909ba1304179947d0dba1b9c833879d21ba2fe46188623195a0d9463d42f380e20094006826f08f2137426085ff003e18543c9874514f628ec5248a6300ca0d92137c071001a0bac15285ff003e184c46787930e621d1453d8a3b149209bc53142a5854a0bcc93e8ab30bfe0a941798b010b622c0431a8a1515dd0bce038800d0563184418742a5803e2c042d886350bfe2acc56284bb04ed09be631893710210786089927526b6184a038c1e1003e1afc0388b2d1526249c089880f054a184c3c986df0e6222da038c1e10d7e007c1378c290b8e01c2137c5ff003e09bc30a87930dbe1af45b88b6684df09bc0f086bf003e0cbc584426f83c21afc137801f056109be137896e856317fc158426f803e01c210fca4916e2240a0f0c2f3003e09bc1ac81e111da2e4c10f41e18bfe1adc1ac82f308f209bc00f86150f261b7c0f084630bfe18543c986df28fa22741848e1904ed07862ff801f155a2c0497381e08d6f0bcc23c835911da09bc00f874d0c2a1e4c4cc88e70dbe0d6400f86b708c703742f0846285e709bc00f883711d60bcc5b248378bfe23bc41b86351166157c3c748ef955a2c0431a85b10f1d239e4ce88e70f7a269a476c57b10651ade2ff889d0d6e09dc462c6370c6a279210fc5e9162e23145a986150b2a087a467c5ff210651f2462c5fb0bfe2d42137c01f06b248f44078ba90bc231dc06e826e91833cb46ac82151f0522de91b82bb26b22cb2459c8af0b2a0ab45618938843f1e5433987930c6a342c10f8778819b065c066489983a631ba442c6bf065d214650b890324722892245d3ed16c90cce2458332902716642cd8a1a87a317e431983d1147209da341c683102520be2fc863321ba09dc3c9881315ce16644bd48198906))) (q (q (ReplayFast.packedGroup 6 0x5820b5c33b1ea60f2c1b88f4c807b0cec7a9912d1eae3b8427483ed019e00f40b581671e9a0dc45cb808a86e30cec7a980b907820f149428f50869f3724072834e82cf0f2c5cb89c682c3058c0b381611d950cee0768d371dc202d419d434f9dc234dc19dc281028a42b471743298e2244ba0dac57f14b504160cd8fe281bb183431440639c5633ec1058e348027018c03d80128107020c0da8533164e07740ef82ed2556245c07c810506764a22041c08301ba4aac176891701f2026c2d08370836b0ca4041c08303690ca61a782ed0a5a4aac07c8916836b0d545934121855a18dc2f78b030c7e1e8c838812106521b9c83382b9094a06d402194b6883317b420c432d8b4620fc04b832c897312e408692390346132a162c2bd27821b94295873705891bb625687a90e92290236bc763055a4f2a199c33303c51b4e3e483750ad11806304860116dd0c9e19383be8b1b16343ab46bf892a136421086768d7b006c8a846b796d6028c5ae469d8232208234bc60d28951a5611480248d2318fca0382768d1b04ac51e882a831710cc267818a8587181416186ed0f111a2e15682f5183d1a0e0d487768cfb0ab40f9871328f914ee29d8b9e8cf73d9c2368e928a5f14bc95346738c860f92331c17d02f203e44664405880a1f5c54e81d31455193e32c8010864320f40d18321173909763228643054243ac414825c8c4729149ff8abe8a973fcc7f28f6f1fba3e446b783f50a961c0a2e8c01f0bf209da240c481273d13864f184e08b8f17bc0e98d0e8b8b196c8cb45af8bde343a2d6c48f2391169608e8e128b3b04d409b8019016a409a2b6cf910da63a9c2348ea0864f15b42ce85a504120c9c2378d008b4b34ac2378cfe8b3b39dc10a820f1e85105e4c0880d0b3a105c0a38cfc8b3b20345c18ce68b17162c7508ea31b3a1a0474f459b9e7a3e441048f6e8b1705042c5456d8ada11bc73f87ad1a05163634586628b173bc46da8eed0d023bba2b9c7af077d067e4ef819f171515c6065911084ab27a495a82548adb0c9c79145679a3601c22b0c8210dae0e54230453d8b6e135c0f5857087ef3d3c1fb8f568a7727cc1488a748a5b296c01981df0ded14562d0851503ba14f228cc5e1197e208206ec35f01b9140e844897089f317b42f78ac489df17ac4fc44cba0ba05c223bd1cb20f22062229c45321722622229c1d503b62662228c191024d04f62b6813c8887190c325831e887f04643a98464804317ac25d8020886f261c1ed443581821ffc1b0811908cd108e5fd833f186510764458f38880b146442c43fda66e2c021fcc22918110f6e526885287a31bbc33d91c886eb028c0064097812e4c7a17ecbb115c5035621190868147007c05183750932028c1ba83530166028c06a82fd0f261f8c59383fd075a4aac084809b171a48cc3b7815d109249b40338221039a45ec2b38b0085fb437430c86150bfe0bf21bac0b30146035404d85a325562e3407c8371a6f61edc5ec433b87260e643f140d581aa009405942df81da421a06ac0b32466196c05180d50136168c5c682df032e0ed4664829b01e5035605180d508f2108428940d581aa02ca16fc42109fd028e02f81cd05be017c0e680a325d6404c2838b00866f00c4995433384a2296218ec1e300bd0bf65ac8481167d0bce7e4854b1ec102ce006801f01650b362108b76816702cc5848b6d18de075c50142b196ca0b3429d40b385fa0bcc05985a3056217d411282f10b590ac686e82fd0f26164c31985eb05622c8c3bc42b185e602cc2d182b104490bf658090dd0f261b7c5b2803b13f50bce17990dd0f261b7c42842f38bf21074580844313310bc617884ad09662592178cc0318c90ac630882cf023a063c66040b3856215cc05989c485630ac413581cd05bf31bc13581cd0f721142158c0b315650a8e180800c8167007c15184bf0b3209ac0e680b28547007c48c826b039a31d214bc33f08a509ae02f800c83eb12fc2cc868c839f2ba44b09239169d07160888814836718240fa40c1886e03020d3c7190e3d062e31b9158830b192c468416d896605b2062c04f018905662f7878082a3130434b413d96162074652411585e21e3a051c5991565017e00f81150146017c09e8c2b140504f62cc8bf8822b028c0388ca08147045486e87930eb6017c05182e900e2494409e815102b217e431981850a0e44c41794185a1ba1e4c3ad85f9191227ec25b81d7226214b40e285d106720424232817f0bca2b64639415186022f9c86e879b0eaa1e4439d86e90bf2320445f88bb0d5612dc2468ccd0ca2132c277904d04ea06140d38bcb0d221c5c18e82fd055a31343859057058e11dc21a864e822b0454158813da1ba1e4c3ad805f00e249440a8813d138a075c42681c502222eda09ec05f02a201c492890dd0f2a1e4c319813c82b327140eb884d17e104f609e85e9185619cc4e6415180e249442fc8633124609da09ec4bb0279045602f807124a204540a88c2b13890546615832f097e23d208acbe716b6045209ec599286104562fc863324a209da02fc05f161102ee4f184de80bf01c430891d9017604545808ab321ba1e4c3ad8b0b109a01143b791b70f361d543c8873b200e17e419d8aef133212dc0e7848d15aa132c27c84c706e216a42d78185034e017c1fc8476822b02ec86e87930e8a) (ReplayFast.packedGroup 6 0x4157c3b1256a0c5a0abc15707c20a9411fc1f3000205c61d892b50629055e07a8b2d02222a4a07ac6590c5a177442b40e995ee3f845ae40c183a6294a022c9430ffa11e421280450c02073400f861121ba1e4c36f82e10212026615f8508808b01142428c4c808b01142428c54808b164c31a804500ab007c0b8404586ea01540608499008a12c402a8479003e026430091b3039a04240748c6f057e1b9c3ce86150bfa2c4a074c4851551026602284b117cd01160608055093203a400f880f00aa03d40ab86150f261d6c42680450bd211e43c880990ede12145658bbf10f61c1415783c7047d03d62428c3a81d3015400f80e9090a30da074c80f0c2a1e4c36f84790c0207348d98109057e121456540558b0612c42578bb900aa030423c8a8f0b3e0d5431280f480ab126c00f8055088a203c8fd405580ca141c02a863d003e03a460385fd0c2a055c8098793067207343b782ca81d3007c524870501090156059847905e211f4246894d12a212c402a80e8891b11f425f84b3177e015461b447d8cf21472178c47908fa0bc42598c1309662ea402a8c6c85e325245d4805512d5030617884ed091a11e42428c350962157406083530d12009233fc4c312bd147e3e6851f042a083c70d4673852229b22c5c58b1de63a9409c8e3c82cb0594737443b887619cc76f82171dcd19ce10682091de910ee76a8ed304223b72161c2ad08760bd495682090585199e1569099246d0d7e24a86570afe0b24811405586be014433480550079198600f8614807b00f423346018cd201c22fdc7cb05490b4e2ed8726854b26a405085fb11e9048633080a18142048441840a193522664050810905a6048415288c50a1d09a64d48a01025b0b4c0508109133227bc62c887282430284084899905a627bc09089bb140626a491b86dd200e51a44ef412194060b4c03082e7024628044f782690f261b7c05081090ce62662050c2d30cce17d43008121025a0ddc32c8a01014602844f9412d93be04843338601025a280416989ef05ce196434889990bde280c31986ed13cd04b609089a9133219fc3f8805e8243277c16989ef0c0226ec4f384ad0c6e26644d482ad02c617bc3f987ef0c1610cc261869302421de4375812c8d27180431e89bb13520b9c50182f525762c52050c2d313ce199c4f780a113bd17ee4cc82d30bf627ba300c99905a618044f74661937619844cc46918b2231143b4467f85a631aa333c9a905a613b44ea8667133119ce91b89a88be713cc35f432984c20ca212ad2a104a90a5e25d82968ba317d481c4579820204d22adc4af22ad14260428b068133164c04c432f80da156a0fbc86b03ed04b6305812c85a7280c16989bb0af226a2169c2d313320cbc24789d485a7174416985088ba3174424889d5065e26622e8c50905d61374289840113320cbc4ea826f1776177c270426f84de179426e851308020bac270426f8cb609bc22f4509933223d44f384b30be617444d48109118a1424287432f865e280433984f113890cbe284801f14060cbc25789e68ce712ec4d48667855a20d44ef45098a121f74572466191ea280c9a989a88c0323d44d485fb83da277a2f9c8f51402266408689a9003e047a2e8c9a911ea26644ef865b24721b9439b925713aa124408184671696105a2bcc57913bd16c632a85d50ccd15e617a89e711f60ab44cc45678af220ca296c5e90d2113a65a88c8705ea2e6a0b5c7310e8a05aa265c59524511296885813689031d9415942cd8696495203fc3530842123c166867300fe51ca20ac6f31405098e1318908835706ac53743f7839a04242b340dd8af2037207ac42107ca42bc07a43d7a19e0c6a1e2cdbf1b7211c46ca437194463cba1a7c3d70d25076e502898d12ee076c4d142fb85f627d453b81d315f5078625e81e08677437c1b18464851b437c444428195224b0213fc56916f909b6087810d150d07a654981f313310216580808504da2fcc577801f158a2b8c30c87930e62198413f828103d2063a140c26d15c602145628bf3003e18643c984af0c6e524a136c00d04da17cc171865b227609fe2d88085158a2b8c25786370ba22c220b8c80f04ed055e00f91fa810b27dc5718085156612c431b880f16ce31a2042c26d04fe27dc407801f010a1ac4309408582ae0a04028810906be167c48c85f508a22f64042817103420894551428192322b54577848d003e17f4309879b0eaa206458440a18bfa007c050848108260eb4828427f8932020c01241e996024b8404181e884db0dd457b41d5809e03e40b9811a835b07cc000417b9c5238cc1058cf882d710bc0bd40ab8bde02aa0b2c6a31a2905864c981d51419054e86a8c8882a3387c71d821519dd03f632586431196110a070c1510e123c2a067c5fb0c01023e13f8c2e81170ab45b9923680030004770403d823a046c07e845e806f1a6c0a94001800200dc69b803d1d1e04e481f8e2e807f0f2c136403da3be00dc69b8001007a38bc0a38f5522960e547a68ecb1c5e059487b8f5707360e2c7a983f701c213a40b390af1b9100f601b8d3700021dfa01bc06d028a38bc86f8280800302d41a7912d1eae3b8419d8f5309d20fb4067807502d6105439287230e5219fc359803d035a022c000803f006e003c7898d370d1e3d04146808e807b00f47178ee1016a)) (q (ReplayFast.packedGroup 6 0xa0c1bc841f23610d2e10280cb0fcd07c63a1823f045e1f240f981f0862f48ac4a5410d89e20432160d0af14cd043626b86590be20ddc08641efa592048a086c053021a2bbc3c682a503de437c08e86bd0f2e19a41e8848302861c1c50281a30f4907be029810d15de120c0f7859d0d4209b67328ebf02723c220f7c053021a2bbc241878d054a09b48e481ee84db04d409b802d132e031c35090b50fbd08c60c7874283cb075c3838a052456188a086c4f1021906d65bd84fc821b19643c6810d03ca078a086c65925921e340da8231021a0c5c13680f5256a0c3402982a5065e442c09b82d31c4e3cd478c8e87058208fa136c65925921e340da8231021a014c169826c862f167c2bf91bc84db0a9418b81d310aa38f4104826d1c610cbe3838a0503da319a18bc18f1c4d095e4f492b504ad0b4e23f848318390a0e20590c10afa1e82118c10d023a06d62f8865906ed059608e8157a15e198a086c6590be20ddc0d3878d03c6472486f8659211a0a941e8810d02ae281421288a882af014c86f86bd0406120c0f182a500a604ac1978d08821b069c0f1870f16aa014c2a4812b1cd9036e27681ed0ed6307204fce730296341a043c0870971014e152805301031964964405398a2036c04f808100a602940e6806d24a22cec0f981f11899014e62880530212020404f8ad5021a2c4c59b859903ae15bc141410d95aa014c08480810cb218240f9810d2086055c174831b05de199a086c1f301b6014c35e8203036a05940868d3d02823402086c843065d014e06d8081036a014c4a98ad1189204340eb831680a7014c56a41f18ade1b02029c0db00a602040da81f1021a25520f8c3170182075c12a8b3703e6383c71881411be906d686791df026a00640178402810319642bf86290bb6020460d85390c9606d409b910b07ad06d632c857f0c52176c04085390c96164406d871d06ba17dc0d3811d082e409c5a580eb06360bbc27c81f08103036c0d3811d013e014c0408ad512aa2f1c0868003010e295a040c6590afe18a42ed85a10a6e0d2c0ef81a7036a0ba406d811d0102105c86780fe8103168417485db0b3a096c3478081063615dc16a8a7c813f196404f81e58afe0b4c314409f81b6027c3cf81e3254e0ba42d18135082e012c97d825a813f0794036809f0462055c62843d1823a01241e8423195122b445068c39159d027e0f2859d00a6027c06d82e90b46097c82184f1239225541188a8915a22ae43d88aee8463043418b81d718a62cdc60089bd186d079607a805303ca0ba42d1825f061a08c48ef857905b508c60f282e90cb22ebc1f041e581ea036c0f28311094a0f848e486ef04571af42f2822a83cb014c04f823121be0792118c0530ae6027e10382032542081495a8255003600b405b8135204e08c452b405381b6196485783d900a6081c10192a1040a4ad400d80b7013e3de404e43d98afe18a41ec85db0e4e29ac2d08c1b0aea2b849e24053a15e036c02980a58f3e4a9c09a841680a742bc06d8053014a0f848e4804f07a10f8606d81ef823a105a052c135026e006405a878d0139014e06d865900a604d41f0801905d20292029d0af01b607bc0298c9b0ae507be85780db03de105a1f0c13507ae006464d41ef832207ba0f4c1e915f90efe2cc8b5c84db081c96e83b10d3108fe13689210222241a0f2c23f03c90d0e2c58209062f383471381411be50bc669e81471a290b1625d81d70b320cfc162423f877e051c28f421d96c6325461287d103ae044436b858881b7036c10e857d18a1087606d86590c52183462841618182058456740c183ae0302091c3b10fb1036e56a812301b615fc0ab40db82462b5432c86290bba177c2fb80db215e295c59d821d03e619f4333812505de19bc0b9841681b708fc06d817523be105a06dc23f05d6381c32c86290bb6177c2ee81230a82036c16592b52216445c1b780ef1052072c17885f3086e0aba178c5410246445c32c836f15aa0bac901919702af31741ab815685971f1c1d8864e855f4dec12c80570f6e2b1c29c40db83c6265c06d8684847f048c533903f01da144c012413b83ae2cb45dc8609055a07cc09d421d82120444178413b8b3247343ac87630dd21b1437382c7043a04ec9bb412395aa048c2c885a118ba055e59d8c4d18aa15bc0eb84812399048e175812282a30cdc416825881eb03d432c902302a215fc57b415182a203d40ab83e10cb218b4549812b054a06b415792a111ba3a04174845282a32b5407ac31702ae03d432c862d0bba0a9411f815103e62db459d8e4b08be04741a18b55098e135c7dc4151862e196431685dd08be0f8407a82a5047e054432c87c5059505460a88e30847f0a9418b815701ea196431685dd07c208fc1a1845f023a05440d68b3b08fe2cb20a8c2032542081495a801b016e409c0a8423f854a08fc212cb3b09062d5218bc31702ae03d432c83e120460e5c15281f300020abc10192a1256a0bac00d802d0236054218bc3170cb2408c2bf8b5c862f0ce40ab80f5054a14a40eb93f082af1964811857f054a0f845b18157062e075c07a93770dc61d7c32c90230ad6055c0eb884d07c2328a1e3c5dd25110c5e1f08c94862b0cfc5bf829682af0f8457e40f587c2055c57e80f502ae0f840888c2483e3317462181f118790bc62308c068597) (q (ReplayFast.packedGroup 6 0x4324020405780a60a940c8801500220b4c85780b701da40ec378820500ae0164533818f1cce4be4250403f83e215ac97c803e80b32334953857f02fe3fc47b782111f21015e05b820500a6064400882d320760a94020c17f0b3500f603982ae802b00542bf8011007a2b1457b803d15fa014c01e819100220b4c08680150ad614140538ab2807b014c152810d0322004400a856b09da010402b850500b210b4960803d0e5e18e439587b880b30044152810d002a15ac020813b00af00446108053054a04340c88011002a15ac01f86a701d10106152810d002200542b5821c807f2bbc60e86a5085a00fc63f8bdd03ae044418a403f8d4a13b4303803d169e4b04156812b03e61efa01ec4ed276e4f843b040158022064408682a501ea196400a803d02a21f1c188803f0082480c1ff83a722661edc20b40418cb203d408681910022005401e82a502a21f1c188803f07520eac1958056802b19640c8810d002a00f61bd820507e60ea200ac10d0322010401e82a5002a1f1a01ed117007901062d09384807f06440868659026e0f5c064803da4060dba00ac011132e04d412c40118cb24b2400a803d0022117c233811905d6381c429865902464a440c886948023004432c81ef0079004607a8011072e187c00a803d00a60bac146810d054a19642f8837f064e12a41868e07030a046422d834907b6071c3664011802a00f417586590c52115c2ef85db0c1a17642308987007e42bc0399043069202c40088c0b02461ffc16a81ca807f0a9401e80150cb218a4306845708c2045c4c38349007e0b2c01e865908ae261c17586290bb2176c2ef80150322043419880ef1c0e10a488b87ff0482072a01fc03d0cb20bac31485d90c1a176c2ef8015054a0dbc1d480cb017240dc1bd81cb250e1f1a00ac03d05d6196400a803f08be14d429985d90c5100fe00a803d0cb2177431485310951005601e805305d60a340b1843d0322043432c85f103c60cdc910801508be119c1de85dd0d3a2ffc31484a904a206bc0dd824d010243241ce838d25920c6c05c903b221205fc2b6803f07de3f5c1fa8fee807f027c0688059008200fc0448f7a813f3fa46f6803f1fa902060868659077a117c2ee862903224b240408283070a0de41f3817f007a10f4152809f014a035c6b58f6b041e3e3a06bc163007d02966e68cdf041e376204fcd611eca083c7c5403f81ae059c01f83251e09020632c92c9007a117c233869d035e0bac029828d02c606442db84d70102027c2b6854b014a034675d846f1fa5029602080891dd6052c6a4409f832205fa040c4d7078a020427d826508d2027a040c54b00b3368c2378de8802b03d4910833703c600f417586590be201640f381bf0102187c00a825102f9020632c8337021a016496481e7037206ec0d7803d0be2078c11682eb02c6064415286290bb209441268081100a02949038676814b16dc1de80a502fe0c8c7be8d71182a0342052c17f1155020632c803d03c60164964862908ae118408482eb0bb209340f381b9039a014c1468191054a01b48648381072240ec040817f0ada08447728e9902823dba040c191054a03845778b5510b6321201ec6590102029402581a70f3e00f4230839708ad029604080dd01f614cc05240fb8102037432c845708c21af43cf87970a6a4e1206ec081034e1e7c23340818102119c040823f034e014c86f82a5045e03ec0a180dd03ae04240c8810d0abe24a435587df09062d54352850e81bb1af40c882a500a619640ff831705d2037419740fb8322014c57786a109063afc095890703463c22040c0f502060c44186835b0102046c07d80f905b502061188659021a040c19882a506b6326c029822f010206440a4841682b310cc0ac4149a3be437c12481490e1a131c33f41498fbe05ec241814912c60bc2198d2c92569040e11880f50cb2040c19883d10c3e4b242f8880b08b6105a1e8c6590c52115c30682030d7a11821bdc34b0c1a155c3144331820608c415280530f8e0dfc1934231845e064415280530cb216741c08391072e01cc96481a708ae02dc0758205254a0bbc230810904620cc4070817f042e15b2198c191054a2bbc0eb8c8084630a9421d822f0322014c118833115de2d549bb82ad0b810cc6273841c86271c3c0d18706847f012401e42318b363a1c2388f36845f064426b41f1847e08bc0f9812b1d2e3a4c7488d990d023a520dac11d046106760c787f7041a38c4234867a8323196427e8501032206d40f182e9270a093418d819d222906d60f883310cb213f42808053068e03d40da84f3054a17c41bd832706220c34189939707a22124120819705b90f46885911486f719641bd831782461af4101405780ae105a0f8c1910662196427e84c10a02109c1a38053036a13cc08682a500da42bc57a90c9073a1eac53386290bbe079417484e083cb28e40f88a0503ca0c5c38341918cb21404213819116960abe864871c832319643ee81a7036a06444cb82598d0a105a0c8c10d0cb2140421387dd0afe06442798259242218a42ed81a7036a105c157811c832319642808427003a409c0da819106924dec20b426f841a223a0c8c01d0cb21404213902706620e9c1bd819104de4dea1bdc659036a105a198c6590a0206d41e8838706f600bc00e83312512105a1e8c4f30cb2) (ReplayFast.packedGroup 6 0x32d409f8cc68297043c23b4149855a0aec36f814385ea1bac83640e18ef218fc3da80e082770bd4346412d86e23cca091cc6f07ee047a090c2a11e41046e9d093cd08d504560a98487295903fe28480ff03a60ac2089c4ed003e0d5c08a410d97de08cc6344103803e25ac04281e1184103fe2cb821f27d903ee30885092742122a077c58d18a203bc36340f58b7203fa070d36d25b20fec17a82ad0e021b9c33a8305060e4f6482480df030e0382077c61705e503b62f282ab24be1192074c1e304d5011e29685c30b9e4332007c047001d02be02380ae81c3011c43f40dd808e199206bc0470f65034e19f81d70b320b142e985d50a564d9414b40d1a542095a037c67100dd03362bf83551a3a176c31740b18922004204bc1130b4d023e3b58b4080e72c9449f80db17f901ae08892f4807b2d1408e401d8b661ada00bc0c305d242bc15280171916432434788e10096190c32d80b10002016400e803d0ac2125c35a83d506cd00f6864903b01da02e405a90af045a0594856835906a201ac1bc853d003e235200ed0af002e1a3c1748c8b0c86016435d4017854a42bc06182e9045a034414e80cd00e6409c00d8017003a012457c808f0b22168c0be805f007a15a413f8e4f1c3e390c06991d903ae4ed45f483c91c8d00f685786d9007a0ef48e38479073623242158be1050e24ea047d0af01a20a74813804900e6033415280c3012e0e6c06b80dd23b20444233808e81bb3c040a38fba81af030c7278e1f1982392c8ec81d72072119c0fb4097a15e034414e90270092006c03980cd054a030c116809701a7393c7098e1f1c86000c72487fb041a148c8ae80d30796150400083450d0e391439691ed217e394204bd0af01a20a74813804900e6033415280c301ae26fc04b86d281af030c02f80d71e620f3c55a81d717d1035e061805f0ff647642a08111185e174406b838b08cd035e26b81eb1e5e378c7d48fb51f42075c1a240d185d2110c12f40cd853a1a3c039929c81870ba432c926301860c7c95a829d000203342ce868f204e0124152820d1dae3a0409c8e1e819b0a9493180c305d2196418f83df019a4ad400082131a0a31440958b62819b4ad40008545054a084c2db8d5e81870ba432c83df1d660c7c780829d0186409c02481391c9d030e174865907be149a053c7350549022606182be80f70fc403840799f7e151c7d440778802033203ac2e328b5011e02382a3008e01d4407866080eb217403a8047014622fa03ac7930dbe1abc0238827109e01d4400947d025901d6023807700ea4f6491b81cd021201c40418d1b0faa05bc43a40478112217403c8047100101e603c8089024101e603c81d3104d01e614880d100ea01e411c81a10d9e1bfc8764047814e011c3ed808910c6229c03b807b00ea224421981a102d9029e05388b511b2195c068807b00f203743ba874901c2035c07484b325fd03a646c85f100f601e444b9301097e04a443340e180ee01ec44d84ab110d037628d80d78b42236432b85f12321029e068808900ee01ec03a80a7114e218c0d2816d08662242053c07700f6029c8c086ad20ce129c44f40d1808e1f52053c08910b9011e02388d880d3123c1ed40478112011c034409f82223072034c07700f622d442e88df113e129c26287490f764b64427404780ee01ec03c804705da4dc40348247014e3b340b98e371dd21bd41768657013d01a62f886570fea01a436d865707761c84991406985da195c034809f8922027a034c65709fa01d403d80a70da20bb49b882431b8609046ea822d0cae0b546f386d1032e01d403d84e302c603446e58dbb068e14041498069042a03b466d40d189c6058c03d807504120a4c6dd40a785da17c432b87f507761c841e9809e808f125456980a709e2109c24a865709fa49c402380f902e60344024839d07220f1c31440d1877601ec03a8deb1b76052c66d4047892a109c938864b02fa011c8df80190cae13f40cb8133082d029e17393708113022446c80a5892a004204fc5f126e21fd48c28875097621a2046c2e30b89022645a88d901120234008807b092621bc0d5883a811b023403d881703562022046c07b00ee45e40ec8746811321f440d80110112124c4384089896a4b0439c86e708362102040d0070eda194c0de8cae80b343d412f4033806620e4616405788a629d2029cf811f2a0c0c77c404d87f20092020c6c31542020c9e1403f9982193201ec467009a236a01ac5870a9e317a008c6592592004200ac1b90d71004600a90af0082410c533801501ea01040759027003a014c152819100220b4c01e8073061a410c94a868f0b3a42bc036810d0cb2015c1368035070e0e740ce81b4806b196407a8053054a04340c88011002a01b4857859d05a60104186868f252a410c0758073007a409c00e8057006a00fc45e837916ae445c116818f0006398c97c808c807f196407a8053054a04340c88011002a01b4857859d05a60104186868f252a410c0758073007a409c00e8057007e4eba02bc4c10506481c8ea81e503e2399c11680031bfe398c72c8e5b1ca609d4336404180a6064400882d3002a1674857810d054a196402b903f204e01cc864801b003a080c0208283240e01640f883431c61016600a8057207e0b02020c053054a064400a801105a6015c813801b0406))))) (q (q (q (ReplayFast.packedGroup 6 0x17e093804d06ea25ac00f90dd0f361d5402286ab21110136094800d003e18440268077063a108416784ff0fda04ba026c375001a24a4026831d003a044a026c375193200841ba8c8106ea007c09490dd0f260034256932d05de0134091805f17ce02b40f3917d0bca2514610412386ea048c00e8c2082530dd465040ad8f2a0bb41ba80ad28722f0c1d78c4a824f0dd464040fb822a03ea086c34d0219048e256848702d503a600e80e8816729c44b240778fba01dc05288c280ef0a6c14e923305d602cc12781790246144c03b84dc82470bac059824f02f200840aa824d014a028423c848f00be327c6178cab07d22fda08fc6f920d9043e087925708fe4f7208cc5ef0f45045e00f8650821b0d840af410b8aa2155401340918122086c10b909f19d103de1768a58807b00f419940df807a112a06ec03d1655036601e837681af00f411240c5807a1fd2059c03d207102be01e9090812700f4941407f807a071a030c03d22b5014601e864c804f00f42f3401d803a124c00882c9003a124c01383530676347c08c92bd01aa409c083404f8b5e143c0ed4027803a124c0088353004e0b2495e4027803a347c93d843909261af40628ce28047182c14a401d803a1264011835300c2049c0134023803a1264011801d06a6126403083e3009e10d408c8117137e0e640fc802500a202cc1964051904a079c0db404f86a60184018802797b2008e04d8024803b0d4c00e848f0b5a01fc91e8023004e10e4062401d804218dc00e85910b3e013c1ba80450219013e00e859f0b2200844ae81eb193e17ac0288479009e4722028c6370ef21d44057404f803a0d4c2d1864b0456117a00ec4d7009e07ac00e82d10ab23bfa00ec051009e07ac1a9833b09ae0b3c00e8eb080eb0b3c7df4051809e1894167853c809f00f4027927f0019013e407837506a6008432e8045003e184c3c986df0e8a013c11986ab01b1013e01e805106a60f8c26b833b0d7a11445ec804f03aa20e420180750616024c81380d681b3154c0e7904d08260f741d684a328da17545678b4d12a1035e0bf86a8815f140c6474043803e18643c986df274202bc5b488eb061209da009d4990c261e643b387930ede18442848c7703c225bc493896d12e61f4c1568c6f023e14340d985a90532208c021810b088215340d88431085e03743c780130d92165c111858e817f18442848861124d02be2e485f90bfe0ae454b40a3978a04ac58d40a18cb6025a039c2110549008663d80a100e6069c0108011092a30f463284ed01461cf43988c1325822b8a051c4c71692304c2eb905680e701cc050849500220082039c03d014631ec05080730042004432c8479092602bc5658aef0d422aec11e8a8b025610b423a88030e7a099c55540af9692028401080110926028c63d8c3d007a181415684ed0142004423c86590bd618cc03980af098e134c26887e502564b04088842d10f21cbc34d86eb100619ac0a6814f20da0b1c5e6850b0a0a036417c82c501ad02be30284ed0142004423c80af183a04ac14040afa92a304a010c0211729028e63d802101422e4461b8011092a124c6308c0d15ba52545a1402195c6008463d8b49055a0bd432a8c3c80432d240108c7b01420ab417a8c650cae12443468c3c8043304c01080a303a626840888c7b029230f2051c11118f60afc36e86e916920ab417a906d1879022e15682f50dc10086039802101460bb40458c7b0c6602bc5998c3705ea1a2c83d8109017e1bea057c021035202bc63d40218042319205fc4ef23b62efa057c4c7015d028e010808b18f6297c52e84d7149e116434184831486028c17e81e31e79028e24980a08043298c04580a10cae31ec24a8021168602fc61b4021814201cc0518020817f0ab409d402181420c0426a85dd092a13cc63d82c90f0615ac05f838f247a008205fcad3014102be05f8b488147026c2d184d908420ed2045c30101420d7c0508c7b1692069c045868b0222304a045c2f509da224c60e876b0836044436e86df0116401c37d936d25b20c141838273030e0fec06f80ae814331e4050800c80d3251403440a198f2028c5718c7918f6007c86e87930dbe31b40e88c7918f601cc050801f18e643743cc8767024603dc638412385662d2207bc03d0b4201cc63c808300e231ec00f8b2b18ca22840ef81dd01ee0b3426440f785de525c66640b385ce4daa039c95b15c631ec0398b9526a62d2204bc03d0251023e035875080e701cc0478c79016631b2047c07318f22b8c5a4895b003e0ab40918097182501ce0088493092a31ec0c680f700e6023c09f84ed002211e4319827d0b224e1209fc0110926125407b8073031a13b423c8b33129a48e437287370bae113a047c0110926125407b8c7b08f20a94039818d011e04fc0a8842d0f822d0207bcc7b01ee24420a8c18d00e64fa404481d3143d04fe2768acb186a25345fe806b2715023e27686a10fca1b5461e814b011d00863198bd518e20084609407f80fe16b207bc0110926125455d8aef02962b2a01fd0af04bd00f632485f5007e055c2f882cf007a04fa01fc5f5023a192432085f10c8e03dc167803e81ef17d40c7403d996a331c32486410bea191c0a88145032600fc07b803c827f331c09f8cb482a30544662413f8c9219043238145027e00fc8568cc482a3) (ReplayFast.packedGroup 6 0xce030822d00f618cc01985090082019a030c05f01d212ec020807b0c6601a4022405d8a1201740a98041027e02b431a8080807300e4030405d808214242f78061007202b431a805f01f6011c03d80e901fe0ab425d87790285010602e80ff0082017c04280470a12049c9f4405d815a165c022805d0055020e4d281b90151019e0a98047024e143a015c5090056019a040c50f008d0196287806480eb378476781691c9101c638094b880cf03ec03d80b326a6011a030c06100cd01a602382a501561422033c0fb0a1200cc03d804705ea0ab437e826880c3037401a4059896203a201cc6430056013201ac02b004900ce022802b815a020c006859300560bbc01080bf00ee17ac07f807b00b21d74074402b8042018405f8077007200cc01081550056020c00682e700ce0b6460485e5055600d403880ad0c6e17ac283877d0e8e01a2038c09b012e043427b4067817e01dc019802102ba05540158083001a0884056850700ce02043ba874900d3403c07440678452089c2d1809b01e604341f2403980ce1b2c11082270106003405f8077006600840818117015a05740aa802b0bd61ccc01c84af00bd00e628385eb235a0eb407480f30071019e01081170106142401982d7055600840aa800d00ce02b43a385eb0b26141c80780e9036e073431b82b90f161b74257866b00e2181404c40678106142401982d7055600840aa800d0bd6416c056850705721ccc0e681b700ea08ec0764033810600342f582e7004200cc16e82db04420aac0568507123602043b88637006a1df4030c43301fd00ce05f807700560b9c0308067087e033c019803100d1033e016806880cf246c0cc810900cd020626580e880cf020c00680210252142409d80e900be12c420c406185de02fc03b802b01060b9c2ee85e10bca40f411082270452033c880888100ce07ec805869d00660204030941c819f179405f807705ce2bc2040c103015a00340a6811b019e02040e48759029204f205fc021015a05b405f816700f6021402380e9075e020c00685070bd60b9c09785d5055649bc16d874905de1eec542416d9236059e0428083001a17ac03d81550a1202b42838167003a1314319804700be1814156842f20c652ca0b3c0ad095a011c156812f81d20ebc0b380fe8107008428485ef015a18d4041804101d20ebc25887a90e9201ec9ca80fe824705bc7d7406782ba246a02cc07b01060034152850900b21bec36f803b008d0166152808302da142404d85a301f64aac02c8123051645b4033412384a6011a02cc2ed045201648408c0881fb18dc81940d78b22035a058c0fd0162063a07ec10905d605dc53380a523be42bc13d40e7863e0144073824f01f902c605881090246299c3f4812f00ee4292058c0b1059d048e058812282733ab409c8efa82df3ed424f8ece82db00340eb850882d7120c26382f50b6102fe25684b1017d059e301818a82bf02c418741578c1241aa0a9c157003a054a0abc0e9097e02ca0a9c05f097a02ca0a8cce90426386a006c00d193d00d6006803481030034040414d801a329a0a4c00d084504fe0069312827700342b14129801a178a093c00d0ad1048e00681888237003414f4117801a0ada08ac00d238d044e00693c28207003436140ff801a316a07dc00d175503b60068b2081d300345fb40bf801a2f82059c00d12e102b60068caa813300345974085801a323a03dc00d196101d60068bfa80e300346194065801a26aa02fc00d185d017600687dd0d8501560068aa0809b003419e8335193d01060068040808f00345b54045801a2a02021cbe7096e320200fc9e904060ec4604401394f20a445d1400d8026003402e804d003e18441ac801d00e207340238055010a0114307874f0f261b7c02180ed0ff214542668519004d015602e8025008e52640268013003a01c40e6805d0abe22740744047809a017400f86110af605fc26b807480271844284804d00ba004c02a85a10b960734276801f008e31bc1848b2d0a42020c05f4055809a004c02e80550a2201ec02281cd0c4a13b408d8b0080ab015402e8025009a004c312809880ab127402e863509da0152009d49900ba13b4026801f015a004c0418071039a03a41848c6f16cd004e00f805d009a1d3c3c986df00ca5264276801300e2073402f80e88027007c02e874f0f261b7c03283c1003e02140098487016502b602e801f054a1d3c3c986df0c220094276801f0bd202b43bc811501fe03ea056c6df0c6602b2074c01f04ee011c9734065965a007c3a787990ece197c1528c290b6a309202ec05d009a167c03240ad8b9e18d453f902125cd01760268071039a017400f8085008a203c30987930dbe4f645b6405d80ba003204cc01f113a221202ec01f21ba1e4c36f804d010a017415f81cd011a09aa02ec05d009a0424170818e80cb035c006405f8c22026422e850880bb017403b800c80bb01940268083004200742cf801f054a02141d9862506aa060c21083ad2082017c26084cf09fe42bc1d184791716017452b4065809a021400f8071039a43743c986df00ca4b141704065810a007c0268071039a2274032804680bf007c86e87930e8a045c2ad865e809b013402f80e8809b013402283750205017e09483751932013402f800d06ea25ac00f90dd0f2602845f387bd15ed)) (q (ReplayFast.packedGroup 6 0x1eca4a803a802f0ce402e806300be00240c7800d00ce196418d800d002e017c004811d054a0044313909f00d20d940488cec80c7003400b800900be0a9484e92b50ace01840c7805500ca02244aa405d80ba018600680a500be3074004807b12922cb40f68c0680bb003400b800900be047415280110c4e063c03181cd001a017c004818f010a0294276807b010216ba02ac00d014a002403d805f12ca310c06d8b54807b0034052800900f6017c4b98b6d01b63172014c029124d00ee4aa8c4d03ea2f1a012c59f00c1002600680a5001a196406c800d010e017c152807b0cb20024596811101a600945ae4009801a0a9403d80090e721b9ca3e805f0cb200ec01e82f7149100f620d807a80770a9403d8009055a021c01d8111058a008c626403b854a01ec00487390dce017c01d8c208013017c2768087012e022c04c8c210012015401e807b055a01ec15281d700be1dcc614403d801a017c603812b18420bac32c833907860f2c146803d001a01ec15281d7002e00443138e831b2e42bc1db83a48013003402f84ed010e025c04580991842301c095807b054a075c43b8011002e189c310839b07e607f41c1813701363a2c67f8213043639ec73f800900b9026e006805f0135015602f84ed010e025c045809918423074603812b00f60a940eb82eb013e00341528011002e189c3108e850b3a2dec1b180550381027e006805f0116026e17586590079026603d8097055a0a94088922d058a313204bc07b00be2cb4088922d1675022e0068659004b0bdc012408780be13b403d8bb90222021c9168bc6810f01ec58f805f1772044498e4085801a18ec2e785cd00f6489c00840818b220182011c00d0e721b9c03d82bd0d3e1cbc374801108f204ac3a580228053052c59d40178102017c0c782a501160034040805f023a025c7228011014a021c09284711c9a40ec7098029073e0e548648017010a0c4c70f408b801a0044040805f023a029404c80010116021c216847909da113c39c869f0cb237e40a783df026a082c17489971c3d026604c8170812f003400880990102017c08e838b071233bc727821b042638ec95a800081170034052805f183a020408e8e1303462522043c08b00f604440068097014a01ec04d857f24c2030c2ed87271676310c52b8087178d026e006807b054a017c040811d0022026c11682e901860e641cf8389072639246778e451c86136c001809f1c3e075c626409f801a020402f811d013219641f590bb0002083c71d409b854a020402f811d00f6078c0608e1e81330db40064089854a01ec9f4808903ae2d7204bc08112a9024e2638c84809f0d5c027408d8afe0032045c05f180d0216006871b24c1001e2df83b9069e232405180068103003404082eb0cb2039c5c64081801a004404282eb0cb20c7c061839907120c640ca8e071092029402f84d706da020407385b702fa10449bd83bc810b0034052802481030214006407b80f62acc0068ad5010210b42f68b010b2a18d40528aef00be13b458484c70f521d04549407b801a01ec042c659014a036203dcad500be2b1448c800d014a01ec577408180be2b1203dc1a3021e2a4a03bc3b9024501ae04f8aee80d301b41b2809104323872033c64b00c1019600680110c4e058c02f811d00c6188406f836300ca019c10c844c80cf058c02f811d03463832032c16300be04740d18ce680c7018c137815080c34f54006405f801a124c008405d801a081404985e1268901560068659015e07fa021c3210b4900760068055003a019402e84ed0ad6016c2b7804300be190c32585a10c560a842ef806105122ef202fc00d0ad6015400e806500b615bc021805d09da019c2ed862f00d214fc19c835d072a017c403821704320dcc6a5406989da01860e6806080cf14e429b81cd0672017a030d2a100c206b459d405f80ce2e0402f8c0680cf122458e4037822201ac01b40658ad60074276805500b2010c02e81d700c22e2c62e8b3b0352022a030c05f17022eb4a4a8b0e80bf0714618816b1659017656a8aa3161205ac5494043984231345cf8af70d06328200ec00d00aa15ac00e805b092640a200ec00d0ade069c00e8ca10d5631345cf8af717ce010c319816b090606a42f783bf2491016e6548ba318a205ac5b14059801a18343158643205214446a0837d0aca0ca49a2405595de2e746488c4316aa0ab417a812b023e085c422404d80021fac8e8846d0301011e261847b0cbe3f02022cd551e5208547bf403582b6321c4f682c316a100ce31b8b8b173226d45868159173500ae00680110642016a006c00d00560084089803300b2142401980ff006a133c03d40358c6e046483380ad09ea03a2019c01d006500360108035008a02b403b850901fe196c04b87dd001a141c03d815301d2011c3a38060808b011402a8509009a035c01a404d82a618dc01a80b100990156019815f006901362e38064806b00cc00e8034808f01ec07f8047086608ea01ac055022a02b428485ef006a054c3d1906700f603fc0108b1101d1010606390768073180c8e9922c806701ec0198039009a0214276805f0bda010431987a90e6e03fc09391ca809b00cc026808d00b90136019850900ba196c058805f0bda0104006804d02a6025c022802101fa4f42026c65b01420132030cb110159) (ReplayFast.packedGroup 6 0x5e00a805f001a001462880dd1f0e005c012cf8106960e1c2db873522363e2200bc01500be151c2a1800111063e2200ac00500dd004e00982a4801b017c01d800c801f00140f1806f02c20374790400d806200a4002806f0016005c046800d014a019c1d4800f0c86176c231801511c216dc1a782a50026135c7c2401780520094152800503c601bc00b802b08a63cbc790804101d2004c102877a805703545ae92ad012100a6002806f069600a41bc9095054a2ef41c687ca8053103420580c101960014014808d014a019c32186450bbe176c06285388053002c002801703c604b40ed80bf0e1e0bd42728f98804b00140f1800b00de13943878f2b00f63c8200ac4690085001600a800523be244c09a4015a19e00160838005019e034c07580d9105242bc36585df056a019403380d7011a1aea002c005014600941ce8500800b0094046856b000a000402f8017005613b400a82a50f9e013a00ac025072e0e7401480250056002c1ce8031071a0234002800100be005401f84d70042011c5778033006a0134621404789ca011c8e88c50807f017c2db4015807e00ac012839d072e023400a902523be014c2ef809f207a168c122805080a7168c02f806501520f7403f840900a6145c01340538016005c0808131026600840cd89fd1c82112460e8047180d00fe00a85dd00ca190c322803e805700941cb8015017a001422f84670092211a012c015000a039a00ac04b227e017c00a80a50c8a48fc0128381015e002c03385df000a0d042ce86f1016240ec077834f01b6120c628402580ce176c05286430096017c1d08537168e0cdc0dd83790196009200ac04b011a079c0dd80150c86191412d40158096005481340298b460f9200ac39700ca177422f808d254e0e741c6822d016a02e4072813301ee140426f802a800b00144f480530052026c0618065002a02a2014c00500fa080c1d8801b0051014e06780d3081d00164f482550136030c03286430c8a0014041404f83d20a9402981d7009d014e31981e900a6013e048804f16b9014e2d582710a0a2bf200bc05f1952014c0658061014a019c32185db002e14dc29c90fd254216dc1a7401780c202943228643054a005c06880f280c303d402982850406070c103808d0d96005a029c20501e9005e0f182fb002d010e2728c42801f003c018805f240e3ea4005804309ce3be2021c3f30b7612847d6400f8016003c2758ef8801f3be41528f8100c20a3c45880e300a6003c0218fa8801f0fb400790f880f711a406e400b8016017e03b80ac8023234c95088c08017002c7dc903b008203a40458fbd054a02047bb801100be01ec7d88585195900460058fb92076010404580e91f7a0a940408f77002201ec7d883fd058616145b240819f06081c00088d30b7a2f8c02581bb1f7602340f3407b880e1602008c00b1f7203a47de807b0b520202005c00b18a2024c654400b81da3eec00582a504c21bc405988d3219216f2005c4c100161fac00883b1117100460768fbb011a0044321864b00ca177c14440118022081c07d80650bbe0ec436540fb8c8a081c00882572426020a005c4c101da3eec1a5800b018222e407ac2a501e706b45b6400b86fe3e7c45e8fb106f202341c2838d066e00c46ac8895001503b607685b71f7a150c2a28fa70fce0002076c0cb01a608147c1800117c616dc7de405b80b6321206dc2ef0c8a036c16c8207069d03a602091c081cf2ef415240e18ce6018200ec64502c9000e001801c80b7000c02d4033800600ca06fc0031145004e0018012819b000c07a400d819a003206ec003033d036e00184e881b3000c22340d78006097206ac0030a75034e0018570819f000c87540c580061492061c697001902f600180bc8183000c33840bf80061012059c003111902c6001873e815f18c400640ada0520032055c49500190296811800c8147195c00640a18c3a003204fc61b0019026e306800c8133124c006409780062e6a04ac003170102460018b9e8117000c153408980062a7a043c003131d02160018aa48103000c5d3407b80062e8a03bc57d001901d60018b0e80df000c150406d800626d2034c62b0019019e317800c80cb18b4006406380062c32030c0031739017e0018bac80bb000c5d2405585da03140be8051012a0aa2027c63302321ba42f782f502ae0382021c00300dd00f60018b8a80772b4c0064031806200ec6ab40319df600c47d98141028e3ab48128e488063003401890af072a124c01e81391c920124466937b023a409c07c8c0b0172035481d8077004100f60068003092600c48578efb204a477c724817500ea01ac0d4826280773bec036814513b2437c7244031801a12547d980311c92437c75681411df500c60a38efa805300c441c82290d95009600182e510720bfa011c0030591005e00184150241004600181e305f610541508f248013000c0c780428007003403d8017055a000c02f80a509da0024152801108f2063c0308bcf08aa008c4aa401780aa018400b803c8007015401e80610006005e0048028800700343198011002e0e6c030859d215e017c004811d00f60ab401d818f0006009402783cd079608dc6fe812b12a9013e00680a5001201ec02f893901b62f1a01dc00d0c66018402f80a509da002403d818f00761e34027403b8012))) (q (q (ReplayFast.packedGroup 4 0xa9400f8c5100022cd200fc4cf0041006e04b806d0022018a00bcc47002b001404c8aef183a13b43b58b58801b001c00682a5001f001404c800f007a025403a8085055a182c09588790dd60b1c0f9805c801f002c002809909da0024007801300222bfa009c00b000a0264276801318a21dac61340138012004600f81ac801f001404c8b2d167e11e454b81a9252e071401b8739042a01c2006c4c7007a31441528b3b000307cc17a800d0001001e00490af000e283c007805500dd003e002839f001e006c101804b01cd003e002800b204e0e7c1c580b7017208142df834f00b5001e002839b006242bc1ca80090016012404c839f0716409c466847326f602dc05c903b01e203e41018c0b05be001a004c00501320022006c3b1256a4a8402240098012002e0558005800a002c057808d03c600341ce8385002a017c15280170022003c3e58f2b11ae11bc463400b802a0034002800b002602341c2839d03c60a9400780171e5611bc23488c7020a3cba00bc23500ad004e005800d014a019c32285df002e00941b484690052000400984010175004e00a805f000a01e40098f848053005c005802508d211bc02f820511ae0104758402580ce177c052864500be0a240128001005201cc7d54029802a00341c380a6804b005402f80250019) (ReplayFast.packedGroup 3 0x1c3c0708f2080070a94005800100ee001c0d480031e010036857801d141d001e03a80010016001c00182a4800f01dc474803c800300240058005000e02640068015000200f404a8075001e021c0088088801f3f8403a4001854a002c0048007001a00540028099001e005c0008c51158205ac0094017800a0264596400f80160024003800d002a001404c84ed08f2005c62880011512023c1b5400180160024003800d002a0004007401780160024003800d002a001404c84ed06d61d4439887c324590056002809909da307400d82a5002e01ac00a84a10071005e6288b350002311a006c00b000e002400680170036)) (q (ReplayFast.packedGroup 2 0x4d40808019026e02d486791df251e0b6c173809d000204dc0648135005e01a404d8379018e16fc016820121be477c00180cf0e6a21941a788f280071674000c00b000a0024000809b0006026403b805900d20a940068645000e003c39a881f04962962007c6450c8627a40418279213a037a003c06f03c6) (q (ReplayFast.packedGroup 1 0x1c001810b0401000e0008137026a001c002800106c6040405080270006033c29785fa800f000409a802f003200b409b80c7000e191406640078002) (ReplayFast.packedGroup 0 0x8c0008363026e04d4063802d0202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29003 : (runProg 6 (evenMask 217) (s29003,get4 s29003 0) p29003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4243 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5755 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z7051,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R (R Z5840 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3375,(R Z7205 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u110 110),Z6751,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3619,(R (R Z7451 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5065 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1848 100),(R (R Z5614 u56 56) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6891 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3825,(R Z7690 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4297 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5216 u91 91),Z1023,Z1023⟩,⟨(R u100 Z2067 100),(R (R Z5776 u56 56) u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3107,Z7088,Z3107,Z3107⟩⟩,⟨⟨Z296,(R (R (R Z4640 u56 56) u109 109) u120 120),Z296,Z296⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5348 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2313,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2313,Z2313⟩,⟨Z3441,Z7241,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),(R Z4956 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,(R Z5462 u91 91),Z1659,Z1659⟩,⟨Z2573,(R Z6791 u80 80),Z2573,Z2573⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1865 100),(R Z5642 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 Z2816 126),Z6913,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,(R Z7745 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4339 u91 91) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5268 u107 107),Z1106,Z1106⟩,⟨Z2143,(R Z5796 u107 107),Z2143,Z2143⟩,⟨(R u126 Z3200 126),(R Z7128 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4684 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5377 u90 90),Z1358,Z1358⟩,⟨Z2401,(R Z6130 u28 28),Z2401,Z2401⟩,⟨Z3509,Z7290,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z553 12),Z5014,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1732,(R (R Z5481 u91 91) u109 109),Z1732,Z1732⟩,⟨Z2613,Z6816,Z2613,Z2613⟩,⟨Z3722,(R Z7578 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R Z5142 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5718 u107 107),Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6949 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4052 u84 84),(R Z7767 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5288 u109 109) u117 117),Z1129,Z1129⟩,⟨(R Z2185 u110 110),(R Z5817 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R Z4730 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6729,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3566,(R (R Z7413 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z647 u109 109),Z5036,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1756,(R (R Z5499 u91 91) u117 117),Z1756,Z1756⟩,⟨Z2661,Z6860,Z2661,Z2661⟩,⟨Z3782,Z7603,Z3782,Z3782⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),Z5736,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R Z6996 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7831,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4255 u90 90) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z5197 u90 90),Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z5759 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,(R (R (R Z4610 u56 56) u107 107) u120 120),Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2255 12),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3382,Z7212,Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4939 u90 90),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6760,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R Z7483 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1852 100),(R (R Z5621 u107 107) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2740,Z6895,Z2740,Z2740⟩,⟨Z3837,(R Z7696 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1054 93),(R (R Z5221 u91 91) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2080 u120 120),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,Z7092,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z309 7),Z4650,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5364 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2320,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2320,Z2320⟩,⟨Z3447,(R Z7250 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z500 12),Z4981,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1678 1),(R Z5467 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2584,(R Z6796 u28 28),Z2584,Z2584⟩,⟨Z3692,(R Z7522 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1869 100),(R (R Z5649 u117 117) u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2836,Z6920,Z2836,Z2836⟩,⟨Z3876,(R Z7751 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4352 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,(R (R Z5274 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2151,(R Z5802 u107 107),Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R Z7132 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4700 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5381 u90 90) u127 127),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2408,Z6689,Z2408,Z2408⟩,⟨Z3521,(R (R Z7297 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5018 u56 56) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2629,Z6826,Z2629,Z2629⟩,⟨Z3739,Z7586,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5147 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5723 u107 107),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4082,Z7780,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R (R Z5822 u109 109) u127 127),Z2194,Z2194⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R Z4908 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z6734,Z2463,Z2463⟩,⟨Z3572,(R Z7428 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z657,(R Z5041 u127 127),Z657,Z657⟩,⟨Z1765,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2665,Z6868,Z2665,Z2665⟩,⟨Z3795,Z7615,Z3795,Z3795⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7019,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4162 u84 84),Z7843,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4276 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,(R Z5201 u90 90),Z977,Z977⟩,⟨Z2024,(R (R Z5764 u109 109) u117 117),Z2024,Z2024⟩,⟨Z3071,(R Z7070 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z288,(R (R Z4619 u107 107) u127 127),Z288,Z288⟩,⟨Z1193,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1193,Z1193⟩,⟨Z2280,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2280,Z2280⟩,⟨Z3388,Z7219,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4944 u90 90) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1643,(R Z5454 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6768,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7490,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5077 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1857 100),(R Z5626 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2772,Z6899,Z2772,Z2772⟩,⟨Z3858,Z7727,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4318 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3123,Z7103,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4661 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2356 62),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,(R Z7254 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5004 u109 109),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1700 65),(R (R Z5472 u91 91) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6803,Z2599,Z2599⟩,⟨Z3708,(R Z7529 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R Z5117 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z5709 u109 109),Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R Z6933 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3880,(R Z7755 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5278 u107 107),Z1119,Z1119⟩,⟨Z2160,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R Z7136 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5385 u90 90) u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2418,Z6717,Z2418,Z2418⟩,⟨Z3534,Z7396,Z3534,Z3534⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5023 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1746,(R Z5489 u91 91),Z1746,Z1746⟩,⟨Z2643,Z6836,Z2643,Z2643⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z869,(R Z5151 u84 84),Z869,Z869⟩,⟨Z1948,(R Z5727 u109 109),Z1948,Z1948⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4104,Z7796,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4559 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1146 7),(R Z5297 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2207,Z2207⟩,⟨Z3333,(R (R Z7192 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z387,(R Z4915 u84 84),Z387,Z387⟩,⟨Z1558,(R Z5401 u90 90),Z1558,Z1558⟩,⟨(R Z2478 u64 64),Z6739,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3609,(R Z7439 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5054 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1789 u36 36),Z5598,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2675,Z6881,Z2675,Z2675⟩,⟨Z3805,Z7630,Z3805,Z3805⟩⟩,⟨⟨Z924,(R (R Z5179 u84 84) u117 117),Z924,Z924⟩,⟨(R u7 Z1990 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7038 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),Z7849,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4280 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R (R Z5207 u90 90) u127 127),Z986,Z986⟩,⟨(R (R Z2055 u36 36) u56 56),Z5768,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7081 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z292,(R Z4628 u109 109),Z292,Z292⟩,⟨(R Z1207 u56 56),(R Z5341 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2296,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2296,Z2296⟩,⟨Z3428,Z7224,Z3428,Z3428⟩⟩,⟨⟨Z484,(R (R (R Z4949 u56 56) u90 90) u120 120),Z484,Z484⟩,⟨(R Z1655 u80 80),(R Z5458 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,(R (R Z6783 u28 28) u80 80),Z2560,Z2560⟩,⟨Z3661,Z7497,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1861 100),Z5632,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 Z2789 62),Z6904,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,(R Z7738 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4330 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z5264 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5791 u107 107) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z7113,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4667,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5373 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6029,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,Z7262,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5009 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1712,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1712,Z1712⟩,⟨Z2608,Z6811,Z2608,Z2608⟩,⟨Z3715,Z7558,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5123 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R (R Z5714 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6939 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3884,(R Z7763 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R Z5283 u107 107),Z1125,Z1125⟩,⟨Z2166,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2166,Z2166⟩,⟨(R u126 Z3303 126),Z7148,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4723 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6724,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3550,(R Z7407 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z621,(R Z5030 u109 109),Z621,Z621⟩,⟨(R u100 Z1752 100),(R (R Z5493 u91 91) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2652,(R Z6844 u28 28),Z2652,Z2652⟩,⟨Z3775,(R Z7595 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z881,(R (R (R Z5157 u84 84) u107 107) u109 109),Z881,Z881⟩,⟨Z1963,(R (R Z5731 u109 109) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6989,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4116,Z7820,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4586 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2242,Z2242⟩,⟨Z3351,(R Z7200 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,(R Z5406 u90 90),Z1571,Z1571⟩,⟨(R Z2501 u110 110),Z6745,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3614,(R (R Z7446 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5060 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1817 u107 107),(R (R Z5605 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z6887,Z2694,Z2694⟩,⟨Z3818,Z7674,Z3818,Z3818⟩⟩,⟨⟨Z940,(R (R Z5186 u84 84) u127 127),Z940,Z940⟩,⟨(R u7 Z1996 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7043 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4244 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),(R Z5756 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z7054,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2249 12),Z5841,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4934 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1614,(R (R Z5413 u90 90) u117 117),Z1614,Z1614⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,⟨Z3620,(R Z7475 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z5066 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1849 100),Z5615,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2731,Z6892,Z2731,Z2731⟩,⟨Z3830,(R Z7693 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4299 u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1044 u29 29),(R (R Z5218 u91 91) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u100 Z2069 100),Z5777,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3114,Z7089,Z3114,Z3114⟩⟩,⟨⟨Z297,(R Z4644 u109 109),Z297,Z297⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2316,Z2316⟩,⟨Z3443,Z7243,Z3443,Z3443⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4959 u91 91),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5463 u91 91) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6793,Z2576,Z2576⟩,⟨Z3689,Z7515,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5096 u84 84) u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1866 100),(R (R Z5644 u56 56) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2818 126),Z6914,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3873,(R Z7746 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4342 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,(R Z5269 u109 109),Z1109,Z1109⟩,⟨Z2145,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2145,Z2145⟩,⟨(R u126 Z3201 126),(R Z7129 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4696 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5378 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z6131 u28 28),Z2402,Z2402⟩,⟨Z3512,(R Z7293 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z555 12),Z5015,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1734 u36 36),(R (R Z5482 u91 91) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2619,Z6817,Z2619,Z2619⟩,⟨Z3733,Z7581,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5144 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5719 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6953,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4058 u90 90),(R Z7768 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,(R (R Z5819 u109 109) u117 117),Z2186,Z2186⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R Z4904 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2454,Z6731,Z2454,Z2454⟩,⟨Z3568,(R Z7419 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z652,Z5037,Z652,Z652⟩,⟨Z1757,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1757,Z1757⟩,⟨Z2662,Z6863,Z2662,Z2662⟩,⟨Z3783,Z7604,Z3783,Z3783⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5166 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),(R Z5737 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),(R Z6998 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4138 u84 84),Z7834,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4262 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5198 u90 90),Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z5761 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z7067,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,(R (R (R Z4612 u56 56) u107 107) u120 120),Z269,Z269⟩,⟨Z1182,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1182,Z1182⟩,⟨(R u12 Z2258 12),(R Z5848 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,Z7213,Z3384,Z3384⟩⟩,⟨⟨Z450,(R Z4941 u90 90),Z450,Z450⟩,⟨Z1633,(R (R Z5417 u90 90) u127 127),Z1633,Z1633⟩,⟨(R u57 Z2516 57),Z6761,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7484 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5072 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1853 100),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2741,Z6896,Z2741,Z2741⟩,⟨Z3840,Z7709,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),Z5241,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5784 u117 117),Z2083,Z2083⟩,⟨Z3119,Z7093,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z312 7),Z4654,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,(R (R Z5365 u90 90) u109 109),Z1235,Z1235⟩,⟨Z2321,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2321,Z2321⟩,⟨Z3449,(R Z7251 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4988 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1689 65),(R (R Z5469 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6799,Z2585,Z2585⟩,⟨Z3694,(R Z7524 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z778,(R (R Z5100 u84 84) u91 91),Z778,Z778⟩,⟨(R u100 Z1870 100),(R (R Z5650 u56 56) u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2838,(R Z6922 u28 28),Z2838,Z2838⟩,⟨Z3877,(R Z7752 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4354 u91 91) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨Z2154,(R (R Z5803 u107 107) u117 117),Z2154,Z2154⟩,⟨(R u126 Z3208 126),(R Z7133 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2409,Z6713,Z2409,Z2409⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z564 12),Z5019,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1741 100),(R (R Z5486 u91 91) u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,⟨Z3754,Z7587,Z3754,Z3754⟩⟩,⟨⟨Z859,(R (R Z5148 u84 84) u107 107),Z859,Z859⟩,⟨Z1937,(R (R Z5724 u107 107) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6965,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4084,Z7781,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4544 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2195,(R (R Z5824 u109 109) u117 117),Z2195,Z2195⟩,⟨Z3327,(R Z7178 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z366 71),(R Z4910 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R Z5398 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,Z6735,Z2472,Z2472⟩,⟨Z3574,(R Z7431 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z663,(R (R Z5044 u56 56) u120 120),Z663,Z663⟩,⟨Z1779,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1779,Z1779⟩,⟨Z2666,Z6875,Z2666,Z2666⟩,⟨Z3799,Z7624,Z3799,Z3799⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5172 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5742 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7023,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4172 u84 84),Z7844,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4277 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5202 u90 90),Z980,Z980⟩,⟨Z2030,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2030,Z2030⟩,⟨(R Z3092 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z289,(R Z4621 u109 109),Z289,Z289⟩,⟨Z1203,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1203,Z1203⟩,⟨(R u100 Z2282 100),(R Z5852 u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨Z459,(R Z4945 u90 90),Z459,Z459⟩,⟨Z1650,(R (R Z5455 u91 91) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6779 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1858 100),(R Z5627 u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2777 62),Z6900,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R Z7733 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4325 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5259 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5788 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7104,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4662 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2358 62),Z5977,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5005,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,Z6804,Z2602,Z2602⟩,⟨Z3710,(R Z7530 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5118 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5710,Z1894,Z1894⟩,⟨(R Z2849 u56 56),(R Z6934 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3881,(R Z7759 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5279 u107 107),Z1121,Z1121⟩,⟨Z2161,(R (R Z5810 u107 107) u127 127),Z2161,Z2161⟩,⟨(R Z3233 u64 64),Z7141,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4714 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1475 93),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2420,Z6718,Z2420,Z2420⟩,⟨Z3545,(R Z7398 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5024 u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1749 100),(R (R Z5490 u91 91) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2646,Z6837,Z2646,Z2646⟩,⟨Z3760,(R Z7592 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z875,(R (R Z5153 u84 84) u117 117),Z875,Z875⟩,⟨Z1949,(R (R Z5728 u109 109) u117 117),Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z6978,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4109 u56 56) u120 120),Z7800,(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4570,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2210,Z2210⟩,⟨Z3337,(R Z7195 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4916 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1559,(R (R Z5402 u90 90) u127 127),Z1559,Z1559⟩,⟨(R Z2480 u64 64),Z6741,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,(R Z7440 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R (R Z5055 u56 56) u120 120) u127 127),Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z5599 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2681,Z6884,Z2681,Z2681⟩,⟨Z3806,Z7631,Z3806,Z3806⟩⟩,⟨⟨Z926,(R (R (R Z5180 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z5748 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7039,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7850,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4283 u90 90) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5211 u91 91),Z989,Z989⟩,⟨(R u100 Z2057 100),(R Z5770 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3102,Z7082,Z3102,Z3102⟩⟩,⟨⟨Z293,(R (R Z4635 u109 109) u117 117),Z293,Z293⟩,⟨Z1210,(R Z5345 u90 90),Z1210,Z1210⟩,⟨Z2297,(R Z5858 u117 117),Z2297,Z2297⟩,⟨Z3433,Z7227,Z3433,Z3433⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4950 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1656 u80 80),(R Z5459 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2563,(R Z6788 u80 80),Z2563,Z2563⟩,⟨Z3663,Z7498,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1862 100),Z5633,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2790 62),Z6905,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,(R Z7742 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4331 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 Z3182 62),(R Z7118 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4681 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5374 u90 90) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z6030,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z548 12),Z5010,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1718,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1718,Z1718⟩,⟨Z2610,Z6813,Z2610,Z2610⟩,⟨Z3716,Z7559,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5715,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6940 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3885,(R Z7764 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,Z4450,Z88,Z88⟩,⟨Z1126,(R (R Z5284 u107 107) u127 127),Z1126,Z1126⟩,⟨Z2171,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3306 126),Z7154,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4724 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5390 u90 90) u109 109),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6725,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3551,(R Z7408 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1753 100),(R (R Z5495 u91 91) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2657,(R Z6845 u28 28),Z2657,Z2657⟩,⟨Z3776,(R Z7596 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z882,(R (R Z5158 u84 84) u107 107),Z882,Z882⟩,⟨Z1966,Z5732,Z1966,Z1966⟩,⟨(R u121 Z2955 121),Z6990,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4119 u127 127),Z7822,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4589 u107 107) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2243,Z2243⟩,⟨Z3353,Z7202,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,(R (R Z5407 u90 90) u127 127),Z1572,Z1572⟩,⟨(R (R Z2502 u80 80) u110 110),Z6746,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3615,(R (R Z7448 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z703 u110 110),(R Z5062 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1845 100),(R Z5607 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2695 100),Z6888,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3821,Z7679,Z3821,Z3821⟩⟩,⟨⟨Z942,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z942,Z942⟩,⟨(R u7 Z1997 7),(R Z5752 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7046,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5193 u90 90) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R (R Z5757 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),Z7055,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4604 u107 107),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5312 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2252 12),(R (R Z5844 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3378,Z7210,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R Z4936 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R Z7476 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R Z5067 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1850 100),(R (R Z5617 u107 107) u109 109),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2735,Z6893,Z2735,Z2735⟩,⟨Z3833,(R Z7694 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1046,Z1046⟩,⟨Z2071,(R (R Z5780 u56 56) u120 120),Z2071,Z2071⟩,⟨Z3115,Z7090,Z3115,Z3115⟩⟩,⟨⟨Z298,(R (R Z4646 u109 109) u127 127),Z298,Z298⟩,⟨(R Z1232 u120 120),(R (R Z5351 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2318,(R (R Z5865 u117 117) u127 127),Z2318,Z2318⟩,⟨Z3445,Z7244,Z3445,Z3445⟩⟩,⟨⟨Z493,(R Z4960 u91 91),Z493,Z493⟩,⟨(R u1 Z1666 1),(R (R Z5465 u91 91) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6794,Z2581,Z2581⟩,⟨Z3690,Z7518,Z3690,Z3690⟩⟩,⟨⟨Z774,(R (R Z5097 u84 84) u91 91),Z774,Z774⟩,⟨(R u100 Z1867 100),(R Z5646 u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6918,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3874,(R Z7747 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4346 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,Z5271,Z1110,Z1110⟩,⟨Z2147,(R Z5800 u107 107),Z2147,Z2147⟩,⟨(R u126 Z3203 126),(R Z7130 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4698 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z6194 u28 28),Z2404,Z2404⟩,⟨Z3515,(R Z7294 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z557 12),Z5016,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1735 u36 36),(R (R Z5483 u91 91) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2620,Z6818,Z2620,Z2620⟩,⟨Z3735,Z7584,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5720 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6955,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4060 u90 90),Z7778,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4520 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5290 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u110 110),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,Z7167,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4905 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5395 u90 90) u109 109),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2459,Z6732,Z2459,Z2459⟩,⟨Z3569,(R Z7420 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z653,(R (R Z5039 u56 56) u120 120),Z653,Z653⟩,⟨Z1758,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1758,Z1758⟩,⟨Z2663,Z6866,Z2663,Z2663⟩,⟨Z3784,Z7609,Z3784,Z3784⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1976 u110 110),(R Z5739 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),(R Z6999 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4150 u84 84),Z7837,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4272 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z974,(R (R Z5199 u90 90) u107 107),Z974,Z974⟩,⟨(R u71 Z2022 71),(R Z5762 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R Z7068 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4614 u107 107),Z270,Z270⟩,⟨Z1184,(R (R Z5320 u90 90) u91 91),Z1184,Z1184⟩,⟨(R u12 Z2261 12),(R (R Z5849 u117 117) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,Z7216,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z452 12),(R Z4942 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1637,(R Z5436 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6762,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7486 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1854 100),(R Z5623 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2744,Z6897,Z2744,Z2744⟩,⟨Z3841,Z7715,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5243 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z7096,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,(R Z7252 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z512,Z5002,Z512,Z512⟩,⟨(R u65 Z1692 65),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6801,Z2586,Z2586⟩,⟨Z3696,(R Z7527 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z782,(R (R (R Z5101 u84 84) u91 91) u127 127),Z782,Z782⟩,⟨Z1871,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨Z2839,Z6926,Z2839,Z2839⟩,⟨Z3878,(R Z7753 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R Z5276 u127 127),Z1115,Z1115⟩,⟨Z2157,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7134 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4706 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5383 u90 90) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2411,Z6715,Z2411,Z2411⟩,⟨Z3530,Z7337,Z3530,Z3530⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5021 u107 107) u109 109),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1743,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1743,Z1743⟩,⟨Z2634,Z6832,Z2634,Z2634⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z864,(R (R Z5149 u84 84) u109 109),Z864,Z864⟩,⟨Z1943,(R Z5725 u109 109),Z1943,Z1943⟩,⟨(R u57 Z2943 57),Z6968,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4086 u107 107),Z7791,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4554 u107 107),Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2196,Z2196⟩,⟨Z3328,(R Z7188 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z367 71),(R Z4911 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2475 u64 64),Z6737,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,(R Z7436 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5048 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2668,Z6876,Z2668,Z2668⟩,⟨Z3801,Z7625,Z3801,Z3801⟩⟩,⟨⟨Z919,(R Z5173 u84 84),Z919,Z919⟩,⟨(R u7 Z1986 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7031,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7846,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R (R Z5204 u90 90) u117 117),Z982,Z982⟩,⟨(R Z2052 u36 36),(R Z5766 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7078 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R Z4626 u109 109),Z290,Z290⟩,⟨(R Z1205 u56 56),(R (R Z5325 u90 90) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u100 Z2285 100),(R (R Z5854 u56 56) u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3425,Z7222,Z3425,Z3425⟩⟩,⟨⟨Z460,(R Z4946 u90 90),Z460,Z460⟩,⟨(R Z1653 u80 80),(R (R Z5456 u91 91) u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2542 121),(R Z6780 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z7494,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1859 100),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2780 62),(R Z6902 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3860,(R Z7734 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4327 u91 91),Z35,Z35⟩,⟨Z1088,(R Z5260 u109 109),Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R (R Z5789 u107 107) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7105,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4663 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5371 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2360 62),(R Z5990 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5006,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5474 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z6807,Z2605,Z2605⟩,⟨Z3712,Z7535,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z821 1),(R Z5120 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1898,Z5711,Z1898,Z1898⟩,⟨(R Z2850 u56 56),(R Z6935 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3882,(R Z7760 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4364 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R (R Z5281 u107 107) u117 117),Z1123,Z1123⟩,⟨Z2162,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2162,Z2162⟩,⟨(R Z3234 u64 64),Z7146,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4716 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2423,Z6719,Z2423,Z2423⟩,⟨Z3547,(R Z7400 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R (R Z5026 u56 56) u107 107) u120 120),Z599,Z599⟩,⟨(R u100 Z1750 100),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2648,(R Z6839 u28 28),Z2648,Z2648⟩,⟨Z3762,(R Z7593 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z877,(R (R (R Z5154 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1950,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1950,Z1950⟩,⟨(R u57 Z2947 57),Z6986,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4111 u56 56) u120 120),Z7812,(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R (R Z5833 u109 109) u117 117),Z2212,Z2212⟩,⟨Z3339,(R Z7198 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R (R Z5404 u90 90) u117 117),Z1560,Z1560⟩,⟨Z2485,Z6743,Z2485,Z2485⟩,⟨Z3611,(R Z7442 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5057 u84 84) u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨(R (R Z2689 u36 36) u56 56),Z6885,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3808,Z7639,Z3808,Z3808⟩⟩,⟨⟨Z935,(R (R Z5182 u84 84) u127 127),Z935,Z935⟩,⟨(R u7 Z1993 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7040,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),Z7852,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z994 u28 28),(R (R Z5213 u91 91) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2058,(R (R Z5771 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3105,Z7084,Z3105,Z3105⟩⟩,⟨⟨Z294,(R (R (R Z4638 u56 56) u109 109) u120 120),Z294,Z294⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨Z2304,(R (R Z5859 u117 117) u127 127),Z2304,Z2304⟩,⟨Z3437,(R Z7238 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4951 u90 90) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1657 u80 80),(R (R Z5460 u91 91) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2564,(R Z6789 u80 80),Z2564,Z2564⟩,⟨Z3670,Z7499,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5091 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1863 100),(R (R Z5635 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2792 62),Z6906,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,(R Z7743 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4334 u91 91) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),Z5266,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z7124,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4682 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),(R Z5375 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2367 62),Z6031,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7279,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z550 12),(R Z5012 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1720,(R (R Z5479 u91 91) u107 107),Z1720,Z1720⟩,⟨Z2611,Z6814,Z2611,Z2611⟩,⟨Z3718,Z7561,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5140 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5716 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6942 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3886,(R Z7765 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4459 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,(R Z5285 u109 109),Z1127,Z1127⟩,⟨Z2177,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2177,Z2177⟩,⟨(R (R Z3315 u120 120) u127 127),Z7156,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5391 u90 90) u109 109),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6727,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3563,(R Z7409 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u93 Z628 93),(R Z5034 u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1754 100),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,(R Z6846 u28 28),Z2658,Z2658⟩,⟨Z3778,Z7598,Z3778,Z3778⟩⟩,⟨⟨Z897,(R (R Z5159 u84 84) u107 107),Z897,Z897⟩,⟨(R Z1971 u110 110),Z5733,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6993 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7827,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4591 u107 107) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R (R Z5837 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R Z4929 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u29 29),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6749 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3616,(R (R Z7449 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5063 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u100 Z1846 100),(R Z5608 u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2700 100),Z6889,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3823,Z7685,Z3823,Z3823⟩⟩,⟨⟨Z943,(R (R Z5188 u84 84) u117 117),Z943,Z943⟩,⟨(R u71 Z2007 71),(R (R Z5753 u107 107) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7048,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4237 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4254 u90 90) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z5195 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7056,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,(R (R Z4607 u107 107) u117 117),Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R Z5317 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z5846 u127 127),Z2254,Z2254⟩,⟨Z3380,Z7211,Z3380,Z3380⟩⟩,⟨⟨Z436,(R (R Z4937 u90 90) u91 91),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6757,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z7481 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R Z5068 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1851 100),(R Z5618 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2738,Z6894,Z2738,Z2738⟩,⟨Z3835,(R Z7695 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1051 93),(R Z5220 u91 91),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2074 100),(R Z5782 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3117,Z7091,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4647 u109 109) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2319,(R (R Z5866 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3446,Z7245,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u1 Z1672 1),(R Z5466 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,Z6795,Z2582,Z2582⟩,⟨Z3691,Z7520,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u100 Z1868 100),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2825,Z6919,Z2825,Z2825⟩,⟨Z3875,(R Z7750 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,(R Z5273 u117 117),Z1112,Z1112⟩,⟨Z2149,(R (R Z5801 u107 107) u127 127),Z2149,Z2149⟩,⟨(R u126 Z3204 126),(R Z7131 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4699 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5380 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R (R Z6310 u28 28) u80 80),Z2407,Z2407⟩,⟨Z3519,(R Z7295 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z559 12),(R Z5017 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1736 u36 36),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,⟨Z3737,Z7585,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R Z5146 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1929,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1929,Z1929⟩,⟨(R u57 Z2940 57),Z6960,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4080,Z7779,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4523 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5291 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2188 u110 110),(R Z5821 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3323,Z7169,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4906 u84 84) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2461,(R Z6733 u80 80),Z2461,Z2461⟩,⟨Z3570,(R Z7421 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1763,(R (R Z5504 u91 91) u117 117),Z1763,Z1763⟩,⟨Z2664,Z6867,Z2664,Z2664⟩,⟨Z3789,Z7614,Z3789,Z3789⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5740 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z7003,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7840,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4274 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5200 u90 90) u109 109),Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z5763 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7069 u80 80),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z271,(R (R Z4618 u107 107) u127 127),Z271,Z271⟩,⟨Z1187,(R (R Z5321 u90 90) u91 91),Z1187,Z1187⟩,⟨(R u100 Z2279 100),(R (R Z5850 u56 56) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4943 u90 90) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1639,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1639,Z1639⟩,⟨(R u57 Z2524 57),(R Z6764 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R Z7487 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5075 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1856 100),(R (R Z5624 u107 107) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2745,Z6898,Z2745,Z2745⟩,⟨Z3854,Z7724,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4310 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5244 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,(R Z7097 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z317 7),(R Z4660 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5367 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2354 62),(R (R Z5871 u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R Z7253 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z519,(R Z5003 u107 107),Z519,Z519⟩,⟨(R u65 Z1698 65),(R Z5471 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6802,Z2590,Z2590⟩,⟨Z3707,(R Z7528 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z811,(R Z5116 u84 84),Z811,Z811⟩,⟨Z1879,(R Z5708 u107 107),Z1879,Z1879⟩,⟨Z2840,(R Z6932 u80 80),Z2840,Z2840⟩,⟨Z3879,(R Z7754 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R Z5277 u107 107) u109 109),Z1118,Z1118⟩,⟨Z2159,(R (R Z5806 u107 107) u127 127),Z2159,Z2159⟩,⟨Z3231,(R Z7135 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z334,(R (R (R Z4711 u56 56) u117 117) u120 120),Z334,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5384 u90 90) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2413,(R Z6716 u80 80),Z2413,Z2413⟩,⟨Z3531,(R Z7357 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5022 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1744,(R Z5488 u91 91),Z1744,Z1744⟩,⟨Z2635,Z6835,Z2635,Z2635⟩,⟨Z3758,(R Z7590 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z868,(R Z5150 u84 84),Z868,Z868⟩,⟨Z1945,(R Z5726 u109 109),Z1945,Z1945⟩,⟨(R u57 Z2944 57),Z6969,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4100,Z7792,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4555 u107 107),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R (R Z5827 u109 109) u127 127),Z2198,Z2198⟩,⟨Z3331,(R Z7189 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z370 71),(R Z4914 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z6738 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,(R Z7437 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1788 u36 36),(R (R Z5508 u91 91) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2670,Z6878,Z2670,Z2670⟩,⟨Z3803,Z7627,Z3803,Z3803⟩⟩,⟨⟨Z921,(R (R (R Z5175 u56 56) u84 84) u120 120),Z921,Z921⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7037,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),Z7847,(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4279 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R (R (R Z5205 u56 56) u90 90) u120 120),Z983,Z983⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5767 u109 109) u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7080 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z291,(R Z4627 u109 109),Z291,Z291⟩,⟨(R Z1206 u56 56),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5856 u127 127),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩,⟨⟨Z473,(R Z4947 u90 90),Z473,Z473⟩,⟨Z1654,(R Z5457 u91 91),Z1654,Z1654⟩,⟨(R Z2556 u117 117),(R Z6782 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7496,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1860 100),(R (R Z5631 u109 109) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2781 62),Z6903,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,(R Z7737 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4328 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R (R Z5790 u107 107) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7112,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4665,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5372 u90 90) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2362 62),Z6001,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,Z7261,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5008 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5475 u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2607,(R Z6808 u28 28),Z2607,Z2607⟩,⟨Z3713,Z7548,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R Z5121 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),(R Z5713 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6936 u28 28) u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3883,(R Z7761 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4366 u91 91) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1124,Z1124⟩,⟨Z2164,(R (R Z5812 u107 107) u117 117),Z2164,Z2164⟩,⟨(R u126 Z3302 126),Z7147,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1490 93),(R (R Z5388 u90 90) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6720,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3548,(R (R Z7401 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z620 u29 29),(R Z5029 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u100 Z1751 100),(R Z5492 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2649,(R Z6843 u28 28),Z2649,Z2649⟩,⟨Z3763,(R Z7594 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z879,(R (R Z5156 u84 84) u127 127),Z879,Z879⟩,⟨Z1951,(R Z5730 u109 109),Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z6988,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4112 u56 56) u120 120),Z7818,(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4580 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5302 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2214,Z2214⟩,⟨Z3341,(R Z7199 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1563,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨Z2497,Z6744,Z2497,Z2497⟩,⟨Z3613,(R (R Z7445 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5058 u84 84) u91 91),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u100 Z1797 100),(R Z5604 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z6886 u80 80),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3809,(R Z7648 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z938,(R (R (R Z5184 u56 56) u84 84) u120 120),Z938,Z938⟩,⟨(R u7 Z1995 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7041,Z3018,Z3018⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z996 u28 28),(R (R Z5214 u91 91) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u100 Z2061 100),Z5772,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3106,(R Z7085 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z295,(R (R (R Z4639 u56 56) u109 109) u120 120),Z295,Z295⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R (R Z5860 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4955 u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1658 u80 80),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2570,(R Z6790 u80 80),Z2570,Z2570⟩,⟨Z3675,Z7508,Z3675,Z3675⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z5092 u84 84) u91 91),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1864 100),(R (R Z5640 u56 56) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2815 126),(R Z6907 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3866,(R Z7744 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4338 u91 91) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5267 u127 127),Z1103,Z1103⟩,⟨Z2141,(R (R Z5794 u107 107) u109 109),Z2141,Z2141⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7126,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4683 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),Z6103,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,Z7287,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z551 12),(R Z5013 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1729,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1729,Z1729⟩,⟨Z2612,Z6815,Z2612,Z2612⟩,⟨Z3719,Z7564,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R Z5141 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5717 u107 107) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6943 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z3915 u91 91),(R Z7766 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R Z5286 u109 109),Z1128,Z1128⟩,⟨(R Z2183 u110 110),(R (R Z5816 u107 107) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3317,Z7158,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5392 u90 90) u109 109),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6728,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,(R Z7412 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5035 u109 109) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1755,(R (R Z5498 u91 91) u127 127),Z1755,Z1755⟩,⟨Z2660,(R Z6847 u28 28),Z2660,Z2660⟩,⟨Z3780,Z7601,Z3780,Z3780⟩⟩,⟨⟨Z909,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z909,Z909⟩,⟨(R Z1972 u110 110),(R (R Z5735 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6995 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7830,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2246 12),Z5838,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5411 u90 90) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6750,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3617,(R (R Z7450 u28 28) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z705,(R (R Z5064 u84 84) u107 107),Z705,Z705⟩,⟨(R u100 Z1847 100),(R Z5609 u109 109),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2706 100),Z6890,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3824,(R Z7688 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R Z5754 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7049,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4239 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29003 ok29003)
