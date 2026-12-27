import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s35081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 891813893100847152) (lf 90117)) (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 1117018059967332424) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 6272586616372495335436) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 9328558120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 136347495612456) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308436063486623764) (lf 9371972930014716657754) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988130267224) (lf 7305658332095684329492) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1220629) (lf 918839882200645643) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 123151745237044) (lf 12416606375) (lf 12416606375)) (node (lf 6241820701) (lf 909808493555515400) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 7969786155846221561878) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 954848888546983964) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 704570) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 855777391849848840) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 8560181050895361425440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3391869) (lf 108863999950918) (lf 1335431)) (node (lf 1026915284114751620) (lf 981879282806915112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480269) (lf 119860458373196) (lf 15906480269) (lf 15906480269)) (node (lf 17114718383) (lf 828759097855049740) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 1138728) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 94562832252972) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 136354877866086) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 7305766418486741418004) (lf 1040507) (lf 1040507))) (node (node (lf 5838725143) (lf 112159246434380) (lf 5838725143) (lf 5838725143)) (node (lf 1107986675349635222) (lf 981896874993221684) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105785658228184424664121374) (lf 936831191234035720) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408153) (lf 8560226081394077073430) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 85765799706652) (lf 6375596059) (lf 6375596059)) (node (lf 15369609411) (lf 981890277923422272) (lf 15369609411) (lf 15369609411)) (node (lf 127008828350631) (lf 12348801032) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 7969759141945038684196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 774704906874748956) (lf 891817186132803646) (lf 10000375941)) (node (lf 26940786663433) (lf 119852807700520) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 6493929535256949604372) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 11543863340) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 9371810775139363586092) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 792723702625468452) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 6272586621870053474326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056276323024904) (lf 704523) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 69823350956091) (lf 14630469684) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589619408) (lf 747685501624123400) (lf 140752589619408) (lf 140752589619408)) (node (lf 3195173) (lf 7453250302382673575962) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293661) (lf 7822284264148849655836) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 8412697187890150195264) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 972891874627551240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560226089090658467876) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 85767678558219) (lf 1044953867785846872) (lf 4899086345)) (node (lf 11611234467) (lf 954875276826345512) (lf 11611234467) (lf 11611234467)) (node (lf 123159329751184) (lf 1026943867054456918) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523817079) (lf 6493974571253223391252) (lf 8523817079) (lf 8523817079))) (node (node (lf 936845490254913676) (lf 139646432870411) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 1144008871808516140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357895706) (lf 765688905285599240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1144039659006836836) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 1144019866924613690) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 972867685371379720) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 828753601639006240) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453062800) (lf 9150503880653881835548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964745) (lf 1008922871206674504) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960171) (lf 7010429357724455305228) (lf 16040960171) (lf 16040960171)) (node (lf 3375457) (lf 1071957877524906022) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7305766433879904206896) (lf 286731)) (node (lf 55528357437477) (lf 9371954881531346681884) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 17046683720) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 6051252709085342334988) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 112159246352424) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 1026943867054456872) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 8486529217773582450784) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456473) (lf 7453250299084138692628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5704491029) (lf 1008911876090232843) (lf 5704491029) (lf 5704491029)) (node (lf 12416508055) (lf 918839882200645684) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701915) (lf 1044916484389896200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 1035913683047612444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 1144034160575987770) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 101166881308680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 972865486751203360) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3506557) (lf 972888582535184458) (lf 1597579)) (node (lf 10846892702916925472774) (lf 1144008871808172072) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 9371972922318135263308) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 94561892663307) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1008900880973856812) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 134700240912392) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 7674737328758622568468) (lf 1007709) (lf 1007709))) (node (node (lf 2214780949) (lf 13690830859) (lf 2214780949) (lf 2214780949)) (node (lf 16644571321) (lf 981901273039798324) (lf 16644571321) (lf 16644571321)) (node (lf 53332690018385) (lf 720660604922314760) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 6051252716781923729434) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 981870486713958428) (lf 10805829787) (lf 10805829787)) (node (lf 15369609349) (lf 8412634137495366893632) (lf 15369609349) (lf 15369609349)) (node (lf 135805189808295) (lf 936853181466918920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490121) (lf 7453277329477995986980) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1220741) (lf 85771235524636) (lf 8560199086184591867974) (lf 1220741)) (node (lf 57727649128485) (lf 136347495383080) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 105557411659787) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 7822338316140471222316) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 108864000188486) (lf 136904298930389) (lf 136904298930389)) (node (lf 140754603131118) (lf 6125039690877872898070) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 85231410240267290920763402) (lf 14630469639) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 15033172020) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1153045214162190496) (lf 909815090625380360) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293649) (lf 105563585773596) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 9371954901322555981888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 1044953867785797640) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359063) (lf 828755801064947750) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 1008892087498440732) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1117004865827602472) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1144037459110920278) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 7969714097152671875092) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 9060286522) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 14698561738) (lf 891789696731021320) (lf 14698561738) (lf 14698561738)) (node (lf 3252619) (lf 6494001593950499291158) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521685) (lf 1144040758518464614) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421857) (lf 136347495497786) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604255219359170596) (lf 792724797103849480) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244337) (lf 7453250305681208459296) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 123151745466440) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643)) (node (lf 3514795) (lf 891803991993270310) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 8560181059691454447664) (lf 548899)) (node (lf 88253503491431971867082756) (lf 126454307012636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124504285601153036) (lf 8412670172889455689804) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1648378493358686254) (lf 7969714092754625363980) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7526974222789667537028) (lf 5771689995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 15301640232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 126458870415456) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185273) (lf 7674638249566820237332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 12885426187) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259543) (lf 1144019866924613684) (lf 12819259543) (lf 12819259543)) (node (lf 53332690001951) (lf 738672804676943880) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 7305766419586253045782) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413179532) (lf 774704901707366428) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630403) (lf 1144037459110920250) (lf 1630403) (lf 1630403)) (node (lf 135805726957799) (lf 972874282441244680) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 1044949475108126800) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 5771788328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 1008922871206690900) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 7969885229540465754124) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 918828891043889196) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 954857684640153644) (lf 7449600047) (lf 7449600047)) (node (lf 5973401673) (lf 134705744510984) (lf 5973401673) (lf 5973401673)) (node (lf 2105581) (lf 7674755343157132083220) (lf 2105581) (lf 2105581))) (node (node (lf 5972959255) (lf 14228185172) (lf 5972959255) (lf 5972959255)) (node (lf 11585104751532957843482) (lf 1144030862041055284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517712) (lf 101165404733448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293467) (lf 7453205266386399789082) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 10469408796) (lf 12819095707) (lf 12819095707)) (node (lf 125358017364100) (lf 8265096213702441074752) (lf 125358017364100) (lf 125358017364100)) (node (lf 9076843046387410583718) (lf 909835981346619400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 891813892295540772) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 864776899690758172) (lf 972886377472131142) (lf 188423)) (node (lf 10920940888539839889416) (lf 1008911876090232872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12396576851988690042896) (lf 9371972926716181774420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 6051225691885624573972) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 116553870114827) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 954857684774584364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644776148) (lf 1103500669920936016) (lf 16644776148) (lf 16644776148)) (node (lf 140204243271870) (lf 7674566193072293806102) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120407194837147) (lf 15033491552) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117039) (lf 1144039658134208564) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 1044923081459761160) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 909811793433018394) (lf 3326247) (lf 3326247))) (node (node (lf 106113677893777) (lf 10469572636) (lf 106113677893777) (lf 106113677893777)) (node (lf 113263053914246) (lf 126456722931776) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355080093924) (lf 5534689831825006821388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 8560081975002093977638) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155211) (lf 10469212167) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 1008922871206674472) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 1144040757645852758) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 6272631656766815633428) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 119852807700491) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 126455380754476) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 693635708220506120) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 16644137080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744817) (lf 1026932871938015290) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425509) (lf 909818389160312840) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 936849888300892192) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 981870486714236956) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593320968) (lf 14630469704) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 130857723052202) (lf 5903633720499123699724) (lf 130857723052202) (lf 130857723052202)) (node (lf 3457381) (lf 972868785286086694) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 972881985465417790) (lf 1204357)) (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 13690912844) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 828753600296828940) (lf 17114718439) (lf 17114718439))) (node (node (lf 647185) (lf 126452897726504) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 16643981352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 126459138850916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 891813891221798932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116558232961156) (lf 123154362794056) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577454231) (lf 589876) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451415) (lf 101165136265224) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 8264916049926136627228) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 15435874362) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 108863999754248) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 747687704405524516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 9060024331) (lf 127555697705054) (lf 2483101701)) (node (lf 1035923583015338118) (lf 139646432870440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1117009263874195540) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1044912086343991308) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1144008871808286764) (lf 16040468655) (lf 16040468655)) (node (lf 6510288981) (lf 1103500666028621846) (lf 6510288981) (lf 6510288981)) (node (lf 1941693) (lf 972858889681436692) (lf 1941693) (lf 1941693))) (node (node (lf 5972860937) (lf 123151745466379) (lf 5972860937) (lf 5972860937)) (node (lf 12684992669) (lf 704564) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 972862187813158920) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 7453223280784909303834) (lf 3440925) (lf 3440925))) (node (node (lf 4362346527) (lf 85767678803996) (lf 4362346527) (lf 4362346527)) (node (lf 1630279) (lf 1026926274868330560) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1044943972181000200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293521) (lf 7674737337554715590692) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 954848888546885639) (lf 1044946171204452426) (lf 1368199)) (node (lf 10994466657705893576714) (lf 116553870278696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 9372062998708729348180) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 7674539170375017906196) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 126452897726516) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 9371900847131911159852) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189259) (lf 693631310173929480) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 6125057705276382412822) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590655615114) (lf 15301640199) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287591070) (lf 17046683700) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892579) (lf 101166075904008) (lf 1892579) (lf 1892579)) (node (lf 3522857) (lf 6493992592248802672672) (lf 3522857) (lf 3522857))) (node (node (lf 864779649745649808) (lf 8265060165114212745244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852103) (lf 954875276826345544) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644907238) (lf 6124985642184786214924) (lf 16644907238) (lf 16644907238)) (node (lf 3539291) (lf 936849888703545382) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 1144000075715018763) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 119852807929896) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 8412724223781565628506) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7674584206371291693076) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 475147) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 112155286782004) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321749) (lf 792714901499052040) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 7453250300183650320406) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 85765799608348) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 1035944469373550650) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 1044926379994693640) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 8560145022098342395936) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 8265123215508996046876) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 15033172040) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693645) (lf 7305586270103599759372) (lf 7315693645) (lf 7315693645)) (node (lf 3162479) (lf 7969786166841337839658) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 936849889374634032) (lf 286725)) (node (lf 29139809902627) (lf 8412724189696705167388) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698537163) (lf 15435874376) (lf 14698537163) (lf 14698537163)) (node (lf 1941677) (lf 828747003226963980) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 9328607272) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 1008926169741606952) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509879316) (lf 126458467762266) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956300009) (lf 7674593213570546450452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3556941843) (lf 954868679756480523) (lf 3556941843) (lf 3556941843)) (node (lf 12416606359) (lf 125351036928052) (lf 12416606359) (lf 12416606359)) (node (lf 6241755165) (lf 936830091722391560) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 792716004097916950) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638229) (lf 981870486713860124) (lf 103914654638229) (lf 103914654638229)) (node (lf 7121298999747529801888) (lf 139646433148986) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616103) (lf 891806189405683720) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 7969930276531855818784) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1044943977549987910) (lf 1597575)) (node (lf 125355869642884) (lf 1008900880973791272) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062963875027697804) (lf 8412724216084984234060) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203773452495) (lf 7453277316283856453644) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 954857684640104492) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 139653412798566) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007707) (lf 7969849205141493235732) (lf 1007707) (lf 1007707))) (node (node (lf 10256777031044682629126) (lf 1008918475777507404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287171734) (lf 1008918473160097844) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 105785658223678075989245982) (lf 972859988789870600) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424537) (lf 972859989193064470) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 864776894657495068) (lf 4228112407) (lf 4228112407)) (node (lf 15369674947) (lf 12885491776) (lf 15369674947) (lf 15369674947)) (node (lf 135805726941383) (lf 127555697704968) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 85765396856839) (lf 7969930293024530235454) (lf 11074117765)) (node (lf 57727649128487) (lf 123151745237032) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 828744804740546580) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1144008871808172043) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 954857684640268332) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 1103509463061299236) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529086) (lf 7305604289999667413014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261056276323008520) (lf 1138774) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 69823216705567) (lf 1144034160575987764) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709555343520) (lf 792721498568917000) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227941) (lf 7453277323980437848090) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 864776896133988380) (lf 4362346513) (lf 4362346513)) (node (lf 56630687899719) (lf 119859653066816) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 114355518177288) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 972867685774458916) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899282953) (lf 85771235803164) (lf 4899282953) (lf 4899282953)) (node (lf 783720904639398026) (lf 981896874993221672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159329734800) (lf 1035951066443415638) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147495) (lf 828750302298767380) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 139647305891892) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 8412697176895033917484) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584816600607743361050) (lf 792710503452475400) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 15435874315) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 116553870278714) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 90166262005768) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 7969741125347505913888) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 9371864809538799108124) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1026937269984591944) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906463915) (lf 7305577262904345001996) (lf 15906463915) (lf 15906463915)) (node (lf 3408225) (lf 855775194974240806) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7674737344151785357360) (lf 548875)) (node (lf 55528894308389) (lf 8486529180390187106332) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162635) (lf 1144050653250650184) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 116557292929064) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 15033172008) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 125359358771296) (lf 14295916693) (lf 14295916693)) (node (lf 136905775456441) (lf 7969759133148945661972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704687637) (lf 1026926277485690944) (lf 5704687637) (lf 5704687637)) (node (lf 16577405095) (lf 105558888153140) (lf 16577405095) (lf 16577405095)) (node (lf 53332690034719) (lf 1071938082556772360) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 972878684648833046) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413228692) (lf 10469310492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933327044768) (lf 1026943867054456890) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777123) (lf 855780690384781320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 8560262115688654241824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1044946176573243466) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 105557411659816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 136353133035596) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 972878683977744396) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 94567328596012) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 11543150636) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 90167805509640) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 7969885233938512265236) (lf 893021) (lf 893021))) (node (node (lf 1543675913) (lf 116554004594699) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 1008922871206674484) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 738675003700232200) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 6272613645666841002010) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 1008892084880834588) (lf 10805829783) (lf 10805829783)) (node (lf 15369674885) (lf 112163071557696) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266394310) (lf 972881979022753800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 7969786163542802956324) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1351813) (lf 85765799510027) (lf 7969930297422576746566) (lf 1351813)) (node (lf 57727112224777) (lf 139646432919592) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 8486529211176512684116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 105562444922932) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 8043699245025388494892) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 1103500669249847366) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153061708850118846) (lf 6493974572352735019030) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85232590831888008332066826) (lf 14630469643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 1144037459110920244) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 936836688792256520) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 7453376403172240179226) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910173) (lf 9371810766343270563868) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768226848774) (lf 8486529200181396406336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 1071975465952673800) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408215) (lf 828759099599880230) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1144026463994478632) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 15301640278) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 720657310548230164) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 9328721978) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 125355869110316) (lf 3557187619) (lf 3557187619)) (node (lf 14698561690) (lf 909804095508938760) (lf 14698561690) (lf 14698561690)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 16643981319) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 954875276826345530) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426148) (lf 101166210138120) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309873) (lf 7969786161343779700768) (lf 3309873) (lf 3309873))) (node (node (lf 3422871587) (lf 8412670146501176623132) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 704584) (lf 57730333745161) (lf 57730333745161)) (node (lf 15235375275) (lf 666609716973174796) (lf 15235375275) (lf 15235375275)) (node (lf 3539297) (lf 8560181054193896308774) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7969930285327948841008) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432139) (lf 116561923440716) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740299874350) (lf 6493992581253686394892) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7527046280383705464964) (lf 123154362794024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1117018059967332392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 136354475212896) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956054201) (lf 7969786154746709934100) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 1144019866924613643) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013854871) (lf 116553870278708) (lf 12013854871) (lf 12013854871)) (node (lf 69825498701903) (lf 747680004065902600) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 7969849206241004863510) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1035953265466703930) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 96763331870728) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3441023) (lf 118759604600920) (lf 1089541)) (node (lf 11745419427) (lf 123151745187880) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 1026937269984608340) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 909804096851623948) (lf 1007667) (lf 1007667))) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 981879282807029804) (lf 11879702699) (lf 11879702699)) (node (lf 8120901719) (lf 1103463281961631756) (lf 8120901719) (lf 8120901719)) (node (lf 2105533) (lf 7969930269934786052116) (lf 2105533) (lf 2105533))) (node (node (lf 5972877321) (lf 14227767307) (lf 5972877321) (lf 5972877321)) (node (lf 11585104749883086422042) (lf 119852807929908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517664) (lf 891797393312530440) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326235) (lf 7674566195271317061658) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 1144000075715215388) (lf 12819095703) (lf 12819095703)) (node (lf 125358554235012) (lf 116561118134336) (lf 125358554235012) (lf 125358554235012)) (node (lf 9076870068535266164902) (lf 936857579513495560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 936849888569327652) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 85770967253020) (lf 8560262136579375169606) (lf 319495)) (node (lf 10920940892388331913224) (lf 1026926274868150312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12396644407632502292496) (lf 126458065109076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958565) (lf 6125012668180596998164) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 9060401204) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 8043735273822407524396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16644833497) (lf 1103509466550960216) (lf 16644833497) (lf 16644833497)) (node (lf 17249067257) (lf 7969714098252183502870) (lf 17249067257) (lf 17249067257))) (node (node (lf 120407060603027) (lf 15033171979) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 15435874356) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876195) (lf 747687700647411720) (lf 1876195) (lf 1876195)) (node (lf 3408169) (lf 8560199061995336056858) (lf 3408169) (lf 3408169))) (node (node (lf 123705863938193) (lf 7822338307344378200092) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457193447558) (lf 136352327729216) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093924) (lf 5682263784414951669772) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1269899) (lf 10469212171) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1026937269984591912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 16643981398) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 6493992585651732906004) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 125353654517818) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 136350985551916) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 720657306387382280) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 747680007824130070) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875768844) (lf 17046683659) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197744801) (lf 13690830906) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789605) (lf 936839987327189000) (lf 15369789605) (lf 15369789605)) (node (lf 3473717) (lf 972878685319921696) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 1008892084881113116) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1117012562409111624) (lf 1663051) (lf 1663051)) (node (lf 129757540335786) (lf 6051207673089068548108) (lf 129757540335786) (lf 129757540335786)) (node (lf 3506533) (lf 8560262118987189125158) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 909835988728627270) (lf 1335429)) (node (lf 125355869642914) (lf 94562832187432) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906513101) (lf 1144026463994560588) (lf 15906513101) (lf 15906513101)) (node (lf 16040911055) (lf 828755799320117260) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 126453166161960) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 17046683688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 936849887495585812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954848892909928580) (lf 1105992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096216887446) (lf 136347495497780) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364418639) (lf 855766396733407240) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 891795195900248086) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 16643981370) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 111063023042568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 94567060045835) (lf 1071984267011932264) (lf 1409392645)) (node (lf 26940786663461) (lf 112155286781992) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695919) (lf 1008900883591462956) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 936836691275677728) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753864851644) (lf 8560262109091584475156) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 5972959241) (lf 125353386082390) (lf 5972959241) (lf 5972959241)) (node (lf 105565801250972) (lf 139646433148980) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709622460577) (lf 84668703784968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 828753601236353050) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 1026906483658801180) (lf 4362346525) (lf 4362346525)) (node (lf 47833655337027) (lf 12885606464) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 1071965570347876360) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 7969885242734605287460) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 972891875030270032) (lf 1630343)) (node (lf 10994520702000933650442) (lf 5771952168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329751244) (lf 1026940568519524438) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007269) (lf 7969687075554907602964) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 126453166161972) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 1008900880974135340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 720652908340805640) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 6272631657866327261206) (lf 17249018049) (lf 17249018049))) (node (node (lf 981870491076804746) (lf 15301640203) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 918839882200645690) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 855774093314916360) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7969732118148251156512) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821505680) (lf 8412634117704157593628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874311) (lf 112155958018120) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907236) (lf 6272559594774731063308) (lf 16644907236) (lf 16644907236)) (node (lf 3211615) (lf 972878685722574886) (lf 3211615) (lf 3211615)))) (node (node (node (lf 42334217805837) (lf 1144000076588236828) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 123151745466408) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 123159932829786) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164312) (lf 7969732111551181389844) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 1138746) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 116553870164020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 101165002031112) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 828759098526138390) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 864776894657396764) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 14227767354) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676901) (lf 1071947978161569800) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 7674737335355692335136) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 8412697168098940895260) (lf 12013887651) (lf 12013887651)) (node (lf 13893214411) (lf 1117015860944044104) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613)) (node (lf 3244399) (lf 936849888971980842) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 972878686393663536) (lf 548869)) (node (lf 55528894275619) (lf 8486511165991677591580) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 1117019159478976584) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 7674539165976971395084) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 105562444922920) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 14630469672) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262711230484) (lf 136354072559706) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 141303956299993) (lf 8560036929110215540756) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 29139004465171) (lf 105562176667712) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819308711) (lf 475188) (lf 12819308711) (lf 12819308711)) (node (lf 53332690034775) (lf 972858889278226440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 855785094336987158) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638221) (lf 1008892084880736284) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 1026940568519524410) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273252903) (lf 909820588183601160) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 936836689732173856) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1071965575314260038) (lf 1204363)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 7969786150348663422988) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302673) (lf 136348770959400) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 94563771777068) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 9372063008604333998182) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 8560145015501272629268) (lf 1007675) (lf 1007675))) (node (node (lf 10671546515) (lf 13690830855) (lf 10671546515) (lf 10671546515)) (node (lf 1107989973884518550) (lf 13690830900) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1843297) (lf 82469680496648) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 8560262110191096102934) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 918820090991247388) (lf 6375596055) (lf 6375596055)) (node (lf 15369674957) (lf 1116998268757803072) (lf 15369674957) (lf 15369674957)) (node (lf 135805726941351) (lf 130854232637448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 7010555471708161441828) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155205) (lf 85770967089180) (lf 972881979425620030) (lf 1155205)) (node (lf 57727112241161) (lf 125351036928040) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 123159530176596) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7010438369321756573716) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1144008872681259052) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 94563771940908) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 134702523793446) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902398014) (lf 7969687076654419230742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 136348502523990) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 1026943867054456884) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140752589619360) (lf 101165807435784) (lf 140752589619360) (lf 140752589619360)) (node (lf 3309861) (lf 891813891624452122) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 8043645193033766928412) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883331) (lf 8412724209487914467392) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 1044949469739221000) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 8560262117887677497380) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605864921497911300) (lf 981870486713761803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 15033172054) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 119858310889516) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825607806998102042) (lf 101164465094664) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 7969732112650693017622) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1117019160485757030) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 5771952186) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418583777378) (lf 1044925280483049480) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3178801) (lf 747685505382268960) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 954848888681562140) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 14227767368) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283)) (node (lf 3440993) (lf 7674737338654227218470) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7969885249331675054128) (lf 286739)) (node (lf 55528894341157) (lf 125354795368476) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8043735291414593568844) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 828750301761896460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 116553870016523) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 1117015860944044072) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368533) (lf 9150612004428334268512) (lf 14564368533) (lf 14564368533)) (node (lf 136905775325369) (lf 828759098391920660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801187861) (lf 1035933476740448320) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405079) (lf 1026926274868150324) (lf 16577405079) (lf 16577405079)) (node (lf 53332690001999) (lf 693636807732150280) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 101165136855062) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228684) (lf 1144000075715117084) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 1035951066443415610) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643271) (lf 891809487940616200) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375425) (lf 1044923081460269088) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3359103) (lf 972891881070067792) (lf 1597587)) (node (lf 10847144904496058220550) (lf 4832264232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449747535) (lf 139651667968076) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1044936278015803404) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 864785695783780396) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 6510288983) (lf 16443179016) (lf 6510288983) (lf 6510288983)) (node (lf 1711434936395595868) (lf 891794096388620308) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5972877333) (lf 981901273039798283) (lf 5972877333) (lf 5972877333)) (node (lf 11585104751532957909034) (lf 1026937269984591924) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 747682203089190920) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 6493974574551758274586) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 1026906483658752028) (lf 12819112095) (lf 12819112095)) (node (lf 125358554316994) (lf 954868679890862144) (lf 125358554316994) (lf 125358554316994)) (node (lf 9076870068535266394278) (lf 104459913379848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 8560081973902582349860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 85771235573788) (lf 936857580453101638) (lf 1105927)) (node (lf 57727649128457) (lf 954868679756480552) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750363153) (lf 125358553464916) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 675621314274443284) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 9060286516) (lf 5435957257) (lf 5435957257)) (node (lf 35737416572945) (lf 112161729380396) (lf 35737416572945) (lf 35737416572945)) (node (lf 15034163412) (lf 134703462727750) (lf 15034163412) (lf 15034163412)) (node (lf 140754603131070) (lf 828750302432985110) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 85232590957989897477251082) (lf 14630871130) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 15301640244) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 972865486348091400) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 8560181047596826542106) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 981870486714122268) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 125357211287616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757367775272) (lf 127550328913928) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424599) (lf 7305703377987562766374) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 1026906483658555399) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 116554004594728) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 1144039658134208598) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 8560009907512451268628) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 116553870163979) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 14698496154) (lf 1044912086343319560) (lf 14698496154) (lf 14698496154)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 16644104312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389089) (lf 981896874993221690) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604257418583777316) (lf 855775192826560520) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3375413) (lf 8560081971703559094304) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098593321030) (lf 136347495612488) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 130857723248842) (lf 8559955859918876213260) (lf 130857723248842) (lf 130857723248842)) (node (lf 3391845) (lf 7969930279830390702118) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 972874282844225584) (lf 1106053)) (node (lf 125905692565667) (lf 139648446742556) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 9371900864724097204300) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 828752500785184780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980775231620) (lf 123151745089547) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1144039658134208552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 139653010145376) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 8560081965106489327636) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 9060401224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819161239) (lf 5771952180) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701855) (lf 765694402843820040) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 7453376400973216923670) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 7822194192156302082076) (lf 2214846491) (lf 2214846491)) (node (lf 1728707) (lf 15301640250) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 1044931877552914440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 7674593222366639472676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3506559) (lf 1044953873154637912) (lf 872488965)) (node (lf 15503515811) (lf 426024) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 1035944469373567060) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7969930265536739541004) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 94567060389932) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 11543199788) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 936825696562053132) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 936830092662407188) (lf 2007277) (lf 2007277))) (node (node (lf 2214764553) (lf 1144030862041055243) (lf 2214764553) (lf 2214764553)) (node (lf 12953559213) (lf 123151745466420) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738332016672) (lf 909811792090447880) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375389) (lf 7969714100451206758426) (lf 3375389) (lf 3375389))) (node (node (lf 855771900802187414) (lf 918820090991296540) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026937276964814980) (lf 9150539929242110165056) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 9076870067985174806694) (lf 972886377069330440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 972878685588357156) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 85771235688476) (lf 1044943972181196870) (lf 581639)) (node (lf 1400875) (lf 12885426216) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 136353669906516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 828747003763834900) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132547092496) (lf 8412670155297269645356) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 136354476007636) (lf 666609712007053320) (lf 136354476007636) (lf 136354476007636)) (node (lf 17249067233) (lf 720658410059857942) (lf 17249067233) (lf 17249067233))) (node (node (lf 711654513434574986) (lf 1144037459110920203) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17114325167) (lf 1144040757645852724) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 765702099425329160) (lf 15369789635) (lf 15369789635)) (node (lf 3424553) (lf 8560262112390119358490) (lf 3424553) (lf 3424553))) (node (node (lf 123708011454621) (lf 918820091662532636) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250566) (lf 139650862661696) (lf 126457663250566) (lf 126457663250566)) (node (lf 15638249700) (lf 5903624713299868942348) (lf 15638249700) (lf 15638249700)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1400971) (lf 10470121500) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 14227767336) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 17046683734) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 828752501322055700) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 126453166161978) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 738671705165299720) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 6494019608349008805910) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 774704900767809564) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 116554004594746) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 972868784883023880) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 101165807943712) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 1026906483659030556) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1026943867054456904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857051963562) (lf 6272568601973985820684) (lf 130857051963562) (lf 130857051963562)) (node (lf 3539301) (lf 1044926379995152422) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 936857586492899398) (lf 1597573)) (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027432077) (lf 8265123241897275113548) (lf 14027432077) (lf 14027432077)) (node (lf 16040911023) (lf 7453250294686092181516) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1105960) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1144050653250650152) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 136354743648356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9187586568371679461560) (lf 972878684514615316) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 116558702747780) (lf 1138760) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107989974287270054) (lf 954875276826345524) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364418591) (lf 891795194289242120) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 8560181045397803286550) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 17046683706) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 114361557975048) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 6494019616045590200356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 112159246352395) (lf 7674737351848366751806) (lf 2483134469)) (node (lf 22542605918217) (lf 116553870164008) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 6051207677487115059220) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 11543085063) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 936836691678330912) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 1044916484390502420) (lf 2089087) (lf 2089087))) (node (node (lf 1261056276323024916) (lf 126452897726550) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1564735) (lf 1008926169741606964) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 1044919782924828680) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 10469457948) (lf 6509830173) (lf 6509830173)) (node (lf 56629748359235) (lf 1116998268757917760) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 936859778536783880) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 8560181053094384680996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899020805) (lf 954848888546885643) (lf 8560262142076933308496) (lf 4899020805)) (node (lf 96218878664867) (lf 589864) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322190992) (lf 14630469718) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 6051252713483388846100) (lf 2007253) (lf 2007253))) (node (node (lf 14027071633) (lf 425995) (lf 14027071633) (lf 14027071633)) (node (lf 105564995961004) (lf 1026915279752052780) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 738667307118723080) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248821441) (lf 6493992586751244533782) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 15301959780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 12885426234) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 891802890870751240) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 8560027928508030550048) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 8486421093999130017820) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453641) (lf 1008918473160097864) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960227) (lf 6493920523659648335884) (lf 16040960227) (lf 16040960227)) (node (lf 3277151) (lf 101166210596902) (lf 3277151) (lf 3277151)))) (node (node (node (lf 80999653353768227677749252) (lf 94567060045864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 125351037157416) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308438262711230546) (lf 9150593986731289870426) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1693419988264583272) (lf 6494001592850987663380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 139647305891898) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 5771837492) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321693) (lf 855765297221763080) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 85766739132444) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 1144030862041055290) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 792726996127137800) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7969885240535582031904) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 8486484144393913319452) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 1144037459110920264) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 7674521151578461880332) (lf 7315497005) (lf 7315497005)) (node (lf 3260783) (lf 972878685991010346) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 1044936280431722544) (lf 155659)) (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 16643981384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7969687071156861091852) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 9060286504) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1144034160575987752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 139652607492186) (lf 14564368595) (lf 14564368595)) (node (lf 141303956299961) (lf 6494019607249497178132) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3557007381) (lf 981890277923356683) (lf 3557007381) (lf 3557007381)) (node (lf 12819308695) (lf 139646432919604) (lf 12819308695) (lf 12819308695)) (node (lf 53332690034767) (lf 81370168852488) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 1026906483658653724) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 14630469690) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365607) (lf 1044928579017981960) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 8560226086891635212320) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3473789) (lf 936859785516154954) (lf 1335435)) (node (lf 56628003282983) (lf 1116987273641295912) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 125358016593996) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 909828289194442764) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 139647305891880) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 981879282806980652) (lf 3154468903) (lf 3154468903)) (node (lf 5973401685) (lf 139654620758136) (lf 5973401685) (lf 5973401685)) (node (lf 1007725) (lf 7453376399873705295892) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 13691314252) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 1144026463994478644) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 1044917583901540360) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522841) (lf 1044917583902130198) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 954848888547082268) (lf 6375858207) (lf 6375858207)) (node (lf 14295867525) (lf 7822338327135587500096) (lf 14295867525) (lf 14295867525)) (node (lf 131407143297191) (lf 891817184522125320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 7305703376888051138596) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 1044939574134685758) (lf 11074183301)) (node (lf 26940786647049) (lf 475176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7305586274501646270484) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 9328607284) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 11543314476) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 1103509463195516966) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 6051252714582900473878) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 139646433148939) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719620923834398) (lf 1035951066443415604) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140752589553824) (lf 891800691847462920) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 8412580074508629049372) (lf 6510092321) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 123158187999296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 118753564753928) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 1044925280483524644) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 981870490002604060) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 13690830888) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1117015860944044118) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 7674566191972782178324) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 105562444922938) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 855760899175186440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 8560027923010472411158) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 589882) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280612) (lf 765703198936973320) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 8560036935707285307424) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1144030862041055304) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251)) (node (lf 3490145) (lf 7969885243834116915238) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 891809489551409200) (lf 548883)) (node (lf 55528894275589) (lf 9371972895929856196636) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928551710733) (lf 8265096220299510841420) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 7674566187574735667212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 9060401192) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1144037459110920232) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109332) (lf 9371972933313251541088) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956185305) (lf 7305703368091958116372) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 117108525670547) (lf 12886007872) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259559) (lf 12885426228) (lf 12819259559) (lf 12819259559)) (node (lf 69825498701911) (lf 720658405899026440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 1044936278686892054) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 774704901304713244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 15033172026) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 936845484885409800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 6494001601647080685604) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3383707) (lf 114361558089808) (lf 1597603)) (node (lf 10847144907794660253702) (lf 116553870114856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 981901273039814740) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 7453376395475658784780) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 94567328710700) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1144008871808237612) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 134703462531080) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105589) (lf 8560181044298291658772) (lf 2105589) (lf 2105589))) (node (node (lf 2214780937) (lf 1035944471588290644) (lf 2214780937) (lf 2214780937)) (node (lf 11585104751532957909018) (lf 14227767348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 765696601867108360) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 828750302701420570) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 1035913683047710748) (lf 10671579287) (lf 10671579287)) (node (lf 116561924341892) (lf 8043735284817523802176) (lf 116561924341892) (lf 116561924341892)) (node (lf 8781695141208057757862) (lf 1044939574134423560) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342667) (lf 855785095276511268) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 8560226107782356140102) (lf 73735)) (node (lf 10920940892388331929636) (lf 981890277923356712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1108019663920054450) (lf 8559964871516177481748) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288604689) (lf 116557292929076) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 9371864818334892130348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 1103509465343000646) (lf 136354476007636) (lf 136354476007636)) (node (lf 140754603065534) (lf 7305631311597431685142) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 1117018059967332404) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 87967238717448) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 7969903251635556663322) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454623) (lf 1008892084880998428) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486173379) (lf 9371972915721065496640) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 1071984262045827080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 7969786164642314584102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 1026906486007955484) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 981901273039798312) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 15435874390) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 6125057704176870785044) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 5771837451) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 9371972904725949218860) (lf 3959840803) (lf 3959840803)) (node (lf 120410617757850) (lf 675621309442588680) (lf 120410617757850) (lf 120410617757850)) (node (lf 3449251) (lf 7674593214670058078230) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 16643981323) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691323553) (lf 1008918473160097850) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241507) (lf 891803990382395400) (lf 15638241507) (lf 15638241507)) (node (lf 3391797) (lf 891813892027105312) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 9371900838335818137628) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123534344) (lf 1035947767908483144) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 130857723248810) (lf 8781316788803793485836) (lf 130857723248810) (lf 130857723248810)) (node (lf 3424613) (lf 8560226090190170095654) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 8560262124484747264048) (lf 1138821)) (node (lf 125905692565637) (lf 94561892663336) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480331) (lf 1008918473160179788) (lf 15906480331) (lf 15906480331)) (node (lf 13503584176538181550126) (lf 7969732107153134878732) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 125353654517800) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 15435874344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 9372063005305799114848) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 855785094202769428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116558702747794) (lf 119855827861576) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577454247) (lf 123151745351732) (lf 16577454247) (lf 16577454247)) (node (lf 52232909938767) (lf 792716001010696200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 8043555121041219354652) (lf 2214846487) (lf 2214846487)) (node (lf 1859779) (lf 1144039658134208570) (lf 1859779) (lf 1859779)) (node (lf 135805324288199) (lf 104465953177608) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1071975470918910040) (lf 1409359877)) (node (lf 15503581351) (lf 136347495333928) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 14227783764) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 972854491634925580) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 94563771711499) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 1103490770423824406) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 8560226080294565445652) (lf 2007229) (lf 2007229))) (node (node (lf 5972959253) (lf 123154362794070) (lf 5972959253) (lf 5972959253)) (node (lf 12953559197) (lf 125351037157428) (lf 12953559197) (lf 12953559197)) (node (lf 12986944727638820388896) (lf 936833390257324040) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391773) (lf 6493992588950267789338) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 954848888547131420) (lf 1318945) (lf 1318945)) (node (lf 125358554316932) (lf 981890277923536960) (lf 125358554316932) (lf 125358554316932)) (node (lf 1908841) (lf 108857959956488) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 1044936279626416164) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 918820094950866972) (lf 8560262138778398425162) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1116998268757737512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 139652204838996) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 7305604288900155785236) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 125353654517812) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 675616911396012040) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 8560009908611962896406) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043492070650799079562) (lf 1035953267949748324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 16643981364) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 792723697592205320) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 6125057710773940551712) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454609) (lf 8043699236229295472668) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 9372062987713613070400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 6051198665889813790732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 909828290939273254) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1663115) (lf 1116978478555529244) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 1144030862041055272) (lf 103915728511147) (lf 103915728511147)) (node (lf 981901281160872082) (lf 1144050653250650198) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023655) (lf 7305649324896429572116) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 475143) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 105557411708980) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869853) (lf 747678904554258440) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7305676347593705472022) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 85765396955164) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 1026937269984591930) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132901) (lf 91265773649928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 1044936279357980704) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 1144000075715493916) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 1035951066443415624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 828759099868315690) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 972886383511928902) (lf 1204359)) (node (lf 125355399856260) (lf 94563771711528) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 8412697194487219961932) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 7969759128750899150860) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590002182) (lf 327691) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 864785690750517292) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 139653278580836) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 1044936278552674324) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 139647037456456) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270038) (lf 112155958018100) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 105784551419033653416149022) (lf 909809593067159560) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 7969930271034297679894) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 14295867587) (lf 1144050653250650170) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 118759604551688) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 828755800930730020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 7969885257028256448574) (lf 2483200005)) (node (lf 57727112241189) (lf 5771837480) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 6124994653782087483412) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 11543085067) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 972865488697360416) (lf 8120901717) (lf 8120901717)) (node (lf 69826438225983) (lf 5903651740395191353366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275651919880) (lf 1106006) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356244527) (lf 1026940568519524404) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345375905) (lf 738678302235164680) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178789) (lf 828755800259641370) (lf 3178789) (lf 3178789))) (node (node (lf 53328528777233) (lf 7527136358968959959068) (lf 53328528777233) (lf 53328528777233)) (node (lf 47834058006599) (lf 8265123235300205346880) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1044946171204288520) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 7969930278730879074340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2751602697) (lf 85770967367708) (lf 1044949469739335760) (lf 2751602697)) (node (lf 11745468587) (lf 136347495497768) (lf 11745468587) (lf 11745468587)) (node (lf 114912791199888) (lf 1144034160575987798) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023543) (lf 6125039689778361270292) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 1138740) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 11543429164) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961242) (lf 747674506507681800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1157564758855778496) (lf 828752501456273430) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 1116998268757737530) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 936838887815544840) (lf 1859779) (lf 1859779)) (node (lf 3309867) (lf 6494001599448057430048) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453079184) (lf 112160655638556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57730333745223) (lf 13690830920) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960203) (lf 828743704692031500) (lf 16040960203) (lf 16040960203)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 94567328481320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 704552) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 125358956118106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 105562176553024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 119852807700532) (lf 12819308723) (lf 12819308723)) (node (lf 6241820749) (lf 891794094777597960) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 918820090991149084) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695649) (lf 125351037157434) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 101166478606344) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 891800693458386976) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 15301640264) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 7969669056758351577100) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 855785096081817648) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p35081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x267404051d385720b8a8e8c3dd08a1473e13282d0a1ff03640c8470b813e43fc38551cd81c646a28e5c7990de94726027806f0dda46d28e3c0590b360f52389c09f0e261f7c40086bf0c29448615391208f5b20743d651c580ea0acc05e51c3809e027c385881b0dea019400191a2a383036c0ed51bf80b20ad405e515f833e01ac8af51bd815202ec16f51bb806a02028dcc0a905c546d6213804f071e46d28dbc04f236b0f741e4470f8e1e027a8d9c99d00f91c3e38786f900c91c5638a809ea363202c37351af891a13328d6c48d09a91e76027879ca357027c38887ff0f0e0d228d4c497226d469e385809ea34b0cac1a451a3844608aa404c823101218ea3a7c33d06491c1e383874ea34314ec23047698df21da28cfc35d05a5467635f8346a3371ffc3c351298026027c89486e48ebf1f7c3af519980ae049c0d9831ca32f0e9410d51958176118284cc52d085642628c7c05701da463a8c9c1ef052d464602b918f8356049a3d1c78b0f4546361b582e2933b267404f518b808609fc8c4c1ef04311c36386809ea2570cac04f912b0291426604f845521321c2a8c3d16d06c9461606b82daa307012c10c51818df21c0a12bc32b04ad45fe278846b0a0a137a8bec505191d45ee15b8358a2eb02dc8ba51638ca2458a876c2cb06c91d568768754a2f30d041af517790621dee411877aa2eb029417151738af2087a8b8c0db05c51c263dd878b0e110f4602d843d07220f42383c7df0e0d45be15a82e2a2db20443c846eb8dd61eea8b5c67d22d31ab440788231041459e3b98757900a1d5a378c6f10f8945962318532a2c7198433e47d390461f4a408c813102143de389809e8f9f1f3c3f488348f7f208c3df50bf8cae0ba417c475b8eb642fc1674779a1ee1de2362c6690a1e1b128b0c2e905ed446e06a911a905b20bc4169102a2bf03ac89b515d887e02f28a8c65705d245428adc5790439456612c875d813e44a43ae515783d21624118515590161d2a37cc80b0df1454e1ad82d2a26f014404f91370245454617b90e9065d453e4178778a29b037429d81dea297195c17b91010cf91d9e3ae876705a11c0640e8700a293447416851478de61b12374c09f0e1e1ba43a5822ea27f01b402981e9227e09643a49145903a1d7289ac1d50719282e029913e935f06540b1809f00fe2676385881b0dfd1d1e4ce89af041a282a376c7a30dd7027c37687148dc71d1c3a786e30dd61bd43d09134a2871c3c04f479d813e1c2c38786e30dd21bd43ce9135a26a01928a0c80b0f3944fe0f4822aa27b0e3c24b83cca27701f416787010ecf20743b3513980ee10ec05e471b90161c6a89bc71b10161c3a3b5c6eb0ed544d600283c8a23701c40c0911a8e2f206c38b513384162aaa397c7ff0e5d44c61058c60a25f027c38786e90e9608a2893d1270e8d44b640d87468e572074395479990361e62895c72b22532074386474d86de0d620acc07302b11c7638e87ff0e99449e40d86f4a24b1bac3a75123856e035c16f42238e9e027c37587128437086c00d822282bb01cc0ae512183d208a20aec0f502b9447e167911d813e1d9440d870aa23701040475119891a046288bc66515c1445633086c3222741c433d511180b60e441e9510f803a00bc10c46f3905a1bcc40fc81f0d594436039815ca0e71984839510b81720d62874d0e90ef107de0fb81f90c9d1bc63788816a213197435d510789fa06f42995105828e05b2881c66121dd436e86d8778a203203c3b7c8230edd1bbe40886ef0f220d7a87fc6e321fb1ecc22850fb8ce2196436d83270d3543e68558030a1ef1bcc3c650f583de010c10e50f3838e0d82878c1c106c143be35086c48ee31dc41b090ed8dde1e42875c82d21d320bc3b650e785f242b635690ad0ee119fe328867e8e731ce43e0c8130f811f463e8882f0e69439633686caa1c71dd40a187258de21c92870c4b11b69437e3eb87e90efd437641787d0a1b720bc40650d983aa15223e4c82f0f91435e39c90d590261dc2869c2bd04c54346321863f09921b6434b47e58a62118e40888130fc9116e22d80a908c5433e3698698a19b1954251846708f9432e00c802d075d43260f7827d04c542561cc9094a18f03b408950c59732170452350c3a18637041ed8db48d3f1b6434f50c387ca37141ef8db2a183044c015821ea17f206c3b250bd8dae42ee19a86baa17302a405c81da87cb0f941ec8db8a16f016c1e850b58f3e42ce3ff871c8b2f16342cb864ea16302bc05a8030a15f1ab43f790ad90262092855c1f103e6193a854c05b08820f42853c69509a94296079847683c319bc34e41dd83c202940ee50a38cb21a7a850c6590cda1a6a84fc37901b60b8284ec0db21370dec171509990361eca84bc2b90c49425603b8441080d424e29f86baa12301dc1c984130876101a847c6ad06be2084411878ea11b1824320908b86721aea844c641210f0cdc35d508589ba1ab43e8882f103d420e0fa8262a103194433e856720ff203c3f6c8230fd941f63568761100a209a83dc64120f3182435d507789e2137a83ac6510cc21a842d885b50b6e182c839c67d0d8641c6406906f905e20b2835d06b188a41b62528c64a0d712ac25b8c36a0d319442e584c10d01419e23784710061419627886a30a0a11ac26e467b8ca219ea831c3c307d9) (ReplayFast.packedGroup 6 0x4a963df87ed0aca18d423e44e58a321392951c34106614a8628784ab0a654a7e3be90d5217d4a762a985eca53707541c3529987fe13a294bc7bf0a1e4a563f18530a527155c01844e18a121382948c6610cfd4a3e15e8358a51b196c8f25289a5120be2945c5570aaa00c2938c4fd24e14a26316867ea50f12dc23e528588da13a2933c4f324cd4a0e8b68360a503074c0e680bca4ff04340b8527d894a49ca93dd14f0e6949e635686270cfd49de8b4867aa4eb0ba41995273a2d219fa938c06b00d249be0e0816ea4db45fc93487d4a4d706dc1c35269902219fa933c46909c5499602987a1228244948a180090455498e03784330fd1498603880d50179497e00c8218a4bb0114048525b808e087a92cc7010f35472e1e491cb00c942d60288497105242d4091525782ce01f292ac65b043d494e2ac85ec868b1d2c1a252518b021842927c2b705bd49362bc83b0a49703bc0d4817502a9483e2ff920ea49305540ac80fd09d1491e16f80bb08bd491684981dca48706ac1b781dea3c7037c16f45a38ac2478a2cec59d0b46193a920d11b03020104145811d0cba0de21cec39d0736193a895c06d055244aa1a3c06d05520cac1a3523f856e0dac91c4381a3460eba1bcc38106f21aea91ec43d07ad48ee23484dca24f449c114523981be0b8a91bc057036602f291ac02b022548ce1ba86baa4631eec22a522f8c0217ca916d155045148ae15c82daa4530ae416f471180ae1c42913c0b703b148961b79223856e45c2910c1ad03b1487e06d845ea43b0cac0cf8148a4370dac15b82e2a433189490bc5590be548563018298a427468c1d9521186320c44327520f8aa617ca906c2e90659482e1d9860508454826017821ea40f1e3c1af52058af20a3e34a85da851b0a3c14686baa4070e4485b5201844247fe01783b0a3fb1a5426851fb892e048a8fcc2c50c4947de3ef8612a3eb008410c51f3a15608828f8c6f900c947be22283d4852b111405e4291852a1ae414851ed808603541468185011d47ae30086baa3af42bc2b551d58af20eca8e8c5790435472606c841d012546ee1c883b2a36f1d7c12c475b80da099c0f3875a8ecf0a7c3b351a78d5a1e541b051a3872e0e54327519f80860a3c2108092a2bf06843f450a18da642828abc29f04ce1d9e0f3876704b1454641287e70a6144ee150823b018a00f4137913aa28f037422e513f81da049a191d1450f050c6e18d864706451d6e14f875aa27701a489d513d80d2475288ac05323451ba602986e8a1871a848a349af818626ba860c0d323a141de21791c88dc70154371425780da095a839c2a3233d20be156915e905701548ab4829886244f2413c6a120e5208e2db90c29043011c860481d80b6475a40dc429236d204e03491ba90170a9c89f48058d4a4542401c04704312006350911487cb0f9c1f24065809e0192272c6a309c9138635184e089bb1a8c26e45698ca615a22b5c6530ad5052603581488453014c114408180d2020212cc06d04b1052e035814a829f01ac0a743c980aa0f2203ec06900f90fde03783f6878f01541e343cd80aa0f321e5c05507950536035814c845b014c116423180a608c2115c053045508be029822e8247014409143f580de0fd203fc06900fd0bee32b82fa85f3195c17c42fd8cae0bf2240c6550901121632a848489071954241447f8caa11fa17bc65705ed096e036825a87f301bc1fc467d8ca219f2360c6a10d810cb6352832c89c71a8c27144df8d46137a3ffc6a320ed0cce352833286631a94198432f8d4a0cba340c6510d0111f632a847c8d871a84361456d8ca615b22b2c6530ac9159e32985668f9b204c3e6472390261c8a3f7c8130fdd1fe641188208e6f208c39b40139016004a3a1c80b0e851fa640d91a68dc3206c37047ab90361fe23cbc81b0f551e563cb87948f031e5c3c047778f2e1dda3acc7970eb11cf63cb873c8e4f1e5c39347e78fd21f9a3ebc7e90fad1f163f487c48f631fa43d847a98fd21ea239dc7e90e751e9e40287a68fe320143f8463b905e18ea3c5c78b10051eee3c587ba8fbf1f7c40047f78fbe1fda3a2c7df0e891f763ff87dc8dcb20743724741903a1d02356c82b0d59209641486ac904320843564807904e1ab2373c8250d5918ee403863a80271b9c00946e58dca004a370c6e1002544860299120a3d310f48e351618cae45828bfc6a322fd1b1635086c4a1a701d486950cf8cb2433a34fc6590d3d078632c81e0a19301d4864440780ee101a04ac0710129024e03880928afb196c2be423980b208e2131c07504c5420e03a90828d2f196434b448f8cba123a048c0710121023e038808e824f015c09346998cb21a6234ec6590d391a6e32c869a82af01cc0ab415580e605520adc07302b50f4e02d83d287ab016c1ea50a9873242a28f3c6d50d751d6e3ad8258a3cb181435d51e38abe00c28f0c41d08bd1d864028760a3bf0dfc35d8605043947763048292a0f31b7419a9078a35714ec0ee45178a32145c8d543d780b60f5a3c4c69509a51e1606e845e8e971f7c3c4438b8e96202c3c2438387161acc1c147af8f161eba394c81b0e51476e03480c504de00f403e478781ae0b8a3aec0ef00611c460d580bc868f1d7412d409f813e1c443ff8787068d4766388809ea3af037c21e80bca363004c8d88702a3ab)) (q (ReplayFast.packedGroup 6 0x3e22487cf0d1de643ec05880a303be4ffc05880a303be35344a881c7121d500602d8dc707ba41429ffc05b00ae0f7478c93fd825e3df29fdc46708f93b6624a8ed8a7f3016c02c8d6f1f273e4c1238fcca7ef016c02c83d907ce35ba9fac23b047a36429f9d34705ed4fc63b482d0a7df090444e53ed848204e47394fe99a2e04b467c4f6380b2015c6ba8ef1025e3d8a786cf0d126e130c48a4f0d895a12c448c4ef39e1a0c9c7798fe900ae3c8c49f93e70162028c0ef812f1f114fae91c90149fd33bcc49f8fe927d64f9c02b80b10146077c09d8ed4a7d70c9c7864fe99e1a0c9c02d893f092a413477993e7113a016402d8fe9016609049f4d239201d4f9e02d80571b8e349424a8db69e1b3bcc819805b2042015c78693e5892a24fa9f1cd9f026234629efd3dd27be33ec02b93e1825234629efc0571a8a4f769ee812f026a390a9eece6302563b32443c05b1cca39b49dd8886a7b708c438e8122a7b334840948d02a74f007c00a81189ecb04ac7844ef38162028c9d38ef31e4f0c9c0ef4ef3a74e1a5477993a51b853bce02c80571eca3c9c7794f6580b63d929ebc0b10146077c19b81da9ecb04bc7b28f8d1efe221e1f188869cd704ac0978e6aa7ab015c69293d51a9d3c9e02d80571e4e3c6c1f18245110d4f560948d06a7a715642d853d180b640829e7c35f279b1e5441b53cb847636529e4c60904414b1619c92c4a78f1dbc17c53c59232071c47f53c3825e04d472453c19a82090c6a153bf8166028c17153bd848a09347af4f6580b23d946a782451f194eee02c8e6d1cbe09146794e959d2a33e41228e7ca7734cc485f4f959f2a09146af53b79ab208ec6c453b5848208f47d153b3847a37129d8c05b00b24ebe2a885b0a75b016c6cc824120014eae00a8021043d4ea62c48d8ca74f40bc9d2c0b5014611829d1c05900ae0d3c18d53a182164afa9cfc5e90bd616aa9cec2a122294e6e371822aa73306bc093539783ca47c6157822a8f6f113c8f887b6a72b11141eb4f6d9eda09047b35393817202a40ef53918ab216aa9c7c2bb04f60b7a9c6c41927170e4c203538981ce05940a55387833a03ac091538580a2069487b538381e2006c0895381814602841c9804900614dfe1538230a5074a0c34041d783ae11642a3537d867206340c880ef2219197e331866518de1b5432f86190d914dee9408546a6f31b5436648cf919e041c08589ea919f26b40848b2c90b7233c422810b10b5233e0848107119d4dde02c8239004e02f23e8c80f0fda15920b7c7d102dd4ad633986c8a1771b7485d47c38ce2175434b456b8f86120431a86390ad64d1c17c47c38f861f1c3f8877725694dd631b82faa66b18ac3169334a65319d41a79328a6e711b429d84eb24964a9a15ec1ad05794dc6330867aa193154c90790c90bd94ab62be804b25594dbe35883fb08454db6278850909b90a5e19c8609011a0a5a9b5c0450129485e03b8075242d4d0e32b9342a6d319bc9b3c6db0d314d9637390d505ed482e03b80710052005c90553638a02042499b536184de386a9afc2090ad94d7615387e8a6b74b74299535980ee01d490793578052005c1d953558f8a11f29a9c60b0d8539567318e5502c6377a9a8c80f0ede42fa9a7c2f9269b1ddc40c867ea69701c403a82970522181c99053498ace4d1e3f88772a67f0cdc0388073267d4d1672e81631bad4d0e856916091af203c44bc76f22c122064408207041a225a440c8810412235a9a0c07700e613b299fc1d503194ce60388025002e01cc99c533d89724cee234847ea67304640c7532d80ee01cc996533788ce129c23f533588fe4cce17c93318eee1f1a997c07100e60632996c46d09dd4cae00b802704314ca636b86cca64f162c3275255866a01c400b8075004e42f492a8298a64b201c3f88564a6470a5c05680a105c54c8600b8027043d4c7e35287f8a63b171c450531b88c2108a98cc2e921cd38160b381611c094c5e05680a105bd4c56955847c9c2305947085313857607d411c5311856a4c1a987c04501251abe357930d83f607f4327530b8fa61f8c299530980da0a7c87b530783da08e2958d2b106720242370c05303ca1b82982c0db26070dec16d5301849a3f7a97fc2ad034e450a97ec0c5019e336a297c52b0a5e370a97dc23d03ca084297cc6670d854bde06d92f5835a02f2979c4170d754bc62759090a5df0dec16e52ed887a117a975c2b304ea4ba60f78262a0130dec1b69008878b03ac0ce80510e1a450c89b86e522aa0f14118482d905a2032973c04b24254b966f481331ba14b8e2fa8601080d4b8606e80d51bcd4b7e0238118a5bb1f9c41242bd80ea0af405e52db8c0217ba96cc0e501d6374a96bc0fb221945ce0259172a5ab012c01852d38daa1b22968c55b259f19dc32752cd853e079c1338258a59710dc2c083c8873311041cc52c989f214c43f187bf09090b9614580d701250b7617280a705b94b1e86a8790a58b02340c852c396ae28d42e38b4ca4d70cf493552c18a9a159a95fc467094211fa95ec50f0d8a4aee29992b98fce20d208ec6db0d75045e08e8019022d432615f90c8a56f1324953439987320f5a95ac2fb076f18dc2b543ad875a00741db52b38826116a958c0d901254abe0228419255b0e4c1d752ab8f8a2092954c50909e214ca953c46d091d) (q (ReplayFast.packedGroup 6 0x14d47f393e70a7e33341ee83e119a224c4816909d0a9124c69e2853f0166028c00f80151e461aeca0e893105c1334644985351fce4f9c66683e119a250ac1f180571c6a3e2c7b1c12f1e4938d644985351fce4f9c66683e119a2016402b80211c6a3c04778940b04823b94a0e93b71bfe09bc43e4e3591263f9c9f38ccd07c250ac71a812f1ed538d64498fe727ce33341f0942b1c6a3d8a7f8d3470ad938d69f793e699a34f1429f8cd11e461aea668c3e107c60f7402c8057009a008c00a802120ba3fb46688f1f20261aeca0580cb048215d47df83b10072102430484211c6a09bca1783c0999b224c29a8fe7199a4f9a505c2a714153c8e05a80a327ed38de163824127f1333629f80b50146016c8288ccd07ce41342a2942b283114fe059805b0dba14fc71b93e900b64efc80583e7201938de36e80b307ba0f849f5905a8a7f02d4051805900ae013401080cb28620f741f183e11fe2090482d8f2320c2502c29f845f1f863e24204841d0072065c1e08e36a86350c402d813320a150c602d80571e354f9e7f393e6a85f048445a542d905a458aa15c01f002a060c089542980b636646cf83d91b39509e0988d44a84b09bc8a443c18542079413783c0a76f028c00a93b6878344f404083c10e064554115542386ea48e2a10c23b2739507e3368696a83702cc010826504c6506c66e826719c1507600f80150672044aa0dc26904de35529f3d3e7127d506635d93f78836117a9a6c01f002a197408c533b89e64cea7f3cfb911253f969a690be9f77008c00a83b30c0a0eba7dcc01f002a446229ac53512a13af619c88ba9d6b02c4051805b03b6077c0af818106b644ec7184ead8c5a0be2735c05b00b23f9c9fb8fe49c9b3eec1f38fb89a0f341c1f383e920a5341e82583eb209d224e02d8ead1a0e0f8c75e8d070a6a39349d283dd11264eac73c489380b23a0c11e88929c9b341c1f083dd00ae3ae475a8e4d0a7639aaa0bc05919ee02cc05182ad054233f48c68cf8a82b1624157914322820f340079136a82734141ec8d02a823118468145358a4a14d2498c337022514d642989310a6925964b285cb113114d642988410a6a02d4051846109a637029e5c5510af946b69e58d78935f1ea440b489d8166028c2ed860705bd2226150804d225d16ce03589ae8a6b227444485b7108246b41f085b30d02205c3f38535016a028c02b8461281f04bc78f45b3a35a0f8444485b31082214c05a80a300b200842308fed28163efc11e88a2a81715e492d51ad90a624c442080b50146016ca0748898b66210405a80a300b62224a0583eb235a503e230904aa35b214c8d6540b90a624c402d8853280f134c829488987c20f8c2d9884110a602d405191ad08c241722d9c841016a028c44485b307c650062308eb691171dbc17e45b3908202d4051805b111516be2d986430b5d222642080b50146016c444888b88c23aa2444c84107c24e94445888910a6176a9efc0b10146077a444c0591d0616dc42983a50af239e411e88a311121a0427d87e491170f849d280591d06475473c823d11154f1601180150cba196c1d952c99e1604bc7b951d5804600548ea488ba592222a9dbc187011d4eae2bc93aa908321041f3885309a650029d6c6390c5a1262493c65b0d76181449353518aea1aea881c05b00ae3b3c0958e649de71984360496d87fe17b2420c853108224c626084a91289210602d8841113a36d2420c85307b20f6c4b68681101e1efc420893109f2433449f48419082214c22589271a530e942ed484190a60f6c1ec844b124e0f7405880a31b4637249d191ad1a1234a4094935f03be0dfc30088409a530f6c1ec83dd1b92214c2654cf18682440a487c6450c9a0c9247fc0b1003e4432474c80f10ef1dbc17b486f8416458242bd3510d01210632e86bb0162028c00f801506ee0cd419b808f02aa2104422c84519e633540b18cf0908b211466d81651a5121160b3816119b1210643b88451082215c34083a5101e21bc466c7ed041a17ec2b6489d90a6134a443c0b10146077c48b483d80d201bc41e8ce50832366a429c0b101463bcc4878853110e1a54466889d03be123448b489d8166028c02d805911d23f5444e82e3275923a605980a300b2008c00a83dd1ad60ecc44e857905c64eda466c90f110e1a5442980b10146016402b81df122e040418d833d11d223fc9e288cd27771dc485f491580b636641ed8da2910f02c442980a303be243c9ef9407025e04ac48a848d110d2456a03891527be04ac09780b110a6028c0ef890f093e007c00a940b281a04649dd888aa81b119c24087bf0fc64f42a05c01f002a04649dd8892a7a313e42994915a7a224528e5c0110006472aa03d3d10162214c05181df00ae4f1476a53df8162214c05181df1a9e4f4442993c4a7a3501c77953a380b6015c69383db1a394d7e02d8d5107b6351a867c05b0b860f0c6dc491f8cda433a48cc5fb26bd245e02b93de90a7015c48794090d2a1a2402c832105ce193418d833d27461b6c24f8ef30cb24f4448c8915119a23a448f86570cd21b1441888350ef61f9c1979107028a214c19b86bb09d617dc48b84f121854f469e883dd1b41496692c807ea81319c41939366a80f016ca02905507d236daa02c3dd07b63732a01c6070d75243e87d80b10146077c4878f0d278a) (ReplayFast.packedGroup 6 0x98c6c145e380b601b40378d830bc636c273bc0b30146016c06993031b1939360f482a7224208c42bf85d9219d392602d8db31b6e10ac29e80591ade32bc05980b1014601340118015004213247dd83af0d7610241bb81d902be061419c8ce904c601a401d80c700fe360c723d35d0dfd342e35d8d0186ee0ca2668c93100b6015c68e800d19a204a46a34cd180b6015c68e853b196f36dc2498db49263016c00689311b3126be4d7852d12a126be420895087df19ec4d783ee9263016c02b8d1d0162028c7868db509a604a47938d468a6b09bc040452f8a764e92006c52f0046005400683af091a14d465b80b50146015c49883dd08be14fc72449318a5e0054011800d075e123465b853500ae4b22493ccf70b12342a006c52f003e005488c800c8dd7015c0cd81a51a1d003629a8cb7126214bc375892719a2003468083e31d6e14ec0978e6c9a03102421a8059009a340c67b8d09082616146808829071e1e6c3d683f6801b14d465b852f12621bac4938cd1092e127c2db8695001a0fc43d3881507831a044a2400d8a5e24c434a8535196e1bac4938cd1092e069421a93c500b239ac1e08e47083a10647418e91001a3ac2723cde70a7638f60978dd487834f1421a840919a2069434a8e6b1c7a14ec0608035034a016402685db0af2391c031812f1cbe0f0472e4e47825e398271ece4d1d2133462048435278a02cc02b8e491e46107429d85391ba238ec35d819b19a2508c7204cd180ae33bc060803507c6393c02c8e3f009a0054010824105420f0489e8e471c79249e3758cb70a6a015c4938497274a3922493c6eb0a6a32dc21a8931278a14bc02c8057124e0f8c66893a51c923a0c0d28e771bce10642108eb11cca3a44006c06f054209040658889001a44da73bd3c5274a1a542048e4d1d2239ae44e8e65a77e395e1be92329c9b030401a80591d06013400a802104820a841e0913d1cf2391e132915a99a302d40519400924f02d405194108dd714d465b8435126214bc1ee83db1a1233441d286eb0a4a429a375ce47074a505c02b8cef034a102405980b10146013422980d101a633cc67c90a70a7a0dec16d892706720762229c6eb08a5391e034806f19aa10646804cd1996e0f7449883db1a120a3c2974cb7926214bc29a805b19a23934754805b19fe0fa47578e6b0d2a015c72381a50856033402c8e81009a32dc732914322aa176c2bc8e77047a3a3a65bc05b19fe015c7238cb700b633fc1f48eaf1cd61a5402b8e47034a10ac06693c50162028c0268e572286455426884d3090e14f427484eb1d424bcc753c37702f20762750c05b19fe0fa475780591d02008c00a924d00c639dc747c1e50451395e051805b002a01a4037806b1bc63a9c72b817708320242735c05900b63a0415082ad1d1e3a841b593be9ccb02d402d806900de378c9c68ea69c9b3ee42974e318de21a02668c52f274a3ee402d853b00ae33fc7238cb7825e399249fc77705f924c64988cb7274d24c6498852f016a028c49f4cb7926214bc05a80a3091a24fe49f91a11cc524fe02b8e43025e33ea498c52f00b624c4246893799f63a641ee8e9a926314bc4988fb91d3524c64988015003e0f7408c8cfa926314bc02d8fb91d311ade332867e8a5f14d402c8057004214bc49f8cd10d6e32dc49b8435126238c46c88dc11a4635d406982a1092e20fca0593851ac244940f2823b045138c649b8931092238c4786493780b6208c02b8db31b6a34746dc8529092624dc718c5410d22131c4a24cb780b6015c65b8e6b1c620f9c78b900b09264eda718c05b1a0e39ac02b80212096403478c80cd08560a840d2940b1c9a00e47188eb527f938c605880a300b601342a085430dba07640af81811c6201a413791b2996f016402b8021086a224c1f083dd1fda3c7c809940b034a125c06582411f7e20fc0f28888927f14bc29a80b50146015c0268021127e4e9465b83e307c24f147558ecf1c963c04792934d01960904791940b21263b9422f8ed30072102420e819b078237fa767c5350a7e32da755c05900ae14fc7784cb7927e4e9402d80571d5632dc78c8e47269a3c8c849813b1d9d3aae49f93a500b604cc0978eab19963df49a68f2321254f9e33e910105f14ede120888e927f14d402d8057127e36d429f8d22927f14d402d8057276e3474249893ea76f124449f534d8d6650ac2a252c98a7e33ba90fc6dd0d760ddc2a2452f8a5e1adc82ec0b301464f149d292391e4642ec16f4fe786f648e235bc05b0d6e3f9c75583e71d513f9e1f083dd1d651ade02d941319fd14be29786b719a23e0e1ba93be8d6f1adc35986b9016a02cc05184610a8a0de491c452f816a028c02b852f19a23e0c68c8d9f195a11847919093284d3e0e66880b50146016c02b84611f06407c0998f069f07334402b83e1278a3c8c84992c899a3016ca148cd107c238d61ee902c99a3407c666c3e7203924c602d8893104624c41ec8dc48a5f14d4297837d277d14fe24b893e8a5f4d3429f85450a5d224e1f088928a5f4e942978ccd1e1a015c6a68dc11a4614b424b8936999b015c1ee83e1281e3e0a297d3a500b614bc78693ff209514be02d80571a8e36d42978d1d092624da498c05b10463722449c3dd07c6417229fc6bb016a02cc05880a306f6077c2a0921f0c120b8229ac0b31126)))) (q (q (ReplayFast.packedGroup 6 0x541d885750af234fc48a8e651a850ef626493c50046005429e83bd076214fc2ba8d0a8a7f0f6c1ee8dbf280a103424b8920877b01e4223860108450a3e9e28023002a00841de93df27ae1cfc1bd86bb0a7e0ec4204860923be0a3c06383db07ba01646bc8d95122a359229fc0c707b60f7402c85750af635e46df8d951aca103448a43bd87ba008c00a935f0d2a14fc1d88575077a1b8229fc3a51161147e41e800d02420d8c46983dd278a147c29f8841074a22ec9eb935f0d2a22c245dc6bb0d261cfc458c3dd0bb64d7a420c51f10811cfe1bf93de8dc3005401183b100f24f149af85791cd634fc14d8d4304de22ec22588b0877b158c03483dd278a01649eb8d4126be15e448b8d3f1a860794150823b04de084c39f912d0dc20ef4115453f8046005420b85ff0761147e006812106c620f4063803b00d20f6c21483dd278a039405a8059009a008c292853f26be35e4a0281a5092e50546e78905080e135c2f4851f1b0e1f7415391d88a7f20f4006812106c6234c2648487018e00ec1ee93c501ca016429f93ab0a7a248c2048417120a245c24b8d931aee24546b14923804602d49e280b1014600541d884070aea13ac75386ba8a7f04841ee853f1a9d245e72b8328922b0794150823b1d6a14d2469c03b23fa234a482c4090162028c29e92f306ee07640af817900fe1c0c38d93870246069469d48d3a78a0f747dd802300f2234c00a83af120a1024063806907b610a405980b101460164026802126be35e429e92f3280a0ddc0d281d902be0ce403f82630dfe4d746c3490589aa1a54349935f27ae1aea469c447004600541d78fbb084522d696e85369083048445a89231242125c42048b58896254229cc5390d751056035806900da02cc058801f0042105466c8ce104c60ce40aa441580d601bc05180151a3a4ac420a8d34913b02d405980a30d2a48e444e84610bb60b7c32d90ba910f11dc327485f82ce0584703483d801a04ac41e93e5024120f6090853f1b8d0d8e0068363107a04ac0968d9e907b0d8c09080571a320f847854363801a040448b812100ae0d8c68c83dd0a5e3d921b1c00d024204ac71b8eab001a04ac6568101122e048405880a30a5e3674214891506c6356442f888703b214f46d081a5116a102441e88d30d763eec2ba84c90bb5234e0af80591ad602cc0268021030a0ce46728263018e01fc7238d7e916b14f465680b50166008c00a8021075e0ec4243857512421aec0c281790672339427588b504c61034203826b1b09217e02c800d025635ac08089170a5e36741b18d5903ca24547558023002a217c48283b10aea39e242fc00d0202245c0ea885f020e234a482c00d0256102441e80e50202245c09080b1014601340ed815f1cf2108420b8ce51b36031c03f838f23610d8e006812b1d4233940348eab00b235ac24f8101122e06dc09080b101460134011801508520f6c48a80c70af247541d884091d86221c0ec84c902be3684482894500fe069434086ff10321fa43ca82a1055a0d8a761c0150046003409589150af20ec401093c9001a04ac6568e79002a008485d82209cf30164006812b195a040448b805727ae39e435d4ea180b200340958cad0202245c05880a300ae3a82755c059001a04ac6568101122e02c40518057007600fc6728d591d4347b48cf86bb0a7a077c73cc373063538de24b8da09a03104c22f41218242340402d800d00ae37e60958f069a03340400681210256016c02b81391e3134069e2800d024238dc73b803700b6015c2978e792756340409580611e2e3bf47708ea11e223bb46fc8eb11d5605dc0738ec29ddb015c02d805902563bb401b804d00d209bc767810725f63c6c3a1842b25fd3b3e0f282a11d023ad691687029d57015c02d80591dda0a849e2852f1e2e028c02680151d6205dc7558ec30e621cbc035819f0ed6476421382d11e2a099420c80929d6302c4051801503b2076c0478091084242ea755c05700b6016477682a1016a02cc026802102be05dc761806b033e48740a58ef709ae4e341318f1504ca0a0c213911f06b63932750c05700b6016477693ab1dc2079415093c50162028c011801506da07640af82290e921c047408df91c9a15d4747c42107613a06137807c9cf304ac02d80571e2e0fa478e4e7786f64efa726c0b101464f7c0ec853d1c93061435d4e37801a048471b8101220538de00681350241178e29285e29b67178c4344d1d8162007c0bf81549a0338dc02d93f919a308f47d34cb7816a028c8f04caf802a47d2170ce5705b5048602d800d1b3204841708d4700b6015c498c1291a39178e29688408893059c061807e85c3016c1708db500ae3474072893108924e946d94449a7be016c02b8d1d06da369c0d180591ade0dec6c682a10bc6034c2249137105e01a4699817719d1112622489509263016c1708db50a76015c68e8db7034a392407285e303aa0ca22f1c05900b635bc02b8d1d0162028c0ec81db1b6e0dec29d81a51b1a36cc15080d3085620fc89b42e180b6015c0968d1c8243016c02b8d1d196e016c6688db31262003402b8d1d1b3232bc0118015025204846a3853d1b6e392468086bb05c2182430383b085c310ac02c805b1ade02cc0518e770bc60a841568d8d20120b822f1c5e300b2016c6b780b3009a00848a191551c9a) (ReplayFast.packedGroup 6 0x216e32585b090a7154c2ff857c90834b8c2f7483f8c9a0c8241ed1cb2735208e0f4937e8fa313cc28084ff13ad1e2642f8e111e6919ae33586650cd232923a1c6770aa216aa3a0c74110450f963a08dc507ca37223a0c8931a0d1cfe13a85790e0f07bc10e46eb88da13aa372c4f72209178e32791a30a7f1574018452f8cc2444c360445d8b264e52224c0fd09ce443220acf93048233421efc6010abe0ff42f643c5878a0f7c4c7820b13350f7e103820913590f164ba8987041a25da1b6c6430c7e19240fb8363856a08e2170c7410e910846022808e8243129c25680e58966311a061c1db2176076205ac5f90ac9008e331854d0fa219f2010c54d0b7219f440787ed10121a9c2b240158b1247c2006c0570242039400a802107c20f7478f93a5002a0394090800d06c6015c01083e10046013609a8ed2804700841f0805707ba3c7c7918cb9243e016477883e31e4a41747808241196e37fc05880a321264eac772826f03b20ce443e402180ae01646918d1307b20f7c6908d2720ba345c69284912756344411d888e802b015c0728363024202c40518059004600540268021018602d46548d131a1e14bc39f93df03b634841ad837b02be4e8c68b93ab1a221aec89d85751d1e335a05ac057016a028c011801507ba0f8c9e2821108ba3b4479083b10e7e4d42108c0b5014611841ee8211278a015c76884210e7e1aea108c0b5014611849e283e307ba015c05880a300b23bbc7688f211bfa4eac9ef81db0d2a39ac771835b02be44ec77f40c3801a04d40728057009a4e944d78d20804301349eb805701ca048400680b50146030c68780211a42117465b84090826335c68f803b085e0e3c22480e98dfe1e5c1fb402181ca015c02c8d1306c6048400684292746178c06893ab1a2200fc0f28f831a2e0a840748cd71a3a0084686833902c221a2074c5e3001a059c1378ebd1b65030e9eb805702020f749d283c4809b03941b18121001a03a406183e3006e14ec0268135012e015c0588059003e3b2476b8ed5196e22749d581a11be23b2c7638ebf048205540af8ece809b0f8c01b853b00ae016402681351d923b5c76a8cb7113a10d46f88ecb00d2030412082a10e1a1c043a093ab1d8e07941378e81020e0842061c0e900ae03946548f230a7232dc20a8cd700ae03940748ca902420d8c79185390a76349437584351a1e0034058801f0076030c0b3853f1a4e0b84132833924ae216c0aa86ff090e343439492f12712136c68f42e181ca015c02c8d130242161421a8ca906c602cc0518caf1a220db41708d168a7f015c02c8d13009a227468b82a10e1a1c04740807d1a22099465743c18e061d0c10940218042028c02b804d002a3474049808f1a1a10640c280e71a3e343c1c78195225100860598057004201b40348d1519ae0a0413140e981ca0f0402b8d21274603a49d58d1081d3015c07283c11a420d8c09093c527461a540068e6b1a2e034c1ed842900b2344c24f804d007e079411d88a31072223c15083c3077619949ce822b0cf61d2440688170dca1f2439280e90282066c24d43c18242039402b8363001a040401b83dd07c63c841e083c5a7863b421e0c69500ae016477793c5004600549d5853d1dc608f40f28e771dfe032c15083c10aea0ec42e88409084215fc6fe822b0e0e14d21e0c0cb00ae0164777823d0162028c35d837703b239340af8ecf1bf903961e280e4851f119423e40e5907a0d8c29f800d02420a3c072800d02560d8c29f883d0a5e1a542db828f093e04841f887a7102a370c24b83c08dc313cc234847c81cb0394080812b1a9632dc44e8cdb1a864bf402c8d41054201a49ea81a5086a46a229fc28f107a0d8c090800d020201641e2812b0dc21e2429f883f108235042c2893d092e4f52420c0590a5e35cc2c28964907f016c02c883b8cee4f4a3c4c023002a0ecc3c493b10d1a13423c4c0590dc21e242c28d730a5e35023c4c92f0216236229fc68d0992214c24b853f12761b842e4888e8dc337142978d508a7f02d40518059074a4ec422e893d1b8a16146b9451f8f7e1f8c29b43c5825200321dec6c120e219fa147c00d02520a3a1b6c1e528410a3e09083db08520f7441e8363051e0ef41b6878926bd0db69e280a3004600549ef93d70e7e0db41d886bb0aea181c0498cec86db0db41bd93c500b2005401086bb0842105c302860919be33b46718ce719d6477c34a85d101a60a840d1806f19ba15fc11d86e8877b0a3c09083db07ba4f1441e8363001a0ef429e851f078a33b4758842103aa39321e2d3c50d2a4eac1e285750bb50f1634a84290162028c02c86bb122e0ddc0ec8e4d067205e466f8cdd19c6506c66c803f03ca034c150883b0789147e41e853d02420f6c1ee93c5004600541d783b1099214fc28f8cec8a7f028c00a8eb1012607543038e4c8a3f20f40118015075e121c1d88363024210a41ee93c500b24eac2ba89230d7613a448b837711fe393466c8cdf19ba338c035819d03ca08ec0698888877b10a41ee93c50146016401180151a824d7c66d86951cd6350c06982a1077a0ec404985630af2099469f803f03ca08ec1098d4f0e8a125c41f9384877b0f749af86950bb60e94268428f82420f7441e800d01ca0d8c01d80c711a6147c14784c9077a4d7c6a4840d1a5201646a093c50046)) (q (ReplayFast.packedGroup 6 0x30929ead31b279f01140c753c989f6304a9e2c14525fd4ef625f8ea0a4fb199493e53ab838e0d923f2c7e50cfd4c6e0c5818f01aa024a967c01b005e0eba939c65b0aa24b3a5eccbd909f62f82624d2790eee0bdc319862d24e52f9e62484c117cd41b6718848098fb13e42798c7c99cb0b2c1af4bbf89f213cc5df4c3980e201dc05080af26350486015811881cb039467284c5024230e2072c0e520da4eaa61fc4f1187d03960728c30a76f42dc2d753a189e24e829d5cbfb0946319a9d3c50f0a1231729d2c12706354e8e32887f8962b12ac58a53a1a2fe1414783539d888602525a1c4c3095a2c52599cb331686141459d4b338a1e1424599539b835a062a9ccca350b962c6265bc651196d4cbe05080ab03be4cba48dc4b3098e2fa2006c00d12354e260398071031d439e32b90e6a6ff062c0c780d503bd49e640c9278a6e30364230536588962fc29afc3a5184122d626188b4a6bb173c34e53558c8a121c34b5351a79e1b0a9a6c20705ed223e28c888ea6931464779533d846a4c662d885ad262b111485b452f8a1e12ac2975303a156086297fc1b70315441e3fc878f06c93efe2508fbe8fab143c88347cd8f9a1f5204ac6d301294bf68b192fba102203c31b8876a5ef18b49f952f38e821a02978c1bd02d94b8e9a392c0a5bb11ac26e4f1f8a123c7a964c4fb09e2307a95fc20d0416288a958c6770aba193a955c20d0416289a94ec5190a12319a94ac06302854946324864524a14a4e3289272a50f112c29852779fb209046ce5269984613d463c4c5f8cc2199462f52578cc619946385251846a16d2926c65124ed381e0e08e06a4874a9c919c393245b01241d8521d8cfe08043a051f5840e2a228f8d34905f947868f084fb09fa276a8f6c5031309478661185031405477e64784fb185147568ea8b230a0626aa8eac4fb09fa26928d9c6710c9d46c632b87f88ddf1bbc33e51a98fca4dc283ec2c720f946962fd87f8a30f4d543f94a19841a082c50c516989e613fc60f51198eee44628adc7ef0f2144f602583b2a257146463051198c5a0bda889c4f309f22cf2750c10b1d41023e06a808ea20b125c6f551038cae4d92539c20714e543ae1058a28a1d3143c36050e58afa0ea494950dba68e0bf245ac1c71169433e33b8320a1931e5487647238f221c8c0a1428f851e193a860c655262942d632a88250f8a2272857d3331139429e3e38727028541f60db8364812b19b436440438086025249fc93f0d5909ce83e8272a10712dc607c10d1d4127a68418c0f13a613ec4f44c0f89fa140c607508389fe13e428089d8a0ff2e9c28189c0a0ef12dc750d3351d4141ce05a907f26e14176880867aa097043499a8f92a0171dd43bb87c50d5a18c424150098cea1b32668ccd109053efe287940c9f77143c9ad4fb9a15e159a7c9c7410cfd3e0e03b9067091e0e4c08780309edb14149ad4f65a57214c279ac6a111693c9e03b839300613c960de89c69e4713142638bf49e4314cc231867a8ebb01dc24783930eb93c7e2878c5a9e3b19849344f19866a047278bc0ef02253c563288653169d3c4692585449e1b1b4c6764caf8cca32ba783c7d325293bfe0a292749def00b400e81189de312dc76a86809ddf00ac8864eed8cb21b6435d4ee3a30e19fa770c101028a063a76ac80f0f7e4a1a769c6d525693b3e0868eb09d93119c62e4ec38cea1b4275fd0e924193af63528eb98cae4c6275ac34122c6436c9064eb1a17e44048b14ead8ce616d269acd3510653aae25b906c9d4f43ac3614ea18cfe3a3e4078cd78ede1efc66b4e8181ba118273cc20111d323a43404d258d42349273bc7f90dce203c86a8ead0cf939362e785511c9939ae95584829ccb1a546a24e4d8cde16aa3a0c88b101d0f963a083e49c8f012c10f4e11a58e0d92385c0d30e15381e1b2916d0cf937fe86e87e09bfb007410f463d8c7a1aea6f8c2d90535047632c811c9b6702dc0ef4d93a4ea43a48b0482d905a19fa6c3c3411701361628785329aff199459d4d49a16e16d228fc4a1021a070428f89049a7702cc0184d359022458a694ca13021a3152692c7f9101e458a690c3411009347e35087f9101e4dc2600c4b5096e300268ec2b305c53456407867a9a171214683d33105f933b633686cc99d707045e94ce5896a12dc2508bec99b707bc10f4cd99cd23acc2968eb899af11fc668c63905f132e6350866124e532de8b48680995f12ac93947b7819a1eda656c04b249932a60cf912a868f067c1a340238b72008a652d3bd1ed90b4e06982d2935f014c97f49ad834a42d24cdc2a92349261e21b925092cb10b4860495b819a41da4a8c0db248514d601e8534928b13e49d0493d89e64cf249dc6b9219124be06f92ec92530adc97b44e588d61392270c4f109c1095e15482569247033c839482b855620aa414c0551051209e32888268e7f012c39f49218572427248ac0f52731241627c92be9027030440948898dae222247fc5ff25390db62c7836c91471b4ca0f47b18da643923b1c2bb210510462ff895b11ba228c034806f0bee01b430188bf041a09cc3b187b1082123662c4883c91a701ac036927491770afc05e48b183aa151a451c6011251227608593369127132434d488f8cd21b02444c34f0d9d21f62de82090bf64b02434c02b0032087a42fd1cb0459) (q (ReplayFast.packedGroup 6 0x19dc2da54c58b4e51a2169c2a505a5266e0cf899a91631b744584535818a14d2676c6d319d952663039498a9871a845c44f158cae3c52010c65300414fb611e93ec9c23384485f51a58ca6469295cc531257243baa60c4f50dcd52fe36a8546a66722741749332822b0124865811499db19b436482c519d952f608390bea977432ca2f54b9821a42faa5bc049075d52d637294b3a1ae42faa58c2e9269f041c9a7473989ee11a4084847f0e721b921a8c35306a202f2a08d41128fd52be0e084fd0a6552b674e8d9f02563c2a6f8c0831be152ae0228049031144ee2f787630b6938ae8028fb51c5644ec7ed54a9a9120b7a94bc4f9252d512e0398071014202aca2554a785d20d043b854a58c8a191c07f54a39e4e13ba2aac57d0aaa0eba69dc0ad1a75528609a81291a2d527e3258643063d16962d2864ea93b0cdc0ea819097b32f6427c84ff17b916c633b85b0a93711b4238910ca933155c10a857c9b67029c6d95497835244329f0c191031a03bc96f4c71835a0622058c073221a02c4018466b8cd631c28a8c50f22a13a9e1a08ea722c14f769ee8d4527c233eaa4ac2e92921524e1949022a8fb081ca3e53618d4a2c1a5c4c6a30d4a2e227fcc25524193fde0d6946f03bd3e8635981909f3f0d046724eef9fee4d847cf4e259dde098a70fc4f914ed385e70b8ff91c4a09ac7d54e179c2e099c1378e1e9c2f385c1348fa0a9230d04197548f947613fc51e548d89f214daa45c0a1015a0b6a5b0c20716c151460a99450a9130acc15c85eea90f0acc131546b8aa615f4025946aa30707c48c1525f83624432725c02b24bd347e3288d1e809b01347348d05025e392a026d485009a348aa42c129025635328ccd19906414ec62a993b08ee31dc417b54839b3e40141208fdaa9030b0411c547f86820d82a3ecce5258e45821aecf89208a0d7480a5019a03240cc35f90369e2705442754ea39e263a8aa3dc645263151e633b94610c9d2d86588916116c14ed60e390ec916b13ec45a4bbd977a35649da8f909237131448d5477840e093aa3ac20722c151ce190947181f2193a543ca770dc22a1aa37c0a7014a0d627fed0051f6a099c7fe546d87b60fa46cc546b8aa617cc8c4857ca8c30bc4a3551c9808a47225decbbd28c14ec69d885eea8d70bcc0185469858608e2838c66120e10ef633083bca8cf13ec2258536a2ef0d04877917706612ef6123823b1ad52b465de8ad097fb368c80382411fbd2f9e8338031021e123a25ac4b517fa2f9aa31cb7d22c22cc262cc08d0845302e326831c896b302c62c84b5192d2ff625d84b717f92d9625d8b649e27518c789546586820cb2a31c12b1b554fce25c93f2a8c33f2c9da8d88a8bf012408c545d9812112c616545b8ce2515aa2cc0f101e6193a7dfc10b1f7d515e179831ca8ab06b41ac5447a88e3f2c1228d88a8a7297460185c1180d51368b083411d7d512e0ef8188a893235c8b153b18c06154ca2a857d042a012c2f98393289601dc19c865b289a512435d86df28a6154c32d866f2762193c01880fb09d5514e30185530be651542be804b042a51341c994490886515aa26c393088601dc19c8407271a0a5c15c82e30146036c01892c501de0632783c5091e0d0d1e0f48346a897154c30185f3088601dca258215042e5134a2a8393080e516433b861d2762514aa2cc3930886101ca24945780ee1894059803102a613aaa2ac6030af2512aa29c339250200c4a298153010606329bed281017a020c9be5453817a0544018945188ea13aa92bc67d22c6495a638c66318e1513e5c08b9d0a3234d2a26c08d052e0ffc15c82e3014a074c9be544b86720a64149808323a5512622180770c8a11d401880b327621892a23c243049a35aaa22cb2508962c6269acd351de52ed630190ba95a32b445da4bbd897e2ef2a21cb39095e2c628f8c20d23e12ef62598bac95a3129c5de4ac5897e12cc61b4ac3958612ec2528ac495872b442578ac2a88312f458c4ff19fe20bdaa1fc661287b199463a52fd841a4bf2a1dc12706520c6a08fc669023d50e62e285c714b93b262348ec8a86f19dc2d6543588d2119c5db543380c63582a18caf3041a2d5aa17c6690f9e1b0297bc20914e932be9e686c28e9f116422b80bc8ab71944657453fa5ee159a24dc55b0a7d047e3e4906f08d6146424d90ef023e1d3a900c04b24011f3e3e7849aa83350648bf482d8cc220b2a15c4f914dd3c763628f1d106550a627c8b2ea84f1b9c1dbc7ef21aa0edc17b526d895649b28f9c04b23e5508606982a522914f7e0a293de89bf137c3b6541f8f7e4cdaa0ecc7b09e63112875c20d21d5506e2828c74a83305140c550eba1d62abaa0bc20d059609c2985c4ad09e245fc28281c72615505627c8ad6a7d313e49f4541389f213c461d47eb8e4e1faaa08d2c705f1503e3b787209edb13c47b6429580b60a52a06c5bb25814cce0859332a80b062c0c68041023150060858d0aa7ff12f42538be8a0e319fc83886c2a4db199493653fd897a2c5a9fcc6730d954fde09485329973194465c4f0789e23c1c26e50c9838e432435644dfa1ba137a94bc4b5252e4332090c01b02414fce61b84a917c94fbe2258be4a7d70cf4786493d82164ccc49e48b5889622d29f4c4f118794f96015802f08ed42be08590aea7bf04040c553d789fe) (ReplayFast.packedGroup 6 0x5c01281130376041c72e484d8d72092c12680ab0142009400b88db0672239c463811303b221340dd81071cc20a1472e48db815a009c45392170471229e05680a1002e009c16d8219110922962db9408910b0914126824b1f1d220e3028c3890ff16146dd4323aafe0c8a42dd16722c11f6e03880750f5b33843d68cdd04ce338a3d6c26904d6355a291c64710b50c8e3d688e310fe1f6cac285850d7a02b4038801700ea009c03985b7123e08e410f8d531ace34b466f81e704d6148c6b6899b0646095a291c6bd060e344c2918d768fb702b400b8075004e01cc2db895712ce23d4a04890d0472226c10f88db041645846958d551aa61dbc1958243240d1eb647180ad015616dc3d6896712d223d4a048359121a0d040568017004e08e444d821f1ada08fc6ad47ad91c621fc2db85850f5a16f445280ad0156009ca0483590472229c44188851ad91eb605680ab004e257c4b088f328120d644858341047235b2291c0731a5a067403b8d71071e10bc0148017092e136c29187db0f5a54f41fa48e38cee16dc9c885b71afa4f4c4718305015e02b403b80750b6e4864358869912e123ae24683b291c735f44b885b72812339c471888511e6220c2e488ea910b005c013821f00ea01cc1a0890b1196360444248e3802e009c10f807500e6258447e88a711c63606105948a99cf005c013821f00ea01c46738d811ab609aca7a8d5b015a028412482e31b1553d605680a105c653d2a45cd2b065635526bec5b71b0533866708d5504de35f26c1c6730ab2553a43fc97100e202b4050801700ea009c2db9409043e357443f8ce985c60a4243fc07119d201d46c1826b291621fc1248d8cab0b257c2de88a4a1cb181487255838b8e082c3a09162ab031aacaa6c5c72a9955fe03a8077241d32be1a08caf28fd0416176810505f155f6989836d0bdd55ee22191f8aaf307b472355778fda4afe43b86370ad148c62fc853e83d707940f582f6845b079411e822c931b283c105898ca41348c437e4b4594662d141048aa8a3eb012c90483b295cf4afc8fa8ae6a26344c453d55758c6e0bdaab9c65b0cb2176aaaac5fb2aa955c60ea8544aadf107492e4c8d81b60a6a627c1ef29f930066278c01191955b625d956c97eb2fd46008be2aadb1304620556b8cb619748dd42d381a60b4aab4c6770649559e30195658ab217baab1c20b289155862ac955f8c3217baaaec65d2115556e1ab8126aab31974aabc31d064206cca398126aaab083429f5553a54a3452aa8c64f061e16d2aa7c6190b5547fe00d91feaa9b082c29f48898c322222aa5c6070af946b623692989fa3186404a4f9b9f3646b46b24f9b9f36090411e8fac9f373e6c1238fd0aa930bac17c55458d72063297ec6610bf64bf2701c5091de51f3e23386690d8a143c25087ce8b7355142dc8e02aa8f03bc07984eaaa8b059c7014c0b8c8a302a46cc43711b1550e1bd91d2aa830304032553f887a0f52797cf2f1f6e401c11d8fde9e5f3cbc124823f1f953cbe7d182431f210d4636b83510d99397e2a080dd0a89396e36c84c90d2d361e5dd8d8718e938367068dd89ca737a472d81631cd1383672981631cbd380e70681611c0516e60b28f2e8a6b16e429a8a98a7c72a4c51b820d144d2d3e1038209169d16e69f18a910b722a5a9f1c5c10b8e326229acc9d0b7a32821e0c5c9193900f601e826f078214d2785d3e3027604bc785553baa7604ec0978f00aa7754fc68b4ee5aa7604ec772553f82623642a9ec409076154ee6b081311a2154e611c830b03ed54de01483b0aa6b00d403e5533a8b2044aa98d0ab24b503ae075814aaa5f0cdc0c6552da61a098aa95c1b12491440625786650b9619ec880934caa533adc1ee8eaeaa4f135c0ab4ec58092044a69cc57904411da698690d2859f1da41674d0d9a1a34e40978ec49c9f04bc7275525876200b40894d0d827604c46865523814a02e422f5521899243eaa8fc1552a370064a8d432f85ce0cbaa50ce41294233e2a8ec31506120e0a700c06d00d6380288ec57304410b4e152911d05a5546e01683b0aa3310b41379420aa2f04a46ef511f80da0a7c133911eaa2b0ce4a89c6031dd9544636c8548aa1f15442e7857c97934dfc0d5818a9413002c00891149387071c0de89c2939728245e481bd139528260e381bb1411543615c91b9212d14c621c842d0a6153be2ff94ee8c2f10e430b53c787fe13ba97dc10b278d435e86b86e48a7f4bec314853ea5f74bec33e53f181964fc403242218096088278ec4ab1e39542e080848ea14f429c24255098c020472a83c51b23b154163058800aa070d341c15501880a13a2a7fc6510a063492a7ec04b1e4d53ee3fc878f27d74fac1b054f9894a533c94854f78b12160c811474d835a1d32387c04f0e1d53d603a8071052221faa79c075057602f2a78c42f071e0f1a1b9c37306d21aea8fdc1a523f5390609a812f1c8153be2a985eea9bb53743c74ee5825e3b92a76d0bf26634cc448254eb867a1b32a74c0cb00c9539e105856ca0ef13e483b54e5a79a51faa71c4fb0ff153860698364a9bf0fcc2f654dd8ef6536a8bfc14722fd536e174832ea9b31dec19754d7825604a46a854d58c96190c19054d39ad616246cc54d189fe4feaa67c80f299b1efc9fd54cb80b6016402b86770b6253263258324a98f))))) (q (q (q (ReplayFast.packedGroup 6 0x378415689231bce06ac6ea80d119aa0f7421485431fce16245f48dee9fcf20f411e82451bae377c9028dec97d320bc6e882571bb206cc05c80b70afe16143128ded1e1a17622a1c9231bce20bc6e881ab1baa37ac2968de90a860f642488be8905f20bc794cdd5025e3352417c9231bce10a412b8dd9035206b466a8dd31bd637840668497105d248e66a9215270e37440d58dd5019206bc6e9806b1bd6095c6ec82ad00a6064c05c8cb31e523f9c6f78ddf2406378c21a87e90eca4f4c6ee824112454f4ea9180b9014a118405b94232452182429c5387817202947f392d9825e46846ea51e384ea478a90acde1035a06cc7d48dd4886337ac21a8de308624e1a50bc0cb19a9095e70582568e33166c11c425784ae37bc7948cd484af374405b8719298a378c66a812f1baa377c0d481ad1ba64b646f58de104ae47ea38cc7191f52335238cc1ed03ea376c90a80a51baa06a40d68dd31bc2377c19595431bb6375c6ee829104ce285a12bc7190e3e45143d193d303c607b40fa8dd71bb6095c1328267260a37729e9c239298a15fc2ca8de31bda10d41f19390a42b383405b8cd51e5204bc0318def1baa48540d481ed260e4b646f594c50afe378c8fd8497086a1c7c3d183caa42b375c12582471bda48546ee4fe79bd24b9409d81ab1ba93ca67948fe71ba93ca60978dd11bbe3ca405c93c1025e37440648193009e06cc6f082b1035e374c03590f70fbe37ac35f86170afe426e2c483d51bc53f9e9e0804f016e06ac0d481ad1ba2374c6f58de12136377c6ec93d3019603346ee8fe71bcd4f4e15886bf00d6064c05c8715105e1e2c24b86151bc615fc1ea53c1886e10cc6f19387a152379284dc12f1baa377c02880a5016e4e1c065909aa723125c1e55387835a37841588deb0d7e10e40d48dd300d6064c8ec871523361e2c30a857f2626266c6ed509ba136377290ac0a5016e165491482e326260cd490a400b8016376c1e6857f262545ce0f69172a69709d416f4d6d855e0914212843d088218546f58de71bca0fa40668d6d0a2a11529a2c0cd0e1d4c9e2d39394a5ab0a1496a931d9c12378296ac2a305624b52984c29f05564b566ee8def01be10fc8df485f87c609142c2885ea40f4c4479b8dd6a387001c00493daa1bf08c438e9386a1170c247d4c12f1ba10b4614f826705a13e9607b94709f3b37941cc8de29f3738246ec4f8f80da0aa48a14f37847a3cb66ef8f2986123762766d1a325a93a5e1848dd09d2b03d40934e859ba2395648a8dd28c23184422a4e53a5c233543fd8247007238ea728c36b1bbd39061bd8dde9c7703340324e1381a611523fdc3dd19a91eae6dd8dd901a61eac3d987fb22821f7c21b805507ba1154308857f26264c1c6ed82c1261237840d18e0d9ba2382e1848dde8c230f7421b881b079618442888dea9c130c146ef4df780a61c5488a87af00220fe26f9c24119a936ee66a8d8b81a60abc1208d8187ba23626bed06b153135c61838dde9adb01bc21391c28c27378418a8dd08c23001400582a501a610a402a87150f161844309857f0b1237646f580d3054a1afc6f082c119aa4c1c38782471bad261e4c3824d19a9261e2c083db054a10a46b683c90f421f7c4c34d6d854a16042148d6d0ff618426b6c00501a60f6c37c806519a9359e94f94da8b2316449934d5b8672020c0c84d5599ca4b1c9a64acf8bf617e45674d53897e131462045b98b723952696ca77068228f2695cf731a8a04cc7664ce7826604e409d8e3a99c7338c13582671bed338e6f982691db9263e67089950216263a670c10702122a8a66fc0cf22ad33763848450994b4c4c988829897fb0114ab5400f801e0f1a528ca511f6e3f7c11e8da294a32944122823f1ab129467c8824b1ad528aea238bfc92d332949e08d5092cf042c08489b292c325744afcf57048a34fa4aec24b047e3502486c90d038e06f44bd490d94a206ec4c248c79d2a231c68482411d09242e07d8154918f231c1218cf6910b3e6c486888512163e6c48688851aad255e5158a1914a524367cd8249049608fc6b4490b8486354a47ec5e9084523d695683ac91e70ecc017822091cf006c01783b291c70704372447f88ce129423f47898f12394a142d57f12ba4c7414248db8d664cba465c07100ea1ac43598298918f09141268e7c850b02bc01490b70509229e13582691ce52296301921690ab18248454851a1be138a426c6470c9616aa424d2190be10c8e0958e9685b70ba4a084285864602b40508971114a0a1416d86ed85c64d2a16dc8a1114a028405682db04960934027807700e2019c00b8075004e01cc10c88a71f463ea479b8fa71c263e7411c8309060a10bc1c783e3018215fc76e8fa50792067415486ec850b2284125824d0ce2229405680a1002e01d401380730b6e1acc34c884d050a0b6c10c88a71e6e3e74182832b1f490a1633885b70d661a641268245015602840388025002e01cc19c811303b2231c142885110aa21240dd8e611c1605947964855849a215400b8025022606ec0838e6090a302ac05081d9002e0094089807100e6232c42881071c1a39841848e40918f02ac05081d9002e0094089824b00e201cc46388cb10a2041c9a28e50918f005c0128113049601c403988c7109206ec7048f2902ca3972463c24b118e21560318854918f) (ReplayFast.packedGroup 6 0xd8c2bf823880173784005822d1bc6038c02f8dd1034a125c0088dd301f6027489b80ff1bde0c7c33a86bf128d002e1168de301c6017c6e891fb0e3e1e8c38d80991bb2069424b8051013a06fc89b8f8f001506fe0088dd301fa32cc50b8ddd056a54e42bf8362813302646ee822d1bc606fc6f7858904b6017c6e881a5092e02740718363238644da12dc22d1bc6017c6e880e30566376c12d91fa837f02646ee805f1ba206941168de3092e027407182b9037e03fc89b40998132335200fc5891be6007a04cca1700be37440d2822d1bc6125c04e8241003e16246f7809901ff01b40378ddb0bd2379204cc05f1ba202740d2822d239a378a00fd26514120f32008c0ff002237bc02f8dd1003e009412b82b9037e02640088def00be37440ce806b045a378c028809d084a110c21f87151bca37ac6f387a3071e125c3fd83c681ff377450b871c802303fc6ee8a17002103fe39f822d1bc603fc6ec805f1ba20acc6ed81e921be37aa008c22d1bc610dc02f8dd1033a027403580510e2a1e8c87b912501fe37642c486e9046200441e4806319a91cfe1168de3086e03fc6ec858900be37440ce806b013a038c39f8363845a378c02f8dd101c6007c0128257017e150c05e8de7087637ac4d68de481ff00ac07f871d142e0d8c6ee471d8e3a08b46f18435886a37aa07fce0900be0514a5280ff0a86285c6f38ddd056a48e4179831f19aa0dec0648dd481ff03fc6f6858f0b2a08b46f18def086e017c0a294a51ba20674035809d01c600b400c801f004a00ac6599137092a37a41799479063e419c8fe471d845a378c02f8dd100d6067438e473fa20a44da07fc145045a378c02f8dd1003e009412b85b701fe0b0c39f842508520a7405e473f80be08b40a285b701fe0b0c0df8dd1033a01ac6f1871d80a2027407191d921661b1e8fd8dea81ff529442685ab0c9203fa117c0fb01fa1692116c02d07a6480c6f5805f1ba210940d2843d1bce150c071809d08823794037913700a21c543dd90f70fbe44942228def0afe33543638ded0b363764411822f045a376c1208dd70e7e3772363c3e908aa143c30a4617a38e37b22d4c0650b3b000c1144433834a37aa12dc71d1045026605e80db1e51017e04c805f1bde0b0c6ec825b057e376c15c8ddd1be6448212dc09900be37bc1618dd901ea374c1628de1057e376c19581e9013a16a202fc59d013203d46e9806b01f203dc04e8cb30c2e377415982b51bb6376412d874900be15fc5058cd5048a37b421985971bc510ce6ec8053086e1c340648be91ba9017e12d87490132185c6ee82b51bb2014c07a8dd30566376c0f4859d00d60274219870d0d8e378c00a805f19a91b1e04c80bb005a0f5a12dc0f51ba6026430b8ddd056e37841598ddb06560ad46ec81e9013a096a30bcf2d1be6285c6f584390b3a03d46e9806b013a026405d802d216e378c2c486e88b3b03d41fccdd3034237aa1a3d23f1bbd026604c8d711bc1026604c81bf01ea374c0cf8e0b1bb201ac07c80f7013a32cc1a3857f0b3a16446f18ded07f2185c6ed85e91bd6379421a84db1bed185e04e81e90656282c2d4c74904b7451412d43f9848a33521a3c099037e03d46e9806b013a067c7058dd900a600b430b87150f5e37ac1a38de509b60fe41c785a8868f374c02985e9068e376a30bcdeb086a16a69ca8de28a4317a46ed41bf803e009412b80bf0a8602f421f8de6813303d46e9819f1c16376404e80e3003e009412b8def0b5202fc2a180bd1bce10f46f18deb0b121afc04c87fd0c2d02662a18de71bd610ec6f284db01321cbc3ee814b0a42057c29281bf217237522d4cdef0b5203d46e9806b013a067c7058dd900a610cc87b87df005a37ac363858907a6378a363c6bf013a185a219c43708663e722d4c67701f203dc65985590c9d16962d085a90c9d0a769708f28813b16946f78fa91bc61b1c04e80e3004a095c65982f3053a15fc2ca859f1bda03e46e88deb23f626b438f8de50f4617a49c88ddb07b649446f3429d8d8e0a7401582388b4b0ac42d28de09f531b1c98e86c7005a0ac49938dee8b4b3824363459f8b3e1692363cdd90542377412b8025053a4bbc66a82ad1bc2007c4948dd5017a0a9c6ed82af1bde00ac65990d305b24a3c17986c701f23ea2977cdd9054e376c1508ddd055a37841578def053a095c65992ef0e9a0d641798dd506d6179ca3983192a2e3742977c2af0c3e37ba928d309054e3762363c6c70bce193a84cc1a7060e3782742c1a503423a126b6c1271ba11e2e01783d28c2706940d386128ea3066c84c422b8b060abc122822b0ea21eec3c58d6ca4470bc492892b0a1bf0abc24b858921bd485621682b12285481e6f08e55834637440cf8e54a40b095c09351e38566478a8aec24129d13f9e15c915c9e6f0c249724be98c16377c84e92ef0566559a007c00f034e066c6f08dd51ca2488a007c3dd0a8610dc02a82ab00da47643f4871521661bd43d18be91e6e16246ec93111bae00e403292071ba2125c00791fa9e6f01b4155843717d201542a190f7224a1c543d183dd0f3a4e446e89207105637625f4c0550a861c543d183dd04ae15fc3ce93911ba2049c17980f91e6e49cc4348dd692470aac12c482f80da099c8a4425784ae378c05c92028a87033466a425784ae37644178dd10366)) (q (ReplayFast.packedGroup 6 0x1d7c39f40b399aa02cc11e87dc816700546f385431bba003c02d809f04ae377c06491c50166109422084451bae37ac6f28def03ca01bc9cb82af224a084c88a40c99bbe00546f385431bba003c02d809f013a37b466a804f04ae376c03682a7141645548928197019202f421290f71bd6084e84c93851ba1032603b80c91135065e6ed806d0a86335402782b9056e37bc6f09207242903262c685930be902ce3c58ddc802b377412b809d1bda003c21e80b31bb2005402d91c51bb607a41e38def013e0b7413288230e92451449140b3856a166c9bb4015801e0054497400f801e02cc064845f002b106c00a40ff88be41e423040c9845602cc00780c91a023792064cde301660f1c6f78437001e027c66a838f01fe03246ea819707921e6c8a282e305ba0acc1328ddb03d2248a0cbccd507c2118429d8de881ff01bc05983c71bde0abc6f1843719aa013c1a382e305ba0acc13292071bb643dc0f491b68167003c6f1809f04ae379c07f8de504b6376c03a91c5237e376411680571ba23354059895b055a084a059c197034602ca12dcde3013e33546f380ff1bca46d43d0912504b6208c6ec425b84aa03fc007809d1bda095c1b684350be908ae8b78dd881ff378c6f3842919aa150c007804f04ae01dc8df8dd901fe08b46ed82e323a60adc6f78de1240e08aa116c257277e471207fc00f04ae01dc8df8dd91bc6027c07f8def0a4210a466a8543009e377c1b58de1240e3e3c8aa882281ff10a466a8543009e0abc07f823d1bae377c1bd836b1baa37840cc878b1bb608ae7c791551055084e7288de081ff33542a18d80801f02ec00782df0176335407f82891bae08f43fe40ff81760b8c00accb30425003e04f8de319aa32cc07f8de7001e48a48e984431bca46d43d186fd044600e46eb82890425003e2128de319aa027c07f8de70a860f7437191cb017632cc6f780151bb237ac0078ddb271e0b8c109ce571bbd03fe04e809f084a02ec6f68cd5078e48e421d8def05be37ac6f2833501fe00e46eb8579051204742ed40ff84ca48e407f8dd90426375c8f1880b1bb5084e9cb82e1042503fe1c7923919aa03fc1e6879f233608ac6e8812f045908ae3098317062a0ac46f0421384ca4e5c0f28749042645142b185db12463c6413d8dda84470f7471d40b386de378204fc09f23a637bc0598dd90b12378c2bf9110813f02cc6ec857f013e48a416f8def0176426a04fc09d0166376416b822b1bce09942bf8ded19aa17642ea8563013e378c2c483dd1bde088c6eb82751ca23c3484b8443241d088e11e81e5007238ec10987450df5027e2bf80b31bb208ac6f382570732088c04f84451bdd027e6f58de5084e01bc2a1835b19aa013c1578e511bc21afc0d3809e8447016c11180bc845715fc12b83c71bde16246f1843d103a088e01483d6816715fc04e8ded056a4c4498980b31bce48e416f83350532181c2ea40b38afe4c4c6ed80b31bde44446f18cd5001e37aa059c2b524520b8c19a86031949027666a8285013a15fc41780b31bb21c7498889ad1bae00e48888de30b020f8c6f7806508861bd46f28deb0f3253c407fcddf092e3a5a059c09d050a095c2c185851bde378c15c8294813b335404e80591bb2091444c8ddf013a03fc059918c81ff16dca65409d850a33540058cb3013a09141258dd91bae377c0f6830b0fbd02763fd8def050a095c04e8dd90456471405e8ddb04460adc0368a0b1bc245549e089af1bd5027641e87fb1bde0a142db8257237e10941e78de3109a14a46f3843b25aa37946f58cd5071e02743cf919b00de0f8c15a86130f3a032407f8dd5062a096c8b84529850a002c659854310be375c0f686771d990f3e212800b079e37ac2948033046a42c2294ccd5056a0a1412b881d1bce0fa42a18e3b0df61bf43fb87bb0b9a115433c85250a52134c6f4483d850a335441e8dd90e3a4c446eb89ad10be44446f149ad99aa382c07f48d983ee08e242fccd507c600e421280650dea1e646f593911c1920f63fd8def19aa0abc115822307aa378c21b883c84570abc66a8425044620f46f1822b03d2376c97581e51bad20f61f1883c8ff70a1412b82b90ff602f2417ccd5048a092c6ec93111bad1fee12b82850132379c66a84431bca11146f191b50f424494212854305721fec3fecdd91c1637446ef909d1c791fee42f8cd486df0dbc6ea47df86023b323eecddd1bae1e2e159934a8e7f0b7c132892280bf378c6ec82a100aa150c2128dbb1bde110c6f28deb00de1fec74290f70fd2449437a805e8e3f37ac02a8543084a07b40fa8dd71bb60a7c309882e8e331e2c38c471d84ae46fc38ac0db0bd737542d4d08b1bbd11766f482a5142e0f8479b8dd91be623621e3ccd5078e37540058257025e35b221ac2c30b2a4dda1e3c435078e37a221ac0dd087e46821e3ccd50016095c24f812725c90d8e1c8845c862f0c5491c825b9bc20d6c8ce422d9c823752111ccd501fe06fe005920481ff03246ea8a171bba150c6f382571bbe0dec8a692e4813b0f8c965409981be3f9a005c22d1bc610d40058dea80bf16a466a40118446208a005c0991bb2002c160805f1ba206941168de3092e00446e980fd01f602740718cb301fe44dc036806f1bb637942f583170c9d03fe01580fe801702646ec802b0016285c6ee82b501ff) (q (ReplayFast.packedGroup 6 0xdbc6a1823d1ebd0dbe123823b1a810db67ac8d3f04823d5a1b5c7ed0ede4dd42b3434784160ba48a543178cae423a11fc317047e257c1a3852d1f290d1e7cc82451ac508fe4ae824b047e35dc2968d72862f0c5c7ae8fc70a5a3f0218bc317065a08f47b3852d1fe90cb66a8852d1b990c5e9d98fee861718bc84042e184aa0cb2168c33903150aee9a38568853b0a7462f42af8c1223f414842a18c4e32da14ec65f18f50a56016801d02250a261448109021626c2144c9ed020e2cba0cbc19713ce041c59441978212042c4d441579426041c5ab40c9819208ac0ab81972812134a13acf091d3604ac6ce4273984217e463f421d8a123192064c25b02ea06fc19b838701920e0c358817b01de065ca0484cf0222087212dc0ef02b5095e63d93a7190d08a664885091945087618d82b5066e527c11482df014a0872114c059194a08d479341578dba055c0d490910a8d055e0df949f0636055c179831f0cee08a2116c33703210876114867725ae0c7a0cbc31b293e087418f86770cea065c0d48228845752b41158e4302723462115c133025a33ea114d313221a00ac016823928d202ec4204197a93e0c6c1c182b5032e4c4c19b83870d620024abe421d80ee0c6c02c82f3221a056c05c81a9066e06fc1c386db0726518420383a7099e0322109c6450c9a0c7a0f2d4690bdd06fe36e83372535065e0ad8159005602dc11c414b8c12117a019c059006503267858d2a816717f403d850304e5028e0679148813f1294a68409d87fe48ba032c0a301ba53f4211405f98fa30fc623405b8c12316202bc64b0c860c7200fc2c525e9005608b93dc801f0cdc1c440058856031c20684db02961ccc39787af0e0a0fd4002807e801706c463840098c4a110c2f9400787f6000e3009252800306fc6e88cd51c7a003c06d8ddd00020a8c6f082a11f35000621880031bb238240004003802a000c6eb81e5224e000c6eb8cd5007200540df8dd1001e02a40978dd525c2088c0034003801e028c0058003224a0024036806f1bb6313c6f24009801e06fc6e880bf270a37aa001c015001e06fc6e88cd5025e375497080090dea012c1148cd5001e028c050800b03c6000c01882230722378a004ccd5037e374400a800f017e013c896800908661fa2004c009045100560df8dd1001e33541208ddd01b638f2003d2031bc500060df8dd11bc2003c66a80151bb2016c02f800b00da376c0fa806f1bca003c05194fd1bae001c00081bf1ba202a4223801f1bba038402b86f50e2e480c3638de280af3354123800f017e02a40328e5300ad016e02d81bf1ba20a74007405fa5c238f202dc1bf1ba2068c66a804f001e02fc3f486f50152028c050800b1966111c00f8ddd01c2377c180830b0066375c01c82471ca61c3c02bcde307d2185a019c1ed1d99007e007871519a900560df8dd11bc2068c00780bf015233540978dd525c2036c6ee82412406378c1ee803300020024893915c802315fc1e5400f803e00546f18391002a378c85b80151bc611046f2806f07a615fc02b800f002237641508cd50482285c374405799aa06fc97281bf1ba2109466a8deb08564b646f34015802a007e0058257024e10cc6e840158016095c09380151bce007c1e38dee803f003c0088dd91ba20a8450b8437220a007a00ac3b9001e00446ec82a119aa090450b82571b16017c1ee84291bde00546ed8075057e02f402b8dd1086620e4019c04f22861c3c8aa859c802b00446ec8cd5001e09046c58def0772017c00a8de1058a00cc2198dd1246e01cc1fc4033802237640f4806d0852335400782a10482285c027912e802b00446ec81e900da10a466a800f0542090450b804f1caa44ba008c00f142e335400882c3057637bc6ed80151bce02746f183dd130e016c0198dec813b004405d91c7001e00546f38cd51bda09341f48a5c80b700e412380650df61dac168401580220aec6ed800f142e335400a8ded049a016c8ab8dd680b7016400581ed29fa07b400882bb058602b402c800b009600c41cb85f4802b00548f48de2806745cc6eb401599aa00441618def001e16a46ea8ddf08ba1a5429d84d2802301640078a1719aa013c12b80111bce44e46f2806f0066378c00a842f048e0f1c6eb8ddf1bde4c1c1828309054a15fc6f08dd10346450c8a088291bd500ce0088de700b2095c21e80bd00520a146f6859b247900566f580111bce003c66a801507c20f1c6f48def0c260a9450b8cd5009e498c3b282570bd60a948a9914c802b10bc03780111bce003c50b8cd5078e37bc15286130f3a1c3c2bf8039260e375a008c01119aa37b41f4800f049a2972008c00f19aa00446f18429002a15fc2ca8def054a016c01982471bae377c3d583050c2a378435f8dea8067285c66a82230066001401c881b1bae1e842bc81ed0ed6473c10e405b885233541ee8a170dea1bf43cc87bb0c2100560088de3001e335412b93071bae091c11c871f26ed00462cd8718801f377404e8ded001e00446ec859b2221004600a8de71bba003c02d82570192004421684271bde379415c8077017900460cb80b31bb60a9c0368cd5002a379c2a18ddd013e013c00841979bbe377490d9206819302cc6ed81e9054e33546ef80151bce150c6ee800f009e02ec21284451bd637bc0649099034a3742064c06d21ee) (ReplayFast.packedGroup 6 0x15341bd4f9d867202347cdc60905353e6619c86071dd93c0624b8f009f2b1b549fc48238bf2208a7c7c48d28bd3ab62ac86191d593d7e1cb864925313d661238d749eaf01249e74e6b8bda17cc15f952c9c8b2d9c2258b729c1f42a447f495b92b60be431986391cd5342e3558d0a968b1974a2c848b008d2cf62ab81ed0af92b9e5738b4482c72cf40b281631ccd2cf600081611c1d2cce5998e4516790b4e21682d282cf38b40b38f7687830f0470ad43917fe172c54843c1980e0f0454c426784ce385279bc3b3075e18149e5499b95ea0b2c5ea478385962bca384c427081a113c384808089271254249900e833f067c4cd832b0f061cac0a64f2d88d62eba3a8c0d10ea1278632789d588ea11cc01849ad93a627844ea87d113593cae21684549e5348e405d8e089e17154c6c087448f431b549bc85450f42150277ac4fb23d93b6e0ab8b9b17a62d5c6718ca6973f1a843528b9e9d83322c635850f193d3ae65d189d103822fe274bc6750c9d3a1624681169cef2c646038b670256215a72fc6030ac209842f743238646365a72ac06b22bd394e0d8890a81ff037c914843f01fe474a728c0a5017211822b4c54d041615a2722cb4b0a322cd2721d12b191d235e46b867a9c8308349a14e3da1d628e4712c20904162aba706d03b29ee3f7a6b8c5d71ae11c2e216870a914f229c0004e0b80da0a7c8a14e0981be1182700c91b095a2fea6ffd16704a5301648d8bed0986319a5b4c21108452c6e2fd85f91599297e58d8b69180a297c105886f0b7a4b8a6fbc20122c137d619c8a129be719d49bc45698b7a15a26f8c1451bb5238e08388e29bdf1a5c24f8d2e9bdb079c38f4739837a12e439c4b2b96264ff45954aff8d461a9457f4b13898612e458948e3a966238a6f5c1bd020e42fca0784c3252937a60858d2e9bcf417485f4de58ca239da6f1c61924a537863bd82e09bbf005ca9b4ddd8cc6170433e4dd38682374a367c78f29d643ca170c6b30c321b3c17095669013152c4044ddba9ba0d826ecc443080d33f667e81331c8933be0988cee9baf01c41484dd5858a0d626e9c36122da458a15ac23926260ad4148496792ce27bc0838b309ba30094089411b8416225a00ec02d003a046a6ddcb730bf22e526c5c545035635b23c5c147021a1e2a6c0c61d24a5137e0a384df217d1c4e10585cc8583084c16087129aef012c2bc91ba9ae314d481a4d6d9cbe07642a24d49a17e06ec86b4d4186c21e3c3c8876f10224a22697d3b9267534ae0838ce29a4b39b4a6b8ed69a0314040868eb899d7315c27c8c9499c706ec16d4cd59e563b040978d2e99670ca4a4f479f8f3e4a423c5d4b30f1532965bd89bd021a2c12154c2ad05523f2263ecc9319d6284a638c2011a41317e0b0947e98b3154c35c857d255a24ea607ca0d169a31346078c9c8d97192c32385ad061e1b2a24cc46b0a321262627c66517d51ebe2fc87ae8f4303743d04c498cd243a2623c5c72ac530fe19b8df091d719244754c318a0249fa5f4c4fd24dd2f8e1209300905718fc4154be18dba55c2594c27f21e9285e06f922a941707cc88e4a09806a55023a6c2b70e99016602c94f28cd719e433545bb8daa16ea1fac18107e927060348e0082bb06bc0ae49af81b255ba4d6c65524f9261e179947292db195c624495f885a50824aec65124f1256e32a900a925f140482549238cde352228fc5010a3d0086331802091d711cca3d48bb825a5212335c6610cd5226e17892b09133140484141d78dba075a42fd0a907a2108a426c5ed0be6111445d484181aa4972023c04721f120fe1349534907b01141c98419076120e621d8d00905f0314a124371814a029c92f8e2501de356a1b3c36706e21aea389c645107d069e0d38712905b132436c85409057190c32583ce90530444087849a904713ec25b9552903b143c95c481ba2ca1ada405c665096e13e4a67867e900f21f48ad90ec8ffb08d40ff47fb8cd20d048bc93cd21dd1fde264848e8fbf132409380ed01f2123a3eec6092ab91ebe27f92a48f57194469247a38cb6500a3d0c43f003d1e7e8b6947e8f3b173ca04479b9cbe117c2a0457183e615c492d47998c9a0bc40aa94a28f170434280816c8ecb081c1048b4c864319d418e955b06411d26329865517c51d162f985ed057e189239fd3f327fe2f842588c3086ef060c1bb81dc8e6712342ce471f80da456238ec04911d5150e2a18ce31be91c6606d81de8e2f012424690cb02311c5686d92c08e1f3d84775812f1ad51c162ba85d48d3f132434f46f58ca245aa374c20b0dc50b8619e82e08dc7195c40386ad0fe21ddcaba85668d8f152c31493530bdd18be04e8649278d0506028804f0281149e1a08cb9252220b440c85270f2a51fa311c8d72521185e25586b68c2b0d043624613a9360622308c4fb250d17ae083810b138117361748ff08b7719cc31186c88b5313a40ad459d80923bdc1d9454380f2338c76d826f1de914a6063803524b246d2290c07904d23bba22ec39d216d10d60539226886700ac01792cf21ca0eca218c18d0082062a217c6e70c5e15921fcc6031e310fd606a804101210f3e1ce83d2879b14cc6ff84dc87974d9461043c98be60a64221938c878f16ec2e18a90872f18044b64389805e098c15f83de86f7082c15d82fc86df12dc926436d86da)))) (q (q (ReplayFast.packedGroup 6 0x866038bff0236061c010807913a23ae45fc8beb09fa12ac40d49cf85d24f9a010c18700f2197484c8f11123a2d9c5ff8c070cbe27445f58bf108d6401c2fb8e4123ce2c6480482e9139e19f4010880f1bc2300a3d0c7a10d9140262db85350b760f7a803c4f70dea14d476986730f41206e84c855b1036390428291ad17e13c4636a846d254e3c442754ec5aa8e3b120b4c85702d24a0a08dc0790cea401c2648bff17461b4c5b38bf91632297408d86cea00f127c1e08bff16ce301c340880f0ede2c644378a5c87bf18641ef90b71b053d6e2ca858b2ab13b9605480b903b13b1e953848f08e228b269fcee51a7e3d6c0998ec69a7f3b9469f4f6da49e0e1a2fac5a30be939de1a78f0c9c5b497c9bc4a2da12e063a50dca1b14592e86953848f08e211bc1d88ba1008a425a5fdd10d2a5d061e994818697e708045f6c10117dd061e5d18bed17fe061c36980790cba2d9c58c8bf9038e2fcc42a8ac7041a45843b7878f21da29725f9c6530cda1b4c84c8e4117be13ec3fc86ce97db061c5f680789437083450d4bed89922f2648e8ba58cda1e8404a4ba19eae0ec2440c3ff2239061e1e08187180a19d45ff8bc91e2a061c03c888102022d9c603885716312206953848f08e222045d086ab1746301c5f58bf917e2071c78c4ba1a1322e845d28bed17f62fcc5fbc1c71ed92e8630c8ba097df4b1483e8f9c9793061c2694ba1a13232dc0118bf709e22fba52fc3392209220636886c924be1acc89c937e89b324545e441878daa402426c83391102061c2ed83c10652086c16e90071c5a368c7db8247115f09bc50d488189b20ce42ed83c10652086c7db8a5f110222ba52fc6d50cea1b241aa85db07820ca474f87a1093e297c8748f77026a368a52fc33d0daa16ec21f85350a8e06dc8a644d980f21b5432e86bb2276176c1e084d90cea247436a86c90652043c0938f0f1b461e8424f8e7689b30f0403c86d50bb60ca481c865d0d7644ec2fb833d17fe42649c4867506aa1b2487f87a10b76110c21f849f14be4a148158547196e06dc26c9283174145365d19283180d43fe89b90e921fe02f289dc0ab016e02e40d881ad1bd244dc20f9544a27306c49cd46f1928a1bc430b4b458cca1bd22b4d3470ad100360068b4493c300344f049d5801a27523d0c00d0f41011e0068046909b00344264829801a20a23ccc00d0f3110ce0068432a26f00349bd449b801a126a89ac00d22713b360068ecca25f0034a7e4099801a026200fc00d003d44b60069478a25700349454351801a0d425f3c00d17cd1d3e006874ea24f0034a305125801a4df23aec00d0eb93e0e0068f829e4f003479345e3801a178a15ec00d057924a60068928a1f3003493050e9801a4a0205ec00d017900c60068030a0cf0034833489d9a0e227278cc505103539062fc8bde939f17ec563451f8daa15021a9c7c508fd0bee85485b480f301e45f2409f8376041c9dd407985f6027c87c807906a62d9c5fc84f921d10d4e9a0835280f343e45b382fb1e3244944e78bff17f23ae47208ba313a2182458c810d17d6241428f87c7088e1cf40b983ff00f2108a4e7c50109f2273a892cf1921f22d9c04f86d30cb221545ff8bf91c832b1c2fd84f92132390458c512187fe13b278cc09f0cda4de419e90f90da619645b38ba317d63c644e88855158e2c64a3e8a5c9e33140478c5115a49213b287ccb6717ca2f7c27f90e997d63c669998b189bd3003405c952326f5027e04f8c068e93182485e409fa652313c1e08be505f62d9c5ff809f0e922fe427c8eab213249342fb83ff2532378c23290f9180534561af8255058e0a5a3a4d115001a1b545d1891d0cea4b4c9bc833d058a0d5c3a794bf036e4a0c8588534813f027c5f2462ba18218ac949409f8e9242645ef8c0721d213fc37387c1013e2faa411c6091e310d4e006866d19da3c340eb835306a21d3c9ce84ed1162492205ac4ff104618a4315918701691ebe3d78d1490fb21bc9a3887c8f17156489d42fb97ca1e2c6f483ad05f62ffa39cc3372a110bee5f88b670e722b1c2798b1905d2042c10682fb0eea1f1444e8bea8e731b4c32c83350c1221548f389d10e722fe26f7c6012abd1e2e5f28de90cda1b4c3c585b716ce2fc458c810b1bdd1e2e6f483ad16ce1e2c5f884f317fe2b1c58c85fb041a4264371511d8c02378a3c5cbf10da6196442a8ba3163227440dd878a9bd32f946038b6717e22c6425f8de8a22b12945f551058c12023414c50f9963200861748020a1eb175448f50eb8c3e0252874c5f917fd4396a449184a1bf0ffca9584eca1b700344ea95010061435e324864309d2179496950b38cda132470045a3801a168a700c00d26821e849694c059c023012858c6192569426e36a8544a1331a945b35097a92e0642842c6a32109423e0d4817503b1347606d8d1ca11708d4a1b508381be46fa7d2cfa5024d40de80f8fdb0b1240da7f2c6dd066e44d26c7c10b1fc935ce6b98d5f0476363a840c6030bdd417619a904b8c061aea73ec65b0c0e42ea739ce7d19f208f4739503b894e4fea807cd13047634421b6c36d2a7604ec0988ee50476344a7b5cd431d9604cc7b54ee9847a3ba27b3ce5b09921914247496192c23d746a8823d1ecd402e26b84069feb181caae4ff18ba622127f3c6a329813f06255881a9f53) (q (ReplayFast.packedGroup 6 0x2f76620941309e631e25bacc7909ee280a5b1cb63095e2dd25edcbdb098212bc60b4bdb97b612ac5ee4b018cf21762554c4ff18592a8e55184f9155126a64d284f513512bee57d84f91601271627989c4a4b319cc729864e975b50d45d65251820e0bf41238142a49f06ec86c523f85962b7a91ed2c5246f3e7468e8a5ea457134c81a52298c8a4de2913cf2700b52a7e27e8cb6943328644ab8209153d46fe27f862a9d77071c7c54de99d76372409a8f8a935706ec4d54b1d816e37a24ebcb1d13ad43664e481c7140d3c961e19022938f271c0dd8f25178902d625b80b49e57034c79544998cd2126241fc0c1107d0c2e313830a8867009c2194e538c8e394a845c6dd21b103ce24580f29de3157484541598362056276ac6d5237d1e6627c8ef08e1713e476a43c9879217ba217c653085d019604280648b8f0bcc3cc43478b8e0d1a1e6c4f107990dbe27c836e8d4f0a94385430b8d4e0c2a290c2c70a4114a620685288867006c21940058342001290ec6a52685486e2ff946aa42b180c9d852078bf6505a2a7c54f0ac9271e4e381c7140526ae0e389aa964313dc59052058c0a15f28fed2c924d1394e3268e5309d50ed602483b4a3f743a40c551ed8c9e468c24594b6905f01a44174c2f93ca13dc61751b5810a0642796c4f109fa27ea620d41318812eb67968baca3430754a4e80ef2a5d467627c8a88a2e702948ce4c1f98ca13ec60c4b8b983e140c5c549ad98de170453f47d18fa226b428184f718192c7627889d894c713dc53149a7963a269c27f89a4963b14042818b1c935b1aa43e89173135911fe086847ea2d3262c2e08a10a1ff140c506507f95163c7e2558a7e9c87390c4f684fd1889390e27c8501140d30ee5a484b7165d305678f8e42982345a460884f51875276e4ed8c14984743fc8d08c22982b46d44f549ef985213fc62849e3982a27bc27f89e2982b14042818c149deb41fc28084ff137d3a8677a8a6509fa25fa4edc50109fe276a0d3c439034d29b6750850114d947a630491089ca7394c9bc51c7a8da36741f1901c983f27ec27a89da971713dc60f4b71971613ec5b851c58cb618148f35029840e2972315d0290c5546163708b40a05318c423e4353a97204341a987749c2b0e8c5f346239c2a188c33a84cf0b7e15448e345738cb615cc8e24d8386721e8a5ecd3950d91133e2df8bd90c46133c1a791851c2a196c33c85511b0640a28c1cca505f940a633a8285221e086489381ed0652555a6c1c5b70c0e378c8548d828de329d42e08c52899f188c33a93790de2188c33a9379099d2f660259184899f38548c286230cea196c33c82850b6e012c8f493290652460ca4c84cf24e63b344b6c0f9063d133e33c84cf20d60ca48c28201050a16dc1799127225e4e645ec845b072240a44b6902d07ca102c5ef51838432460c11a831ca3d3154433a865b050a16dc8f183a1046a44b410c803101f2084c3a48328a3c715449d783912631474e1038ad6a0e32c145ac9071161d1bce27d86f31891472e36e9086a07740ec9e48c44a07713e49eb46238b7e188c70a8a5b8aa20a142db83a32396296a53cc6e114f2298c65cc4ff2075188e65c85c10c46314c65186610b822d4c6c78b988c4738542ff8cb90b962c6470a85b72796154410091d318ae30dc259862316f5474ea1f85b7097e042c90e857c9973461452c8201197103ce079945e9d432984281898094db13fc4bf4a5994b212ec53a46f194da3a845458a350de229d265cca351536188c52346f18de229fa331d2931972198a750c5c116a6314c7508c90a39f2a2c27c8a748b7f16fc52e85c1180516fe2e585bf152d473684a88fe986b0e8c61a51cb846a30d28e3c2850b6e0eac1d1933d22c9461670a85b710a52f665ec85cb18c7461453a4c358aa20eac8b24b5586f2151a4aec3e307b6340a0f2d31303c9198e4ae862d0cc61ddc17b8b5494db318c53684ab1869318e25b84a518c6170453d4c438472015a61acc430b8229c2536cc350b8229b28e2c4870c9d37560d88dd4a3870eac8954f739b3e3a7409a8f72a37f19d41ab86cca37712cc25f8c32a36f17e4a7151b58a0630428d2c0190125390e7218c78a34313fc620519d83960cdc0a8919b8862024ca97518d83960e1a8c3d51f0dd5461627c84ff14c945ce27a89e6a2df16c411a9164a2db1974236864ea2d72c9c27d8b4aa2cf456c01851658cba419c896475da2b61d728afc6491052123a8aecf09025e367252dc67726320e442d84a5994b6129452c515b8092123a3f2c66109e214243f25159887a11728abc51919e1455632f943e82df13c40b751538d4a469226fc46b09ee137a8a6d16122774b1c8bc47a18daa1e8289cc40309d1447611a85b0a20b15648964ea189f23a8287fc4fb09f23042838c34120e142661a680bc877b143c25583bca12f449c327507d81120ec2051c2a5014540e620285eca05702340c64d8f897e363a804c79517dd401e0a286ea97432e840468ec69e231b740ea800e9d7309543634e4189fe1eaa6f0c61b0c3a02f217dc2fb24a52f26329932491c7041c6f341878cba421a0b7c4ab1e31046e0b784e280434ca4010407989662faa010cba3030e01e484c802116ce2ffc5fc89d1163213f447182e9020e2fc4873846d25323902010c11b1792008240dd067091d) (ReplayFast.packedGroup 6 0xe0447f83011bc23d640a88c631e31171e42986790542176433b833506ea13542ff86230cb6395c14d868124ba011440780a507021efc2e383011eb24e6a150d0cb28be4b3c2ff865b160219dc15083370d760dfc0c8930f008a029c1d79135072a54b2150c5ff0cb6395c580867906ea188c4f493c1249a0a84796437590a60dd42a983ab2afe0e8c2ff865b0cf218ac7ad4375958a0dd4429867916aa3d6e1d5957f0746449c32d85ff2176176433b8f5b26ed2d561ba83ab0746154cabf88530bfe196c33c862b8bb244b4243921e86eb17fc32d90bb06ea0d3c6f943758bfe196c8e586230c560dd436e88530cf2176433b937b0f1616545de924716a90dd62ff865b2396214c3118679272e0dd42ec93c31da618aa9e1c8530bb24f0633b9398a72f17fc32d9396a72b154c2ff85d9259e4e5430d861d2716098c2f94a398f5628e29dfca3306de28ba9ddc6d7030d4ee627d87aaa7672a2c27d8a669c2b0eac70a53b1a66a2d047f38b24a37f4cd459291bf165d46168c28b2ea66b2aac2fe8b249d1f043499a8e8f0cf540163188cb69da718647694b159f6a367c123900494971eac65b86a51495242e48584ea94ef29dc2608b1480f3131c03c4b35a7f64ec24eac09d04c2275494c4b1784c2397c907861b080d29de59a84af162d18ae340880f0f7e4934536862b14ed4ec69d88c1896d30ffc1cb8745180210fc5b44d1f88fa4e2468f8c56a7634e242fe928096032c0442951cd8b2647329d3c083011237847cb539b94f229d29ccc5ff10a613449478f590b2a1e2a696d50529dd29366968a4c92f7140c4bd53978dba1aea3d7c4bf0f5d1f5625687d4a72b53bc47f826301764e2a9c3d38715693f3e1228fce944750545744a1d944613e450e47838f062a629c8c6a516f51bb605080ad0dd933a603a8071014202b4674538f9872419a9c6d57f0c414bfe3a7835586aa4de2936c4151ade08ec6c642fb8ab20bea3c1c78317a53c66545926d150a29fc0a292ff1e3149b65428a7f24da2a2a310c6210c3e02f29c4cc130bfa2b5a9c3c5fd16e54d969b28a90a6fb09541f9920ea4b311b486b9258a6f74a3c2ed53778bfe23fc854878aa6eb07040b753658bf2299a926ca250bfa299a773cf5d1dce04bc6b24f2d8cf6493440786a50c621efc23e8a3c9cc339845794b759e5a2dd29a9c6190c063e5a971d2e319154d2e3a78422a54b4a9401051d78ca6475a9a3c5f30bda1884974534389924282993d3c327b14c260d686cc9d97134c9534e618bfa30aa6a1d4a11cc2350c0958eca8447322c2fc8c24807300e41114e71914e39c2443d1a3110d40e63cd80b91ad92b3e56793088713168c1c480309f2f3e5c03a85a3207200c2700c6291f712b4e700850109e627fa4cac9950a0213dc56947298e52053a914c14709c5265e5b984ff16f526564ca84f3132d437e94c90df24514c8e5c784f916f54c769f4941ca6372af42fd8bcca62317e43565243a4864a12984cc290bfa2bba980d5291a114bd61d08030a5df182c7af52e59e2602f295ac55925b61d8c2d6401d891a00723d6c47102b5150e2a1812b0f593de629d81b50e9d38d695a8af299ef33dc71a8d089d4b36bc7bc81351d49007600e9286a5c717ec57452e19e4e108a4f8c4f30a0227c296cc5591b024ba42f952d58bf6267a969d31b145a024c052910c8abf4b4c64e43fd8abe0e261c483fc9803029c054862497eb2fd4ab68c00a5a717e461552d18c0248bc15f85eca5971b6434d4c1d89fa30727dcc6531f714b262ca85eea2fb1a8c3528b869eef309425b8c12990345f464043fd87fa48ba787cda31eee04bc78752c78d4a2e5a58dcb1b15d617f461352b58bf63272958c60305353c16300929486470c8c78251bda37a3822952c5d1238d393ea2990349b7f136c6df4d259f0e0f747c04cf79a4a04d47274cf599ea08ec67b529b805a0eca8f7ca8b0896299a71ad4d71a4d17d6a9185f4999b333471a5025a15247bc47f4d7ba53635aa633c04b07613016602891b18cd160e7ed81331dd516062c085830b0a40922c0cfd50b023f8243fc87f1ade16046bd51359e4e483a2fac45f087e44d405785f49c6b407c71a8d9ea5373f541ee8fd8a52b00242f7528fa152164c47f528b880217b2944c0db29510afe15f82629f2f17bc2f880770b453d8e7c58f631b913d667ac93f51ac209047d54f599f9e3d647cb528780920eca43fc58310fd23ce2bc88f2a5034fec56f526f814e02dc0ed4a779a3e29da923c0df248d471e8e3926e98cf130c2588c66999b33346ce83d91b3133361f08ccca4ff0e9422d51098c0a4422937cda320620f748114257a4de095a93ed1ef012949e62258c2a84af319464a851904ad49be9d3941b04ad49a611a9558a4cb1d5c1295263a1723a023a9c75304a51fae3f581429ccb35447328d4c9c0330f427b89ec97b719d47004a9f953e27e627d84f50a0627e254fc6ab17b6275c54f84f718392b264ca850315912c862598c6c935326a42818b2095972b2c28184f5132d2b2e4c984f71595498633a92d293b313dc27a89d8a4b74b4424d912ca0d31994255924c98bf525462f90be988317e43d544638982519c2319068885f19f440788110fda10ba31ac07500e24c8a241c63509051c2e233870a938b14044e24c1789f61bd23e8c6ab0fa1))) (q (ReplayFast.packedGroup 6 0xd9e555820906150bd630c8f948193188c1b382f501920dacaa68a9a86df5534535436b8bf230b21b3c2f50456327a17ac0c904560d9c53082f52772168c53342f581920d9c17a8b8f188e2a2a1b3c22b184e0dbc27d836706d60bd48b188170fce203c3e9876f0192246419a822b172a42fc3d58101098a100463f92a90fca06dc205818b028a1382200c1010cf23b2a1b7c2f50456322a1b5c2f50cc21a84064822b06d629843d7840106de28ca3d7c22b14c219843508c170d42458c40789db18825604538436b85ea08ac6118c4d29f231aa17ac91916c608ac06487af14c20d9c330891905ea10041b58d8f14750dae8b1880f04160daa17acbb50c82180c61f91631022203c35089db05ea0b5c5328a4485eb2ed43019163101e1dec19a8f1105260cf417a8255241a28f2465cc270f5613fc62647af86ce032448c822b0c062ed461f864111960b5c5328c110f5d299699f913925c9232e5da860322c6203c3bd83351e220a4c19e82f504aa232a522c6512a9a3f9c5374a3396de311c53249db89fe276a1b3c0c904560d9c5228a3314c317e42d19364948b47843d58223098a19846dd94b1141928ce3d58a791d4128a64f485f91eee277c7478c1291974834522436792322d8c064822b11960d9c144958293b717e48d848cb8456276c3d7d3bd1899168e6238b7286cf4d941b3440196d6311c5304367aa9a29b43d540c981922d6213ccd7f0de90326115867925862c9448c86030f5e28a459a822b16ca557446584010192182c5a483bd1671032632e860306ce0de472b82d7066a397c06482790bde559c62140c9831a064407781110b463e5c2f6815d01911006301955d119617e461f833505260a6c12f82610112419c200860b0bd234d42748b3288034ee4833865d0cf228cc661857f0ab2459433b9253168e193c2008301061e02f40e5838299874c4c7f84b47968e19dc17d47af923228a45928b630cc21eba17ac6791fca3c4418285db05e92cd659a8b2523aa31025b2cb49016a2cba59acb3516c719745da4b35934e310459247af8f5e2cba514c22b169924661158b3512322d8c56786232aaa5534514430b8616380437a4b6396b2246659a822b12322c6c31192fd144a458c40787ed29cd246659a8a351556188c8b1880f0fda246259ac22b193e08ac5758b4d0456188c8b1880f0ede2a4458bd47517290dae085836a950f56044d34a798f5655348ea4a4d8982184217accc3198e08f4658422b822a2c0417a8ce90cf208ac1d583a3224e19dc2a8832924d230d2456c65b0aa20eac1d18b35162e30d2115cb0105ea045433c88ad0c0e432c7698de3072652dc265832901ca3dcc8c8822a915b2b1445648c596c612945b248ad822a19e4580855105ea432caa586770c461a0440787bf0652517c46291cd115a0ce490a8a2d09a24abc13c88ff162a16545438a79149a41d2462cb0105ea181c865945f259e04546748679115a0ce490a87a304be1b7c46280b902a247ea462c339274e06448b8829a915b19e42688679022a0ca4865945f05123a7217acb01022a0bd433c83291c5522ae46288ab068222b2715c6770aa255fc61a82f124d1385e32d932d08da347e44d8c34966b4cb4236912c85eb19e408a8b0105ea3b4c26a845b01ca0b74194902d162a2a7e8f78a5c85eb2b1408a8b010bfe19e43118681101e1dbc3df8853166a347c33b94bb0652385c3bd82dd259e134494793991f6a3a743c58a35291e0bd430e8a9f04c63ff45144e17932e29548df947515792cd67188b349a3f1a0440787bf200a347a696c2071f45318e8c785448e13031c384440388064a125fdc60b29bd2cd63558b3527112d56194903495532dcc5928c5f13bd2a7ea32834104aa34b2525c0bb2215242e20a926d1ab9210611a83248ffb00640888a2c8eb74694150462b83aa0cdc8cd45c79552315a1e4c2f10ff90dd688883e4854307548d08bfa822b0dd448d8115074655fc1d591270aa617fc32d82a1160219dc8b291ed00562c5c11a85c707920d9c72b831c8b8f0cdc96943c990a62c041ba86790cb604542a983a32afe0eac9bd91652446186415094c3225a121c11a8b170c462a7c7ac924d14950a8608a83a32afe0eac893846d24e62c0208ac37520d60452119c233252904562a9957f10a617fc32d8679259e432c15085c7066a176408a862b0eb60f2413c83792196517c0c8475b866a0de4a2f9405045a05449d3462b8bfe30fc19a957f05364abc47f8de10396540a08ac8530cf2171c2ec86770bfe0a841ba85532afe18ac16c81150cf2132ca448f7321721c44115462b822a0cd42ff865b05362104022838307020c4618893dc8b8f432c96785530bfe171c315948925120b7c06b822d290e4e042f9462b90a619e49ca867906ea132c2e3833710a60a8433c85d922e6057c86592cf2afe0d6ca2f93d50c5607440bb8de129de1d8c715462b866e06441c1804521a644d22e3c2a1259e0dd42a988530bfe196c33c811526d62c0433b845b272a171ca4482df06ce521c05294ef0b2a302c485831c8b8f132c429835b0b8e49bc13194ef1c2e16544c794831d263acc73d8e8b01a61d6a2e3d57f2a060e0c07090d31bc253ba150d0cb06ea55fc42985ff0cb619e426a945f05420cd42ec86770b8e30fc3d18e5706fe0a6c0c58089255e) (q (ReplayFast.packedGroup 6 0xe8c84b4b038caa195c5964af98ca646da57bc8370d892b2e6498ac989f231521c2d1c10709224e36c88929543082c1048aa0950718643c54a71959229c42798a82959313c4a1540e1810e0382554c50f0cd21a847dd926b21852a8ea148b48951f2f1c27c8bb2950f0b2c5554a1d8ac62b9c27c92f7143a082c5514a7994f244cc5124a798412083451a4a6f8e722c6a536c5fb1449229e2c794d480030004453826f1d0d29963508fba89b344fc26c4a6389a630148304a618d621ae41c64a3b980a134c82d4a39a8b64e92514c337069a463250ccc9309f630aa500c6490c9a555a4fec0a70c02437c04283ff269527e61cf83a717cd278e2fd89e293d31a848a849e3841a3ee24efc55907fa4c624eec44b252d27666499279180d274e4fc89d2937f2d2458289bf1671275e1ff92d093a7275c4ec8c1c939f387c54749bf8d4a41a24bdcbbf12f526de5a584f9166126d62b18a189367378496d49a99daa19d497f47fd81121ff24d3c1cf2a05269611a9198934302bc85b421386b2084a4ccc0751bad264e3b7877b0ecd24960468339258a24940c6499184c2297a4c6cde1000d25fe04683390c0248dc52f8f9d258a063412f8261247203bc1719381084525ee5d784f117612076a28881c92f3106c8e5463d8c120cdc36b908d011a4b14a9780ef0c7a4a6492f40cb81a6032c6ce492581de517a31ec63d0d99011e421804691c718041ff839711c637843a248e387fe05442764859a2262cba421c02f1bf920062878b388ecf42fc9ef94da8eb711b4532462b8c561d6c886474784360322377c9b10a022cba31dd2ef1001185e04583b28acb17ec555455b9c062fec9b6453f8a7e13c427b8a068a7f31ec27e89fe8617291418540238456008c61382798456008c87f822b0046188c13c853f0aca199437a86a50ab62c0a2b2c623166e156e0838a3a8a7f188c4fa86650dea1a944dd42798456008c3118279141a14fc332867d101e1dbca5e8b948a7f008c1158c6a88f731b433288e2885f203c40c876f0ef61e5462f436f8cf246ec60742ef8d424b1a0cdc6d501473b5433a86210d91008e051819b0046188c177954d1d4210ba177caf923aa2c8c352855b163d008e051819b04f2277c05180c904562eac011822304e64dd460c40238d56028c0118623045636ec111892518320704332861709563f04703880f11ae4a0c288850d0e6e082c19f86eb105e05145f44279845629120cdc0a30046066c13c862305de55344bf836f0cea2984531842e86df028c011819b04f20dbc177c62315f22c9c352867514c22c7c4d48b4484f308ac4ef8a450c460bbc33e880f0ede09e2177c65f185909e6a5e8dba8337188c05182790c4603244d29555033509e68b188190f2a203c3bd876f01922aa45848b5b02d3041c7584023804627a4311842f0046188c1158a291489008e0518623019209e44d38ef52aaa264c30182ef13c6008c27b8501181a2dac6f98bdb067a127c0b440238d56498430c802313b90bbe8b188190f2a203c3bd876f05de140462f8b6a85df458c406906f0cc21aa432889b513a60ba475882ef08f618ea13cc0a3045609e4311842f0c46277c5228c1316e630b432f810d139d0d9e0868cd084f3188c8b188190f2a203c3bd876f0f5617ec05180c903362aa45d38b091d9e2d6a0cdd16310321e54407876f137e26d44d2917928fe3ad46239161019e1d9a051c5f9014655340cd8a6f0a0613d45368ea10cea29844c1419b8146188c2fc897b0a7e0814aa6836704ca29bc28184f509fe066c13c80230aca28044fe8eb506820954413860b2acd15962fc954d04f2140c30186230456490c24f8681101e20343f6906f0aca2634177ceb506823ae213cc50312f1066e4f189b710b221743308eb50682374c377829f04b250b441380cf228a10e40cd870c81470d9c132897b0c4608ac051827914de1d1c54342798bf2268453c82790a0626a44238843136611b48b183411ba6203c40c942d104e1dec3ca8439033645e427582cd05920514386949125464514177825884f31a943d5827881470d9c4bd86230456028c53c8a6f0e8f47544d48ed5230d028e13285f90c4626843a38503108e210c4d991630682374c40c942d104e1e5421c819b014645e23a3c5f90c4628e21b3c5f90c461d1caa689910cea26641b391d51352298686b8e5322d90d9e2fc954d06cd26662fc8a87085d26462fc954d159226cc712850306151d1e2fc8623045628d4aaa853f13222bdc32e802314c213ec2818acb133249643a34af78c4655542fc8993085d264631185f92aaa26443528af70a0625d257bd5550f56445c37a4991932253fc55c4ac98bf253fc4d84a798bf2269c21749a1934253fc583497b819225ec2fc86232a9a268c57b85030d4a1bd43328b0a92f70324311897b14c129be2fc8623085d29862fc842e8c530954a32442f8ca210bc3148627264929162058b4c91c7283c59088e3172d264e56484ff0a02264a51dcde50c4e18cc9f34a33891e456ca92489d821622724ebc9f913ad1f962ff87e4879315741e449db8ab237ba4ecc4f113b1246619c8ba0823713dc08d41a78562069a1a9c50106a520769a090da8fcb02ec78543718cd220720acc37102b11ebe76292a68b470a8414591ca81934ca4064440b8bf22c92200d5551449) (ReplayFast.packedGroup 6 0x2d9e00d9234848b09145b383e307b6352a5b3cf7b07d2351a1b4c6dd06d2151a5a7c0990a8d2bb60e880bc95272a4c9f14aad8222419a549ca93169e4aac5564a9395262d3c5764ac7874208aa4e8d27b1861247619b865b0dae4792362c66f26b904563628c070c461b146038b1916ce045410091610eee2064627867c822b2d9c3628bdf181204545d18b19004224744e88c0704562fc45638339074a47145f28bf920d641dc3408101201220625f8c22b05d24584474877710320e9433e865f20d52b1e5639029163104565ef8c0900421b14603865b123a274419b86d723ca04541008b1916ce45843bb881900f21a025efc6c5180e357458c86c5180e458c407876f17be08048b08b6697bf2c643628c070cc208ac5b383a51b1e2f9248ecb1902be1b14603891d004608045f8810700f24bca37ac6ad22321bd248ec6c5180e24745ef4bf18d8a188c603491d923a2ffa5efc6230d8a301c5f2850117bd2f9e75f90be97bf2b14747491d8d8a158c0108c071ade30223cec66f17cd1b1658c8b67123a2fe43628be502161e72537c1c71f7d297627c810b0972335c367479da9da2faa362c91d17f2360456386c513a213f40de8107296a42fc5f8877508da1cec9788173028a01ec9e38bde8d8b360456382e9123a2fe43628c0914ba4d343b7878f26524ed45d146c59b022b1c1748657123a2fe432c8d8d17461b6c19390fb066e127c5f586c514de2aa427d91eb17bd1b161938beb0db628a433893670d7a1e742b78a5d269a1db483786c5067a17fc0f28a389b0324745fc8d811b76375c6048ff50db6366a6ebc6d31fe936ee48e8bf9004230241fc8d9b974636360e38d7f17d5360648e8bf913a213f40de8107296a42fc5f887750e76401c9784d7fa9ca185248ecbeb1afe2f94a90891c9aff2c6408582e905f21dd43e2876d229e35fc60484a726664d8c69784ff13a22fc45ef8d810e722e8a6c0c2e9292a51940a282550c5d35fe58c802114ba1b6408590bf0eea1f145f59363265237cc4e88ba3067a360ca3e8ac6923b2e8c338891d099235fc3d08c089aff2c6452e834128fa027c563951513a12ffe1d28bfe9adf2d9c6238a5c9abb0084604866117fe2c645b3834714b90d9e3df876f0a020d9a698c201019134964078a1b8402225a4dac62325f924667078e4c91fb0a9c5e640339a4a00cc0ee84351dca1b64264882d0f0a1d3c1d38d8b035a419c420c64d0c8a2102019c033090e23f448c82dc91fb00cc692846f136a419c1d88a1b11fa104c20d87b1039a36043a748fd9a6211bc3268649105a4e4c47e4a1b83de0a5c10d48fd91fa16540fa92da91fb248c0ff860111f926d60198d31090e012c1d3846d123206dc2db8a1b1aba2f344da8bbb14aa12c4a194d5d8b6e2c6c6ae8b4d15d62a44153820700c6355a6aec65314f215b43fa87ef0f2a0d9468d8fe7159a0b2c5334d1b95ca0b2c5424a1b96362ffc50d856d0fea1e545d18d1b14b934c63228e5b03ba121c34b86b31d8d00ce692848708de191432485cf263211c4326865d0d2e1ac4019950e9a4b02bc03b80750c92349436c84c90a8248bc3c24d25815602840ef4d13842e08540184d118ce20ca2122cd251aa1090e1228d111b72090c6b74d11849a09047f54245a02236341228fcc9a1f124c8064cef8c9e42ac07d912e961b0b0ca9c83010b3d2aee57381c712af26d44ab8b0d040e2aea56ad0d9037a493c5e34aa18b9e552a539cad514e62cb250dcaa11435307632e83a7220930566cd8da109b634c241acc1d182a31b2098c13102663542363c6370c521b1a3f2d20f0fca4ba2250c4a10a1e13e42338c49285e20c441a87bf0fce4fdc99b45698ad221ba49fc657127d08ce407880d0fa641bc2ad40c5818a382a0f2d31304660792673c1171cc532069f290aa983b30546404495a02a124e2498f0309223bf220acc1d082a339c11d926d092a344a673cd5d092a344220ac415048e090476c48bb835a3c3209bc13927da04cc71f404d809a339c67788bb026e343a677cce719de33ca68bcad705962eca5ecc39d17b1307660e84951dba3ba468b436d86da3d626a1ca7f1a3b48fc5dd4d1ba1da2b1a67ec61905f5334605d91b8998f4e4c8a34cc39d4633f409c812d1a352ebe0c88baf031d310e38c80b722e1310600c929a878f31041e385c9193131061e38a9698473f8c6d68245208d1ec69c98e80856f0adc3d84c1da4da3e9a4b4cd4319ee231c4b4824d048604a46894c179cce352c0958ed0982319c49654c0f809e01546cc4c0da406407a5fdc43f01292fa621f86249403191450041e98c46209a029c05303d12f9e2e78698854f2a441658aea83d307a4153871e977f0a6468e829a82c7058c79981631c0a39625d8d48128d21ec21c2c385070d0b061d5906684270b041094baf83521c62584c6750cb615bc5844ba78cb22e9a4b6c96d0c9d2e9e369885488ff140423f4ba187fe486a599c5531666214a5cbc6710db21a621cdc39907a60e6c27448938ce2224a5b4c6050aa62da25b7c5ff23952d962a9929496b70fcc96e4b4588da2d125a5c6230c764a6404e833d0ec6302a5a3c60b16692d1632e804b26052cd62a98396966707b40f24b31837627ca593c3ab224d2c8e2ac876325912c8611c93e511b12c2e1d083a9224d2c261d58487160f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c04409826909f1031606d8fcb1ad601a402a84b51fb210ac29780bf014a10242f48fc9053e03148a2875f0e1a4e140d08eeb1d2a3cea062c269053e0e4c02a8259259a078c7c8912f0ce603140d081a51e7603d477546738df232b431f437d9ad606dc1be463d9fc218f4339464189ae4e2a31ec06900aa12d47ec842b0a5e02fc1528f2b0f661fa472a8271834a09c213fc5c11faa3f7431e8fdd1fae01bc06a8f6101ae3f2c02a84b51fb214bc13f8fc9053e1d4213fc04501ae12d47ec8641007209fc3838579243500e66b58bbd00723e42320c4b51fb210ac29780bf241118f606b8fcb096a3f64215852f1c26035402a84b51fb210ac05f87b30c7a035c3208fca8ce73f2c06d8f6106fa35aa320c2a5053e13e47f0463f97c6282231ece550e1e245479d462d9ad600d47e584b51fb210ac29780a7081a1c243db826504d22ef49748fc88a5f14bc2e0c0a9240514be25a8d7a89f317a47e444b59ad603747b0837d814a04d4387913f1cfd09c679d89151dd5017e100885280b3017c02c931c83a3443c725847680b3473c675932304e216dc1be903b0c02074402c86ab151e26047cf834104121e3c3c687ed0ef641bc363856686fb40ec1ff81d100b22cd4907860b04aa2a3c1658f9f06821e3c9a8877b0c5a5192138d323239e12d402c82cb207609945d0837d19d64534551405f80be188c56585b7099a228a02fcaa300be4c8c8e785532076074402c86ab040e51d43b98761263a027412a827105962a3a02fc4f91546260402f805889f32a8c02c86ab09f2083429785cd0c7914be9918059041a45843b987612076074444089db12f629c412a920689f340ec5ee88810c8112d60e88a8e872f081c40788190ede19ca0e8c1d120750df602c8265143a2b9c27c8a7283a3074431f86232652016413286a90d560df41cb89cf0cc24efcaaa9449233a29ca1bec5c103a318fc311932900b219e41be89b7096a1a04407876f139e51d410381d086fb18fc3119163101e1dec3b786610a5e390c19b931d251a154432d86772682016413286790d521aac1be93bf072e42fca24810104020ea458589e101ca0f2412a927516960514471c37f03150df61be931d0a5e0164132910f0aa2196c9a083a9043244b40f688f311d521661ff87e486fb390c19b931d251a14bc2a8865b0cee4d0402c82650c7e19e41d48b0b13c2132c072823516960df47ac4641991213e4625452fa39e14bc2e0c63f13025604551452fa646390c48e8ceb0c7e01642978c910b82458c407876f28ea2a8a297ce43263a24746758b470c7e13e4378852f186d18fe72183370c7e0474565463f8c0240ea31ecb7909f22e321cbca4309f228f20e8d46309f22e4202fc20d0d564b043fa877722c24c8a02ccac903a2017c4748e432076288c02c885917b9074672188e92076288c02c83ff13aa074402d93411ebe10fc3208397013a18fc31e46418c824a6231fc2611c8d18f63048c3f11c50e5e32586430ac2179c7668a5e83a3182431e874924aa07440e5863f0c420e5a564ca232076208c474c8e9207526360c782551dfd23a64c68afb159223a257dc8e915f6288a42cc6ab10b12bee68a84f90d562cbcaa691ce91d3263464988e9151d216642c954d14e123a65118d150d5623a457d954d148523a64c68a231a2a390c68586ab169255346be82e90d02215c4748bed1031345672180fd1301342e3118aca97f342fc3b6914f05d20ce452f8f9d04aa0b1c1998e11028a06dc8154a2f8c4650b24c9c1b7132526364c68a2293ab054c23a93c6931b390c81d8ba71319264645d81de931b390c19c8a8f2646263427c8c95180e2d224c6c339165e301c62b4981989a13e4645475984360b747d6467385fa0b2c3ca875921da04d412944d58cde1a5a1f2c981020e28ba1d0d38d0c4903f619c80fd20564b14077899081fb196c07e85531322516402c8d1527262634685810f07420ce48f584130af242dc3388d1109aa1b7c07283e50ce6393a4c8c3a1075255fc6898991006103f61d08339011a063c0d4957f1a2a154c1d4865b23d601645fc86df13aa28b496b80fd1d2d3456abf865b067247ac02c808d0c0e479c849921526de097c8744bf9867202340c7957f0cb6154c5fc80fd01f646ca685c059246d263602d80dd13192fe602c8d13246d2636230805a80b3196c3a4808d0672181c2a991eb2afe26341d2954b00b24f841bc81d103960a5c12f80bd07f64dbc5f488fe931b0ea4abf8339131a4b1481580ef0af2297c13092f4931b181c32d83790af23e7202cd57f0aa6023419c86070cb60e841d2954b27c20de40e881cb052e2fe44c68059276d3236a5c876d21ba453c933937d24e92fb6100879517d9020e3588339010632346ad4c7198e2040485f876d0ede453c3c78d15241931c60468339258a063c0db8df0981306dc3b34c0786820234603878f0ede1dec85f8ee129b5301ea3f9179036e0b1c8158f9d028a31c24adc65512b5120e3e2848296df196c5b748258a0a13c4412935b0fae06dca0c47cda0ca1f3424c4bff8cae4c7a41cc413212220e422d91ff075a546c9c092b68ad7042c685856a97f3485c6f04bf19fda404c1208dc0882b10547ac4be5806a00ec6844bdf89e6533c35b4ba38a1e3d946244b038ca62c0a2a1c487076500062a180011ce1) (ReplayFast.packedGroup 6 0x19ec406906f235a2d0459c846b0c020e7c1d380e90ab2459433b823519fa0bec5ac860b269103a658c862322aa19ec40687c9102a1e9c59c867916a60f4c2e883c320c6414c24e83ef088e1ccc095952881cf46b45a08623098a1a0440787d3167226c48bf8b04819b455c58240c792762c141f99228817f1b545a480bf0daa30ec5978b490c461a043858b38818b2a1c51a40bf817e2ce2060c62316ad02fe36b8b0f038e05bc8d68b4080830104077817b0225026e19c808d131a297a04bd4d31b4901fe1a081e880fb28c41048aa48077086c01d8aeb169a0ca403f403b812e01f453c803b1556026cabb880e813719f43328ade807701f404b809b14f2086c16e80bf161e2a1c01d40bf80fa025caaa409b880228d204bc62300f901fe16e88fd1a5a2a4203ec2dd0f06086c549803b86523e8a01cc35521d100de73a8e8d048e33ea01ac6b90d623db4530402581ea464200cc44b0229004626b9090800b067c7b08d6b04d2067c7b080bf000a3f6429d80111ca2076a008c19f1ec200147ec853b002238646b58035018202fc0af846108b6109421e843b08123f547eb807f071e03a2008c0051fb21074008800508b63f62008c19f1ec200440c08e7f000a3f6429d8296802300144d78fd8800b00dc002819f1ec201f46b58019017e00dc0cf8f61002201f40ec803b012e026c36e835b198a00140128fd504ca030c146828b1f962ef4167803880fb00947ea819f1ec206ac7758fdd092e111c6bd8bea8077004401b8005033e3d840e78d6b0076006688d808f1cfe006409581271dd500ee66280bf033e3d8400280370022073c6b580cd0dba0d6c0128fd50852015414680c31f220a0c145807c802300947ea819f1ec202fc01b81db03563bac7ee849703523cec03581ad1fa6064c85c81dd24de10a402a8005088e33146b58d7b019a04ac73f83f52236490420487491f961a9c1518fe1228618948a08010806f00947ea842900aa0014223819f1ec202fc0af818102ee39fc79d80e71ad635ec09580371dd606ac01d81df018a06847ee40c586b635ac066806b198a03141b983791fa63f2c65482a31f924d145158bbd0af22ca2062c045017e467c2108f91261e0b94141807d9f962ef488f8fc8807700140cf8f61030239fc6b581391fb603340bb8f3b030a00947ea842900aa02fc662853d1fba1aec0d08045233e1084172809300723f2c14186f91c163f22012cd6b000a067c7b080bf198a009473f812b1dd6031450091110b2e0aa47ef402587ea060488d8421018606ac7428582800b001403e819f1ec2489418d400580fa38640638447033e3d8405f8cc50356463c09389151cfe00ac01280e31e7600ec0d2816505a63f5402a8d6b1af604e45f58fdb04b20b54269853d1fba00140d08fd704e20cac18c8fd301ee0acc0a6432ba8ae1b243a642d58356049c01680190d1228e44c389510ade1f7c1d9425980fa0b4c2238d7b033e3d848c78e7f1c32245479d81650356049c01281a5007602fc7ef82591fae09c42c085af18050966206825885a7067c7b0918f1cfe386448a8f3b02ca06ac09380e305a50a5e14b8fda85a742a47ee80051fad0a5e09c8d6a84e30ae4221871080fb067c7b08d6b00fa09a2023d321008d01f66b58447033e3d8466282d31dd601f41f48d7b1fbe0e4406283d31402165a03ec27102be38646b580351f9601f47c88bbd23b6460471d407d84e2057c70c8d6b006a3f2c063804b06563f5c1c982970c7e1bdc380883f05aa01f214bc04b0af2086c1d88cdb052d0cae138815f1c3235ac01a840d084e0962169c27102be38646b580351f96031c0cf8f61025639fc024817503063cec0ce82d31fbe28ac1f48e3b0dee1c048ed883f00fa3e4416acfc904ca4622169c48d1c320b4c6b5804f1f9601a41b18d771fc23e445de951885a735ac70c84471faa35ec169871d0baa0e4c2bf85291fad0b4e7e58e190af215d47c88bbd053622ba138cd6b04e209fe031811484e3067c7b080bf1fba10ac16a8fdf1ad6013c7e58e19018e01a4223827f1af60d8c7f082a505a61494138895f105e114c1328f91081215e49004271834209c2169c1db03ba064c1ad82d284ff00d40638e3b12fa1bec37e876b0f76114413f845485ab35ac154c3e9022909fe292807b03ba0d6c16a42699fb6160c09c918f1cfd09660638cdd00fd078e3908142834b10ac7ee419f9ad606dc09d8fdb026a39fc38780ed81da3e3a07bcfc9055203da0a6c06904c617a41328fe100fa0ac44ce40f7865601ac28b832b00d605340cf872f2a0d031607b9190817f069405f85c11fa902fe05280a7015212d47ec8fdd0a5a3d8487c8e191ad600d406d8fcb0a5e078c7eb80bf081203147f0839327160a9412c93f117c632b45de42599f960994137826900f63e447e4804b03de1c1c40e85791456262a05fc1e31fae029405380a9096a3f642968f6121f238640348d6b009e036c7e5842b0a5e02fc1348fc90bd23f8415286a712ca14548fb87b8817f029405380a9096a3f642968f6121f238646b5842b0a5e02fc66e881283c712d47ec852d1ec2029405380a921f23864215838f096a3f64206852f017e0fdc3cb90fc834b3f742e08fd504fe38641be8f6101b606943168fd6834b35ac06d8fcb0c7a12d47ec842b0a5e02fc062844f0f6a)) (q (ReplayFast.packedGroup 6 0x291c141803a86a7008454281c9268629d427982cf94fe0f1c51a41c986a629d40e48a35059e2a6c08582d314aa291c17490bf06821db43ba8d67229e1f140a29465022a095425e862f26762a12167c021150a13cc16741c9946a0d4c53a837d14ce13fc92681c914fd0f1e9998a4686a70d4c1bed51505a60ca21a9c2d3146a0ca41a98a9114f229b43388e5b0b6e17345234353874a0d4c4168785087e10ec47f435389920b5636c854485a70b4c1e38a9906a6127c51a837d14ea4554311867b101e1dec5238de711ae040410080c9074a026c16a4353878e2a648aa8a7f05a6422c51a835306fa29d432e84b30c4619ec40787ed12f2032410091cb0ada15ec54843c7a1f6132453a837d14690b4e169832a86fb0d4c1be83ef15320f1c5488b6f1316340452343ef87de299c39c898b0a020b3a1f7c4ff059f0b3c52343c786a6188c1f79329078e2a6c7208a6687df188c20043c78c461b7419a932920f62a6c94c87ab09e62a121a9c6ab06a62a4453683f916c62a649de8a7486a717dc32d8e7d23964934523898b26520f1c5428ba116d20e942e78a7f14ea0d4c54c43c7948e196c2fb8e7d239649344c580e9074a29d21c7d0e705d2291a1bec6a126522a6a1aac98b03760d5452382db296a2a6c0108a8486ab2a2c1958671148e262c0dd832b05b642fc54d876f065f1b4c367432b93162a6451a81070c460cac54584c510ae291a195ca990656203c8b1867d0cbe2a6a195ca350ede0c6685f8a468617041c27e92f085ab29e454842d39316548453a8a47146a1404167d33314fd0ace1a086c6852f194437a4283a2c208040b742798c46458a138c14710a24a8a134c7bf0dc109661e190e0846b02ec203423393362a6a0f4ccf7060e3a920efc53b0f6107666ff9160839342bc31990b4835b3a6c34a8eb2834b362434a8d948327082c16588cd0ea500e6653834117a5008636a90b1034a3c34676803921364d04859866d0cb252fc0c990d7035a3e943a781c90042076434a83c719ed07660d290b30072426c67694bf26823c340d6874f0326435c87a81c98cb219b47d285ff1dda316434a93dc835b06c48909522834b00e40c9909b0cea37cc86b84d10cba11b48b6921105fe4f720c9c0392136551c7c74039a4c219d49a081930c3e00e20cfcd070901064e0c98e530cea2f6c86b916d09a1064e33a835517b637cc9308ed526524d0432c90b321ae187c31089fd007224a487c8e53222a193c2f485df08ea3bb447a869523324c1c148833a830317ac4d1416f874a08aa0b2c40904f105362e784d481ef52243c340e9828e3232066c5811c19031e71e8a9515de081c5a840c1873e459a05fc5011d1d02ce36f955c81630724a70948c8147188c33e404381822d2405980b1161e2ce40218b2f094a1adc40787bf29a22c9431188df160a031c5ac80bf1daa27f405140c7868218ea060cb390086202c59740b39672010c59784a517be2d02058c043165e2ce425286b7101e1efc058805927f502c659c8043165e129435b880f0f7e534459286dd1632433437791850c02422494c407b88d208ca021c0b1164a02cc5a484fb0182008c100862300860c2c5a64043822a02cc5a480b1164a188c26080c100861a0440b87e7149a26c451a846303822c3c303865d217a20045ac40438c4602c4060802313622c940598b4909f64cd4555804300f629dc58c845b089632d465b40c18c4602c459280b3169213ec0609335137d030646f80c1169a02c411582150582085c19c8679018e02cc32e855320961b7c33a8b06818f03045a680c716b217fc9dd40c7816202cc5a48b2522c6205c3f38b390956143c308811481832ce40588b2501662d2425586b7101e2c143528af88167510c0608b41018e033405986ea81cf2c3c1a08b04819b11b432e88df1a3d02ce32880b1164a03045a080c7045603345ac80e70166182c074802b0806189405b85ff20e2055436e818681d303045a080cd018e2d6435080b10456012c1008b25103a26c483885030cc62d8c99a40b38d42012c10094ef04aa07bc40e89b1160a02cc1a08aab16c62c3a073c0cd16b24a44407877b01822d0406381e90c161bac0a294ef04aa0cc458240cd8c4603045a0846d21ae13ac6f986750d02051419e916d160a203c17394d8818f2d340608b4108da188c0638b0f0d02203c3bd80cd16b2435c2758df30cea051419e916d065e2c12066c62301822d040588b2520e618dc58290072921031e058865d01922ed410d40c181622c9435184f501822d6433080c7148a4a4a063c0c116b24a440638b6f0199031e0608b592522204426b80b10ca2031c5b193b0818f26c40608b59161e06ec3cf8b04818302c459284f50d46197432f8b3908d603044d880230cfe4a4c40785f7148a1f4c06391e681831b5432f84d70162194433f881101822d346c193b0818302c4592865108163f9a058c679074a039c30080b1017e4eec3ee803a8163039c1d28b4d16b203045a484c501d20cdc3118b0522c646b4407880d102e2d0483787e709e2380c95491530c1606dc555839f074e40ac72f92c501de02c2074cb5901822d2426280e7074a2d3433c8b0f0dbe1f742b285271609030607386790c0219748e580c1235a2d048b180cd901a41bc58780cd1671039ea2183a50c46039c5a488df22aa) (q (ReplayFast.packedGroup 6 0x1ab4873877705d20bf45248207156d0826467898f04120f921bac11508b60dd2317c375022918b603184b11a09189625384ad1889187e08b92df10aa392a30dc0a723291846103820b15d5179e693813b1dad170625e81148b5f0eb41d980451f35160e10585bd0e29145e2ac8593212a17b203ec51700fa2cda28bc20b0a2d160625181148af7106c22d45299a46371c24b8db4878f15ec29483350d661ae4aae81dd1dca480c1e384c9086a19742c088bb114619b406190f901424d2c1974581866a1acc35c955d03ba3b9490183c7099215ec29484350b020e943cd45818d661ae4aae8049022613242a0865d109216042f692530baa43422c0cbe90bce19bca2c457b8d661ae4aae833503ba3b9490183c7099215043d790908acb31b45bf83411771150e1d285d48a530cd435986b92aba3b9490183c703ba150c45d865d0186037426485288a870cd435986b92aba07743fb864909924adc21a8541212226bc2f6803317d10f1e2b286b9078e150c19a86b32aba077421a8ee50af6108c87c8675026d15ee19a86b30d7255740ee853b1daa35b22b2c6b9078e150c6f183350d66557477287850aca24ec19492a48acb150c35986b92aba0cd40ee8021036e008c6fa8b57190a2e6c0ab94b48a870f1c19a86b30d72557421a8ee50a86212413e82810846008c1fa4543866a1acc35c955d086a51541e38ee503ba14ec3c28d6d073e02ac0d583a5074e176c19a86b90a8632cc3a245438ab245ba1e3c3350aca01dc1948543078e17622a1c6b30d72557419a8ee5074a150a2b2c3350d661ae4aae81dd0bb60ca408a91c726e642422a1c7850a5f471c08a45298d661ae4aae83350a820772293cd111cb5145e1038adc8a2b27c461744f9a17e2e3a096c12d1eb20b4a096c12d05a504de36a9309297d04b628a813709f204b480745159ce633d412382411cdd13e609b8fe889ab164c04a42b9848e3ec215bc2b9056d12fe44282d2896b05d408b44b38eee55d2257d161171d127625489e884a70b2c03181c704a61d5487644838a9a278a231c6971a22428a22ac33920950436280810d08a7082c17e837b09061dd218bc657062e487435682c704021e047fc8292889f082c169444b8bf213ec37444438fda082c95f43e587ca0424085897688572ef4169432f80920a54089922d0ade5162195c4c917490c661c7832a85a70e3c4c582d3151606f451a832f02020c64197810105a62a2c3ba87c5088610ac53a4443865e04041c7898b05a62a2c27e87750e7605b40a286eb150a051c523435386a60e3e52382d308864ecc1978101146a1a94174838f14aa42fc873876d26ca49348a7844b153618a490a444b88962a6422182d327660cbc0808a3505d21a9454590e7249a4d946eb844e871f28d435282d308864ecc197810108962a6432c86db071e17dc8434443946a291c197810105a62a2c85f876d20de112c54c84430db61b4c52a8a9b0c2a29fa221ca35065e040452382d31516110c227ca7529da29fa221ca7f022a1f741d2832f0222043c221844b1532196451a8a470d4a195c1698a8b152229b4227848908da43ec5428bf714a9113e51a832f0202291c85f87730fe229b453c940d152e228444d83888897291c1978101146a0b4c54586231e3e215a21dc6b1177e3e821a9ca5513160d4c51a432f946a0b4c545832f14ce10ec54c811508b6112c227898b037a041c73381dd064e3a6a227c43b15320b3c08a8a7f08860cbc5338a470d4a28d432b82d31516113c52a81c7116a35fc9b2924d1bae2a6a227c2d3276628d432b8a8b2652113c54d4451838e35fa227c6db066e0c9c55485f72aba4932221c11505a62a2c2548a7e88770cbc523843b05a64ecc51a86230d4a32dc3409365101e286c115432f948e0b3c51a832f1532188c21d8681101e1dbc3bd916104020e945488a7901360caa21dc2d320fd0cbe1678a35148e0ba41698a8b0ce229fc21d820105ee1db43b7906f0886295430a832f1535110e411919688770b3c51a83a5152210ec193882314f239d40838739131510ee16783a51522045451a8a55087648f41a9898a88770b4c54582cf073e28d452382e9114229b453c82f7243a1dcc27887f1150a50342368c1d152d0b3e1698059059e29d2215c90514fd0f7e00383de88530e542a1442786721ff2212c65d217510360108e2c881713cc91d44078aba4472201c551154103ae0ce80ea8803010c5ab40078c36001a1fbc603274d0fd676d8a1287df4e3c24743c7874a22b21cdc6a10de50df60558b1c86ab012c47942d3946a07244c582d314aa0d4e08383548393291c0e487c70eee0d4c53a837d217e28d20e4c39b153207241a98a75182229fc233849f06fa12021cdc35314ea0df431184bf14fe119c836437d821628d21a9c11506fa2a641a98a9b05a629542639291101a41bc1cd8a8514fe455c523439b83920b4c51a837d1532188c08a84c7078e0e6c1f785db07ea471c854928487eb077c78789150dd50e6e53f8115152e17641cd8f2487df11b4311927302de0b9c73c43c7a06a176c70b85d886fb0724449435380422a1408a83531532197c1be8a7509e612ec33f880f299a29fa1bec2d306a62a6432f8651022a008454286d514fe12bc33f880f10221dbc1be85f71fce299c304860500750df654c8a352aba) (ReplayFast.packedGroup 6 0x227461e837d18f613246c8437d96821b4c33686cf0ede0cc6a3a8b8683b304540ec8c7f190e1b4c542806304b22d0462e84b1170e0ba49998c3d1fea27fc0dd810721c60be212cc331187a076463f825918f613ec9af4259822a2a140318331187a076463f8c870da613240a68c5d190649f412c43319682045462e8ec9170e128c174810b05f21dd43e2848083b32d0408a81d9187a12f4227856a84a712f42b541d9990e1b4c08a8b4104a6127c2648c7b150a1724105806306622e1c6f581d913fe4ca43ee834d9a362f0a1a5d161170d0cc603185c907960fc422187a484a743ec5e1833118f6321c5a088a30b6e0454542820b04a62b948be8b87089637ac6108ba713fd0cc6643894d17490ab644c8c3c849f188c5a08ae52aaa31fa118c0a70152449204dc09b0ef22fba0f5c24f22c207ac1568349071608c20d2c1a51b210cae0858cd6861718e43cc426b9dde14841358fa285af0b5c120824d1fe50b5e7e7901684f30f6408a418d9af236e42c48dce83174cc417e400f973609e445881d5066e0634080819103160364458832b001e0c2ca4d82d6865722c40079522861722c415080d9001e18ac5b1827984f2100216bd13908bd003e5f088b103aa0cdc36e84d108020b5c0c88101001d0b5e20f818684f33154085800f17350636200800fa17e1db48a78be109a2003c0ea88b1066e25c419e834d0696536c906874f028a09540c5818d0862043c06c85f4801f22c413c88b10dba075400780df0cba491c1be82d70eb6168a13cc65d12f107f6080809a83f71ae42109545032203bc7c7417b8a26183469a406780ce05ec40780a30cca09e44a3806702f6203c0518c4f00ce05ec40780a30cbe019c0bd880f0c461a0426080a30cca24e20e4c0b7287505ee3bd80670cf223e4469840082e3081c18c411b822e1974a99406f840e0b4a036c77922f101ae16582d280d3041c17e406782f601bc0fd806700d22194435884710c201ac832406987f22444034806712de254c93881c10e761e4c9f5406b8fb21e04469884a80cf07ec0bd806b00ce01b443284f310b901b627b85011259019e033896f065601a2035c96f00d219b4033806b09921e82035c06b00de01b439a90dd229e046c0fd88d511a623c2036c17b00da21ca08dd26709c611ac495406d8dfa24ca034c06d02f621e41fc891303f6253c035806f00d2251c235811a80db0cc44a981c912de07f4035806f00d201b418584f70822112447792a304e21dfc232873b02e204043fb893288930c2c035806f00d2499c3ec873d18622372208c06b00de11ac034811b8376046a198c1fd07f207ec035806f00d20cc44a789130382046c2358946866301ac03781c924e21cd486e84e10617252c0fdc1fb12e60c2c0108b8f12de1b4c336833106160fe447292710e6e1b3a198c30b02f6212a185c1fd03f625bc18583310822255495b81010e1510460108b490df600840838b4886630c2c0358069066200845a4841118890cc60fd806b00d224d4198877f0e7630c4470433183f61c1a185c1fb061601ac03692710e6a453c4698331067a07ec4b78f0d11c10c2e26b817b07f201ac37b884f1192234c3bf873b061507ee1fc81fb122110464e888d28477194c98841fb80d601b40fd81fd24e21cd48a792a311f107f60bd887283f725bc0bd83f900d601a40fd884f1212239446488d30efe1cec6188903256e46b408089010a0605c20fdc8f9068223740bd809f10e507261fc891082f725bc1fc81c902f507be0858c4483630e64066417b82f601ac03681b112e6244447c91770cd225020d8c17b12a625cc287894082f705ec9ce81b11e1a025467685e906ae01ac03689c11e7e43e41838cd4836305ec0d885e9012906c60bd81ef0cda1964034806d1e1a02540d884491c360bfc2f2864e83df1b4c32c817f0d76177c04a417b8da619b4272865900de01b424b8f0d03de05fc0bd817703621aec2088059293613643b48ef91d1204a47b441ef812a01bc035806d1e82139478690d303de3ce40fe81fb0ec63cf436984970cb2178430c8f511c9243947988f4304763d1c2c28f4f0a5622522c2c9630da619b432c806b00de2f6434a8f4b0b0a3d4a24bcf0d0da619b4034806f00da387432c90d303f638cc7e88e2717b20c1c71782dd1bf6125c7118d1d11211c2e37d88e08e130d045c7470791a62382272c4e50da6254c035806d122225cc47c92a306822504380c78115ed139632c84548393545446e87090e0e1c040e4806700d601bc45b88a911a61bec3bf81010fae4adc24788b90c8a13943d088c2839323e4035806d1b26081c0e4470989921c1c38088d08e0f237408586fb11f11c06035806d116623b46c9820711191bf6280806b00d204240b846fba53e234a1fcc96f11f2237446982e90efa43541fc88bf269a227a37cc59528d11bde483891300422422213c47108da11bc2b0842700611bd633c803a8de719e4311955508011b5e7468efb02563622364c0171ba11b1e1a590988d6f017408a44f989f22d22056c07500ee02b405788488d530e4491646a7999a045233dd327182d198e8c9829a8ac300bc30185610cc519ce03a85ee8cc709842f7c5ef1bb217ca31fd44916d918f6018932f022518ee5a489ab037a268a2f3ca7915d504c67b181310bcd12be2578b488c6f)))) (q (q (ReplayFast.packedGroup 6 0x45432c865d07d6333c1f084d119a50fae32e81150cb20fac1f184d119950e3e623838e89c302e48fd44b78682469a205d57f0cb60e8c1d584872209026e080809a87fb149c34f43e9a88a2d22185cdd3036e0c2a1cbd0a9109a1564415430b86821d9a10ac4e50cb602c433a816f042a419c58342cf8672301a113d30112ba0fa2070c4cd21f502c607080b10146203c3b78227160208042908042851f434c3b1890e844f05c4070c0a3101e1dbc07093290162088c0218353041621bc652888a8447188c0f5cd53017d052603a8077245d02d65a48b8f04462ffa058c0b5061603f41cb83fd265255fc2a9860101c2028c40c8795102e1f9c40a8757101e1f4c3b7862302be016433a86bd00860a3c1009347095e458417b83f307fe12dc47b8b5d156a18e41768b870162102c271850b0a0e0524167872f059651dc67281eb044e125a147c65b0146203c3df84e1224e3aac14743978146203c3b7804315ae0dbc5bd430b816a4ca41858bb306be028c40c8795101e1dbc0218b7b22c22fcc85f435f95ae1bcc626430b8cf2100405a80a3101e1dec3b780e100b20c2c100839706be4b8c5c781fd09f10d7e99480e1016a0c2c100907702020d7c19c808d175e3e721cbc0a3101e19445ff8b8f0ff218c431187988617028c407876f095e028c407876f0c460c2c17b40b58a3e028c407876f01c202d410084af096e1efc02c804305ee18e423e40b58a3e038402c822b016a0e5c9de8a44872f1a941cb40b584562e3c5b98623016a2e5228fc0e1188a4e44051880f0ede19e42008b7b22c208041158c1315f231321cbc0a3101e01649d1436fa8ea0b4a070c0e106de0ce499c8ed5004208c40cd436f8146188c010932906de010c28f852b072e2f0a295c0a30c4613cc5d98397872e0b4a28fcad709e62b921b7c35f0146203c01086790ca20dbc57f87f9266a55fc0cd845909a2147a1b7c35f06de069e051880f0ede188c1158201034d0dbe1af80e12afe1b540cd80a70152116489b435fa6521bd2070c6d5265203841af836f06764a321b7c0a3101e038429586ab00860dbc96a85fb06ce2b5a295c0e101460084407865115a61fe4351824e86bf010c01086790fa20d7a0d3c5a3034d0d7e070835f101e028a1afc023040219443b782f70b4618cc3fc40e18146203c07086790802008c100852a81c3008436a862326524d640cd86750146203c3df88190f2a53ac33c80e1036e0d7c1b08ad086bf4a0c33d40e188b2152424f867b06be0b1c070467b976627145d6847c8cbf13445aa4629a6ae26a2135c0cf094506c60d888fe84cf3bbc13582671c41189e82b906109b63d52134cc7904d231122fac02304021dbc32887f9148a17ae8b08b948bd32b9c25740bf941a010c05f8c4c8bc3210c63345df887e1e122d7d13d0b5d0d4616c83508b474cd48b09386831b21fc0c64245848a0452097cdb71e3604bc7bf43e99d5233fc1f48eae867f0cfc224451390b609421e4c6910d2637221abc3571e19091633d8cf7048a0fa41ed893119fd0b861f0811482e3010c051880f0ede19e428982e102e223140728b6f22c20804115897f14b2081c56141718086028c407876f0cf2177c8b0817105c2168c28985e101fa0f242798ad687930b842d180430146203c2ef876f22c2080428985e100b20ba43bd86050aa20ea407e865b0cee23045728b0b004227848e58af5079218a455e45e18b46010c051880f0ede177c8b082e101fa144c3df85e125022b5a2efc5a305c203f455a85df0086178633c81708bbf010c2898b7b0146104440745a38086028c407876f0b4608ac100916116e5168e02180a3101e1dbc115820122c2144c3df8b7b19722e02170c5130086028c407876f05c208ac100852085c3144c562851305c22dec28980430146203c3b78515851242fa170c5a304020ea456385130086028c40787bf0c4602fc37085e900b217841708867004221ea170c0a3101e1efc2d18201158e0ea40218623017e17a42f0851300b2177c17486e10ef614542f591c505c20cea2f5c0bf142917a62a8865b08fa4fec2328863225917860218623017e21d431180430a26168c10080bf0146203c3df86e10bbe178428ac5510b4608041d4865b0086144c58580a3101e1dec2f585e90a2917ae2a885a304022c2c289805900860ba41d4865b0146203c3bd8e7d0bd226544e69101130517a633b89e10792095493a83ff028a13b22f0c9ff0aa20ea432d8b0b0086028c407876f217e19dc31189e10792095475a85ea8bbf010c31180bf1379168e28980430b0b028c2b5c80f0a571dbc290d1612305144e289816f042a010c051880f0ede08048b088fb1869144e02180a3101e1dbc0b7820122c219dc2ff92d921522a0c3c5860b168a2e1c051880f0ede08048b08623289d13de051880f0c4619443fc87ab1711028e27b86230d02028c32f891a89ef188c8b1943d0145139610b84e1875208aa14bc10b05f9069e14b86270c66452a033c067034d128e0339128892f019c8ec448180ce1c32225c06721ed004e03380128893019c8a444118216222a1fcc3a720cd08e669d823887b3480c05c8126879754ec7b5438b8e0248321bec5fb0dc5026604c809484b336d434a8db883b3321c73b8115190e2a14031825916822f0c0ec8ae505ba346c1038c5d0962) (ReplayFast.packedGroup 6 0x2802285c3e125cd13de1f088d889cb0f84590404787c2011a268c3e12209130e1f0904a897b0f8484344b387c2221a24bc3e123d90f3e1f083ce88bb0f842cb444d87c247aa21ec3e124b50f2e1f091ca873b0f847d2438f87c21d2207fc3e101fd0e2e1f08e6a87030f8422e422f87c208ba1bcc3e10b490dce1f0922286a70f84766434d87c2167a1a5c3e10b210d261f0912c86870f848f3433f87c25542198c3e12a610c661f0953885db0f843b442eb87c254b216fc3e110a90ab61f08e4885570f841b942a387c2484a150c3e1130d0a761f08380851b0f84a2c427387c2226a061c3e1018509b61f085e284af0f8472b425387c242ea0fbc3e103ed093e1f0930c84770f841ce423587c20a320ecc3e106f1075e1f091a2839f0f8485541b587c21aea0d1c3e10c9d068627887ff278a14ca0cec3010a45065e10d82dd1a7e0f2c0638ae71576350c27884ad14c905ce1f085390af2471a0b6c85f087a4dc20b5c3e123e504f61f08bb4824719c434c409baaf613a201ec09b007a04f436d940902da048c2ba8186824700f404d813d066e1b6c0b6928d064e28a40b58123184105ae19b86db251a3f941508f9902d5048e63d8115024630f44ee8c5c82db05b42bf809b027a1754a04416d807a026c09e8739013604f4a04816d0b6e31fc5a08b8705a609cc389416d8136173c641416b81ae18aa0b2d1111b6904f609e8bc2829f0e8c593413d968204f40b281c7029e0b4c10685fb21da0edc3c84165827a053c1068c7b02ca30f4129811482cb026c264814f041a158c132835b0ce2396c2db821b069a0b744668fab0f1e0d9409d8d56829f053c63d81c702ca048a0b4c4c30229059662e8d7f170d053e57283e101361b6422a803c828351f4169413d827a2b9404d8c7f02823e6401e414198fe026c01e813d15ca076435e8c7b06b6485412a8b8706820e2c62e413d827a321c132835b069a0b4c103914d170d04f635e812383b2026a082d16310321e54406906f101e1deca4a8eb51ba633c48bc807f03420aac06784390e3d026e0828c7f007a026c64280a3101e1dbc07e822b04020d2c5a0409b95ca3214051809b101e1dbc1a9833116810416082809b06a6082c5a0410596823214051880f0ede0d2a04dc09b190a4ca4643803d16820e3c5c340d18aa617fc2f792e9046a1f9204dcc7f013632149948c870c46458c407876f02d22d0204dcc85168200f407e822b04024ca4643862328922e1a040c5f90d42475c259823a80c3026c5fc405d90321e54407877b28fe45e466f9464807b04540da8c8513fe2d0408381970a4a0a74263808101a206ec7c98d411dc619fca58934f04020a8c407880d102e0bac17681650e6e1dbc3e4872524a205040a1813d007a017403081a302d6053c39687310e5e1c6c009874b092e048c1dd83490a364eb2068c0d11785020626381970a4a0a744ff8b41020e03442e280a31bce203c40b87ed0e6e1dbc466888b0e4a0414aa48201041e05940e78141028604f403081d70026153c355817302da02040ce87290dfd075e381872d102605ac0ce814e836b27fc0da81970db203440eb824f0fee095c6c5804d04da00cc4d7854084db093c0eb81970baa3d9a127c1d9036a065c36c81d718c609b406883fd0b6e093c0dd8b4104ae208415680631cca3584772820b240614a462d42ad9682093c0dd810705b62902136c4b118b9095e0cb86d901a20e9481c424f83ae0344127825709622eda12bc0d1032e06d45a083fd149e018c6cf8d1107c22d9c068832f28160e946b0820b1781093e5a08107036a03445db862d149d075e16981171682041c0da80631a0a12f461e41b581a206d44ff81cf83762f0a0dac1b500c60b4a0dac3e101a2065c2648117168213940da868d0d2a127c0a187210ede0be41738cf31dca46ac22e8226836b398c77291ab240624da0cbc0d118f62f0c5a0853f13fe25245c381c1032e321444c8c3d036a08040b7824f18fe099410580a3102e206462e87e70f2a04542548fc10a6e43c41b285110a1a113419f41b5a2c21ddc40c80a2832f2e1c0688bc313fe07040ec8d7f18b903465a080d1032e3214051880f0ede05a65728331063105861f086770dba188c3009217256a277c305861d104e0cf40eb8de105be073c4d3951d0a8a06d458687ad09a103460cb8c852652321c311825702c203440118201246218fa0b0c25702c2065c6429329190e188c5c2816913f503461f0907901a1095e0cb80431909058673e80d198f614949948257032e32143119329190e34d451782b104da099429280a3102e1f9c407877b0cc22d045c389ff1292317429f82e91d6251241a184ab23523c84298816101a237b4199426d8a4a065c64280a3101e1dbc994826d055a008c4e982010b4613da136c197190a4ca4643850b04da2b8c5598c47144109b62928197190a028c40b87e7101e1dec9948c870c4626d45ba8b8513f6316c27b82e91d6251242558d8502c209b4199450b954e1bcc59f42ad96820e940cb8c85055a27fa283c32b0fc5065e4ff81151682065c63d8b871bd60b4a0cbc11521f6132419382d3022e018c0cb8cfa89cb041c08589e689c7042c62b43eb8802184416943dd87ba04521f0d57307c2196c32c83c119610f861f086b507d62ff442f43eb8cb619741d643e1aae6)) (q (ReplayFast.packedGroup 6 0x17d419c843087672034837805d07650f96406906f101e1f4c02e803d106a13741f983b3a4a6182c7798c9e875f156433b81a30146203c02e916d052600f48fe86a30be9068645285590cee068c0b88679000e0684111c38104460fe21d0c17100ba19e441a82698bb60f7a111c5db080d06862ac86770346119405188170fce203c3e9805d0162354c111833903ae0e8401e883504d242940d043a183ae001c1ff82b31c1216ba111c05d04450a5e2ac8149014e02dc12f89b282e7028c407876f188a2d24573829680c708ac08a85ff05a619e419484c700c605cc6cf43698146203c3b7822b0402168c31181a7044d0d563b7851516f50d46051880f0ede45845ce434f937a0a0c4f64347885e2dda190d163101e1dec3b7944903fa34c2185c05d11950af602e8b94856b0e94058429388da11bc32486030ce6109a02ec05d0bf2010caa682d281ef180c14980f7053109de72380c88117455c1858b1e80bb01740458b73185a010c62382d280bb017404593291755017615a805d0116010c15e8277183619941a38a6a857b022c0118d25014509de13b86030086188c04583390686306461286650956113c46b405d8c460ad40219163188e0ba402e9448856b022c5b9425b84a60162118c0a50461022e02180a3101e188c04582012aed022e04580430c46158c33c85db0652096a159c6090c2e108a045c27702ba045402180a3101e1dec3b786230c12158c33c85db011607f47ce8257171e1304915408b8cf2158c2ed827702ba188c304808b09a63014298903484b7113c7db408b8cf2158c2ed82770c120cd414d91dd04c209dc045815d0c46182433c84d3056646b41f7803d04b6301420c862685670a2402180a3101e113c44542afa64233a213dc3370899027604e855b007909de37980a3101e1dbc53c8ab522c2010a120c4e9007908ee375803c846b41bc15942278ca21fe43d59360843f053c2b941f38e561202030d21d040201820f8c657103d01b6036949483a3198c14d804b10d2489a0aec60904a5056624592868297082c08a85c900c6359209bc1150b92082c2fc856d0fe61ea4223827f07e2127c3fa84090eee1fbc3298563075a0bf408092a71fce00f206fc58f0b32068a00ac00b185a13fc63a9333173900369438f8f0aa60a32005c66d26f2052c18280150d2a04dc325809501be1b64676800b022a13240068a0b02b21ccc1d68c410546089c20680450a8e1794211909d0d7222140c783e482b3154c09b414b826e33b404a801509920084336891f029615bc09b864b002a13246208320826f00543369379012a0d3c67684c9001a008409b891f06aa0b74215814b8b2a139209bc69505fe068c25981d12196481462040df8cda0d8c98a891f05fe08ea005c015099219b400580df01ff0a34a2f40df802a002c2648ef70aa64a1a005c0df002a33b433693790a76002c09b866d002a025406f800d26f203fc29d80210b4a06240ae93dd0d2a0c144b48a24826f19b400a80df19da4de429d81370017002c03889a88017062400580730e9d04de3368015012a10fc06f800d26f203fc29d80210b4a117c0c4815902ba1034725800081bf0034336801526f2025407f84c901be247c14482d3060a231a07fc34f142d037e33680150d2a4de4264800d01fe0d5406f83af076647141a7833a81bf005434a80950036037a07fc095005e34e406fc0ff0df210aa05ec56f03450056451801509aa444200fcaeb15561c4c55a40159e1a003487d90a1060a0c1c00a866d05a60b7420a89430f41005645191d1001b0254006801f05a9003600f800d087e005436c88bb01ba33b45d29321029a0e82006c015003e228c87d866d0db2012c2bc93211086087c0e781f303e25444285800d046a00cc2ea409984820b4a043c92719fd007e00a80210db2007c04387a304fa424490740878992007c31483ac803f007c93e85bb2405007e00a80210cda132428f81150db208d404c8339022e007c0434099802a1b6411a80210cda132428f87a3010f0eb40258c410c124b8200fc5790179005633686d9010e007c05280db01be035c04c84c902960b7c304885f026e558413b88530aa60e7400a42778992045c08a85d50186089a0a5c01f0152480c04c8115010e007c26480df01b6029436c83ad21963e3c6c18127002a02f61448226802b1a5400a4099810e007c06f80db2a21007e04382b7003e43ec171401f810e02f433686d9015e02e43668099003e151c1b483391dc902f626482b7017a005c01483af071e0b8a05ec2b70cda02f41a89174803f025433693790db206d413b801f029652fa13bc0950cda4de436c80b9244a2d3a09bc27b04ee0d0a043d0eb1332021c3368291026e4de415e94bf1352117a09bc597010e04dc04380210cda4de415a8695055d0ad67e88561056a10aa157c91f060a12fa09bc459055e0252061c4c90511021e2cb89990cda1b642cf84030c12021c4d481370186151a201c597099201141d692cf0c0e100c2aa8bb10d2a10aa2d2c0d917f6117a2cfc4c90db2360c5d383ac8b2f26645d2459183ae48b20fed161217e08040fe454f804200f21f0c3e1248914fe1f0861e8a730f8482e453187c2245a22ac3e108a90cbe1f0832e8a570f84677452987c22c32293c3e122b1147e1f08c808a230f844b6450d87c2) (q (ReplayFast.packedGroup 6 0x2c040f287e500fe21641fd8e4b01160cdc13d92df145a02148c586c71e0a02dc88688e32749022e03f83a9000e2c04725804700fe17fc2a981e50cf24624a778f05058a072203fc047000e2c0410080690c460da403dc047132e010ca2485c680d301a41d5807880d301a403cc07b008501a601180a3101e1dbc3118047000e17fc2a9816f03ca0e94100910f1c9603448c485a308da53bc5b2809b0c16300405b809300d22dbc25e84af274a13141bf822d020201e41de92f322d6089a03cc0a3101e1dbc0218283170101a62ff8679008e154c0b780071c960794a1d40478cf24ca405880470cea01a401d85ff0aa605bc15a910f23122d142f74069808e4ca433c803b075602c2023c0230672180c1a1867909a6008c99483390dda011c03c80070cf20ca46b840478aa60852011c04300fe028c407876f08f201a41a780430116008c1008047014501fe00380b10116008c1008043017e45a403f40bf8162001c335808b004608040218521017e1ddc4978819094a26b433e40bf800e022c011820100861bc40589257101e02d644b8b7a8117001c33c85d900d20e94058885304020b4c08a85cb0086001c03fc56b24ad01a602e8c6b00fe02c404580a3101e01740348b950fa6322c506917f013b46b401e408b8146203c3b7808b008501a6034807f0cf24ca4021800701463b5440785d3055e1dbc0cd80a701161d3c08a91110652471a045c0231bee0af203fc07f011601a4301842500ba001c33c81150bae3c8c888809d18d601741e18c98813b188c33c94068117017403f804300d2180c12d808b141e27aca7c89f48117028c40787bf0ede188c02e808b16ee4584100802302ba07aa045c05d08fe52e45bf407f8c460174003807f01162f2c04e8bb88117028c02e8043011610bc5ca409d800e19e408a85d722220f0ca49408b8146203c3b78623008601a413282d300ba21b44dd91610406041203fc04300ba11ea034c04300d201ee051880f0ede0b4c02e8b1715d501a61698069040e01ec1d280a3101e1dbc8b08b73137a140c0d3407b85a601a4103858480d3001c169806916022bc44cf83a504023774670874080d3008c100800705a62bc44cf8ddd008f203c3b7806880432bc41658bd0800f05c42ac86790cee01fc326807b000e4ca417a86190daa008419f86cb0076180c0d08516800f05c400380b500ba05c403d807f114a001c17782f305e20b9c051880f0ef61dbc2ac8047057a022c52282f705f2080408080c900460ce407b8a2d04aa097c0448333224e0514270809c811700f4051880d20de203c3bd876f1022188c02e86510ff23f9c5c5827718522ea419c808a813b229411886030ab244946f0928a808f01ec03f88a50c06001c17982f105ce1934051880f0ede094c02182f70402008c22a8f1307ee0ce417b82f90402040421d400780fe193494c807f00f6027408a815d05e6193433b8171000e023419c897f008e28b2003c1710146001c03d809d02ba02fc02e8c5117662cb41a389ea817f188c25d827c800f01ec2ac814900fe0bc4179864d018204540b88e47000e0b4c33c85db013a0a5c0ae832912fe29448d6815b24060c4c1878f79238d027633c81710bb601ec2ac807f05e2180417380a3101e1dbc16992d1007605cc1ff83cb02c101ee03f82f305e20b9c051880f0ede05c42ac82d30cf202740a48601017e17a4968803b07120ffc994803d02e601ec1d3835e817f02742ac814900fe0bcc178864d02e219e40d080bf09a6030205fc62300ba19e45fa80bf0cf2176c16f86df0c02188c169867909a640d46e4830104ae0b5a0d0c1710cf209a20b9c05d15de4d345a8409d82e202d4051880f0ede05c402e809d019208042f58042813b05c402e80a3101e02740b982ef0bea0ce430186790dbe06d20b9c07f013a028c407817100ba180c17982f105ce55846f1825503422e5435285f50ef60ccc0a28f571e4d027603f82f305e20b9c051880f0ef605c42ac805d0cf201648f091fd16e209dc723809d0c060ce4aae80f70dbe09549a98333028a3d5a04ec171016901fe0b8807f013a02d633c8747007502762ac86770c4605c402e8679016a3c8c04e916d0742176c2699060813b02d433c84cb02e21564003807f02e602c402e8f23043619dc1c0860103461194051880d20de203c3e986230bb64ad42038fc5057e027406340b5800e19dc1c0807f0ab205c433c85db016a101c4eb40b58c0201fc0b8805d0cf200ec2ed93290796058464f407f8ab219dc0d181710cf2229403f8007044601e405a807f02ba188c0b886790bb6197a13ec05d017d01fe185807f02e2017413e91ba8617188c0b8805d0d5609f4058830b13dd01fe03f827d914a156433b81a308e245b4149856106a6008a03fc05d02e202d42ac867703461194051880f01620f9417786030146203c3bd86230ab201741298cb704fa42043058b9500fe2f3213ec25300ba09545228b9505d251945e641a184fa0ce401140b58146203c0b8805d03420ebc02c8d53076602d42ac867703461194051880f0f7e05c402e83e50a1e11f461943e5816205c402e87bf08fa31421d9c1a102e2028c2ac86770346119430183af0162016402e8d5307ca11d41d984e7101e02d402e82ef0c06205c3f3880d20de203c29981b7193e3bcc3058e5f1f2e) (ReplayFast.packedGroup 6 0x1140bb833307620e442524035a1f61a5436d848d006a0cdc06b4035a1f6123405385cf0d2a19bc01a8335042205ac2c68155240505ae10d8283122a16e41e2828a806b43ec243848d014e173c34a86db0cde0e1c08e82ab006a47a4a8d83112331035e06b819082ab02e41ce93dc814f43ec24680a50b9e43ec34a866f02aa029c141839d024e163ca2d40a782aa43ec36d95210d2a029c35c81d9090e19bc19a85cf02d62c8c21542d9894a0902053c0a9014a029c0508385085e0e1a0aac5cf21f61a5424381551b3a0b4c155800524ee08f48018fb305b2086a155c30f01bd0556a9090fb0d2a173c24380a502aa546c43484a909560aac14180fb2382037c21544ab814a19bc2ac839c895302a405380a1066e10bc8da41558152029405380a1024e0aac0aa842f05050aae11d80a9240612741c9900b0c020aac14142fb8c1219bc1a580df05f50db61b682d2839f39946a582791a8d03c61cf83a7104618242e7866f036a3bb431a86910d1e12a424781cf006203c4434845d01be10ac79486a6839f00ac12781cf04da297c9c144a98c1206d434888230c6a0fe4238864d0cde2692252c3f7093b30541ee90211e8a136c80d416d82da116a05fc0bf06fe0e246ce40bf817e368a242c64b0c8e16b422285228907340c75b837f1d5104ce784902d02663672240cdbd09b6370a23fc35b1b31058e3c4884506b6058a23dc795275511e61cf912704d911de1f583c10bb63eda205c257044e018c1698207081511d649e807888e739f40b7840102b6028c0e2838b8a9e055c6a4430b808609cc33b85590bfe0eac1c5830b22c911b633a91270345117e085807888b313d40b0444f80ee0cca225c347274110c62ca842a885f072c576442785f20c2c199442584fe0b4a1fbc3f7204d106635e80a3007205bc63884008817487405144038dba057419a87a282bb102c0ae853504a6001c00782150805102e003822305a6094c00785830801100e2a6806323e210021ffc00f02b6028c26f817287f713fc2e0848485cf15341738482837f3a7c8888e9906fe33ea007c00f037e0a221fac3dd1f61003e08086dd03aa0cdca4e80d7064e003a186c27f1ab10a2e7d88d5907ba3eca06bc38d036a035c1458034837f0c3408083ff293a3f940df813d22450c361fd86dd0a8e0404a908545061a0fd467b85db08161762186c303061a245499486dd0a8e54842a2823b090e0fd400881a30806103413f81350116041428c8f8c881b37346df8d3c880b10147bd8f8706fe352a202c40507ba0e246a844059a8e0aa47c044038ade176a1ffd52102ad0feea9081d502ad09be714900304de3eca1fbd02f09b63d22142c3bf07ee0fec14285b707ea19bc72d84d1073e116a1fdc3bf050a16dc83383d1080d0fde2db83f5077e19bc72d83a708b50fd61e08a5b077d0fc6021950a87df194ca1343ed800e082c20043e7868e2e8a1f2c35f19310efe0cd82d3077e0d7c22d83a519310f8e0e38d7f17310f6e021848e877f16dc1df83cbaa420ff21e1c0dd211e08ea1dfc25303370da416940bf87ba40c2058c19b0162141405f43bd864209021ddc50f068e52ba1d9c321007904561f68114875f0fc408a43a1877604521cac3bf02290e261ed811486ff0f8c08a43698b8604521afc5c902290d6e1f3811486a312c408a434f878604521a3c4a902290d1626b8476867f135c886403d89da00f2199c4ef00790c861ff803c82a3054401e430b880a00f217cc47300790bde23a803c85eb002c4c84159872a0562177c6a310490b5e1a484f6857f0bcc28840b38c0e02ca12dc65704b50af616b82bf05de1aac0518401057a0b4a177c3a5000d0b9e35591f085af0584281815a857f01e4280815a857b04542e48712856b3dbc34a8f7c852f2d245c78ae724390a0e39993dc84fb073c72342778b362ef212fc49d0229054e0a9803c800f001c64e400f800e003a12dc0070c6d00e6003803884af001c50c4253800e3282118c007286108b60038d288457001c4ec4227800e3982111c0070abd08560038e3483d7001c5cf41c9800e1e0a0e2c00707e9069e0038c7c8343001c6fa4157800e055a0cdc00725390666003897082f7001c4b54173800e31ca0b8c00716bd05be0038bd282c3001c615415b800e284a0a4c007151904160038a9c81ef001c55f40d1800e324a064c00717ad03060038ca6817f001c63b40b1800e325a051c0071735026e0038a488127001c534408b800e2a02042c007144d01fe0038a3680f7001c52b4079800e3152034c10b1d79018e0038af280bb13ac01e4047a8a200f2021c46d0079008e61384fb1915001e021805d00d2008c07e822b0402001c03d80470b7e5122023c0690c06008c03c955d00ba19e4023807b01fa001c8628b7311ee2e645c09257102e1f9c0318b8f0dbe13ec0bd8f1d25420ef41ad82b1033207141a2844a80c701a4011805d01fa0ce4003806280f301ec2678079004601a402e80fd04560804a248b7a80f70174034802301fa08ac100804706a1018e5b7902500c501e6311847900ba008c03480fd0456080403d93bd0085017603c8069008e008c003805d0cf214d464f8b950642100203cc05d004601a419c8047000e19e429a8c9f172a10045e692570682374c4c9880e80d301e403480470046001cabf85ff0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a602a8459080201540b9808300d21464060406988d61a8c32b81f120de020c8428069111e0302034c3f3000e182c47f40618182020c02ac06f000d00fe32986ad103e2f243c08234807742a407d4007880201e401f80a301260d0401d8223000e00e40b982311a420edc0a2883300a900fe200806900f2028c01d81610076088c2008039000e194c049833900c20d04132803f09ea05cc0bd866900da029c3c7883100f651fc361805501a610b40dc82a5028a11241f68804814f00e43bd80ab292901ee334835106821e3c3d2883128fe045436190ef019e06e41af82a50a361122034c06903d600ec11180070ca60af435687950eee056c06080930076088c03481eb03e2453c62f80a28077018c03481c5080200ec051807b059e01e203dc06900c6032420c800700c605c407b820d0bf601ea01fc069018200e405180630802001c0b9816f068200fa040c4fb010101ee03185cd06be01ea045c03922c21db483782e9068234846aa81450116015633490ef0a3208ea01fc06d0cd201541ca83a1007e43bc36185190a3a0a9411d81451a42376c6b38205041e033c072406d8ff601b428c80aa807f20c441b876f0ef61e548b090bf241a536ca3f8205007e040c14f819504d501e6060806980d2094c03c80690106174429a803b2222029c16f86d509a6301482940a78146100403485d10a6a444404980a700c6069c0ee8f80814f0e2c0ad409380c605ba034c269010500ee01d806380c622240344063816207ac01c80a70086024c00780630802052416982bd077a081c113893e829301a42ac80b10072029c021809303aa2dbc10d83eb0cee068c23b85db07820c0c77340b180722d8c04940a7812604f4031809301621b7413d80a6816310040b98093018214641ff40a782c213d42fe86a30126003c12d84008127024c053822a8127301405380b104463c540ab83ed0116024c082814909f627a20abc4010162029c11180a304ae4872058c0a700d200e42a8845b04560e8c1d580b101a3010c1a48073047502c60588a3a814f00e41d283c10bb6134c6028dc904fe022c08281490a1e298a034c06901a2100c12985d90336444403780a682a315e431740fb80860902068c0690bb2214c129819b0bb2443c1e982d300f209fc6dc40a788b608ac8278079869e05ca037c3a5007101a629a806f01060e3c1f5840104a6001c2a68083071e0854034406f8182057412985350ba605cc068850f22220d3c82a40698ace1fd43bb9161014500e620080a300f200e40ad86a502a2340201cc0a30d4a00e402c806900f219540a886ad0eee1e0403781fd080101be01c806f000e028c02c8151080208c490e406f82a201e432a8069014600e402c80fd0d4a10043568777014d00e6034803900f2028c03782bd01f605ca037c6dd04f501a603c816109fe05442008069014500e62008039045a01e415e815112b501861a086a10d5a12dc3bb8781181100e60a8807902de00e4060808302ae1004051806100720304200807902ae054490e840100de018a01cc039080105061908422807305bc35e807902a2028c01c814102c213fc0344141814631c40a0806282af0164279854e82a305cc05180790d5603ee999840081d3154c1d483210be6098407480fb0b520be401840fb85ee0902074c42706660bdc018408381d214940418059014610041748079215e05ca053c36f00c5020e0b984010106055c0518083057a029c75e408381060582072c1030945020e07484fb01060cdc25685250146029c20086571d7a040417784d307e1020e074852501461a94053840104ae195c37387c1010601e40b980e527f5020e074852502de10040518257014e1a9417490e701f604040ab910304020664205860306720c5c19e86750986020c11d86d102a2188207dc0e90a4a10040518257014e1a9417490e70202195c40f90dd02e645fc0ad840b03420bbc24f80e50526123a074c16101a2153c27a84010cae028c35280a7215a03a4031840106de028a074c0d10daa1154068854f02c213d40518401014e055c75e40d780ba054c01840ab828a08ea053c0a3080203a406b854f01a2088c05380ab00f103a6200845f01ae088c055c043075602aa06bc0d700f2089c111840101f61b5422a815b01d2028a07dc40101460ba4068847501af088c11383ab01ae028c0a3815b052602aa06bc17301ae089c2fb833927760d0c0b7930b01a1035e0b98227044611cc068822b089502ae111855303320e8c23640a7a9da05ca00fd521003e43ec22d8823237a1b6c34a866f0b9e086c053838d066e0e0c728848d090e20e420e82ab05da49245de82670b7225d2053c45b24c6106c0c34035891205d41fb8240803f00d405385cf21f61a54a9086db0cde1234243801f24de076c85c80ab035206ac901805d04ea12741c986410ab214e41d395090436427c16b842a803f43ec243848d006a173c34a86db066e061c0e580d7031e007c854845d048203ec19f412b9ab23b7c0958e74803f43ec19b848d0b9e1a5401a84870db6061c06b818f122a17dc2db816b1046086c13a801f07ea356200fc2d30eca007a0b5d0fb066e12342e795210d2a00d424386db030e035c0c7891523fe391c13a89150b9e0fa40aa8d191b32356471b9131003230620aac3dd1bf23a6206bc421107a) (ReplayFast.packedGroup 6 0x432206bc27f1ac901be003800f07b6010c03c82d304660b74037868d029e068c02e8153238502c6069804300f20b4c0b880b107460eaca4c80d68163001c00783db01621a1419c804304fa10ec41e80fa8163001c02183db0fee360caae857b030e19bc34680f7222202c20c3c00705be55746c180430fee1a642f0818701120b941d888850602075a0c3c00f0672061a0b8c007001e0ce402180d307b61fdc34786891b060b7ca8d827d23fe05c40448187975e4ac20b8cf2701f5034e069848d000e003c0b88463008601e40b8818f067204440c380070ce20106358804304fa01020c7d4991c2905c60038043067201e40b886b10d06063c70a857900831abc020418f80860ce4088827d0082093c0c3cf8301f5010614c804100b905c66c182df246603ea069c00702e213240694171820205c40bdc00f192a071c5ea4173801e001c58882d31582081c10d8bcf1ac235641af86951ac905c6169811f04fe050c39087250ede1e4c0b890ed001e2d845884171957242fc557416b801e086c063823305ba330208fc35102d231a208ac34f18e9000e0018b59001e001c0b781bb00162d240ee84fd022a2d0c08f82d302c709fc732411f8b6e047c52d83df1489047e003800b07be116c1f48cbd197653ea08ac00700162d240dd8b4316722d4c08a800724fa0d3c0b54003801e2c3c003800f16720b4c00184c906a206ec13f809b086a45c46c88055150d000e59c8b4909fa058c287834702de0eec3f187e10fa641bc624860b000618040b885f10bda4c4c3258643023e02720b8c3f325ba0c82001c60b1692143c27e800316b602720b7c00f161d05ae15a8f8082c705ac5a491d502c604f41f48b390a1e0d1c95c80e7801e039a0b5c007001e132436c903882c7001c33781630b9e396c5a481bd000e003c0b1866f0b9e396c1f4845b16922ce428781dd1f09058e0038a4502c613245198ddf23fe05ac8334163801e29140b1416b801e001c024804502d61b642648d8b0fee00cc026416b801e058e8ea8b4908b60fa40ee863b168632ec79a40d3800e003c36c85410786151200fc007001e2ecc00f8c450016034c597401f801e2ecc0e081630f1e1f8c1b0833d001e001c29281dd022e2ecc0e08671186e0a2400f86250faa39a462b86930d99058e1aa8b2e82c30b6c5bd415d801e345a069c28918ae338c5bd40bd84f2242a00fc00f0512034a007c007064e001c169801f017a045c87d84cd001e056e13f8cfa827b199c3348c6e823b143c64840bd800e04740ea80bc817f103409e8389017d04f60ad8db6823b001c00f90fb023a04f4266411d800e1b6c19b8387071a047489190fb0e2e064208ec007066e43ec0fd811c82b736c426d8d3282af0d3c74c414999f60f7474c414780923cda0a2d545083e116a08ac19b16a503860f78b48817b038400fc007064e001c05e8335023a007c3829408803f001c00f9368817b001ca04801f0ce243ec24385d505a602f42b783a3075615e413f81a3224e4c5c3ed40bd800e19c42ea88c1029e02f2082c01915d103de0cd83e4817f120469b40a7817e029c81140d383ba2b5467340cf800e16dc06786b10245033e00385b7123e033c07b811501a616f4081814500b2154c003891f0afa08040a38105186d051e25c9400828b001c2db891f165e2d645a985bd02062ce425081230c161ac459981b0825f042c19581e2822b001c2db81e101ee1332082c10517664ccc5ae4105913a315c2288b7a820731346358bcd169a29bc64f40f7800e033c2db891f0336034c1af8a5b18d62f3464f80e588a22e52069c007123e328c5e883e318dd033e06780d300b1033e0678c4501a70d7c0cd8c8b14b63242067cc65169203269998b8e8183001c33785cf23c502de13f8d988167365c7d782471ffd02c605f902281573fbc1ee8fea814f0aa480e40a382ea077204dc27f1a99024e0458c9481233e047c684911f15022e25685051f1102161a790508107413482d82e11b8501fe00386970cde18ba034c00700aa43ec0ee86450c92010c238846f00d20eac1608d13074a116c245804d122a0e740529175036602441488f0d02c601fc0fa809280d3001c02186490c8a015487d81dd0106022c0428915073a02dc05280b91ca245d40d98f0d02b201a441e925d0c120fe4078837305024862034c0071e1a058c03f835100d2281a049c35100d23d644c24085800e43ec0ee80848117001c23786490c8a015487d81dd03c24c64184808589160132041c0070c92191402a90fb03ba175431782851ca20e74098407f800e43ec5dd807b02d21e241ae850913ed01ee5c78b4913e634ac634406d930a280c2b48a0480d3141466c8f89026a371a031c1471a1a1b9202ac0070db2132402a83c70a8901863e1800680ab544c0034047800e1b64a9084c923d240e201cc2d5000f001c01c83a3007201ec034806d08aa0664003806300c21af490a82611c2a14f402a8293075601fc018848d04a6444402382d1122a05cc1a78519025d01fe01c800707560664268407b80da018c003803900d2018435e80b280db018c03086bd038901a604980690072010c03c800700da214c18585d880db080403181c905ba01b4031832900dd01e6039844e80df09fc6c4406d80aa020c08280850136022c03f4069800e00e403483a5044d)) (q (ReplayFast.packedGroup 6 0x9c015802f23fe44ac893820f017a029424b82b4868b00e422d4331803600bc013912706620754015849b041a02f405281a302b2083415ac39d00990a5e9718296839f16dc0e7835b07ba0ad2001c00313610cc6054802f028342dc20340bd805e02a485b80bc81ab517464a40bd81ba02f43178407017b037406a80bd11ce15d400d8027005644ac967802f041e449c0d18345028102f606e82d701ba02f4041817306070f6c925823a8107020c17dc2fb1b6e09e46e342fb86b60f7482840bd81aa08c405e81d511ce09cc06dc159006502f6118826b01ba036c054802f07ae17542bc8241060a01f6169807d017a3d6203fc305048101f65f8890b05c235ca006c013071a0fac04c800d05f60fc403f8049044e0ffc2c5811b09160d2c181836308060cc40a68455039601f21ffc01301320fc41f5838d001a0bec03f82270916100c1398049029a0ff41cf840107fd100e18080de8803163490180af22c90ffe1f88559298d0ff62c886a90c960c04a6343f7838e022a1f5c00d099a0faa1fac30106f10fae04c83f1001a0bec1f543f18132004c1c6800d05f601fc11380ff07e2175203ec07d05a50fc611380f3009215bc1d181a32afe449a03fc00d235e0262006c013071a026403f81a11dee00321f6cef70e2e14fc0a343e595d60b7c613407f81320fb403f801280fb2fc420a890b00fa0f9207fc59d0ade03fa03fc21d00fe06641c685d500921c142b7824f0306046a1f6c2d7043a0fae0a6859c866315e419843e585c2357a17dc2d30026088c0d382fb0c5e0f941af8a5b191605a413f8dc087cb09fc6e242fb8026069c081c27f0e7e3702007c00f020506060078180800f0bec00340f181e2001a15ac2b5000d073e0e780068017002c00342b7856e001a157c00f055d00860078020802b005400341238246001a1f1c00f1575065e007819687970f2c003435786ae001a1e4c3c9000d0f867328006834b069400343df801e331a12cc259000d0f160078a4a8787003c6ea43c1801e48821dec00f1a850eee00783e0876f003c6d943af801e18f21d4c00f175d05360a680068743003c2b24395801e18ea0efc00f03bd08ce0078232871f20e40034033800e003c01942f5800e003c17a438d801e34421c5c00f11f90e1e0078ff6870b003c3d84383801e310a1bac919000d0dbe007875886bb003c6684359801e34721aac8bb000d0d1e00791748427003c10943439126001a19ec6c5000d0cee007923c866f003c7944335972e001a194c79d000d0c9e00784d8862f003c4554311801e18d2186c00f28950c2e007931a85f3003c4e342ef801e3b92176c00f211d0bae007945485cb003c8bd42e3801e35b216ec00f1b150b5e416800685ab1f7c00342c18fee001a15ec00f08690ab6007890c854b003c4ab429f801e236a14cc00f2a190a36a8780068517396c00342839fa2001a140d515000d09ee0078d8684eb003c4e5426f801e270a135d0a1000d09a6007946e84c3516c003425b801e4cba12bd355000d025604a800684a7248c003424f9dda001a120cf0d000d08e60079170846b247c00342319146001a116c00f272507860f080068457003c19d42278d2e001a111c691000d08863698006843b1b6400342158d16001a108c687000d083e3388006841b19bc00342058cda001a0fec00f14a507de0078bb283eb003c5d541f1801e27220f7c00f06b107ae0078bcc83cf003c5e241e3801e0b8a0eec00f03b9076e0078bca83b3003c5e841d58b9e001a0e5c00f05b9072634a8006838b1a7400341c18d36001a0dec00f157906c60078bc6835b003c5ea41ab801e2f3a0d3c693000d068626480068337003c5ae4199aa22001a0cac1f70471064600788fd04162a1c4ab418f801e2b52044c33905be06440da808905c9061e00383071e1905ce0b1821d18e9058e28c85051929026600381631d6e06b404c8ea905c2340a0b8c57923e90266888800f02c63adc681859b1d06480c66880991d21058e0b881631d22003c668920282e316dc241416385a6093468141539f32001a09dc01f13d904e600f89e48267007c4f54113801e2eea07cc7eb0a6d028e00780a281db17041d740e3800e004c6e286951b81029e91683da807b07e40f2403588420ab2016cf8f006a1cca009cd9d002609d4099802d21523e3c39980a7006b001c344856f051900b600380ed1ee2004c13a8133005a132425a83f7007900b600780ed1ee2004c13a8133099a00d40ee4013801e001c0768f710356367435b827f009e24548c781271d3600ac01680e301f20bcc3388139034640b408984c903ba4e4c6d9871902be42dc87c900326fe40740538e29067215bc11082eb1f6609bc7fd91db143e079c38183a10025044e003867105e6068c2668b970ade3102076cd9d027604d48ae902d01da3a6a069cc11000d030e00384cd258a030a067c00f04fe033c6d1406f80de034a07bc35f193d034e02180d322b60f6c08980ef0475034e003800f0992272c0ee849f05a600ec0638405050a09fc6a840c7800e16dc0b140b1801e001c6888b67091a0e941978c3507fa0dd204ecfc51aca0b847de406f800e0b4c06983db016201bc063821b013a1a54186409d800e02c406983db008601bc10d80c70fee325424f82d3013a2b3c13f81731aca32ac1af8aef23be) (q (ReplayFast.packedGroup 6 0x4c21490b705b1004e00980050016220a009d57f1bbd0016015800505a600741a18335043a00b42ea804b00de229c01b835d00ce015c22b80130062356414482df005d01be48a9191024e0d1c037821b04fe35640c88d8880df04041a18074806f00b4002801d006e01c4037407585a20a22038c02d003a0d0c8fa801d005a0014080834300ae0cec144406f82020d0c10d93dd02560734104405786860eb201bc04b0012007419a802d0baa00140808343041e084c0d18057046e0c3c0338037039608e406183ac80cf0d0c8fa403785a602cc01b807500e226641338316806f0014080801d006e43a49ee4057a98e0c6c16281ee8097007419a82d3005a1754107859b0b1a164c02b825310862ef41a382e50095015e10780b9078a012a016c01d043a00141a1802d1b060a22016c01d066a15d42bc82d3005a087419481cb03ca2ef201bc01d000a0d0c144402d8ade0cd2015c01d066a087401683290ade00ac10782a129020afa016c34318810016004801d05a6015c01682af0e660cd42ea834302e239d419a8cfb006e08f41ae8347000a166c84181490025015e01682d3003a0d0c10e8d83022e056a016c2d3003a0cd4004821d00de015c194802d00cd01be0e58563043609fc6ac82a504162a1c6c4406783963a34888802102ae0ef202bc3350012072c1c5802d1d1900c61ee811c803b0074037820f00ae00c4324839d0172394406c40578a1a00c602b803103ba083c169827f1a8a0be41ca820b04fa356202bc06f03aa154400e805701950076018806f00ce075400e40678062077403780bd00ce00760ee8009003a4f72033ca5b1e1d015e05c8e51240614ba018c13d00de00c403380571ca20304065858f02461acc1934057841e033c05c812501b2015c1ec85b481b30024266820f06260e04297848701bd033e06080cb0b1e168429740cb841e0e72060c20f0365019e0378009027a00c406781df00260e0c18d857f0182166c607802d0dae0c8c0aa80cb1b4a019c6d040cf841e0c7c17980091f1e4f72060c0cf05a500c601880c100de04f421f820f0012118422d81df0ab2036422682bf1f1e3e82060c0c100dd00c6037803101831acc19c81230652072c10d8430806304f41078167063a0bc41308c0b00ae0c6c0b6825b002601bc004839d068e1334060827d1eae2ef4018839f153d059e0b3806e82db01bc09e816d035e0c6c0b3c59502cd05b6037813d041e05b42c58595009505b609e816d041e0c6c0d9c057073905b603781678b4e14ba09ec0cd00de04f4091852f0d66059c0b681b3219e121490141b383660c9a0b6c30f06f1059e09e852f041e19341e28380827b04f41c381670a1a0c549ee416780de04f415583c5070e075490181e1122a0f0ca6a94c6827b01bc0ea87330011033630d8e5103dd02de089826f1661025e1e291f880df444404b806f0ac617542974097801213340378563041e54fc0ef845b0c362fa4399841d090e0efc2ea833704fa13dc09181bf02ce3cbc0668fa1131101be00484cd00de025c1d2816c812f025c05b8009099a01bc1d2845b002600640fa84511c8902de04b806f19220d3c81280b705a5025e0378c6518ea31bc08981c705a609fc09e860b0bfe154c81281e5012d04f609e8113195e2e020d5c11505a501be0ed81e718da0d3c0d58009099a07e40b180fb00de0e6466441e783fe07f408981e704fe143c6d041ff801213340ed81f903fe29f41b4827f0baa368a0ffc34f02c6143c07d8a89073202da0fcc1f91eea071c544827f1b4107e61168da107aa09fc810834f14f9076e6378c8903b6326c2288b9283c3062402e883d0949074605f83dd05520716824905509b63d320e0c3d5015202e41cb416d992a116ca2e8012811b0ce4304808d03a1016e19d805b07264a1a08ac1c7128a227409787c7048e11ea069c5d5046902f62668008805f1d942f3402180420b4a004c0d300120d7419b8013005e480c05e404b85424e92004c04b001207fc0094009801254fc22d873f074a0efc2ea902305c2368a025c009041a0cf40f081c10d621acc16981c50026116c0b6804b0229071610681c10d66078419e80bd009609da08ac41d053604546cc811d8572400208ac2e11b42362424883bc8097210c02583b1038a086a004c009067a045408e82d2838b03c48fa411da90655e458a411586ba0cdc009802f805e3032004d03304d60024637811d194500f601e94688013071481a811505a609ac00482992905002613593130df20b0c10781f900121ac40e0411584d6444480f9037022a4064a4081f9041e070435881e4822b09ac08a41c58b6e083c0e241ff805e444423f901e805f09e41ee8d9e8037155c017820f03fe089c3588b3d263200bc1e9801a83ff00bc00d81d507a5009e10681d5275d006e1348557003610cc2d88150803709a400d81cb0af201f200dc269014a006c2ab802f0056009c689912703fe09740f1807c84d309a496786050aae2cf40ea81e484d309ac03f80a5046215e403e82b703c50466134811906b609e46d342699b5240f41709042823336ac1ee903e817b0d6c13c8d98814b0cc408c82310c5e09a405e80a50056049c15a88e7077e04c215ac02f004e006c1079127044e0c943588b3c82330ad405e80a50056006c08c812700990ad619885430036) (ReplayFast.packedGroup 6 0xb8c1b9915f298e100c556803300ca4c3a009cd0f092a124c780400f8002083407f800500020e1400781cd03aa07246208127008d003e0028001070a088c0e482dd022e011a000c08903be007410680b50d7202f43c580050112004c1db801d260a02d400d802703ba06141bb80bd033a08b441d834d0066016414b84650d72101c131921907e60c2400b81790436127c0db800107662c6c860800e80030f34284850500022b8205ec013045a480a05ac0050112069c0da80b5000a0074013821b00260edc98284be816b00141808089041a02d424380c0816b001400e83010bee02240098027041a06dc02c8b03002e02d405e80c18ab2068a05ec49f002e119486040b583ee027c883401780361a840b5400f803601cc0fb8c451606016400b82d3001e02ce5bd820b294d00760028089002607740d38454802f2d245228a651671004e00b83cb004e15641d692032416004a00bc005041a02241e58027034e067415183ad002e00740e681d3016602d200ec005041a02241e581a707da009c0ce850b01320a8c02283ad03ae0af400e898f05664e7c11c82908133026405e8389055233fa05ecd0907ba3aba05acde1256902ce16f83ac814b0e241bf8dc2814702fc0e8905f06fe4132047c1f7165e529c62b4027811201d404484cd004e07340e9957f1bc20dd2013c0050aa2022424f820d036e077417783cb2406067420380270b5614a4abf88530c160d4c23282f7027613cc23e808f00160b4c4b3827f214d023e3e387770e4e1e543de906f111e044ca3f836513722bf49288a3e811b371c126901481130014047820d044e087411681dd070602243588385011a028c14682172406067414e40a3811e0834113821d070a02241c181dd011a0eb2047c20d044e087411681dd070602241c2808f011b03f4046408f841a089c35986b10622457c149808f091d02861ed80a30475027e0fb806b15ad022604482d2812b07dc56b806b06c902261078227043a08b41c2827f01121cfc0818dc90712480c6da4089841e089c10e81dd053e08b404489f9073e0502044c20f044e087411681dd053e457c3598089011f0014107849724060672044c48f27aa05dc019407f84fe341467c85c102b9011e044807f008e083c324864d011e0c944208595051e4b6a047c005008e075410d81cb060a04b2044c005008e075410d81cb080604b201ac48f074e00cc01a808e80ff0754014848f08de0ec403cc0450065013601982c0808f00141118079009a077403f83c7008d01fe002822303aa0eb403cc01b05be18240ee82bd049e0bac1e38cc300ee04ec03c84251a0901e600d8967194a04241a0818080ef17041a88138809b0134032802880e7006c62b406586720754160846f01e241f4019404d83aa006c1168383070a023401483db240605cc041402983aa0eb200dc07900ee01cc0148231001601341db822d07060d5487c801b091e11c4763812706724744096401b809a0bd406e800b070601cc014807f16920b4c00d8b1300160fa45f8401b80f2013416982f501ba002c1c18073005208c411082df01123d6410d8e4b0aee006c032408980fe002c595407f85a60134005838300e600a4110820f00fe038408581f702d23d643678201016901fe0058077005209fc39f8d04809b01dc01480a5009901e60028241060e00a400581dd009a01de03b80290462083c07f4077805201cc118807700f2175401d8eac80f300a41188043041e01e41d2856f029e125a03bc0f3012a001401482310442083c1ab824105fe01cc0d1856f0ae2152c89f8101001617740da837700ee11540e5836c80ef00a411885b700160b4c001818f06f631ac0458c8a80e701fc0024029800a07240148853000a072416980290142022403b809f1dee03cc1da8073124a072c44240a1800a002c1c180a0813f00140e482d30052027c12040778016077408b8076814b061c0024077851201dc7368cf304963972050c07f11090226002802905a607240058221090e12340398088813f00140058221060a022644281cb0706022404f4029800a083c014848704fa15cc17f8240813f063c4b040778016063a03ac0050392083c429957f043d01ce00283050a523b0a033c06b00ae2bd4174800500d623040058ae9038e08841028a5d15ae0d64256827f00ce072403a83a508b601cc566407584360e2c017835f1ac901ce13f8221040a006407186cf049221da033c00b1a9a07741c282f51b82029408289f91599015e1ac806b00ce2ba402b827f043a22f416482cd06a201bc56b81a1029a0084038c34f02c901be3348341013e0ba4999810b25f613cc16d8d670e4220c40dc813f0d8643bc075843903e5019e228835880af01ac1c5886f0eda41bc02b8ae90c2a0d6202bc00507160ba41a0802f0ee206dc10d835f0072072406b404b80d62ad2018c031006f06ec005801f0a020b4c01b836704161e3c44e827b06c100de0dd800b0a022d64582947f0f1e507c59c403180162d3464f8ce31729007608b8265051200740e5806b05a600b613f8cf88057062c089401d85a60a240b7820705fa1dd43e281f702264d8c0f84013888202e405486011099002622a8b1a800b002400282350026007458480298016133200ec0050506034a009c005001600240398017005201dc05080af08c2)))) (q (q (ReplayFast.packedGroup 6 0x17403c8017000a0e9400e815904fa1ac4359821d222218bc19b83bf083a0274048829b07c5007610e80050d6230e400b839f00f20e941ed848f07f219242388023222218bc72883bf071e107430995270039008e03c805d2679006610e80050d6230e400b839f22b6449c03c83a500ba08ec07d80ef071e09b43174005843a017400b801905a600140188023058e072c01980410a3200dc0b781eb0362082c256808b1f86063c13e828701e63e82020c02303960064359805d002e010c1ed823b01f601043ae40338442087400b8c2d16b2327c64a81ad06d613ec32b81c7095a32fc8834023800a00c401140058442044c59c800518e9008e0198221043a005c011817b0125008e01982d3043a005c28c8037036212b40468022806f087400b800507ee2d22019c2d3003201e402e801700860f6c11d80fb04fa456c07783930eba22140ca855d01a100c6110821d045a00ca011c079002e12b42879060803301e410e86b1002e0e8c22d8031262a18bc20392171869001610e86bd000a00dc00c866900963b040118c8b0d82071c25692ba809701e410e805d002e0e8c22d8031262a0d4431780c30002154452d84971bd10066169821d002e319460c845b02d209fc00c8dc0806f0014305803118d60874025403180f2087400b83a308b618bc7788743134230d2002c2d30d42082c01b80050d420b4c1058031006f087460c8c1f0bf20fba018c2d3041600c2019c21d002e00048a383d500520282002c6a10c16000c01985f9000900ce10e8c2508a22dca002c563043a017400b83ef09f613d4648800507b500c63348ea716e617e432b821d07362e3a001c033000600c403c804d0afe182c16981cb00c253bc47f9313073209fc1a883bd275235a2018c03300f201342db857f0c160b4c030827f29de23fc98983991aea162405e400385a609fc305803300622c140b78053169a2ce42288b490502000c14480371361014e026857f11fe0e6402b8b388063182c01982d3009a15fc0188053041607ac47f83990226015e1a783511b69014e305819b05a601342db857f0a26161c2c4805303d623fc1cc8db506a2044a029c2bb22c100c6169860304ca00cc03c85b70c1a00c4085810700ae014c5bd955d1379015e01881070202180c35e80ad05a6182c72f803300f2013410580572aba206c1d58a0c80af042c03c82891b063132018c2d30c0609940198065009a1834307860b0062082c101805700e22dec043c5c101fe3412038c34105b62f9c0dc81c304aa1c7ca77895880af0b4c101826500f2557402b834119c60b6c5f388710372070c38f4057809a15fc0388b808063180c1698265006601e42db860d00a60bf43ba8725006255744de8b8103760d440a140318c1a00cc2db82d304ca014c5bd82fd0ede1e3c30680330b6e0b4c13280530062057c140805900ae033a018c0330b6e0b4c17e87730eae0944112860d04ca014c2bf860b022e00c447f8399010d00c65ca82fd0ede1e3c3b987f1006616dc96086ab01a6035c01880ce81af063c38483608157064c403813505cd01c61a8807080a74534a2694a70a260b340dc8052806702ac01980d705a60da4169827f01b2167468440d985a609fc0808289075a0cec0178d6481af02ac01991f481570b4c01983690afe182ca7788ff0bfe154c429931325d60e64956818d0486104c2c480aa80af015c06b40d3838e529c0698b7b01af071c25c850727a1034e35f850f21e630dc208878e80af1afc879404b81ca322a019c0330afe182c02582af00ae180c0e082d306d209fc0698b3918d6082c6b240d385a60da41a78db880af0b4c2bf884307a6391c0f6827f0319012e1e5857f00ea214c93f8150806700cc0258853006615fc169836901a6012c107932b043d012e1698369005e0dbc06280570095034e1e582d3222218bc22d83a5043600bc04e403385a6083c13f80d306d215fc6e686bf1b5e00cc1e740d381ae07dc1b4827f0b82034c05e40d786d2044c1e5827f0362143c6e640d3869e044a067c9bd05022e3a002c3fd0009032e1fa8004816302c400240c3833a0012060c3c9000902f612c8004816b07a400240898632001203ec301000901e6111800480cb0854002405d84220012026c1c900090126183800480670bfc0024017834e0012007c049002e003c1d280330306122c000805d006a18bc0088047850a007201ac005044615d40da403385de1e14013401782ea3c5a007c001002e003a014c2d702c6020a00bc0170916000406e8413050a0bb40148332802f122c0009233146605d41998017050a00a62ea801d8c4e103417081c4802f0004007c5d50c5d0006002820d000207240ea800f002e00746ef85e100520cbc2c886a910520c04a63892100f900a6002800103aa005c8ff8ddf0392007424780791035007600b80290001005e00280170002075462081c9041a03fc8c88046802f001400780010446072400b8035003a00cc087811103aa0e7c0ac827305ae0eba019c00f004f0b5c0ee401d800a00040e48223002e00d400781d52236086c0e586b910be0564201807c802f00140008223078e47a2007c00500020e1400b800f01ba0754111820d083a106c1d3804d01b606d48c7840303060f04a64811a802f0014000800f0392037411192ed08b61e142ef9523015e) (q (ReplayFast.packedGroup 6 0x1e4c04a8c1305fa03f4100805a801f0d7c229400d800a006c62b800d0036003c10e801108ce129c00a8017173a4ccc28082df1429005e1698af50027081c0cf4011803631d2007cc75000a016425381ab1929003600d81ac800f04ec002c01b041e001c145800503ba0042002c00d002e001c00780130eda1f24002820f044e127c012828b192a01140b1849924fe086c5738fc706fe358a008c00d002e001c007820f051649fc0084013841e0a2c93f85e88023083c1458b4904362b9c142801d1eb9003e012820f000e0a2c0068b49002e0014008800f002600641d2828504ae09f400e8f5d1f1a058c898401d85f2052c1564019802e083c003828b08b5004e962845a801f083c003828b002e00140074011841e001c002848d044d003e0ee82df07bd001e0128017001a083c02680110026123c8ad83d10202003c00c801d052a1b24863912700aa2e3c5a484f901620cbc3ba80070e76018c036401d800a0ce42a2805680330134009801707a2123c0078011000a472400c810f2a8a01341e8848f001e0d14026915b041e00141d2806108f2151461c4019841e008c1974013802e006400080270026015411587050775004e00c802700020134002801302a60182009c20f002e19342938019004e073416a8025000201340e5801d002608cc010851906a2021200ec04d003200040028061004e0e943cd83c504f60072013c385002d008e115841b0369006600c820f002e1934293804d000a151422d80230c1230e40344023802e013400285451ca21924107839d001a2d2432b845b0032009411581b5221217dc0cb4019841e005c3268527009a009400680050a8a2e3c64a8045019a00641a081b0802301340128017000a0044011949b0a8a3942008c04d000a123c008803101de0cfc0da841b2a4500960138017041e0a2c01b4017802e0094014803b000a083c113848d009208ea014c017004f010c026915b07b6001411d80fb1e2e05f41c98035036a105c0534025802e00940268302804b083c002828b044e0e1c0124017841e005c0008033004e0a2c11683d50081009e0138017000201348888028804f005c0138005008a06842a04045801a2e3c5a48045192900ce00b8027001a0b5c5c78b49192a058c0224017801a005c023803302c601ec0894033802e011c0c78f850066353c026835b1f11011e00b800d171e2d2464a8045041e00cc02680292222163490183910b3602bc05c83c5008e0e7448794ab06910116002811314f60d04a3e845515b500ce0068017192a2e3c1078005044e095c246803302c6044c53d8341016a0d7c0228a5b18c100ce5a48657171e0ba464a8041240644440658033078a044c53d83411845010602080a5209a0aa46db404586d23242020d05f1b9a0f7482a4033893e11ac33486a3041e0ee490191110196126422285ad10121f2a006c033001a010402280530a4a13c4026849f091a012c22383d1135e0a1402e80b7072a09d428283710cae0f9c12f8e391b9a415482c844b056210dc2078be5009e16ca02ec42507c1012e0068487091a00cc020804500a6013402e9111240602bc2228ef1019630d4723804a80bb149420280b70a0a012405140538a4a013424f83f32152004420280b704ea141423587cd1e0e02941ee832c808b0114006852500820134019805d122a014c1428cf680a7043c029405d800a1494019804500ae0ce402e91c903110176246800c80af05140da40539ca20cfa022c00d091a01140068041009a00cc1c883d3216e4c5477880b9078a011c16894ab0432121c065804b847e0b4a023c915067e08bc1799568808b011c0068041009a00cc292820f080a1234243830d008a053c1d581a3013244ac02980f504890116006804d090e12340198405008e0104107800504fa026402982d3047e01f40eb804b008a05fc1d881fb0369014e09a80be809701240c44047801a013401990a9091a011c024c9150489011e246818900ea20f2020c00d009a00cc020823b01f62454854848d048901062928037a56603ea006c0330a4a00140068169006e010c1ed915b0af608ec0da817d1e2d00de29282d304fe35346e381c702c6044a006c169000a083c1138033008e02ec05480b9078a0b4c0068037029a01040f1859b0b1a3d641ce890f04f90036019800c808f003402382d2801b0014107822707b6040401d800d039e14b417d4047a40601060148113038e026a01bd1110052044c0e380c680671494000822d070e0f5401980a1006e046404180290a1208a45c18b3b05a6047c2b4827f074237041d280d4806f14941c240338a4a0b4c02681dd00020edc107848d090e0c340448383110a087c13e4025809a077400083b7041e010c11d80fb011200940ba817902ee0c941d4864b0a5612fa018c0ef02fa16a200ec1a1003a330a011c1a9293500760009111001d00660b18dad208a0b848204017800a06842a4400580f2087400b800500020e143174005800a0e9400c801d05a609fc011835f18d5008e0898079043a005c09880c1009205a43848dae803b044c03c8221043a005c08f8c9505a603dc75d4019803a087400286b118720e7c1d2805d074e0564893827d004610f40778033000a0e940ac8031003100ce03c920306f20d7425f4031800a01e400b83a5044200a41c780468047) (ReplayFast.packedGroup 5 0x7dc00c80030016199c169820b1d4e16f400e86a10dd200144cb401d85a6005c00a801d05be001a00ec005002a07dc00c80030016199c1058ea70d4200142de81f701562ac200cc0150016001c16980190036001456c887d16f9006600b8454802b002c0858014802f01e4006401580160b4c2de8fa880170b4c005800d002e07545a9400b803a00645a4800b002a000c5ac401580322d24005857f004609fc6e58097002a36aa014c1a50532372a00cc01902de199c00181c7195e2c12013c5d50019008e00285c1165d005e5a68023002e072c2b1821b02de0314006804d005e51047d54017800a00640068079004e182c0018b5300522c1400b82df0ddd005e0028609165e003403c816f2aca494c16f825507e60c8400b89b080530014597800d02de1a842db8563148a2c9427f8603007e2c12013c019004e0004006804d005200e45a44029800a2cbc2508b38804f00342b185d480470014597401d809a003200bc46904e1004e0028c56801b0014011800d05120a0400282d3001a0074009810b002e07da011c005001a004c08581f701c2071c00e801b004631345bd805f011d008e00282d3016607da00ec005002600340858072802b039c5ac40138032039c002800d0036004c02c8b4916b22cbc25c8b390f9e04a495e4013802a2ce4002801b041e004c5558b59165e05bc1698ce50cd203143c793510f7e182c00194d116a64ad4592401980362d6200ac005001a0a041444013800a127c39f821d044d00360028013001a006c1698b59165e05bc582827f0b8200540dd81c713620a045a440158e4651fa009c00d00362d640b78b0506820014006801b16b22ce4334816f1556072c169806b26a200b400181211dee200c0a38b52801b001400681f70226119c25382d3002a004c0de4015800a0b4c006801503ee044c2538467003207ac0cd93330a02054c0f84019800a07dc105819e802b001400681f7002a0b4c00c81eb041600aa00cc005001a07dc00a84b900b2214c1009400802b06c4006c005001a016400c801501923192006c2d3003200342e0801d00462ad45c0820708ce067a011d0bf00ce44ea00ec0050032170413f8025001a006c1408117137a0b6c1a0801d004606dc1af80b4804b14040dd812e8047180c05682811a5e338c0748a0c803b09fc2e082db217e070c3ba876f0e4a1f143c7813f07f645e40288c19059201ba00cc005002a0034622813b050200141698017813e2b5c103914d16f500560068015000a149402c800d003612e41958a6f0f1e09ec8794015800a071c0b04011800a1cfc02c827f025e050c07c813b0e421c9422393ef0ede))) (q (ReplayFast.packedGroup 4 0x5c16f401f800a314a00ec00515ad005600280150266001c00582d30046283200ac027002e001400a800d009a002c00082d30a92111c09d800d0b6e110c3d2827f01d90056002805905a6001409d800500160a240074007801607ac169800d000a005c10581f70b6e04340f8819b0b9a11541854003800a000c0fb82d3001a0194026800b021609fc0434003800a002c16980150036001c00e80590006313464784b9022a31b2001c025000612e46454003800a000c02c832b10624be41a08b94803b001c00f801d002a0a045064025800a3132003c005000e007439f8153000a01da003c00505a60034026801d001609fc0128153022e34140858006804b0b4c005801d04fe006c2bf80250006003402685b700520b1c3038dcb007a15e47ac4025800a016413f8c95038e04bc62b401f80160b4c002815f003e008e2e0827f0049007600d801d15ea002c00e82d3003608cc1038005001a16dc27182fd0ee609fc932401d85a60074001800b02160014006804d039615fc01182010b8209fc03f8dcb1eb20484a344023800a003402681cb0b8209fc03f8d610242200a00ec2d30016007400291d30015007600281f70006199c7538b7a803300146094015800a00540fb80190006002c33382d304163a9c00e80230bf22daa011c005002a) (q (ReplayFast.packedGroup 3 0x3244000800d03aa002c169800303b2007c08581c700210006002800b02160004007801b000a0054003800b193e002415380128013005c0048c26802f0b3c5ca4009881200244ad4013801a0b4c0268005005e086c0e585c11f55003e00682d3009a001400a800709fe309c0168c6b00520b2c2c0827f03963642000c027001a0134000800f007200aa007c00b000a0b4c085800e800b006c009802500160b4c00a8005004e0004006804d002a066400582d30b6e001c13f8193003a04dc0148018800b082c350800d0b6e00ac002837d01020064014801c8013005c004402d802e0f92002c005188900ae00280588053) (ReplayFast.packedGroup 1 0x28001001a07542db800b05a6000c13f81d9003e17040118a1102a600840e581a4800b000400681d50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35081 : (runProg 6 (evenMask 217) (s35081,get4 s35081 0) p35081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h100 h107 h110 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7690 u28 28),(R u1 Z4 1)⟩,⟨Z864,Z5035,Z864,Z864⟩,⟨(R u117 Z1909 117),(R Z5696 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6920,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z270,(R (R Z4128 u84 84) u90 90),Z270,Z270⟩,⟨Z1110,(R (R Z5163 u84 84) u107 107),Z1110,Z1110⟩,⟨(R Z2160 u34 34),Z5827,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7100,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4427,Z440,Z440⟩,⟨(R u91 Z1369 91),(R (R Z5333 u90 90) u93 93),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2367 62),(R Z6742 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z4911 u84 84),Z689,Z689⟩,⟨Z1652,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1652,Z1652⟩,⟨Z2619,(R Z6820 u68 68),Z2619,Z2619⟩,⟨Z3596,Z7472,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R (R Z7751 u28 28) u111 111),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5065 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1969 98),(R (R Z5729 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u117 Z2866 117),(R Z6982 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R (R Z5866 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7138,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4518 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1391 91),(R Z5365 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2425,(R Z6759 u68 68),Z2425,Z2425⟩,⟨Z3433,Z7285,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4938 u90 90) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1744 98),(R Z5590 u100 100),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2655,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2655,Z2655⟩,⟨Z3649,Z7508,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R Z7779 u111 111),(R u65 Z66 65)⟩,⟨Z976,(R (R Z5107 u84 84) u93 93),Z976,Z976⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z7042,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4244 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5246,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6359,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z7176,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1557,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1557,Z1557⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6780 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3489,Z7337,Z3489,Z3489⟩⟩,⟨⟨Z774,Z4981,Z774,Z774⟩,⟨Z1771,Z5626,Z1771,Z1771⟩,⟨Z2675,(R Z6874 u68 68),Z2675,Z2675⟩,⟨Z3710,Z7559,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4087 u107 107),(R Z7849 u111 111),(R u12 Z159 12)⟩,⟨(R u117 Z1056 117),(R Z5138 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5796 u107 107),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3019 57),Z7071,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4311 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1232 u120 120),(R Z5284 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2319,(R Z6719 u68 68),Z2319,Z2319⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4692,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5520 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6802 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7413 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z810 u76 76),Z5010,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1827,(R Z5665 u100 100),Z1827,Z1827⟩,⟨(R u117 Z2749 117),Z6892,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3758,(R Z7596 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7698,(R u1 Z13 1)⟩,⟨Z877,Z5041,Z877,Z877⟩,⟨Z1924,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6932,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R Z4146 u84 84),Z290,Z290⟩,⟨Z1115,(R Z5172 u84 84),Z1115,Z1115⟩,⟨Z2166,Z5838,Z2166,Z2166⟩,⟨Z3105,Z7112,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z453 12),Z4443,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1375 91),(R Z5341 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2404,(R Z6746 u68 68),Z2404,Z2404⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z700 u110 110),(R Z4916 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,(R Z5565 u93 93),Z1656,Z1656⟩,⟨Z2632,(R (R Z6829 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3611,(R Z7483 u111 111),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R Z5072 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),Z5742,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4199 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5201 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,(R Z5962 u68 68),Z2247,Z2247⟩,⟨(R u62 Z3182 62),Z7153,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4543 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5374 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2459,(R Z6764 u68 68),Z2459,Z2459⟩,⟨Z3441,Z7293,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4944 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1757 98),Z5602,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2659,(R Z6851 u68 68),Z2659,Z2659⟩,⟨Z3658,Z7516,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4060 u90 90),Z7821,(R u98 (R u65 Z70 65) 98)⟩,⟨Z983,(R (R Z5113 u84 84) u93 93),Z983,Z983⟩,⟨Z2035,Z5773,Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7048,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4263 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,Z5258,Z1187,Z1187⟩,⟨Z2280,(R Z6543 u28 28),Z2280,Z2280⟩,⟨(R (R Z3258 u111 111) u125 125),Z7189,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z620,(R (R Z4637 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1579 u27 27),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2506 u110 110),(R Z6787 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z778,(R (R Z4988 u56 56) u120 120),Z778,Z778⟩,⟨Z1788,Z5637,Z1788,Z1788⟩,⟨Z2682,(R Z6879 u68 68),Z2682,Z2682⟩,⟨Z3716,(R Z7568 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4094,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5146 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5801 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7078,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4374 u93 93) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6724 u68 68),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3322,Z7216,Z3322,Z3322⟩⟩,⟨⟨Z665,Z4708,Z665,Z665⟩,⟨Z1635,(R (R Z5530 u93 93) u100 100),Z1635,Z1635⟩,⟨(R Z2584 u34 34),(R Z6807 u68 68),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3547,Z7428,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R (R Z5673 u100 100) u107 107),Z1837,Z1837⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3763,(R Z7615 u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7716,(R u1 Z17 1)⟩,⟨Z885,(R (R Z5048 u56 56) u120 120),Z885,Z885⟩,⟨(R Z1949 u34 34),Z5711,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6942,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z295,(R (R Z4155 u84 84) u107 107),Z295,Z295⟩,⟨Z1123,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨Z2194,(R (R Z5844 u56 56) u120 120),Z2194,Z2194⟩,⟨Z3115,Z7123,Z3115,Z3115⟩⟩,⟨⟨Z484,(R (R Z4459 u56 56) u120 120),Z484,Z484⟩,⟨(R u91 Z1379 91),(R Z5351 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2408,(R Z6750 u68 68),Z2408,Z2408⟩,⟨Z3386,Z7258,Z3386,Z3386⟩⟩,⟨⟨(R Z704 u110 110),(R Z4923 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5571 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2644,(R Z6835 u68 68),Z2644,Z2644⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7761 u28 28),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),(R Z5754 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z7018,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4210,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5225 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2251 12),(R Z6022 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3201 126),Z7158,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4578 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1471 u30 30),(R Z5381 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2475 u64 64),(R (R Z6769 u28 28) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3447,Z7301,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5610,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2663,(R Z6863 u68 68),Z2663,Z2663⟩,⟨Z3677,(R Z7524 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R Z7827 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),(R Z5120 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2053 u56 56),Z5778,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7054,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4275 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),(R Z5268 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6674,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7197,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z629,(R (R Z4662 u56 56) u120 120),Z629,Z629⟩,⟨Z1588,(R Z5407 u90 90),Z1588,Z1588⟩,⟨(R u121 Z2535 121),(R Z6791 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R Z7385 u111 111),Z3506,Z3506⟩⟩,⟨⟨Z798,(R (R (R Z4999 u56 56) u100 100) u120 120),Z798,Z798⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5644 u56 56) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6884,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4109 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5150 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5810 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7083,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4391 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5304 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2351 62),(R Z6732 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z7223,Z3337,Z3337⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4724 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1641,(R Z5536 u93 93),Z1641,Z1641⟩,⟨Z2590,(R Z6812 u68 68),Z2590,Z2590⟩,⟨Z3566,(R Z7448 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R Z5021 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1844 u34 34),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6902,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3780,(R Z7627 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7737 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5060 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1957 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u117 Z2862 117),(R Z6961 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4170 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨Z2210,(R (R Z5854 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3119,(R Z7130 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4486 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2413,(R (R Z6754 u28 28) u68 68),Z2413,Z2413⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4930,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R (R Z6841 u28 28) u68 68),Z2648,Z2648⟩,⟨Z3642,(R Z7498 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3903 u84 84),(R (R Z7766 u28 28) u111 111),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z5087 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5759 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7034 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5234 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2255 12),Z6218,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3208 126),(R Z7167 u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4595 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,(R Z6775 u68 68),Z2497,Z2497⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4970 u93 93) u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1765,(R Z5619 u107 107),Z1765,Z1765⟩,⟨Z2668,(R Z6867 u68 68),Z2668,Z2668⟩,⟨Z3694,Z7547,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R Z7840 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5128 u84 84) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2071,Z5788,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7063,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4294 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5276,Z1222,Z1222⟩,⟨Z2297,(R Z6715 u68 68),Z2297,Z2297⟩,⟨(R u126 Z3302 126),Z7202,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4681 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1603 u93 93),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6796 u28 28) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3515,Z7400,Z3515,Z3515⟩⟩,⟨⟨(R Z805 u76 76),Z5005,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1823,(R Z5653 u100 100),Z1823,Z1823⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6888,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3741,(R Z7592 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,Z4119,Z247,Z247⟩,⟨Z1105,(R (R Z5157 u84 84) u107 107),Z1105,Z1105⟩,⟨Z2136,Z5817,Z2136,Z2136⟩,⟨Z3071,Z7090,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5329 u90 90) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z6737 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z7232,Z3353,Z3353⟩⟩,⟨⟨Z681,(R (R Z4907 u84 84) u93 93),Z681,Z681⟩,⟨Z1646,(R Z5546 u93 93),Z1646,Z1646⟩,⟨(R u98 Z2602 98),(R Z6816 u68 68),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3589,Z7459,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z5029,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2789 62),Z6910,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3818,Z7639,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7692 u28 28),(R u1 Z6 1)⟩,⟨Z866,Z5036,Z866,Z866⟩,⟨(R u117 Z1911 117),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6922 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z287,(R (R Z4136 u84 84) u93 93),Z287,Z287⟩,⟨Z1112,(R Z5165 u84 84),Z1112,Z1112⟩,⟨(R Z2161 u34 34),(R (R Z5829 u56 56) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3102,Z7102,Z3102,Z3102⟩⟩,⟨⟨(R u12 Z443 12),Z4431,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 Z1370 91),(R (R Z5334 u90 90) u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2368 62),(R Z6743 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z7245 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z690,(R Z4913 u84 84),Z690,Z690⟩,⟨Z1653,(R (R Z5558 u93 93) u107 107),Z1653,Z1653⟩,⟨Z2620,(R Z6822 u68 68),Z2620,Z2620⟩,⟨Z3608,Z7479,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7752 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5066 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),Z5732,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2868,Z6986,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5198 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,(R (R Z5867 u56 56) u120 120),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7141,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4526,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1392 91),(R Z5366 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R Z6760 u68 68),Z2427,Z2427⟩,⟨Z3434,(R Z7287 u111 111),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),(R Z4939 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1746 98),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2656,(R (R Z6846 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4057 u90 90),Z7787,(R u65 Z67 65)⟩,⟨Z977,(R (R Z5108 u84 84) u93 93),Z977,Z977⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z7043 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4251,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5248 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2260 12),Z6394,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3233 u64 64),Z7181,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z4612 u56 56) u107 107) u120 120),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1569,(R Z5396 u90 90),Z1569,Z1569⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6782 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3491,Z7347,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z775 12),(R Z4982 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1773,(R (R Z5629 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2676,(R (R Z6875 u68 68) u111 111),Z2676,Z2676⟩,⟨Z3712,(R Z7561 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4088 u107 107),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1070 u93 93),(R Z5140 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5797 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3020 57),(R Z7072 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4312 u90 90),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),Z5286,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2320,(R Z6720 u68 68),Z2320,Z2320⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩,⟨⟨Z654,(R (R Z4699 u56 56) u120 120),Z654,Z654⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5522 u93 93) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,(R (R Z6803 u68 68) u111 111),Z2560,Z2560⟩,⟨Z3533,Z7419,Z3533,Z3533⟩⟩,⟨⟨Z811,Z5011,Z811,Z811⟩,⟨Z1828,(R Z5666 u100 100),Z1828,Z1828⟩,⟨(R u117 Z2755 117),Z6894,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3759,(R Z7602 u111 111),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7713,(R u1 Z14 1)⟩,⟨Z879,Z5042,Z879,Z879⟩,⟨Z1927,(R Z5707 u100 100),Z1927,Z1927⟩,⟨Z2825,Z6935,Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4150 u84 84),Z292,Z292⟩,⟨Z1118,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1118,Z1118⟩,⟨(R u98 Z2171 98),(R (R Z5840 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3106,Z7114,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z456 12),Z4448,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1376 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2405,(R Z6747 u68 68),Z2405,Z2405⟩,⟨Z3382,(R Z7253 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1657,(R Z5566 u93 93),Z1657,Z1657⟩,⟨Z2640,(R Z6830 u68 68),Z2640,Z2640⟩,⟨Z3613,Z7484,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7757 u28 28),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5075 u84 84) u90 90),Z940,Z940⟩,⟨(R u7 Z1986 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6997 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4200 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,(R Z5973 u68 68),Z2248,Z2248⟩,⟨(R u62 Z3191 62),Z7154,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4555 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,(R Z5375 u90 90),Z1461,Z1461⟩,⟨Z2461,(R Z6765 u68 68),Z2461,Z2461⟩,⟨Z3443,Z7295,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R Z4945 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1758 98),(R (R Z5605 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2660,(R Z6852 u68 68),Z2660,Z2660⟩,⟨Z3661,Z7518,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4067 u93 93),Z7823,(R u98 (R u65 Z71 65) 98)⟩,⟨Z986,(R (R Z5114 u84 84) u93 93),Z986,Z986⟩,⟨Z2041,Z5774,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4264 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,Z5260,Z1193,Z1193⟩,⟨(R (R Z2289 u100 100) u107 107),Z6638,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3259 u125 125),Z7191,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z621,(R (R Z4639 u56 56) u120 120),Z621,Z621⟩,⟨(R u91 Z1584 91),(R Z5402 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2507,(R Z6788 u68 68),Z2507,Z2507⟩,⟨Z3501,Z7377,Z3501,Z3501⟩⟩,⟨⟨Z787,Z4990,Z787,Z787⟩,⟨Z1790,Z5638,Z1790,Z1790⟩,⟨Z2686,(R Z6880 u68 68),Z2686,Z2686⟩,⟨Z3718,(R Z7578 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5147 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z7079 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4376 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R Z5300 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6725 u68 68),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4721 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,(R Z5532 u93 93),Z1637,Z1637⟩,⟨(R Z2585 u34 34),(R (R Z6808 u28 28) u68 68),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3550,Z7440,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z825 1),Z5015,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1838,Z1838⟩,⟨(R u117 Z2764 117),(R Z6898 u111 111),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3764,Z7616,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7723,(R u1 Z18 1)⟩,⟨Z887,(R (R Z5054 u56 56) u120 120),Z887,Z887⟩,⟨(R u98 Z1951 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6948,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z296,(R Z4162 u84 84),Z296,Z296⟩,⟨Z1124,(R Z5181 u84 84),Z1124,Z1124⟩,⟨Z2196,(R (R Z5850 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3116,Z7124,Z3116,Z3116⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4467,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1381 91),(R (R Z5353 u90 90) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,(R Z6751 u68 68),Z2409,Z2409⟩,⟨Z3388,Z7261,Z3388,Z3388⟩⟩,⟨⟨Z705,Z4926,Z705,Z705⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5572 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2645,(R (R Z6836 u68 68) u111 111),Z2645,Z2645⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R (R Z7763 u28 28) u111 111),Z35⟩,⟨(R u91 Z954 91),(R (R Z5081 u84 84) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),(R Z5755 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z7024 u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5227 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2252 12),Z6030,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3203 126),Z7163,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4579 u56 56) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1472 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2477 u64 64),(R Z6772 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3449,Z7302,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R Z4951 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5614 u56 56) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2664,(R Z6864 u68 68),Z2664,Z2664⟩,⟨Z3689,(R Z7526 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4074 u100 100),Z7828,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R Z5121 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2054 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7055,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4278 u90 90) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),Z5269,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6694,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3291 126),Z7198,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z632,(R (R Z4663 u56 56) u120 120),Z632,Z632⟩,⟨Z1589,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1589,Z1589⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6793 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3509,Z7386,Z3509,Z3509⟩⟩,⟨⟨Z799,Z5002,Z799,Z799⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5650 u56 56) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6885,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5151 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z7084,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4400 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5310 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2354 62),(R Z6733 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z7224 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4727 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1642,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1642,Z1642⟩,⟨(R u98 Z2596 98),(R Z6813 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3568,(R Z7449 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R Z5022 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5685 u100 100),Z1871,Z1871⟩,⟨(R (R u117 Z2770 117) u125 125),Z6903,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3782,Z7628,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7748 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1962 98),(R Z5724 u107 107),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u117 Z2863 117),(R Z6972 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨Z3120,(R Z7132 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1388 91),(R (R Z5361 u90 90) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R Z6755 u68 68),Z2418,Z2418⟩,⟨Z3425,(R Z7275 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6842 u28 28) u68 68),Z2649,Z2649⟩,⟨Z3644,Z7499,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3907,(R Z7768 u28 28),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5104 u84 84) u93 93),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4226,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6329,Z2256,Z2256⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7168,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4598 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5389 u90 90) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2498,(R (R Z6776 u68 68) u111 111),Z2498,Z2498⟩,⟨Z3456,(R Z7322 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z770 12),(R Z4973 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1767,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1767,Z1767⟩,⟨Z2669,(R Z6868 u68 68),Z2669,Z2669⟩,⟨Z3696,Z7548,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R Z7843 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5790 u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7064,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4296 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5278 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z6716 u68 68),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z7203,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4683 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,(R Z5510 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z6797 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7407,Z3517,Z3517⟩⟩,⟨⟨(R Z806 u76 76),Z5006,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1824,(R (R Z5654 u100 100) u107 107),Z1824,Z1824⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6889,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3752,(R Z7593 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z267,Z4120,Z267,Z267⟩,⟨Z1106,(R (R Z5158 u84 84) u107 107),Z1106,Z1106⟩,⟨Z2143,(R (R Z5820 u56 56) u120 120),Z2143,Z2143⟩,⟨(R Z3092 u64 64),Z7091,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R (R Z5330 u90 90) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2362 62),(R (R Z6738 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7238 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4908 u84 84),Z683,Z683⟩,⟨Z1649,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1649,Z1649⟩,⟨(R u98 Z2605 98),(R Z6817 u68 68),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3591,Z7469,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),Z5030,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1900 117),(R Z5691 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3821,(R Z7647 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7693 u28 28),(R u1 Z7 1)⟩,⟨Z873,Z5037,Z873,Z873⟩,⟨(R u117 Z1914 117),(R Z5700 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2815 126),Z6927,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,(R Z4140 u84 84),Z288,Z288⟩,⟨Z1113,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨(R Z2162 u34 34),(R (R Z5835 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3103,Z7105,Z3103,Z3103⟩⟩,⟨⟨Z446,(R Z4434 u107 107),Z446,Z446⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2402,(R Z6744 u68 68),Z2402,Z2402⟩,⟨Z3376,(R Z7248 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z692,(R Z4914 u84 84),Z692,Z692⟩,⟨Z1654,(R Z5560 u93 93),Z1654,Z1654⟩,⟨Z2623,(R Z6823 u68 68),Z2623,Z2623⟩,⟨Z3609,(R Z7480 u111 111),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5070 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨Z1977,(R (R Z5735 u56 56) u120 120),Z1977,Z1977⟩,⟨(R Z2876 u120 120),Z6988,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4184 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z5868,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7143,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4541 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2454,(R (R Z6761 u68 68) u111 111),Z2454,Z2454⟩,⟨Z3437,Z7288,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R Z4941 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1755 98),(R Z5596 u100 100),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2657,(R (R Z6847 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3653,Z7513,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4058 u90 90),(R Z7791 u111 111),(R u98 (R u65 Z68 65) 98)⟩,⟨Z980,(R (R Z5109 u84 84) u93 93),Z980,Z980⟩,⟨(R u71 Z2022 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z7044,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4252,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5249 u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),(R Z6410 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3234 u64 64),Z7184,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4614 u107 107),Z599,Z599⟩,⟨(R Z1574 u27 27),(R Z5397 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z6783 u28 28) u68 68),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3495,(R Z7355 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z776 12),Z4983,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1779,Z5632,Z1779,Z1779⟩,⟨Z2680,(R Z6876 u68 68),Z2680,Z2680⟩,⟨Z3713,Z7562,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z164,Z4091,Z164,Z164⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨Z2083,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5289 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2321,(R (R Z6721 u28 28) u68 68),Z2321,Z2321⟩,⟨Z3319,Z7211,Z3319,Z3319⟩⟩,⟨⟨Z657,Z4702,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u34 34),(R Z6804 u68 68),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3545,(R Z7420 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z5012 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1835,Z1835⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3760,Z7613,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7714,(R u1 Z15 1)⟩,⟨Z882,(R (R Z5044 u56 56) u120 120),Z882,Z882⟩,⟨Z1928,Z5709,Z1928,Z1928⟩,⟨Z2842,(R Z6936 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z293,(R Z4151 u84 84),Z293,Z293⟩,⟨Z1119,(R Z5176 u84 84),Z1119,Z1119⟩,⟨(R u98 Z2177 98),Z5841,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3107,(R Z7118 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨(R u91 Z1377 91),(R Z5346 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2406,(R Z6748 u68 68),Z2406,Z2406⟩,⟨Z3384,(R (R Z7254 u28 28) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z702 u110 110),(R Z4920 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,(R Z5567 u93 93),Z1658,Z1658⟩,⟨Z2642,(R Z6832 u68 68),Z2642,Z2642⟩,⟨Z3614,(R Z7486 u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7759 u28 28),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6999 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4204,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2249 12),(R (R Z5990 u28 28) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7155 u111 111),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4559,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1469 u30 30),(R Z5376 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2463,(R Z6766 u68 68),Z2463,Z2463⟩,⟨Z3445,Z7296,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R Z4946 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z5608 u107 107),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2661,(R (R Z6853 u68 68) u111 111),Z2661,Z2661⟩,⟨Z3663,Z7520,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z4068 u93 93),(R Z7824 u111 111),Z88⟩,⟨Z989,(R Z5117 u84 84),Z989,Z989⟩,⟨Z2048,(R (R Z5776 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2963 121),(R Z7050 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4266 u90 90) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1199,(R (R Z5265 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6642 u111 111),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7192 u28 28),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z623,(R (R Z4640 u56 56) u120 120),Z623,Z623⟩,⟨(R u91 Z1585 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),(R Z6789 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z7381,Z3503,Z3503⟩⟩,⟨⟨Z788,(R Z4994 u100 100),Z788,Z788⟩,⟨Z1791,(R (R Z5640 u56 56) u120 120),Z1791,Z1791⟩,⟨(R Z2691 u56 56),(R (R Z6881 u68 68) u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4097,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,(R (R Z5148 u84 84) u107 107),Z1083,Z1083⟩,⟨(R u121 Z2115 121),(R Z5806 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z7080,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4383 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6729 u68 68),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3328,Z7220,Z3328,Z3328⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4722 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1638,(R Z5534 u93 93),Z1638,Z1638⟩,⟨(R Z2586 u34 34),(R Z6809 u68 68),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3563,Z7442,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5018 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u34 34),(R (R Z5678 u100 100) u107 107),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6899,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3776,Z7623,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7727 u111 111),(R u65 Z19 65)⟩,⟨Z897,(R (R Z5055 u56 56) u120 120),Z897,Z897⟩,⟨Z1954,Z5716,Z1954,Z1954⟩,⟨(R Z2850 u56 56),(R Z6949 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z298,(R Z4163 u84 84),Z298,Z298⟩,⟨Z1125,(R Z5182 u84 84),Z1125,Z1125⟩,⟨Z2198,(R (R Z5851 u56 56) u120 120),Z2198,Z2198⟩,⟨Z3117,Z7126,Z3117,Z3117⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4478 u100 100) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1384 91),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R Z6752 u68 68),Z2411,Z2411⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4927,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2646,(R Z6837 u68 68),Z2646,Z2646⟩,⟨Z3619,Z7496,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z7764 u28 28),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),(R Z5756 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7027,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4218 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,Z6083,Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R Z7164 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4587,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1541 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2479 u64 64),(R Z6773 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3451,Z7303,Z3451,Z3451⟩⟩,⟨⟨(R Z754 u111 111),(R Z4968 u93 93),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u98 Z1763 98),Z5615,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2665,(R Z6865 u68 68),Z2665,Z2665⟩,⟨Z3690,(R Z7527 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4076 u100 100),(R Z7830 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R (R Z5786 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1208 u56 56),Z5271,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6713 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3293 126),(R Z7199 u111 111),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4671,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u91 Z1597 91),(R Z5411 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2541 121),(R Z6794 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3510,Z7393,Z3510,Z3510⟩⟩,⟨⟨Z800,(R Z5003 u107 107),Z800,Z800⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5651 u56 56) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6886,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4112 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7085 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4404 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z5311 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u62 Z2356 62),(R Z6734 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4904 u84 84),Z679,Z679⟩,⟨Z1643,(R (R Z5542 u93 93) u107 107),Z1643,Z1643⟩,⟨(R u98 Z2598 98),(R Z6814 u68 68),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3569,(R (R Z7450 u28 28) u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z5023 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5687 u100 100),Z1893,Z1893⟩,⟨(R (R u117 Z2771 117) u125 125),Z6905,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3783,(R Z7630 u111 111),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7749 u28 28),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1963 98),Z5725,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u117 Z2864 117),Z6976,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5192 u84 84),Z1129,Z1129⟩,⟨Z2213,(R (R Z5860 u56 56) u120 120),Z2213,Z2213⟩,⟨Z3121,(R Z7133 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1389 91),(R Z5363 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,(R Z6757 u68 68),Z2420,Z2420⟩,⟨Z3427,Z7276,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z6843 u28 28) u68 68),Z2651,Z2651⟩,⟨Z3645,Z7501,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,Z7777,(R u1 Z41 1)⟩,⟨Z973,(R (R Z5105 u84 84) u93 93),Z973,Z973⟩,⟨(R u71 Z2010 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),Z7039,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4241 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2257 12),Z6331,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3211,(R Z7170 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4602 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1553,(R Z5390 u90 90),Z1553,Z1553⟩,⟨Z2499,(R Z6777 u68 68),Z2499,Z2499⟩,⟨Z3458,Z7326,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1768,(R Z5623 u107 107),Z1768,Z1768⟩,⟨Z2670,(R Z6869 u68 68),Z2670,Z2670⟩,⟨Z3707,Z7550,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4083,Z7844,(R u12 Z156 12)⟩,⟨Z1050,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1050,Z1050⟩,⟨(R Z2078 u100 100),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7068,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5279 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2316,(R Z6717 u68 68),Z2316,Z2316⟩,⟨(R u126 Z3306 126),Z7204,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4684 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1614,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6799 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7409,Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),Z5007,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1825,(R Z5656 u100 100),Z1825,Z1825⟩,⟨(R u117 Z2746 117),Z6890,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3754,(R (R Z7594 u28 28) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z268,(R Z4122 u84 84),Z268,Z268⟩,⟨Z1107,(R (R Z5159 u84 84) u107 107),Z1107,Z1107⟩,⟨(R Z2157 u34 34),Z5821,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7096,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4420 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z6739 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨Z684,(R (R Z4909 u84 84) u100 100),Z684,Z684⟩,⟨Z1650,(R Z5550 u93 93),Z1650,Z1650⟩,⟨Z2608,(R Z6818 u68 68),Z2608,Z2608⟩,⟨Z3593,Z7470,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),Z5031,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z5692 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2792 62),Z6912,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3822,(R Z7648 u28 28),Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7695 u28 28),(R u1 Z12 1)⟩,⟨Z875,(R (R Z5039 u56 56) u120 120),Z875,Z875⟩,⟨Z1919,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z6928,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,(R (R Z4142 u84 84) u100 100),Z289,Z289⟩,⟨Z1114,(R Z5171 u84 84),Z1114,Z1114⟩,⟨(R u98 Z2164 98),(R (R Z5836 u56 56) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3104,Z7107,Z3104,Z3104⟩⟩,⟨⟨(R u12 Z452 12),Z4439,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1373 91),(R (R Z5339 u90 90) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2403,(R (R Z6745 u68 68) u111 111),Z2403,Z2403⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4915 u84 84),Z695,Z695⟩,⟨Z1655,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1655,Z1655⟩,⟨Z2626,(R Z6827 u68 68),Z2626,Z2626⟩,⟨Z3610,Z7481,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨Z924,(R Z5071 u84 84),Z924,Z924⟩,⟨(R u7 Z1981 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z6995 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4188 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5200 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2246 12),(R (R Z5872 u56 56) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3181 62),Z7152,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4542 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1427 91),(R Z5372 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2458,(R Z6762 u68 68),Z2458,Z2458⟩,⟨Z3439,(R Z7290 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R Z4942 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1756 98),Z5598,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2658,(R Z6849 u68 68),Z2658,Z2658⟩,⟨Z3656,Z7515,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R Z7794 u111 111),(R u65 Z69 65)⟩,⟨Z982,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z982,Z982⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7046,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4260 u90 90) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1182,Z1182⟩,⟨(R u12 Z2262 12),Z6442,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3255,Z7188,Z3255,Z3255⟩⟩,⟨⟨Z609,(R Z4619 u107 107),Z609,Z609⟩,⟨(R Z1578 u27 27),(R Z5398 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6786 u68 68),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z777 12),Z4985,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1787,(R (R Z5635 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2681,(R (R Z6878 u68 68) u111 111),Z2681,Z2681⟩,⟨Z3715,(R Z7564 u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z4092,Z194,Z194⟩,⟨Z1077,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5800 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7077,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2339,(R Z6722 u68 68),Z2339,Z2339⟩,⟨Z3321,Z7213,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨Z1634,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1634,Z1634⟩,⟨Z2582,(R Z6806 u68 68),Z2582,Z2582⟩,⟨Z3546,Z7421,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5671 u100 100),Z1836,Z1836⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3762,Z7614,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7715 u111 111),(R u1 Z16 1)⟩,⟨Z884,Z5046,Z884,Z884⟩,⟨Z1934,Z5710,Z1934,Z1934⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨Z294,(R (R Z4154 u84 84) u107 107),Z294,Z294⟩,⟨Z1121,(R Z5177 u84 84),Z1121,Z1121⟩,⟨(R Z2185 u110 110),Z5842,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3114,Z7121,Z3114,Z3114⟩⟩,⟨⟨Z473,(R (R Z4458 u56 56) u120 120),Z473,Z473⟩,⟨(R u91 Z1378 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,(R Z6749 u68 68),Z2407,Z2407⟩,⟨Z3385,(R Z7255 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z703 u110 110),(R Z4921 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z6834 u68 68),Z2643,Z2643⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R (R Z7760 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R Z5078 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5753 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z7016,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4208 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5207 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z6002 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3200 126),Z7156,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4570,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1470 u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2472,(R Z6767 u68 68),Z2472,Z2472⟩,⟨Z3446,(R Z7297 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R Z4947 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u98 Z1760 98) u100 100),Z5609,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2662,(R Z6854 u68 68),Z2662,Z2662⟩,⟨Z3670,(R Z7522 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,Z7825,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R Z5119 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u125 125),Z7051,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4274 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,Z5267,Z1203,Z1203⟩,⟨(R (R Z2291 u76 76) u107 107),Z6646,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7195,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z625,Z4647,Z625,Z625⟩,⟨(R u91 Z1586 91),(R Z5406 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2515 57),(R (R Z6790 u68 68) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,Z7384,Z3505,Z3505⟩⟩,⟨⟨Z794,(R Z4995 u100 100),Z794,Z794⟩,⟨Z1803,Z5642,Z1803,Z1803⟩,⟨Z2694,(R Z6883 u68 68),Z2694,Z2694⟩,⟨Z3722,Z7584,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4098,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5149 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7082,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4387 u93 93) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5302,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6731 u68 68),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3333,Z7222,Z3333,Z3333⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4723 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1640,(R Z5535 u93 93),Z1640,Z1640⟩,⟨(R u98 Z2589 98),(R Z6811 u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3564,(R Z7446 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z5020,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1842 u34 34),(R Z5682 u100 100),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6900,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3778,Z7625,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7728,(R u65 Z20 65)⟩,⟨Z909,(R (R Z5059 u84 84) u93 93),Z909,Z909⟩,⟨(R u98 Z1956 98),(R Z5718 u107 107),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2851 u53 53),Z6955,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4168 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨Z3118,(R Z7128 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4482 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1385 91),(R (R Z5356 u90 90) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,(R Z6753 u68 68),Z2412,Z2412⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4929,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5576 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2647,(R (R Z6839 u28 28) u68 68),Z2647,Z2647⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),(R (R Z5086 u84 84) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7031 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4219 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z6206,Z2254,Z2254⟩,⟨(R u126 Z3206 126),Z7165,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4594 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1542 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2480 u64 64),(R Z6774 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3452,Z7309,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4969 u93 93),Z758,Z758⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5617 u107 107),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2666,(R (R Z6866 u68 68) u111 111),Z2666,Z2666⟩,⟨Z3691,(R Z7529 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,Z7838,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5125 u84 84),Z1044,Z1044⟩,⟨Z2058,(R (R Z5787 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7061,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4292 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5274 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2295,(R Z6714 u68 68),Z2295,Z2295⟩,⟨(R u126 Z3294 126),Z7200,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z647,Z4676,Z647,Z647⟩,⟨(R u91 Z1598 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2542 121),(R Z6795 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩,⟨⟨Z804,Z5004,Z804,Z804⟩,⟨(R Z1817 u107 107),Z5652,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6887,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3739,(R Z7591 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z5156 u84 84),Z1104,Z1104⟩,⟨(R Z2131 u107 107),(R Z5816 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7088,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5327 u90 90) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z6735 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,Z7231,Z3352,Z3352⟩⟩,⟨⟨Z680,(R (R Z4905 u84 84) u90 90),Z680,Z680⟩,⟨Z1644,(R Z5545 u93 93),Z1644,Z1644⟩,⟨Z2599,(R (R Z6815 u68 68) u111 111),Z2599,Z2599⟩,⟨Z3570,(R Z7451 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R Z5028 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u53 53),(R Z5688 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2772,Z6906,Z2772,Z2772⟩,⟨Z3799,(R Z7633 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7750 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z5726,Z1966,Z1966⟩,⟨(R u117 Z2865 117),Z6978,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5195 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R (R Z5861 u56 56) u120 120),Z2242,Z2242⟩,⟨Z3123,(R Z7135 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z493,(R Z4510 u100 100),Z493,Z493⟩,⟨(R u91 Z1390 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2423,(R Z6758 u68 68),Z2423,Z2423⟩,⟨Z3430,Z7283,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4934 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1743 98),(R Z5586 u93 93),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,(R (R Z6844 u28 28) u68 68),Z2652,Z2652⟩,⟨Z3647,(R Z7502 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),Z7778,(R u1 Z43 1)⟩,⟨Z974,(R (R (R Z5106 u84 84) u93 93) u107 107),Z974,Z974⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z7040,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4243 u56 56) u120 120),Z334,Z334⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2258 12),Z6335,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3231,Z7173,Z3231,Z3231⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1555,(R Z5391 u90 90),Z1555,Z1555⟩,⟨Z2500,(R Z6779 u68 68),Z2500,Z2500⟩,⟨Z3488,(R Z7333 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z773,Z4980,Z773,Z773⟩,⟨Z1770,Z5625,Z1770,Z1770⟩,⟨Z2674,(R Z6872 u68 68),Z2674,Z2674⟩,⟨Z3708,Z7557,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4086 u107 107),(R Z7846 u111 111),(R u12 Z158 12)⟩,⟨(R u117 Z1053 117),(R (R Z5136 u84 84) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5795 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3018,Z7069,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2318,(R Z6718 u68 68),Z2318,Z2318⟩,⟨(R Z3315 u120 120),(R Z7205 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z652,Z4688,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5519 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6801 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3524,Z7412,Z3524,Z3524⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5009 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1826,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1826,Z1826⟩,⟨(R u117 Z2748 117),(R Z6891 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z269,(R Z4124 u84 84),Z269,Z269⟩,⟨Z1108,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1108,Z1108⟩,⟨Z2159,(R (R Z5825 u56 56) u120 120),Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R Z4422 u100 100),Z436,Z436⟩,⟨(R u91 Z1368 91),(R (R Z5332 u90 90) u93 93),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2365 62),(R Z6741 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨Z686,(R Z4910 u84 84),Z686,Z686⟩,⟨Z1651,(R (R Z5553 u93 93) u107 107),Z1651,Z1651⟩,⟨Z2613,(R (R Z6819 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3595,(R Z7471 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R Z5033 u56 56) u120 120),Z859,Z859⟩,⟨(R u117 Z1905 117),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6913,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3823,(R Z7688 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35081 ok35081)
