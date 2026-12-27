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
private def s30714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647037456424) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 14227767336) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 5903633724897170210836) (lf 2023655) (lf 2023655))) (node (node (lf 112711552966797) (lf 981890277923356683) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 936830092662407188) (lf 3326217) (lf 3326217))) (node (node (lf 3556941829) (lf 1144040758250029158) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751532957843482) (lf 13690830906) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971941) (lf 720658405899026440) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522881) (lf 7453376403172240179226) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 15369674947) (lf 123158993305676) (lf 15369674947) (lf 15369674947)) (node (lf 1941613) (lf 1071953475719790600) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 972867685774458916) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335431) (lf 105562444922932) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1117018059967332392) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206673) (lf 134703730999304) (lf 15101206673) (lf 15101206673)) (node (lf 9445854496202495295672) (lf 7969687075554907602964) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433745) (lf 1144026464598868044) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 12885426228) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321749) (lf 134702523875376) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 8781370837496880168982) (lf 3326231) (lf 3326231))) (node (node (lf 1543675913) (lf 1008892084880736284) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 1026943867054456890) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 792718200033984520) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 7674593220167616217120) (lf 3342673) (lf 3342673))) (node (node (lf 4362346525) (lf 8486511165991677591580) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511622) (lf 119860995244116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911055) (lf 118753564753928) (lf 16040911055) (lf 16040911055)) (node (lf 105562176487435) (lf 1044936279760633894) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1155205) (lf 1138740) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 864785690750566444) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 720657312494387220) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438225983) (lf 7969732111551181389844) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 704523) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 125351037157428) (lf 3959840803) (lf 3959840803)) (node (lf 105785658228184424664121374) (lf 1103500669249847366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 7305703369191469744150) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 981870486713958428) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 8265096213702441074752) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 792723697592205320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 7969903254934091546656) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453079184) (lf 1008900880973791272) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987)) (node (lf 85771235803164) (lf 7674701315354766327856) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 221195) (lf 123154631229498) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 1103500666028621846) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 855785094202769428) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 1144039658134208564) (lf 12819259559) (lf 12819259559)) (node (lf 123709555343520) (lf 792710503452475400) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473717) (lf 6051252716781923729434) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397525) (lf 8043645193033766928412) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 8043735291414593568844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016103) (lf 936839987327189000) (lf 16712016103) (lf 16712016103)) (node (lf 3309935) (lf 7010555471708161441828) (lf 3309935) (lf 3309935))) (node (node (lf 15235113123) (lf 125351036928040) (lf 15235113123) (lf 15235113123)) (node (lf 13758980237) (lf 9150593986731289870426) (lf 13758980237) (lf 13758980237)) (node (lf 958517) (lf 6493992581253686394892) (lf 958517) (lf 958517)) (node (lf 105562176487464) (lf 118759604600920) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 155659) (lf 155659)) (node (lf 10847144907794660253702) (lf 123151745466408) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040714443) (lf 9372063008604333998182) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 828744804740546580) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 1035933476740448320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 112155286782004) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357895706) (lf 1103500666968145956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 8560262109091584475156) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 16644137080) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1026937269984591930) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426148) (lf 101165136265224) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 972862188216320026) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 9371900838335818137628) (lf 4228112411) (lf 4228112411)) (node (lf 1876181) (lf 9150611993433217990732) (lf 1876181) (lf 1876181)) (node (lf 1941733) (lf 114361557975048) (lf 1941733) (lf 1941733)) (node (lf 3473789) (lf 828759099599880230) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335443) (lf 9060401204) (lf 1335443) (lf 1335443)) (node (lf 10920940888539839889416) (lf 16643981352) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107603027) (lf 134705744510984) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 6493974571253223391252) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1008918473160097844) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241820701) (lf 1103496269726875696) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 828752501456273430) (lf 3277083) (lf 3277083))) (node (node (lf 5972877321) (lf 774704901707366428) (lf 5972877321) (lf 5972877321)) (node (lf 17114325167) (lf 1117018059967332410) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 747685501624123400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 7453250305681208459296) (lf 3539285) (lf 3539285))) (node (node (lf 6509830161) (lf 125354795368476) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 8486511196778003169364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 130849266450440) (lf 140203773452495) (lf 140203773452495)) (node (lf 85770967089180) (lf 8560226090190170095654) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1105927) (lf 139647305891892) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 11543199788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916693) (lf 134702523645972) (lf 14295916693) (lf 14295916693)) (node (lf 141304358887615) (lf 7969741118750436147220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288604689) (lf 139646433148939) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690051105) (lf 1103496271471706186) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 855785094336987158) (lf 3195179) (lf 3195179))) (node (node (lf 981871590655615114) (lf 10469408796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 141300197744801) (lf 12885606464) (lf 141300197744801) (lf 141300197744801)) (node (lf 8781695141208057757862) (lf 909817289648668680) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 8560262115688654241824) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 105557411659816) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 15033172054) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 8781316788803793485836) (lf 2007251) (lf 2007251)) (node (lf 1026906483658555399) (lf 972874282844225584) (lf 1026906483658555399) (lf 1026906483658555399)))) (node (node (node (lf 1269899) (lf 1105978) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 1026915279752052780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 134702523744288) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 972878684514615316) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1035953267681312868) (lf 12013707411) (lf 12013707411)) (node (lf 855785096216887446) (lf 17046683700) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859683) (lf 720657306387382280) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7969714100451206758426) (lf 3391803) (lf 3391803))) (node (node (lf 103914386186381) (lf 9371810766343270563868) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 9150539935839179931724) (lf 1630403) (lf 1630403)) (node (lf 16040960203) (lf 792726996127137800) (lf 16040960203) (lf 16040960203)) (node (lf 3391859) (lf 7969786163542802956324) (lf 3391859) (lf 3391859))) (node (node (lf 29140078370853) (lf 12885426216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697804) (lf 136354072559706) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543)) (node (lf 9060401192) (lf 130854232637534) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 548899) (lf 11543830572) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1008926169741606952) (lf 15503581351) (lf 15503581351)) (node (lf 1513254010252525584) (lf 134700240912392) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 136905775456441) (lf 7969669061156398088212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647185) (lf 1144019867529101376) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 123151745237044) (lf 11745452199) (lf 11745452199)) (node (lf 14698561738) (lf 134702523793446) (lf 14698561738) (lf 14698561738)) (node (lf 3244303) (lf 6125039690877872898070) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 774704900767809564) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 125351037157434) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789605) (lf 972859988789870600) (lf 15369789605) (lf 15369789605)) (node (lf 3162443) (lf 7453223284083444187168) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 14295867525) (lf 139651667968076) (lf 14295867525) (lf 14295867525)) (node (lf 15906676909) (lf 130854232637448) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 792724800190939174) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 119852807651339) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 1103478675124649996) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 7969714097152671875092) (lf 2105589) (lf 2105589))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 116554004594740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690001999) (lf 1103509463866605616) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925))) (node (node (lf 5972959241) (lf 8264916049926136627228) (lf 5972959241) (lf 5972959241)) (node (lf 35738356162593) (lf 17046683706) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 891800691847462920) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 8560081971703559094304) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454623) (lf 9371981903129110954012) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564335815) (lf 125358553464916) (lf 14564335815) (lf 14564335815)) (node (lf 974947) (lf 6051198665889813790732) (lf 974947) (lf 974947)) (node (lf 85771235573788) (lf 8560081977201117233194) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 581639) (lf 116557292929082) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 720658411603361814) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754603131070) (lf 828755799856988180) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 11879456909) (lf 14630469643) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 1144034160575987764) (lf 12819308723) (lf 12819308723)) (node (lf 53332555800657) (lf 1103509466014089296) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506477) (lf 1044936278686892054) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236565) (lf 954848888547131420) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 8412724209487914467392) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 1044925280483049480) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 7305658340891777351716) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 123151745187880) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 1144039658134208598) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603)) (node (lf 1116978478555529244) (lf 909835988728627270) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 42334217805837) (lf 139646432919563) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8412697176895033917484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288981) (lf 1103500666699710496) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 7969849205141493235732) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287171734) (lf 1026926274868150330) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15369789603) (lf 101165002031112) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 828753601236353050) (lf 3211583) (lf 3211583))) (node (node (lf 103914386137229) (lf 8265060165114212745244) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 1117004865827684428) (lf 13624729795) (lf 13624729795)) (node (lf 16040878251) (lf 101166881308680) (lf 16040878251) (lf 16040878251)) (node (lf 3375481) (lf 972878685588357156) (lf 3375481) (lf 3375481))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 125359358771296) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 7453277316283856453644) (lf 8523800679) (lf 8523800679)) (node (lf 125353386082344) (lf 7969930299621600002122) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1204357) (lf 9060171828) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 15033172008) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206735) (lf 134701583253512) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812360920) (lf 6051225691885624573972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81605370723245044590002182) (lf 13690830855) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 139646432919604) (lf 16040452263) (lf 16040452263)) (node (lf 6510321755) (lf 1103509463195516966) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 7674566193072293806102) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044682629126) (lf 918820090991149084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 1026940568519524410) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 720660604922314760) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8560027928508030550048) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 119857237147676) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 14227783764) (lf 1630279) (lf 1630279)) (node (lf 1648386740299874350) (lf 936859778536783880) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539327) (lf 909828290939273254) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409392645) (lf 126452897726516) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 1008900880973856812) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 1103464382010146836) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 6272631656766815633428) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 123154362794070) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 14227767348) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825498701855) (lf 134705745166440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 6494019608349008805910) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 85765799706652) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421881) (lf 8412634137495366893632) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526567) (lf 1044923081459761160) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244383) (lf 101165807943712) (lf 3244383) (lf 3244383))) (node (node (lf 864779649745649808) (lf 94561892663336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1908945) (lf 136353669906516) (lf 1908945) (lf 1908945)) (node (lf 1007699) (lf 828743704692031500) (lf 1007699) (lf 1007699)) (node (lf 954848891969896476) (lf 972878686393663536) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 2751602697) (lf 5771837451) (lf 2751602697) (lf 2751602697)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 1103473178237517846) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067233) (lf 7674638249566820237332) (lf 17249067233) (lf 17249067233))) (node (node (lf 14027202705) (lf 1144034161180262490) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 1117015860944044084) (lf 12819308695) (lf 12819308695)) (node (lf 12986944727638820388896) (lf 666609712007053320) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309873) (lf 972859989193064470) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521685) (lf 10469457948) (lf 51129505521685) (lf 51129505521685)) (node (lf 7121298999747529801888) (lf 126456722931776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738601) (lf 101166210138120) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162479) (lf 6494019616045590200356) (lf 3162479) (lf 3162479))) (node (node (lf 11476983971) (lf 139646432870440) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162635) (lf 17046683734) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108019663920054450) (lf 6051252709085342334988) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 94567328481320) (lf 111063023206474) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 95118293082253) (lf 954868679756480523) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 1103475378200330276) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1144039659006836836) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 954875276826345530) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859779) (lf 81370168852488) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 7453277323980437848090) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 9150503880653881835548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 119860458373196) (lf 15235375299) (lf 15235375299)) (node (lf 130857723248810) (lf 936845484885409800) (lf 130857723248810) (lf 130857723248810)) (node (lf 3506553) (lf 7969849213937586257956) (lf 3506553) (lf 3506553))) (node (node (lf 125355869642914) (lf 116554004594728) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791)) (lf 327691))))) (node (node (node (node (node (lf 90117) (lf 139646432772107) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 1117009263874179112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027448519) (lf 139653278580836) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 6051207677487115059220) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 139649520484396) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 8560226080294565445652) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 1144040758518464614) (lf 5704687637) (lf 5704687637)) (node (lf 11585104749883086422042) (lf 1117004865827602490) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134604257418583777378) (lf 738672804676943880) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3547567) (lf 7969903251635556663322) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 1745101) (lf 9150593979034708475980) (lf 1745101) (lf 1745101)) (node (lf 7315693645) (lf 104465953177608) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 8560262117887677497380) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204363) (lf 116557292929076) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 1144039658134208552) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322190992) (lf 134704133701640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040507) (lf 6051252713483388846100) (lf 1040507) (lf 1040507))) (node (node (lf 1695889) (lf 116557292945492) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 954875276826345524) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321741) (lf 1103486374122078256) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 6125057705276382412822) (lf 3408153) (lf 3408153))) (node (node (lf 5972877333) (lf 1026906483658653724) (lf 5972877333) (lf 5972877333)) (node (lf 17114341567) (lf 1035951066443415610) (lf 17114341567) (lf 17114341567)) (node (lf 56631493189671) (lf 101165404733448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 7969741125347505913888) (lf 3391829) (lf 3391829))) (node (node (lf 6509830173) (lf 123155772080156) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 9150566961834990714964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 1044953867785797640) (lf 16040911023) (lf 16040911023)) (node (lf 139647037456395) (lf 1071957877524906022) (lf 139647037456395) (lf 139647037456395)))) (node (node (node (lf 11074183301) (lf 136348502523956) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 954857684640153644) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 1103472078591655956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529118) (lf 6494001592850987663380) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214731785) (lf 1138774) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 704564) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424395685918) (lf 134703462727750) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 7674638250666331865110) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 1008892084880834588) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 116561118134336) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805189808295) (lf 101166075904008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 909815091967901728) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 11543085096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 1144034160575987798) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 7969660049559096819724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 981870486713761803) (lf 891809489551409200) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 352267) (lf 125353654517818) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 1103509462121775126) (lf 53332287348821) (lf 53332287348821)) (node (lf 1157564758855778496) (lf 891813891221798932) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1812127763) (lf 15033171979) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 15435874356) (lf 12819161239) (lf 12819161239)) (node (lf 140752589619360) (lf 855760899175186440) (lf 140752589619360) (lf 140752589619360)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397517) (lf 8412580074508629049372) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8265096220299510841420) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 972868784883023880) (lf 16712016101) (lf 16712016101)) (node (lf 3342703) (lf 7305703376888051138596) (lf 3342703) (lf 3342703))) (node (node (lf 1351717) (lf 475176) (lf 1351717) (lf 1351717)) (node (lf 15906513101) (lf 125358956118106) (lf 15906513101) (lf 15906513101)) (node (lf 2040053) (lf 7969732107153134878732) (lf 2040053) (lf 2040053)) (node (lf 105562444922920) (lf 1044953873154637912) (lf 105562444922920) (lf 105562444922920))))) (node (node (node (node (lf 286731) (lf 94563771711499) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 126450683002920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 139654620758136) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988130267224) (lf 7010438369321756573716) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 139275) (lf 12886007872) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 116553870164020) (lf 11879702695) (lf 11879702695)) (node (lf 104576584816600607743361050) (lf 1103509463061299236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 1071938082557378580) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 17046757502) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801250972) (lf 1035944469373550650) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418583777316) (lf 855766396733407240) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3260743) (lf 8560262112390119358490) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 981870486714236956) (lf 6375596059) (lf 6375596059)) (node (lf 1745029) (lf 9371972922318135263308) (lf 1745029) (lf 1745029)) (node (lf 1941709) (lf 118759604551688) (lf 1941709) (lf 1941709)) (node (lf 3506557) (lf 7305703377987562766374) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597587) (lf 5771788299) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331913224) (lf 17046683688) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107619411) (lf 1103463281961631756) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 828750302298767380) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 13690830900) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241755165) (lf 1103500667773452336) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 7674584207470803320854) (lf 3293467) (lf 3293467))) (node (node (lf 2214764553) (lf 7527046286976412385308) (lf 2214764553) (lf 2214764553)) (node (lf 17114325151) (lf 1144039658134208570) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643239) (lf 765699900402040840) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 828759099197227040) (lf 3359063) (lf 3359063))) (node (node (lf 6510092321) (lf 9150611967044938924060) (lf 6510092321) (lf 6510092321)) (node (lf 1712327) (lf 123159530176596) (lf 1712327) (lf 1712327)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463)) (node (lf 85765396856843) (lf 972868785286086694) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 73735) (lf 105562176487482) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 1116987273641410604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564368533) (lf 1103490770289606676) (lf 14564368533) (lf 14564368533)) (node (lf 140204310388927) (lf 747678908312502292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5436088337) (lf 1008926172627337306) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1026940568519524404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690018385) (lf 1103500669518282826) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 936849887629803542) (lf 3244331) (lf 3244331))) (node (node (lf 981870491076804746) (lf 1116978477548339228) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115557171377) (lf 1116998268757917760) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 936838887815544840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539297) (lf 8781623044573571514400) (lf 3539297) (lf 3539297))) (node (node (lf 2886000675) (lf 116553870114856) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 1117015860944044118) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 5903633720499123699724) (lf 2007219) (lf 2007219)) (node (lf 1026906486007955484) (lf 936853188446388286) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1400971) (lf 475147) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 11543429164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288983) (lf 1103490771094913056) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 101165002637332) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 1035953267949748324) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270054) (lf 918839882200645690) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6913040483) (lf 738671705165299720) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 6493992588950267789338) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 7822338307344378200092) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 16040960171) (lf 855777391849848840) (lf 16040960171) (lf 16040960171)) (node (lf 3424627) (lf 8560081973902582349860) (lf 3424627) (lf 3424627))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 139652607492186) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079)) (node (lf 5771689995) (lf 7969930293024530235454) (lf 5771689995) (lf 5771689995))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 14630469672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513262256791076880) (lf 134700912082952) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303956185273) (lf 675621314274443284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385035) (lf 1144019866924613643) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 125351036928052) (lf 12819226795) (lf 12819226795)) (node (lf 14698561690) (lf 1103490771497566246) (lf 14698561690) (lf 14698561690)) (node (lf 3260687) (lf 6493974572352735019030) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 85765396955164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 704570) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 82469680496648) (lf 15638241445) (lf 15638241445)) (node (lf 3195211) (lf 7674584212968361459744) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 8265123215508996046876) (lf 10805829787) (lf 10805829787)) (node (lf 15369609349) (lf 1008922871206690900) (lf 15369609349) (lf 15369609349)) (node (lf 15906480301) (lf 972881979022753800) (lf 15906480301) (lf 15906480301)) (node (lf 3408255) (lf 8560081975002093977638) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 123154362794036) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 954857684640104492) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569923) (lf 1103490769752735756) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 720657310548230164) (lf 2105581) (lf 2105581))) (node (node (lf 1695903) (lf 1144030862645379156) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 1008922871206674484) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825498701911) (lf 1103512762401538096) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 7674593214670058078230) (lf 3490077) (lf 3490077))) (node (node (lf 1261056276323024916) (lf 8486276978811053899804) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 175926223028272) (lf 1144050653250650170) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 936836688792256520) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 891813892027105312) (lf 3440987) (lf 3440987))) (node (node (lf 106113677893777) (lf 136349911810076) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638077639) (lf 9150611997831264501844) (lf 15638077639) (lf 15638077639)) (node (lf 974931) (lf 6124985642184786214924) (lf 974931) (lf 974931)) (node (lf 864776894657298443) (lf 891813893100847152) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1237127) (lf 116553870163979) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 1103469879702585366) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754603065534) (lf 7453250299084138692628) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14026940557) (lf 14630871130) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 1026943867054456884) (lf 12416606375) (lf 12416606375)) (node (lf 53332287299617) (lf 1103509466550960216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 7969849206241004863510) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 85767678803996) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 123158187999296) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 1071946878649925640) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 7674593222366639472676) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 125351036878888) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 15435874390) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 7453160222693544607756) (lf 1859795) (lf 1859795)) (node (lf 1144000076319801372) (lf 972886383511928902) (lf 1144000076319801372) (lf 1144000076319801372)))) (node (node (node (lf 80999653353768227677749252) (lf 139647305891898) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 972865488697360416) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 8560145015501272629268) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 12885426234) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1892579) (lf 855765297221763080) (lf 1892579) (lf 1892579)) (node (lf 3277119) (lf 7453232287984164061210) (lf 3277119) (lf 3277119))) (node (node (lf 720662262378037388) (lf 8412634117704157593628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 1144026463994560588) (lf 14161600707) (lf 14161600707)) (node (lf 16040681643) (lf 855780690384781320) (lf 16040681643) (lf 16040681643)) (node (lf 3408249) (lf 101166076379172) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565667) (lf 13690830888) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 7674638245168773726220) (lf 8523800663) (lf 8523800663)) (node (lf 126452897726504) (lf 972888576495386698) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 1335429) (lf 9328607284) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1117015860944044072) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206733) (lf 134701985955848) (lf 15101206733) (lf 15101206733)) (node (lf 9445854497302812360888) (lf 6125012668180596998164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187979) (lf 13690830859) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 918839882200645684) (lf 16040583343) (lf 16040583343)) (node (lf 6241869909) (lf 1103512761730449446) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 7969714098252183502870) (lf 3211543) (lf 3211543))) (node (node (lf 10671546515) (lf 954848888546983964) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719620923834398) (lf 14630469690) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029942616135) (lf 738675003700232200) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 6494001599448057430048) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 1117009263874195540) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538181550126) (lf 972891874627551240) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9060024331) (lf 936849888703545382) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 2483134469) (lf 126453166161972) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 11543150636) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 1103466581033435156) (lf 51132995624981) (lf 51132995624981)) (node (lf 1941693) (lf 6493992585651732906004) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 125353386082390) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 1117009263874179124) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825364451415) (lf 1103490773108179006) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 7453250300183650320406) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 864776894657495068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 112163071557696) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 1071944679626637320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 1044936279357980704) (lf 3277151) (lf 3277151))) (node (node (lf 1008894837821505680) (lf 864785690750451752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1908953) (lf 139652204838996) (lf 1908953) (lf 1908953)) (node (lf 1007667) (lf 7010429357724455305228) (lf 1007667) (lf 1007667)) (node (lf 954848888546885643) (lf 101166881685552) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9740061023700435124228) (lf 9328836666) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 9150503889449974857772) (lf 103915728511141) (lf 103915728511141)) (node (lf 65427317907527) (lf 1103478675795738646) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249067201) (lf 7969786154746709934100) (lf 17249067201) (lf 17249067201))) (node (node (lf 936845490254913676) (lf 1144034160575987723) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416508055) (lf 1144037459110920244) (lf 12416508055) (lf 12416508055)) (node (lf 123709622460577) (lf 738667307118723080) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 8560262110191096102934) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875818004) (lf 7527136358968959959068) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 136352327729216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843598311524) (lf 855775192826560520) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244399) (lf 7969759141945038684196) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 112155286781992) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1144050653250650198) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 6272613637970259607564) (lf 991349) (lf 991349)) (node (lf 9060122664) (lf 972891881070067792) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 112710479126669) (lf 954868683447631936) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1103478676735262756) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7969903248337021779988) (lf 3211529) (lf 3211529))) (node (node (lf 3556941843) (lf 15435874315) (lf 3556941843) (lf 3556941843)) (node (lf 32439015923739) (lf 981896874993221690) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859747) (lf 1044916484389896200) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 7674638252865355120666) (lf 3408193) (lf 3408193))) (node (node (lf 846764701413179532) (lf 9371864809538799108124) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1679555) (lf 9150566957436944203852) (lf 1679555) (lf 1679555)) (node (lf 130857723052202) (lf 972874282441244680) (lf 130857723052202) (lf 130857723052202)) (node (lf 3539321) (lf 7969930278730879074340) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 981901273039798312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 139653010145376) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 936849886958714892) (lf 2040055) (lf 2040055)) (lf 1138728))))) (node (node (node (node (node (lf 286725) (lf 139647305891880) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1144030862041055272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 136354877866086) (lf 16040730831) (lf 16040730831)) (node (lf 13872496543863466164312) (lf 6124994653782087483412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7526974222789667537028) (lf 1026926277217255488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 9372062976718496792620) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 1103492970386636836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 8781587009179482718228) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 116554004594746) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280612) (lf 747680004065902600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 909811793433018394) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 1876173) (lf 9371954907919625748556) (lf 1876173) (lf 1876173)) (node (lf 7315693613) (lf 108863999754248) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 8781623046772594769956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 116553870114827) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 15435874344) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 134704670638088) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 6125039689778361270292) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 116554004594699) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 112155958018100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510321693) (lf 1103490772168654896) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 6272631657866327261206) (lf 3424537) (lf 3424537))) (node (node (lf 2214780937) (lf 10469310492) (lf 2214780937) (lf 2214780937)) (node (lf 140200686117039) (lf 15033172026) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 936833390257324040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 747685505382268960) (lf 3424597) (lf 3424597))) (node (node (lf 53328528777233) (lf 9371954881531346681884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503777987) (lf 9371927890719907987540) (lf 15503777987) (lf 15503777987)) (node (lf 17114718415) (lf 1071975465952673800) (lf 17114718415) (lf 17114718415)) (node (lf 774704906874748956) (lf 891803991993270310) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1220741) (lf 139647037456436) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 981879282807029804) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230484) (lf 1103473178103300116) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14093884496544902529086) (lf 828753600833699860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473609) (lf 136348502523990) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 136347495612468) (lf 1466515) (lf 1466515)) (node (lf 105785658223678075989245982) (lf 1103509465343000646) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 7969786155846221561878) (lf 3408169) (lf 3408169))) (node (node (lf 711654513434574986) (lf 1026906483658752028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691323553) (lf 9150539929242110165056) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 855774093314916360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 8560226086891635212320) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 12175202411205714526218) (lf 1026943867054456918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 666609716973174796) (lf 2023669) (lf 2023669)) (node (lf 1008892084880637963) (lf 7969930285327948841008) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 614411) (lf 126452897726522) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 1103472079396962336) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 909828289731313684) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1144037459715145824) (lf 10134659219) (lf 10134659219)) (node (lf 16577454247) (lf 1144040757645852724) (lf 16577454247) (lf 16577454247)) (node (lf 140752589553824) (lf 891789696731021320) (lf 140752589553824) (lf 140752589553824)) (node (lf 3522869) (lf 6493974574551758274586) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638235) (lf 105563585773596) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033746499) (lf 8412670172889455689804) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 91265773649928) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 7453277329477995986980) (lf 3482023) (lf 3482023))) (node (node (lf 29139809902627) (lf 136347495383080) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027432077) (lf 9371972930014716657754) (lf 14027432077) (lf 14027432077)) (node (lf 2007269) (lf 8560027917512914272268) (lf 2007269) (lf 2007269)) (node (lf 116557292929064) (lf 1071975470918910040) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 548875) (lf 548875)) (node (lf 11745419427) (lf 704552) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 134699569741832) (lf 1712209) (lf 1712209)) (node (lf 141303956300009) (lf 7453160227091591118868) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 5771837492) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825607806998102042) (lf 1103512761596231716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 6272586621870053474326) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 17046683659) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 14227767354) (lf 1564735) (lf 1564735)) (node (lf 15638241507) (lf 891795194289242120) (lf 15638241507) (lf 15638241507)) (node (lf 3293511) (lf 6125057710773940551712) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 1026906483659030556) (lf 4228112407) (lf 4228112407)) (node (lf 1876101) (lf 126457528238156) (lf 1876101) (lf 1876101)) (node (lf 1941677) (lf 12348801032) (lf 1941677) (lf 1941677)) (node (lf 3539325) (lf 7674638259462424887334) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597603) (lf 9328836660) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144050653250650152) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 666609718919331852) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 7305631310497920057364) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 1117004865827602484) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034775) (lf 972874284790382640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7969732112650693017622) (lf 3375389) (lf 3375389))) (node (node (lf 5972959253) (lf 7822194192156302082076) (lf 5972959253) (lf 5972959253)) (node (lf 1144019871287591070) (lf 15435874362) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 135805726957799) (lf 792721498568917000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 7674638256163890004000) (lf 3490135) (lf 3490135))) (node (node (lf 106113677910173) (lf 9371972895929856196636) (lf 106113677910173) (lf 106113677910173)) (node (lf 1777863) (lf 9150593983432754987092) (lf 1777863) (lf 1777863)) (node (lf 1144045712428351662) (lf 5682263784414951669772) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85771235524636) (lf 7674638261661448142890) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 188423) (lf 105557411708939) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 1144008871808286764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070630109332) (lf 1103500665894404116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140754603131118) (lf 8560036929110215540756) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 5436219409) (lf 14630469639) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 14630469684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018337) (lf 1103509465611436106) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 972878684648833046) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 1144000075715215388) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171361) (lf 8265123235300205346880) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 972867685371379720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391845) (lf 6494001601647080685604) (lf 3391845) (lf 3391845))) (node (node (lf 3422871587) (lf 5771788328) (lf 3422871587) (lf 3422871587)) (node (lf 14698520779) (lf 15301640278) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651)) (node (lf 10470088732) (lf 972881985465417790) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1663115) (lf 136348502523962) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 1116987273641639980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120901719) (lf 1103492970118201376) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 1044936278552674324) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270038) (lf 954868679756480570) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15504023779) (lf 747678904554258440) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 7453223280784909303834) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638229) (lf 918820091662532636) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 1008918473160179788) (lf 1728707) (lf 1728707)) (node (lf 15906660555) (lf 891806189405683720) (lf 15906660555) (lf 15906660555)) (node (lf 3539315) (lf 891813892295540772) (lf 3539315) (lf 3539315))) (node (node (lf 55528894308389) (lf 954875276826345512) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 9372063002007264231514) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7969759128750899150860) (lf 8121147495) (lf 8121147495)) (node (lf 123154362794024) (lf 936857580453101638) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 1106053) (lf 1144008872412823596) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1026943867054456872) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448525) (lf 134701180551176) (lf 14027448525) (lf 14027448525)) (node (lf 141303956054201) (lf 8559964871516177481748) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 385055) (lf 981896878281670732) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 475188) (lf 16040452267) (lf 16040452267)) (node (lf 14698496154) (lf 1103500667102363686) (lf 14698496154) (lf 14698496154)) (node (lf 3293455) (lf 828750302432985110) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747780) (lf 85765799608348) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823216705583) (lf 136347495612474) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676901) (lf 1044917583901540360) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 7969732118148251156512) (lf 3342667) (lf 3342667))) (node (node (lf 10805829783) (lf 8412697168098940895260) (lf 10805829783) (lf 10805829783)) (node (lf 15369674885) (lf 1026937269984608340) (lf 15369674885) (lf 15369674885)) (node (lf 1957999) (lf 936857579513495560) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 855785095410728998) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 123154631229492) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 94563771777068) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 1103492968776024076) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 8560009907512451268628) (lf 2105533) (lf 2105533))) (node (node (lf 1695919) (lf 1144030862041055243) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 1026937269984591924) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690001951) (lf 134704671424600) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 7969741119849947774998) (lf 3522845) (lf 3522845))) (node (node (lf 1261056276323008520) (lf 94568469331996) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926223028256) (lf 7822338327135587500096) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608413863) (lf 972865486348091400) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 936849888300892192) (lf 3490139) (lf 3490139))) (node (node (lf 123705863938193) (lf 139648446742556) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143175) (lf 9371972926716181774420) (lf 15638143175) (lf 15638143175)) (node (lf 974899) (lf 6272559594774731063308) (lf 974899) (lf 974899)) (node (lf 864776899690758172) (lf 909828291610361904) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1368199) (lf 116557561364538) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 7822338316140471222316) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106488855) (lf 720658412006014998) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271870) (lf 7969759133148945661972) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11879587985) (lf 1117012563415990362) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 1035951066443415604) (lf 12416606359) (lf 12416606359)) (node (lf 12986944728738600517712) (lf 134705744511070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 891795195900248086) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 981870486714007580) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 9371954901322555981888) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273498665) (lf 765703198936973320) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 7969741127546529169444) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 426024) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1144040757645852758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 6272586616372495335436) (lf 1859763) (lf 1859763)) (node (lf 1144000075715018763) (lf 108863999950918) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 81000833945388945089052676) (lf 918839882200645643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8412724198492798189612) (lf 3288719403) (lf 3288719403)) (node (lf 8120967257) (lf 1103509462792863776) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 1116998268757737530) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 936830091722391560) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 828755800259641370) (lf 3309887) (lf 3309887))) (node (node (lf 846764701413228692) (lf 8486421093999130017820) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235342531) (lf 8265123241897275113548) (lf 15235342531) (lf 15235342531)) (node (lf 15235375275) (lf 891809487940616200) (lf 15235375275) (lf 15235375275)) (node (lf 3424633) (lf 1044936279626416164) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565637) (lf 1117004865827602472) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 9371972933313251541088) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7969786150348663422988) (lf 7986798679) (lf 7986798679)) (node (lf 126453166161960) (lf 8560262138778398425162) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 1597573) (lf 105562176487476) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 1144037459110920232) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432081) (lf 16443179016) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812229816) (lf 6272586620770541846548) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187975) (lf 1117004866834595916) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 105558888153140) (lf 1450033) (lf 1450033)) (node (lf 6241869901) (lf 1103478677137915946) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 720658410059857942) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 85767678656540) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719070832476190) (lf 1117012562409111610) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616103) (lf 747682203089190920) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 828753601639006240) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 9371927859933582409756) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 8265123246295321624660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13503584176538181550126) (lf 114355518177288) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9060122635) (lf 972878685722574886) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 10000375941) (lf 1105972) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1116987273641361452) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262711230546) (lf 693635714730115092) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140753864851644) (lf 828752501322055700) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214731789) (lf 125351037157387) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 119852807929908) (lf 1466419) (lf 1466419)) (node (lf 69825364418591) (lf 1103509464806129726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 7969759134248457289750) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 918820090991247388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421857) (lf 954868679890862144) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941383) (lf 747687700647411720) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 7969885240535582031904) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079196) (lf 954857684640038952) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638143185) (lf 1026940568519524438) (lf 15638143185) (lf 15638143185)) (node (lf 811091) (lf 7305577262904345001996) (lf 811091) (lf 811091)) (node (lf 954848892238331932) (lf 1044936280431722544) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1138699) (lf 119852807700491) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 134702523662358) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 792714904586289172) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 15301640244) (lf 16577405095) (lf 16577405095)) (node (lf 141302345441441) (lf 747674506507681800) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391797) (lf 8781623039076013375510) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875817996) (lf 7822284264148849655836) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 139650862661696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 891803990382395400) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260783) (lf 8560054952304818077732) (lf 3260783) (lf 3260783))) (node (node (lf 15235080355) (lf 116553870164008) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 8412724223781565628506) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958565) (lf 6493974566855176880140) (lf 958565) (lf 958565)) (node (lf 9060171816) (lf 114361558089808) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 112711552868493) (lf 105562176667712) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 9371972904725949218860) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 792723702625468452) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 8560199058696801173524) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 1117019160485757030) (lf 3557007381) (lf 3557007381)) (node (lf 11585104751532957909034) (lf 1008918473160097850) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 1071938082556772360) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 909828290133966874) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 954848888681562140) (lf 1302559) (lf 1302559)) (node (lf 1745091) (lf 8412724216084984234060) (lf 1745091) (lf 1745091)) (node (lf 129757540335786) (lf 96763331870728) (lf 129757540335786) (lf 129757540335786)) (node (lf 3187075) (lf 936838888755429412) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 1008922871206674472) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 9372063005305799114848) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7453376395475658784780) (lf 17114783975) (lf 17114783975)) (lf 136348502523944))))) (node (node (node (node (node (lf 548869) (lf 94561892663307) (lf 548869) (lf 548869)) (node (lf 10847144904496058220550) (lf 119852807929896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198023) (lf 139653412798566) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 6493929535256949604372) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046280383705464964) (lf 1026926277485690944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 105557411708980) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 1103496268921569316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 972858889681436692) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 16643981323) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 981901273039798330) (lf 12953559197) (lf 12953559197)) (node (lf 13134604255219359170596) (lf 792716001010696200) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3211591) (lf 8560199061995336056858) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 1679493) (lf 125358016593996) (lf 1679493) (lf 1679493)) (node (lf 7315497005) (lf 111063023042568) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 828755801064947750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597579) (lf 116557561364532) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 1144040757645852712) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 118755510910984) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 6272613642368306118676) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 981896874993221684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241820749) (lf 1103492971191943216) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 6493992586751244533782) (lf 3195163) (lf 3195163))) (node (node (lf 5972959255) (lf 1116978477548240924) (lf 5972959255) (lf 5972959255)) (node (lf 140200686117023) (lf 15301640250) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777123) (lf 738678302235164680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 8560036935707285307424) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 8486529180390187106332) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843527) (lf 8412724220483030745172) (lf 15503843527) (lf 15503843527)) (node (lf 17114718383) (lf 127550328913928) (lf 17114718383) (lf 17114718383)) (node (lf 85765396856839) (lf 7969930279830390702118) (lf 85765396856839) (lf 85765396856839)))) (node (node (node (lf 1351813) (lf 139646432870411) (lf 1351813) (lf 1351813)) (node (lf 59926403915789) (lf 1026915279751823404) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368595) (lf 1103478675661520916) (lf 14564368595) (lf 14564368595)) (node (lf 14093884496544902398014) (lf 7674593213570546450452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5435957257) (lf 139647037456470) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 139646433148980) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 1103512763877933126) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 792716004097916950) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744817) (lf 981890277923536960) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 891802890870751240) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 972865486751203360) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 1144008871808172072) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 1035951066443415638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 8559955859918876213260) (lf 2007267) (lf 2007267)) (node (lf 1008892087766876188) (lf 8560226095687728234544) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1155211) (lf 126453166161978) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 1008900880974135340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973401685) (lf 1103478676466827296) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 936849887495585812) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 1144037459110920203) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 16643981364) (lf 16577454231) (lf 16577454231)) (node (lf 1153045214162190496) (lf 675621309442588680) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359035) (lf 7453205266386399789082) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 116561923440716) (lf 6644359235) (lf 6644359235)) (node (lf 16040960227) (lf 1044926379994693640) (lf 16040960227) (lf 16040960227)) (node (lf 3359091) (lf 7674638258362913259556) (lf 3359091) (lf 3359091))) (node (node (lf 55528894275619) (lf 1026926274868150312) (lf 55528894275619) (lf 55528894275619)) (node (lf 15906480269) (lf 126458467762266) (lf 15906480269) (lf 15906480269)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253)) (node (lf 116553870016523) (lf 127555697705054) (lf 116553870016523) (lf 116553870016523))))) (node (node (node (node (lf 548883) (lf 1026915282100977708) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 136347495612456) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502292496) (lf 134700106678280) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956299961) (lf 7674521155976508391444) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 385041) (lf 1116998269764829248) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 119852807700532) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 6051252714582900473878) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747794) (lf 1144050653854679160) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244527) (lf 1144030862041055290) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425509) (lf 936831191234035720) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 6493992592248802672672) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 10469687324) (lf 6375596055) (lf 6375596055)) (node (lf 15369674957) (lf 136353133035596) (lf 15369674957) (lf 15369674957)) (node (lf 15906676941) (lf 127555697704968) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 7969786164642314584102) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 94561892728876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 1103472078054785036) (lf 14295916739) (lf 14295916739)) (node (lf 1711434936395595868) (lf 7674566191972782178324) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 1144026463994478644) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701915) (lf 134701986332720) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 6494001593950499291158) (lf 3391773) (lf 3391773))) (node (node (lf 5972860937) (lf 8043555121041219354652) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 16643981370) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 101165807435784) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 7969786161343779700768) (lf 3359067) (lf 3359067))) (node (node (lf 123705863954589) (lf 126454307012636) (lf 123705863954589) (lf 123705863954589)) (node (lf 1908935) (lf 8486529211176512684116) (lf 1908935) (lf 1908935)) (node (lf 1007735) (lf 5903624713299868942348) (lf 1007735) (lf 1007735)) (node (lf 85765799510027) (lf 7969786166841337839658) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 319495) (lf 105562444922938) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587207) (lf 1103509461987557396) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061708850118846) (lf 6494019607249497178132) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805715085) (lf 14630838362) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332689952801) (lf 1103512764146368586) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 101165136855062) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 918820090991296540) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 119859653066816) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 90166262005768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 828753601907441700) (lf 3424613) (lf 3424613))) (node (node (lf 6644097059) (lf 119852807651368) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 1117018059967332438) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635)) (node (lf 10469212171) (lf 104465953439806) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1155085) (lf 139647037456442) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1144008871808516140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 972865488294707232) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 1071957876316946452) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 105558888153146) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1876195) (lf 792714901499052040) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 7969732114849716273178) (lf 3522875) (lf 3522875))) (node (node (lf 103914654638221) (lf 8043699236229295472668) (lf 103914654638221) (lf 103914654638221)) (node (lf 1859779) (lf 13690912844) (lf 1859779) (lf 1859779)) (node (lf 16040878283) (lf 972870983906312200) (lf 16040878283) (lf 16040878283)) (node (lf 3252619) (lf 936849888569327652) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 981896874993221672) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 8486529217773582450784) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 8560054939110678544396) (lf 8121147479) (lf 8121147479)) (node (lf 123151745089547) (lf 972886377472131142) (lf 123151745089547) (lf 123151745089547))))) (node (node (node (node (lf 1138821) (lf 1144008871808172043) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1035951066443415592) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573325) (lf 134701314785288) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 5903651739295679725588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647215) (lf 1008918476045942860) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 136347495383092) (lf 12819226791) (lf 12819226791)) (node (lf 120410617757850) (lf 972868787232243750) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223))) (node (node (lf 5838659603) (lf 864776894657396764) (lf 5838659603) (lf 5838659603)) (node (lf 69823216705567) (lf 139646433148986) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 1071939182068416520) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490125) (lf 738678306127511584) (lf 3490125) (lf 3490125))) (node (node (lf 12819112095) (lf 8486484144393913319452) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964814980) (lf 1035944469373567060) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1648378493358686254) (lf 108857959956488) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3506559) (lf 891813892429758502) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483101701) (lf 125353386082356) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 981879282806980652) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 1103500665357533196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007277) (lf 6125057704176870785044) (lf 2007277) (lf 2007277))) (node (node (lf 7600842271574581133446) (lf 119855827861590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1035944469373550644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701903) (lf 12348989534) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309861) (lf 747680007824130070) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 8043699256020504772672) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 87967238717448) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 972878685319921696) (lf 3539291) (lf 3539291))) (node (node (lf 123708011454621) (lf 94561490010152) (lf 123708011454621) (lf 123708011454621)) (node (lf 1777873) (lf 126458065109076) (lf 1777873) (lf 1777873)) (node (lf 1007715) (lf 6493920523659648335884) (lf 1007715) (lf 1007715)) (node (lf 954848888546885639) (lf 936849889374634032) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 1630343) (lf 9060401210) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 1103472078725873686) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249067257) (lf 828759098391920660) (lf 17249067257) (lf 17249067257))) (node (node (lf 14027071633) (lf 1117012563684425818) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 15033172020) (lf 12819308711) (lf 12819308711)) (node (lf 12986944728738600517664) (lf 1103512766159634536) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244337) (lf 7969903249436533407766) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 1026906483658801180) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 125357211287616) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 792724797103849480) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211625) (lf 8560036937906308562980) (lf 3211625) (lf 3211625))) (node (node (lf 15235063971) (lf 136347495333928) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 16643981398) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7969687071156861091852) (lf 1728691) (lf 1728691)) (node (lf 94567060045864) (lf 1071965575314260038) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 81000834017446539126980612) (lf 954868683179196480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1103473179177041956) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 891794096388620308) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 1144039658738401380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1144019866924613690) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 972858889278226440) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 112160655638556) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161633475) (lf 8412697194487219961932) (lf 14161633475) (lf 14161633475)) (node (lf 130857723248842) (lf 909823886718533640) (lf 130857723248842) (lf 130857723248842)) (node (lf 3449251) (lf 1071957877390688292) (lf 3449251) (lf 3449251))) (node (node (lf 94569074278532) (lf 1144026463994478632) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 126458870415456) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 8560081960708442816524) (lf 17114800375) (lf 17114800375)) (node (lf 1105960) (lf 1044953867785846872) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1204359) (lf 105557411659787) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 15301640232) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085556881) (lf 134703462531080) (lf 123709085556881) (lf 123709085556881)) (node (lf 9187586568371679461560) (lf 828747003763834900) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 1026926274868150324) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869853) (lf 1103509463463952426) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))) (node (node (lf 2214780949) (lf 981870486713860124) (lf 2214780949) (lf 2214780949)) (node (lf 12953575599) (lf 1144034160575987770) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 765696601867108360) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293521) (lf 7305658338692754096160) (lf 3293521) (lf 3293521))) (node (node (lf 1318945) (lf 8412724189696705167388) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8412697198885266473044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718439) (lf 1044949469739221000) (lf 17114718439) (lf 17114718439)) (node (lf 9060171787) (lf 101166210596902) (lf 9060171787) (lf 9060171787)))) (node (node (node (lf 11074117765) (lf 425995) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1144008871808237612) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 1103469879568367636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 7674584206371291693076) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 1106006) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 123151745466420) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 1103492972668338246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 828759098526138390) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 954848888547082268) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 8043735284817523802176) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 765702099425329160) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 891800693458386976) (lf 3342687) (lf 3342687))) (node (node (lf 8265006124671624773776) (lf 981879282806915112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127557846040774) (lf 14630469718) (lf 127557846040774) (lf 127557846040774)) (node (lf 811059) (lf 7453151215494289850380) (lf 811059) (lf 811059)) (node (lf 85767678558219) (lf 1071957878195994672) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 106507) (lf 123154362794042) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 8412670155297269645356) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 1103490770423824406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 8560081965106489327636) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 1117018059967332404) (lf 16577405079) (lf 16577405079)) (node (lf 140752589619408) (lf 765688905285599240) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424565) (lf 1071939182069006358) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 864776896133988380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15638257893) (lf 909818389160312840) (lf 15638257893) (lf 15638257893)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 123151745237032) (lf 12013887651) (lf 12013887651)) (node (lf 14027432139) (lf 123159932829786) (lf 14027432139) (lf 14027432139)) (node (lf 958549) (lf 7969714092754625363980) (lf 958549) (lf 958549)) (node (lf 9328607272) (lf 1044949475108126800) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 95118293049477) (lf 105562445103168) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 134702523777060) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449))) (node (node (lf 5704491029) (lf 1117019160754192486) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 1026932871938015290) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731139264549) (lf 693636807732150280) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506497) (lf 1044936278955327514) (lf 3506497) (lf 3506497))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 1876163) (lf 8486511192379956658252) (lf 1876163) (lf 1876163)) (node (lf 130857051963562) (lf 1044931877552914440) (lf 130857051963562) (lf 130857051963562)) (node (lf 3219847) (lf 8560226089090658467876) (lf 3219847) (lf 3219847))) (node (node (lf 125355869642884) (lf 1026937269984591912) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 126459138850916) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 909804096851623948) (lf 2089207) (lf 2089207)) (lf 136348770959400))))))
set_option maxRecDepth 524288 in
private def p30714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5120a5c0690295455632c863ca2a7163c31e515189f200ba806c6e10d9f1d9436746f58cc20c1480643a980ae0ea21afc73d0de90d661af863506b11c5637b8714a29f017c05f8245007601ca8a6c26f2297034415c514980560e5a8a3c0e7005d45160ca80b6a28700b41cb46c983a207f2349c6c9046502663498098a283036420180b6a27f0a3c15c507584760a9a346c09920ea1a32890c0dd224144f63828678a277012c032866d2255425e13e90968e271dfc389513980d60a2405b513780960264346877d0cf2016c002911aa26b0344899c055051602da864c18900c24322898c0a3016a0ad2897c03300ed44b605182b88d9719f43655123818a0fd4891512b87da012c1b2839ea253012c1cf5127818a0fec28f91228d230264348867d00b51a5e34b8098a24b027c05882b4a247089c384c04b0e11448622e90b0a23f1a3404c511d85f20c7288dc1ff04091da63c287690b85446633e86d6a22f0cc4155431b82fa027c058864106360cbc15c51158c820c6a379c75f0de5444e05882b8a2230a3417546cd8e7a1b32887c053023a06741755025899e0fc4812510583120184882510980a60394884510d83a609b2885c0532213065408e470f8dee1c3a883c33f0571441618c813b0dea1cf43555103807e095c880c1d303ed1a3e3478098a1430be404c90a1027543fe1a882f6a04b026420990250d1943f686b8336a1f7034415850f9867e0bca87bc2d706b9431602190c4a1eb180c17b50f3808e07da878c67d0d0d08be17c822ea1df126421584ad090d43b62568bf4a1d7066c874c28d0659438605890e0a19b176c86650e785420cda872c3110665438e3c986e98f0a1ba2870c09f0571437e28981fca1ab034486a50dd8c2e0bda86dc0d505711a2e39086f70d151a26366873d0d114366068825d0561251e03380d104ba251a86bc7750df9435612e82b4a1a7181c868c62f0ee61e143c146098bb610a4239849b0c1119d633a8726a19f1d1426b50cd8bd6181a398c7850e611dd63bb87748d2b1a5404c472d8e5a1d243cb47238f0a1c8a835c5e1057e0b2a373d06b0dcd191e2f984b30c8d432e15f82c8a123033c848478f8f221e3c83c50c981c642c2863c405016d43160e881f6a187178415f90c2a13f08c4364c099213e1b223b7c1cb0a4a082a35ec76f0d7919f63b7867ca163013404c90b10231430e164906105fd42ee3c886e689b7035c26d81c0a15b178416490770c0d1b5636486d5054d1a163bf8684a127424c15349a78cee191a4a3c03f010519ae04c86910cd61af410449338efe1b22360c1b706c11ae602790ba8ce324cc4a381ef134d19b638780990ce21a5a333c6b90d82199c33686790e1a42b2860c69101311c2604c868d0d22199c33586790e1242b6856805aa17f1dbc38450bd8d821cf438650bb8396081285cc36508ba0e8a85bc073054a1a1436ac77f0da942d603690b3880202da34ec76f0d3942c634e876f0d2142be04c869505521b6633686d8a15b001c1cf509180ce05ac84846998efa1a62855c1ed14751aa63af86a8a153013c853c0990d2219ac35e8202a137426c35c50a58efa1ae2353c77f0d4d1c163be8704a14704f404c90a18d4e427e3bf868ea13b0d14196414980d2052234fc69f0ebe1afa84dc77d0cf1426633686c083ff1b0404c866d0d2907e60fc801b03fd0536034814ca12f072c101414d81da053284ac2a521270264369877d0d19424601e8082a11f112c088508d80aa0a5c0e88212a11717bc53750898bd61914843d0050c09421600e802d03ed19de3c786770f031e04317508380d20532803c5eb200d4206059832ca0c3418437341db83b607742ec507f8bc611ec2b086188c1310fc39386090ceb19d43bc507d894a068c26b507b8272056a83cc5eb20c9415682a86e6a0ef1dcc36ec7850db919ce3ba86730dfa0cca83ac66720e71c6420850718bf6178c32f82f50c3941be3a386750dfe0cd2836d035005d41ae33b86f8a0d3074c01f81faa0cf06ac19a50658c46191a36fc6df066a19cc37e50638f1e41863c886daa0bf0b2c81bc62f206e1b7a82ec5db0c111dae3b585c28e4b1ddc392472f8e5e1e44356505b8bee193a82cc7350e921bb282bc7910e5d41563c88770a0a706dc273472b8f221caa358c6b120a31ddc36f504f852608e2826c4d50e8b1dd43bb8744a097195c30d504983a6095411c502186e24082823c0e50215188632e8620a08b042c01481fca087196c820c3050c7940fe05180b3037540f6385903b8ebe1a7a299c5290a66176281cc62f0e9e40de3bb8786a06b07540eb85d8a06703ac21b50319d0e384c22a8e76838717e430f41bd8386027c0de502f88fa1882816c5e30c4140ae2f185f70c3940a606a902786a20ae2000c3ef000e000422884cb073a103c38290258efa1c62811c28f0b594086036840707a9407e036836b07be10041ea501d8b26172480dc3090c794066183863ca02f076411c50158bb6181c28290138ee61d363c2874ca02318bc36787650f11403e2e4900d8b2618f2805c499090d402607580f502e9108620c8421016d401e3038645200b1dc4801c7910f1d40062ed85ef08da18227ffcfff175611945e44fff88d211bc5cc4ffd885e10c40174ffb8bb618242da82c89ff3126431284ad08561212302c5db0c09) (ReplayFast.packedGroup 6 0x1941fb87489fe7089c7d04f43850606448604f419e863fcc2678f409e87132c2698f42a45717c4322522981aa489e0cb80b6a44b0d44159522385120ad2910c289049e487e0e98238a43b0cd437d86fd0dba1dd47fd478f8f1e1dc290dcdc3025236aa90cc57f0b160f5290bc0d7019e37028ccc3ef23320e8290ac0430221484e3a38786852701ac14980b6a423162c2bc40df81be038c6d6520f81e6420a906c6690cf5482e37d8334a1bf011c86f5209808e00ba903c6590c99481627a92038c021762900c275039208f411851ff87fa146c1cf51fd8e861c8c22242bb84c2034404342b38576028415951fba0a21bf28fcc08102f547de57389d50ab22b728d8c30d236147d62758504a3e7109c231843ea3e3135c8f7c7470f2d045632f863c821f045400c810ea0930a5482451ed88f2478a8f5c5bf0a1147a63938786a3cf12bc8f2c49909ad478e216844ca3c316fc28151df8e461d3428185bd0879123625d848ca3bb0c4418051db8cc2137a8ecc6eb20a241aa8ebc4ef0aed47560db835aa3a70f342484489895e12228e8c725087d473e2f5905ca39b0a4c19651538bca454a8e5c1ab09b146ce25291b2a39311bc21e51c7885a12428d6c49b2359471686b8334835f06d40d780b6a38704140af51c188ca46d28dfc30d066946f685d86aca37718bc2d7905ca373434430251b7857e0c0a8dad0d120b946ce030805f235f069c0ae4733a1de46bc39951b1833e0d6a8d7c77520b946b6214848aa357013c38690bf213243040058204a353019c06780b6a34f00640fb51a5808202128d1c04303f9468606380bb018a37ca8cfc227233b0d948cdc39f233344f402d4789809a11743c4903d0231465e2f281fca32b13cc2bb51938a36165a8c8c28d0569463e2898397077611328c6c0e7032605840a251638b12458a8c5c145029203d424851898cf2016a8c3c195068a07028c2c3452307065c0e05151806e016a76bc03302a601d229ec4fb22a114de29b853d0bb139ee848816b007a098408a85e7069d38367068121025e3b5a706ce0d025239ea889d11303710dd616a82df06e70dd41b985d8a143018c13f90a08d27018c13f82f90d25426e84d8204856f020415b434f86ae0d3c31e5181a136080a85ed0bd040d45fe06c82b8a2fb014c0ce80b6a2f700a4085434b869618f28bcc721082545de2c5857ca15309f40e58063215145d614782b0a2e70a3c15a514580a645128b8c0b1037145be1a2916d851a436a09dc2f9031204ea8b5c33f051a0ae28b4c5ad22cf13cc2be51658b1a09ba8b1c4ef0af942f685e83a0a2c30674378515f857e0bf28aec6fb0665098e13282630c790d0e1a1863ca2b7117408c5159853616b28abc14f0215450639e859886d30da41d4513b8cfa016a897c70f073d44a62c6826884d7102c05b426784d618ec13346498536192419651278e32103a891c58b0c79447e28981f8a237163413646cb8d96016a36ac2750da9445e317870106690dbe1b7836d0bb1432601f826507ce021a861c18b0e9140ae32b902aa17309d411e86d583921b541185089817e00ec12290888de3039408e42f192661bc2174c2e90ba20bc285bc209217a0e7a844c05f216d4116027911a8cd7013c33549a78c46269a817c0cd0821402e0329122a00f09dc893479187ea44ea333c0510ccd08be031822e8f1b09e488b478b850643223b7c0510edd1e261fb90b88f0b188c8034783808641123bfc05722811df61f791288eef017c897476b8c4e430a3b2c62321111d8e2f1902e80b7012c02d448d8c4a1232244c6250911121631284848a0f177428345098bba142209dc0610275080e027820280ef017c03b423180c608c209ec06102790e7e028839e80e7017c03943c580ca0f121cec05107390e8e02883a2874301441d04207809e081a105c04f0415081602782048413013c1044119809a04621e1c065078501d602f8074859b178416642cb8bc20b2a167c5e1059d11062ef8440888b177c22244438bbe110a21fc5df087d0b262f082c88467018c11943c780ca0f1a303c5db0c0d190e311864285fb189c17e448b8c4a122a243c625090d1d86312900a8607189c18143018c4e0c0217fc62705fd182e2ed860a887b177c21e46458c461912285c5dd0a15140e2ee85028a0b1774282475f8eee1daa352c7770d491d3e3bb874e8eb31e143c146af8f0a1aba3a4c77d223d19963be86648e231df43ac47038efa1c42380c7030e011bbe38186ee8dcb1c0c37246c78e061b1a35ac7030d691d1e3a487468e6b1d2439a47278e921c9a38bc7490e2d1ace3a486b28ea31d943a8466f8f2219ba37bc6f70ec51cfe37b873e8e431bdc390473d8e7a1d8235bc73d0d6d1cee3af873a8cd31dfc334462f8f1a18ba3c3c78b0c5d1e0e3c1862e8edb1e2431747678f0e18ba2e1c76d0b8519be3b385c2802719bc00946698cd2004a332c6650025425e0279096a197178486550ef8c4a43ba323c6230c8d41fe2fc907ea09f01ac827504b8bc6412a310c5e30c41070e2f181c2a09301ac82443d580da0f52044c0670111021e03380868a2f179428b421380aa084a11cc06b0471405e03590168c33178c30c444d8bce1132042c0670109020e0338082823b014c08e461b8bc6186a30fc5e30c3d18762f1861c828f01a40a3414580d2)) (q (ReplayFast.packedGroup 6 0x340c158825b21b205ea67cc0ab0fba02740e08d370fba027445d80ad00aa007c00a811f08f6044467d8ced0fc2087415c8cee915717dc82548a98b0a4a5a419c053261d1f7600f80152656044402988bb2536185c02a82e925ae197c23085e30ac64c0c41988a925c6007c00a81111152067c94a87dc9153014c9848d8c8fbb007c00a811126160d143ee4833803e005408888a91066040c73547dd8fba208c42285df0942188c90947dd802a00840fe801f022222ac3ee885125ca33e2455c5e10c4e4c84455532b88f622ea994c499134d4c862509212a53717ec17a929aa62707f47a2c5910c7922ee838931311763d1420680570fee0efc055809d03820054010931b042e4c842b181fca62722ec6d04f8b820633da477c427087922ee3fb90711e8a1034055809d00ae005401081c126260efc477856303fa3e2c45d5313906611ac41448ef881a015c1df856311dd3e2e0f6809d015a0ae40298f8b1a8204a47534f8b80ae014c10d8d032626351a751c4551d453d467a882211f154c9e10a82171af54c9693f82c8a6474464153532180a63ab46a681251e294c7e67581231a054c7610d812f1c752376683812319dd22ee00a802103fa4c6c7f688bb08d61fb441981ed11b94c6e02a80531ac63ad40928f22a62b015402993151a0a04bc702531580aa04a40918cec9fdb01540298fec9177005401081fd00aa014c3f48829117607b47f6cd3d02523a8a7a2d31505ea3d147f680531db222fc98b80ab013a070498cc1251e8d3fb67a288bf1fda4c6498b8053015602740e081311d394c6617a93149fdb4c5417a8057117e11547f68f45262e1fdc02a80571f4a02b410d917f1f854c5e02b80531b42344c22a8d96a62b3d147f080571faa014c767931388aa22fa988cd8b024e3422987d309261633c4029930d823e3422985c0531a5e4c26984812502563822984ce2b02423a52983c20b0d3e0462982cd0f023e33d297ec2f503814b8e055809d03820c1c0dd4fdd80a6344c69b811f19f11f863f681ab0fc13d169718fdd1e8a4bf2981c05500a6007c00a8d651d6e04840888e4a9fbb185c1de8fdca60313cc2a552ff80ae3f5297ec0ad0156015402982e90bf64a6c19652fb86664be63808798a5ef08546bf51f9861247e297ac1250256383a971d2e31e8b185c23d83b71e894bce694821d1a594bc6056809d05714bbe10f82271e35203e0f481ed101d2146428810310314bb602a8e351c4a087c67452eb9cbe33bc10f8e42a5d3499c8354f458156027400f801505ea070408892e91e8a4bac45481ab10ed4bae02992ed25d620ca976c05303562074975c1031c1e049467a4f4580aa34cc790821f1e894ba600f8015022202ac04e81c10fda1f943f087db0356040c71752e7844a3582971c5f720960ef496b92e2a5cb086c10b8f5ea5c702ac04e81c100a63b2c6c481251e694b8610b8d9ea5bf015c02a92dd89da152a96dc21b1f654b6600a802103f94b5e02a805306460ba296ac10323e5496631c9258a5a7199c10252d183320472967c1c7259b0a14102513b881e44ec38e4f319e62086c79352cb8166028c0e052c98b424b1e279854484a70a4412982b4a58b0f84961c36b07a94b060c380e302314afe026818f0d290de61bc85d8a57b09f410552bb808a0e5c22583bea573471430552b7861205dc0bd80e721054ad62f685ef17a619642f4859f0c994ace0d784e4a56301ec1f449458cb2194241bc83701fa040c4c14837928a03fc55a47b9906e1ea408187b8906f03fc07e88228fe34ac43f881e9106d4ac60f781eb0fb54abe02a8213004a02da397c7730e9a140a0aec72f02b94ab62fe864ca083198482052ab8b7e0b32954c5b30b6a49aa92fc5ff0646497a953c19705254a962f58604a54716f4284504989de458c8248576a54313bc11a8578a3c341443a791e105954a7e1848593010209b294ec37f071a00ba8a4c019229102260208088a2cf01b40359166a4f7178493d529b8cbe186a84dd09b00b54a6625480ff24d94a5e0f5850aa52b160431e5213a426135a949c41b09cd4a2603680670b164a22948c72708794a3e25391b4a51b1654322528b8ee61b74835528988360fa2943c2cb250b1b943bd905ca507019c035826d04ce164492852818a0a49fe3a886e0a4ef0c1c033806924ed49f671181531b6149ee81b90caa4f31dcc713c6dd2195387603680690929376e0358e1d1bb6054c0aa8e269bb73874033806b1b6a05446ed5277836e05da938c0670046005c0349270a4eb11c4939c429087d49c60888178a4c701b40349262a4df49bc07f80fd104d49be3d681030f7949b62138467087d49ae21f92698596499e3728728a4cb019c0348176a4c710b424b5261802e00940fb525f8cb6194292ec5270bb1496e1828067002e01ac012904324b3465c13752578eda1d442814e1d80ce01ac0348dd51dc6055c70e525584da494e053809b057146761fa919ca4a3005c01281fca49f189c3ac524d8ab21fea921c6e52485492e15f905ea4931d7c3ca5247814e026c15a51d1a3a21d9a922d1e90879490e3bd86069bbf05546ef524185220764109523f851648d291ec041010d48ee318923983be07842ec523780c609d434a523583a2084a919c09f0845199602781c70cc948c606a8351056148be29283a0a45b) (ReplayFast.packedGroup 6 0x4872a1bc4bb178950d62da82c8a867126c2508ac8a863126c25384a116e950be08193c6a85b08b41374083819e020aa15c5c50b8e1512a14c45d1b89509e0f489fea84b07b44e354238966190aa10d27f059d500631185eb2801507e30082eea83b1c0487352458bbe49123c3c5df0f0e1c9c9c5541ba4d24e2aa0cc19f066d501e2fb864c86f317b4a03437786ee0de29a1d3430c5d0b3637282cca023173c249424da0220932a0bc46f282b04149e35413a822504c4b584a31301504e25284ab16c5504625384a1095225c24aecb3509562572a07c46f278f4aa49e3540da6be404c9525077a0ee1812a05c10525524feaa04c1ed23e9501e2a98606a80b1b8c37287270c5e16e422154038bfe19429b4d369088550062f091b4a3fb12cc8fe53ff8966484a9fed0390a094fee9e0905ca7f301b47fe844d06d6041c01753f78be612ec4d353f580da0dac01753f38346258a3a2c4d70e8a18128a3c06d089a0dac8a353f189662ef29f7c30502294fb6073810aa7d7176c2ee8adea31b463427153e98cae4e4a9f3c90b27cb238425988bea7c7176c2f08842a5df17bc97753e1826e46da00ec02b003a04429efc46f2392182a20ec41d016d4f762f1865d0c7943f687e905c8c13040c30453db81f204dc0bc51c98ee61c8c8e453d98cb619329ebc105279d4f562ff8654a7a7189c925c5e124954f4618890cd20aa457a9e7d06b20ee43329e6c5ff05d54e9e9d38794a797418c32253c988ca2b0a9e3d05d278b1dcc9b9c6dd0e464dca94ad2950c154e8e31193a2a65b1d643b3877320a24cb430353c3a3d2110a9e0c54d0ee54efe02381fca77b47ec19b468d819a1a329ddc33721ae181a3a0d0570e814ee600e81fca76f171431e53b5855e09c208ac5e302294ece05881c0a0c346dc83090ca8f1f1e3c82e53b186222c4a9d7c4b309ad4eb62f78ac6a75702b401753a9883611f426f53a78eea43329d2c9b3020a2ee29d1c7590ee64332843c51f210d1dae188876aa743188c3ac877325494e7e14482b8a73b1dcc302539b9cce38ac2678e6aa73311149cbd267059d4e560d3815aa72717dc3285373887e4da62e082caa693188c2f591b4a1a34344305533188de118c56252ef88d246d289dc0c72275467e1fa919ea31f011c8c750a183124282349c1890d251cbe2a9872ea4b318dc92c4f31a5de3cc27a1c04f1e85466606391988f13063c3c4511d84fe44728c9c3fd232540be1f9902e8f23031c3c8518781aa461a96ac03b26914b4625092d4a4eb126c93a50498c764122917c3fd245d48a61469228891b10ac246448989321222117c27f045d1e36064878c8edf0a043b747858bb61e12950c04726e502f601c80bca3e7163495051d781da4b4282dc4a123e51dde05d87768ec719743b146538cb6194a80bc58923ad14ae29593689137195c99847178cae416a368c291202d0f762c488f1107e226c02f80650b02018c2c6881303de0934368871707b94e4629292d29aef018403191b69a9335dc6a4821b1ec935de10a82171aed4e3e23b84dea71b06dc272489b8b16226a9c5c10324d94e2623c861ca70f17cc32146538646194a9c2c55503d616148fa53838aaa07ac2c29381845247d43a686c4a6ff00a400c81fca6fb412c103537b8baa152a9bcc4ef0b12145a90cd2190af14dde2eb82eea5a7412c96952bd83964af2774c0430225377e24d84a9094e25ba0abc1571bbe3ba2604c5f50bde17cc60453758c0213b42a25373849e144c9b8c1d303f54dbe2168492a0f7127c83d536d89ee00ba843c5eb210e190a9a5c0f5091e420a7a8cf5104364d2a9b5c58b09f20f2c2bb53698b9a171c2e981db26cf0a2c10953658082020a9b1c46708d611b45d65361837641040dc535f8b06140a397c5ed09d61cbc303535d815602740b081baa59b1494966535b82563a6a9acc6830e060f129abc49b085210f29aac60126014d4e321900520b94d461a582f69baf10dc2ec415782ae05446eb534f84361ff29a6c16f0c794d2e10b8f62817b055c05e8074a693091403b5347824a36ba1a9d2f106970d4c1a553458cea182a9a1c6e5059d4d062f7905ca67f071c10a8202a67b181c83b82caa6770d448bf5339824a3b6a99bd27f0a151ae613e86b8a66b1e3c8665333848a424a998c5f70c314cbe00f80150bce0442939c49b24e54a16942906aa65b16d4165532ba132082a0e6c1cf039a19ba990c5230c0a19bc3b852f789da145a6b3d2f71acd4c3e2758502a617144c8d1454d8dba0b3a2a4c54d0b9a1522981c5eb0c854b8e1e68576a5af0c4483c52978b9e175c17943c386ca0f0a94ac77325171b741644cf983da432a45dd28b0c1522e63a6883383de161428547e1815602740e088328fbb22ec3f086170fba02ac04e801f002a070441987ed88f604423f2c6df20d51f8645d847b0fc222e467c8121024a02ac3ee809d038222ec230801f002a1fb48fe811125da1f928fec42708821c8c3a1919a8fdb007c00a811125da1fb28cdc4a109ad22e667c87e10242049445d8461117211ec45184a123fa135a825c011000a466a3f0ccf901561f7404e81c11176014c74e805500a6007c00a812b08f6044470a8e05043e1f8267cc0ab0fba02740e088bb015a0154029801f002a33e468a8d051a0211ec08887e119ce087410c87b91a0e))) (q (q (ReplayFast.packedGroup 6 0x19047c055338136029c15854fb828653eaa8ec289051e15e2a2cc4ef0a2e011ca8e50f383aa43ca9d0c19b2105469e01491a6a6b7176c9d04e119a2238c467b81251c21344669a935b1a2134d608f81211a69443e88782ee836b13bc0da4be1a8b22f042598be08dbf1b7c16455319b163ee410d8f9caa5f0a5c109552d86220cd2a95d48f23f6432a7e6cfcd1fc219047f24e718282124a6c9cd931ce154a6300950d0bb153c60f49060a5cb53c46a192e51e9d549e24a8436aa4b07a4865552385de548607885d8aa3f028404f832caa3b13bc2be91010a2d5436161951ca9ff015405694fea0ab415430554f1a9e254320dac1b50af15476162802e9f2354747c882271ac9547610e821f1af9546e14c8212a00b17ac80253538bd64d4a7f7cfef0a4a3eaaa8ccf9d1ee2085c6c555178286125a871c31120ca438c1805515833a0cb2a78c221042a3562472c8e511b212b44634b45a9e22d12a89cd8f1f7a086c7d055119ffa00bc083844caa1f02041f44ed38bae0baa6c9cd931da50bf618882fc9b2704846c9550d9f124b946b8550b808a0442a81c5fb2a05542607480eb0bb1541e08191fcaa070b1417554fd832e0cb2a7ad4f51f12087c6b854f9838205caa7bc31110bf217c2598856a5bf49e486641b58b1a13bca81851703e6011c2be836b036a01b418485e529f253dc31e866329fa13bc2f285f925be176401780f3092553f62c684ef0afa540c28b804703e653e41b594f70812541aa7cc36b081201b418483d5258a4a7c14782b9013a035401791f901ce05da349c1cb0d2506d6277858d0afa102403694f903e607d40da950306d60f54a8486010b464b7ca7e550986d610241ea94f72a0f01b42d680ad005e54160a18492aa07163428994f8aa0312749fb54ff80a602ac19682e8a9fb0c240d7802f29fa050c03c8176a56f06bc05b8079256d53f605b8141005e53ee21a8492a8ab181c866945497ab17b45ea41b581024a7c1e6828f0572027c0da92b6a9f30c24137826900f244faa7bc40900da173c21a802f015a4b7c2d654f5843a089c6ac528f8bb6119494753a7a74e4c0a5a5c58d20812d165a58b44a9e311cca78544d83de5132a79c465177d53c62368b3ca9df2ee42338bd69697119c5a554ed88e611b45cc5337a66e0b22a75c5eb29d317bc5ec546f83de51baa73c11d05ee0ba2a72c49d222d538e3008546a9c315644f44b478852109c5a354df950207bc57354a7a94e1e02396c5f30e5a190aa6ec1eb1401191697c8644a9b717e432e847d29b3158430c546b8cba11f49494b7b96f6126c24e8b6896f72e8c2538b7a882f107c20b80b6a5df176c977536da8d6141227ac4f526d91cb6396845ea9af1704243478f8bd61e3aa6ac4a113f5534e2508ab8a9a317740f791eb8ece1d3e3a7905123d60b22399c4690e65527e09b949ea99f06ac69a81211d3553369338442a997529c36d5281a502226aa64c72324d9531e08f845ea98b2f7c24d8baaa98727c424e8a10a84b07bca1254c1895a2f628f8d1f120c95096a128a3ea97f07bc150824aa97b048476254bb89422982a51c4a1294552e62508499173d52de833841da3f60b2a20ac415083909ae02b826aa5030b242a89280a96b0dcc1d45269820649a2a59c17502ee52c601e8110a733040c9cc54af8ac6226a802d05d200a1912399c5ef0e6552b62fe864ea957035c0e080b3084552a608f84d6a693176c9a4541d8356507431754a7a0ae121a909c1ab2425523600d948ca94b0c349f45275820649a493a54a389322e82a50c029005a10daa0dc1032835527e07c8174a93b129c5c0549b973a52660208178a92f128c5b35477826e51daa4ac473285d47062f791c0a86306ac19b4b63a8622d8a826d04d20b92e760ba8179019e021a5b1cb63094612645b04b6396c612745ce54938b664912901c5e509da480a7fdc7290e4e1b943bc8ffaa68b4d1422054918942126c5f0548f85420cca5a6c4a109362d32a46c0290221522e24c8ba2a91312cc2578bbea90f047417454858bb61d62a41c409280d2b46a418ad1095a2b1aa41c4b3095e2af2a3fd47f13a952060cb8174a8ff155c57150d18bb64342932c09b014a0704932505f8bc2417aa3ec17502f2033c0e051bb8ef646ea831d06305954bee97d8644a8f707a4164538789764e1aa3cd03503ed51de0cf8174a8eb1d64a39c6fb066d47f623191fca8e312cc83e54078cae501aa37d0cd28db40543b985bf251551ae2da9324a8d34f0430554678346056aa32d27f23e94e562529394a8c710ac24253f1895e4fc2a30c4a309322ddaa2fc1ef03da2702a2ec60109ee1762a2dc1ef03da2712a2cc4bb095e2f2a8dac5db2369515e5be849d17b92f0e2f585ef178551562f685ef17a946e62ed91b8a777069c9dd5453a19e41724d0c4a31341514682e81e32781513e0f48a14a89b4a041675449a892128c2528972a89712ac490544996fa12ac4cf5447a88e2e1425589a4a88f128c252897aa88b511455484ab1285511625184a51279510e2f08758a88307bca134981a882126424f8980a8832e74252897e8ce719cc303543fa09a4a92a0cc29d28314a462c287588ea74a443a949bb83de07b44dd543b895250eaa1ec49b094e2dda9fdc10327f550d63729434a877126c2508992a8731d3c37e521d833e) (ReplayFast.packedGroup 6 0x4b4423d88b28f3f0c64470801f002a04443cf847b2acd1e7e3ee89048ed3015c02a85d510da41ac36d90030c861654292854f11f91aae421890f00aa014c17482ef061a0af483186468ccb015402982e905de0c342eb849310de04dc41c4319822e238402983190cca1aac3b4846b2a9d1da6462861d0cbe1f82355c05308ea553a332c31911c2015c029890b0ed21994355890b0ed217ac18c88290f3e22dc8f188a302064a1442b479f80a63a1a3b4c7d70d572384355846b117d1aae485831900a61aac4628e110156027497e46ab91c2015c029866589664c5c76c812120610c66485801f002a0c64088431d8942503a18cc8e1063a22dc3ee8319105223142f580f910ae11d49424319863a22dc18c80ab262e1f74470809d00aa014c1af846b1f563b640928f4703820d449a78fc886bf015c0298ecf1fc211547ea4319803e00548ab8665003e005408588e108d2014c76c9317024a17cc470846900aa3eac0298ed901f202ac04e8f47038205841978f09030e038c3b4813d0d561e3c1af928505060c623b4c4690be61264a294665a62e17cc3ee88e100a6210c417846909323b640929452863b4f9445f93170fba10b424988e100a619943b487d1063a058498c8ed88ed3007c00a91568ccb4c5c234842d0926014c76c801f002a042c0b0931888bf0afc42f41178bf6045c3eb8117063a23121a9d2f92a590c7623588e0822f117c08b835301561f7418e88e1013a07040d582f71e710d4e2fd811711c217fcab3431d91c2223c3ee85f7112212cc43e411788be0c7443e845f063a045c47084b30bfe224218ec117063a17fc45b431d91c220f408b845f0b9e124c09b831d034e23842f4905d0ee61ba436e8665096617fc3e9835329fd1996332883910ad0c7608b88e1107a17a482e877b0e020cd4186831d094a1da4332c6650622215a3b4c8e1022e20f425985e920ba1dcc37486dd00aa014c2ff82e90fa60d4e1a98800863b17a4470905d0ef21d1c26c85cf0ee61abc2498137063a1f3407e9394863b17fc2f4905d0ef61c0419a833704f206441f880cd00921dcc374879f01321bcc36e827903220c3402a805305d253dc18e8353219642e48db473389461d621a9c5c50b9e21bc24990cb2a4a04dc0f181ed102a46dc47b83090b2208b41a98268822f045c055845f0c06015400f878f061a539a08bc1170ccb17fc463411788be027405581c111c217a402b805500a618042ff8901112221143d181ab1d3a3c9479f8d3721fa045c28f839b0242086c062866528d1117e2f488e12ada1f6c45085ff0ed21fc439988c711b2126421590010ee61dc43bc86dd0e561d1c22f84d7023e41ac43747338fe21da445087db11c255b445f878f26a60a1c19785e9119e40043bc874720fa1dc439587730dba1264215873309ae117c08b811f20d644123f8d56d0faf11d4470476991c255b423a85ff11c255b484387d7118e21bc31387688faf421c450956d0bd241749a987730b2a1b743748869202204dc3ed85cd219646dc11683890fe215e42c6880f0fad44be3748838a10f2284ab6860300a6007c00a811108fe3a1e76c8da102423a1a6cbc13921dd239602b8d970a4a36a2450c5ff27cd1e7e6bb879e90730afc17f476987060e2445088f70946160c97740138dba0afc865906b0ed200dc07d852306ce44bc00947db8bfe2384414805700aa014c42284b310723b546cb8fa525fe049479f87db06a2086c7e1483991c220a442284b32ada11a42e788e510724a943bc874711c220a442284b300aa014c75b8d65024204947258f2509ae4d7424c8493105d20e64148845096611a49a986010a3620e2472c8e50c0220e2472c525210d22de47088e5096612bc45b556d8bf62412ab5c8e101560274029801f002a1f4408581bb034603f470055698dd20bfaab3c90f09662312ab2c0ab003e18f41838144a07340e49af444589521112ab1c121023e34e2ab0c627057e19ba8c4cd590a4a3612332c0370cca4622906d20d00b5557e25388eeaabb1dcc39188eeaab7015c02a80532ab318047c285d505e550ee2a0951aa23b062488e538d8cc24e324c0d43b13014b5605f92d4a727195c9c9553f8b2254fa9f5c5e127d50c6e143831aa63b085c98e53bda77a41aa948c5dd252147be26a91ef20c9555e15782ad016d555624e8766aaa719642725269a7160afc93453938bee193414d9392aaa303f4835528788ee138a2d5c5fd0b56193a83dc10520d51ac683d86b120d50c9e15f80fd250d0c961938325016d107620e952caa9f39a46c581211d994ed603c93b4aa9b15e4368854e87ef547415a43c387ee120c1e154f980d2019c04d80a529f1552e15f83110dbd55262e785d101ed4c360b9809f010d2cde9868b37094e2cfa9d5c0a72755551e095811f1a0d55162ea85cd05d914fe29f85d8aa6b0c1c0db817a9f0b18042a54f799ef254d47c2554389464bbaaa0c42d0862420aa9fc4f103e6145aa9ec0a1276554ee0c99082981305ec0bb80e724292f566048bd4a7970c449e590ca85bf0b7c2ec530d8936127459a5309a61234bc9868cf0aa730afca9b552b83d254aa7d7c62715312c7e3128627163d3d6e31a817a9beb0c44a474ded894228126f1cde31f5e37d41208f689bc7378c11e82451bd9378e6f1823f1eb554de18882feaa6b)) (q (ReplayFast.packedGroup 6 0x3a1e2f185e7157603f44c34e77930e040c4a54e4b81a60efa719c45508a6330a716c60105e538962c68e2189e615e270dc1ed25bd38562798e138b3e15e26eac5e72035372e195811c9b4f0bac177819d2a4604726b3c1ef0f9935468ef939c9a6f1764170854e9a63167c2a24d1383da1f32688c59f0ca534362c8851698ab10b48e94c518b3e501a5aac5fd0b3e151a517ca2f1ace3542517ca2f0436085c7b54a2f9eae08847c949d7809601340288d0c82ff061c0bf8d00934b0cc413c908892d307448d1490f8bd61614a37490b948e28bc0f689b8920b173c76949018a3e0a0c85b48fd87fa4e4247bc351227d23a605d805a864b196c192865091cb197423c861891c32d249d88bd8919f233c6d948d99b8638840a98e30919f386c0a98e24916f154c45b8a28918f28844eb81ef138922fe0f481eb15bd154e45f8a1f0aa6289245fc5570ab22ffa45bcc010aaa3012459d3110262049476648a1914204c40928ec4914322cc6834117914204c408b48b3824e35ea450cd4d024e340a448c21305ba076a447c03300e5221681a91a290fb0c1c0bb4877a47208e2437c19b231521a6022810a90cb48e482742a5a2320a9242fc1251c29215e10f851f25a5212e1b283f5073d211623c9070905f0af417f4823840e551c677481d80c601846ea4819823e36e240ac06304ea08f484a4801861216349ee47fd8cba139a3f8d47d032a05d21b8c40706e20ea23f6d1ab073e1fa6006801120891f763ee8b55034625a23eec1ab034226923edc28f225a408a3ebc3ff07e613520e6c589039916761ff859c8fa70f3424b47cd8f9a16c49b647cda8da181a3d1c4a9278d1e86062932300b51e7e25691e48f3b083c0fb476981f21132392c5d309251a9692490648d23162c08a466987a61242332c5db09564e8a264c04727e9117e32e847d0c31116ea52833488b31194aae91ce88af064c03480d721650e6e0c9814486cf065c84e435f80961a421a4c06b00ce099c3ec431987ea0d941ce42c786920cf431e42b7831e456a103c12b024a381a0e6c4ef0af104ce89786fa8027004c45f4117824a3ab2080d06b01f7499c82d4093861a1942047c0c500b5022e0f6850a80270c6492f831906be117c470846b022e02ac04e80530382116400984cf099206ac425926910ee11ec44786650256047c1db8d0e8027238408b831906be117c04e80ab03821164045884b011e004c23d8877094249a2047c05700a6340422e8d308027189c3d088e1013a02ac0e087250bc211ac258805700a6012423f888f200217bc332877302420e2436e8e97110a432c22b81e70025022e1af809d0156070418c845f00ae007c00a876906be027405581c10e4a0c6422f80531d2a3404045821f05ee185c74f408b86be027405581c100ae014c74b845708b6340462a88e1022e0c6422f84590e4a178423584b100920adc83386fd0df21a940e68133020203ec045805b0cf24294101820701260e6c906408b8bc2014c62a81cd1a02015c74b80ad0092023c04580c50176080c7498dcb0d7643643348e8f06ce0b1c33742b780a6027405581c11a02015c74b8319015e02b4186828327d21e7496980c7018a02ec74c90fd1d26372c21182b72ad51e7628f83bb1d3d116623584b1096a015c02a80530f3a20740d588190c4e1c943cf8c511d2e340422c845b08ae0cd419b830d061e086c80380c527d20bcc9698843057a4c823cfc1ab00ae007c00a876988ba34c4090908f1c591c9602b805500a63a4422e8f1e88b311ac37d86fd0e461dd4800884308f61164411445f91c211ac055809d0ed2117c92f881d038206ac3924769a4be238423580ab013a070439281ab10951c9602b80530e49117e470846b0156027402b805308be497c0e08d110cca223c0d587259d36117479e46658bde4a1222fd3e9061a117c838888a88bf0afc47080ab013a014c19794b70382533a22cc4a111dd0d7e18c811711c202ac04e805308d611641af93171db204947a381c106aa0d0432844598fba0c6423f80ab013a497c0e0844b0f450c6641e8459022e0c6422f88bf08c223849a0877120061dcc36e860300ae0154029847f0cca12cc3239353061a165417985d50a9e21943f990cb03da0e244744459822e0c6422f88bf08c223849a087730dba180c23f84590ccb200443790cb03da0e2447b445988c24d043b890030ee61b742f785db00ae015402986230966191c9a9830d0b2a0bcc15e84590a4a239476a81210595116602b805500a63e9475b852108b219ba22fc3190cca231422f86ab803e00543f6445f8cca2314414831908be040c23d88a288bf199446287dd116e20a44638319022e1f7447080ab013a117c30b82f50fd221f40e081ab25d9117e02a805305d20bbc22f830d0bae217c249813723b20bfa332c8e10cca210c42284b30fb919963cf8319022e238402a80530cca559c39287a30d561da46898eb71d9e0d443fe821b1d8d1da63d18055024236341a887fd1f220eec6d346ab8f46243c2f9805700aa014c73b8e4b0d560d043b482f28f47014c7ee87a31c66049470947a3824204ac74e472591c202ac04e80530382223c7ee81ab1c66048474e46658156238404e87dd116e12cc33281c111221f840d5861710024bb423d81031165199647087dd09660bd433286eb0e4a) (ReplayFast.packedGroup 6 0x44a43fc36b1d5921ee2f285e70036450a439c285043e44da433c5e305ee312242ac5e30bce219c42a846308d22aea42ac8670bc621544c848678bca178c433899108ca2fcc0f68a1a90cf17942f185e708c611a476a486398be33046258e3312f9218620583a890b7216c28e851f198d216e64d851b192521562328ad8909f1a2c2084849a48248fc137400f801e0e7241dc83b1eea3e8410b8d8e907720ec10f82191a8520ee7a782251ab120d6a7a9512905b3cc49798d3890432084786821f1a4d208611282191a510bee97582fb19f6086c726481b81e6051217dc2fb043a33b23efca2f10421f7c40d8a2f10421f7c6a04827939226ec4f34821945e088c11282191aad206e10e8d3c900b17bc947443f884e119421f415782ae23620a9cf9302a623ca3f1c7e3112e126444a47e3893a128c465420788ee11320a9d24d1212081c054802702a60ea23d8c63524c91eb6033806b0c6618d413742fb843e089c72141538aa24a6c0a9907f0c66459a0a9c7e3014a026c0338023002e01a40e0811102e6054c0368069092a26020a9c8271042029404d81c1002e008c088806700d205cc9378153100a1ec415f88350f5a069c6ed82fb1c2d1ec640d885b0f0e21520a9c06700d205cc3138c3d185a31040a987b0904f16048b34821904221fc43d9269109d2016052809b0382019c0348017004604440b9926f20be20b441a882720b6177c8f447ff848208fc71d47e3840e02a4013890929b60ea2262c4a7093a13123e3c58d22cd1f062c9901a8f7b416424547b58ba217542a2441da2d215ea178c1211cc10ac615f841c840f0bc4053809b12121f8c10382b10cdb0ae494142b18ff61f8c04d80a705620894113804b00da019c02e801700d6009403481f70ffe3d7c7b28eeb1ec637847ac821305b60b5c1fa8365017614647538f61073e061c13f866c840f1fec11282270bf61f8c053809b002e01ac01280690aa218d430d8805040e0ac40fb87ff1dd63d6416b82f91ec1081e2fd85510c6a186c113821f014a026c0338023002e01a4184810b03721f0412d82070f6a1eb40d08e291bba055477247b58aa21864112822721961b8c39387bd002e008c08581a101fa38a2103c0a5013606e400b80230216019c03488210f6a03f44678e2905b6081a3e0c0a5013606e400b80230216089403380690f8220843da80fd24fa38623e0c0170046042c112806700d21f043d681a11bb23b840aa8e228f83154430c822521961b8c393883b0f7b117c23d87c70f824b443de483b802e008c08581a101fa388a402c63b044a089c052809b0046005c4028309109e206c08581b90f62068407e8e2904b6388a402c0a7004a1ffc8b382128fff029c04d8017004a0ac40fb87de8fc7154494d47df843e089c1128f4c85e33e4c17847d999be1f6466d823d19c11f6611f82411a811ce62e8937a898b235c45842f18e7221243ec87df1fba147c31f80a700ce005c035802500d21544455821303fa34f46aa8d1d19ba072412084c51ab64474178822e898b18fc16c8d05098a35923efc0a7002e01ac01280690aa223ac47f88672536222410987f503fa20ec0f690cb1a3634fc69e86dd05f208748ae47399092029c05285510e7223fc481886725360cb44448311014e005c01282130fea07f46ad82191a891ce642487d90aa2147c39c85550ffe029c052802525360cb410988050fbe1f8c6ad4739814e029401288f511f2218c94d832d110e0c441098d5a898b01a468e818700da357c1b283f508ba120c2628739217e0e72424c6010aa24b1c2a88d6d2602212416b80a9014e01b4035855122d218cc30d8908909335b448485512536029404d8017004a07f467188490fc6218c3ef881b109e07b4a6d8861038206ac69347e3802e00940fe806b00d20c4444388211ad61f8a424c017004a07f4035806911f221cc40288491ad707b48084ce3802e00940fe806b00ce338c6b58d45048240c46a280a70136088c15c8d72a063029c04d82b90691404668d82f91a7d35b62a88d3099bf337c69f82451ad134c62fe84f31a611f664848067014e026c00b806b004a154494d81fd1a8e1f64672c2b904cd1f660338ce500d635b412095330fb2088c6ba4fdd91ea15543ff48d7a4c6235a7d5c55903da4f048664fa58c5a344e2ac8d129f2701ac03691629f2309bc06880848c8b0c44322952c9eaf490429585789d9f17947674f3f8c5a10f279ec40922b13c963a68f1fa51616fc2834f098b061f3276cd1330a8d3b565d981ed14053b4e8bc868095a7274456981eb147129d6a2f944f14e93b3e12e81f89d9b16fc1644e979d9a17942f38e9713793b362f285e728813a5e0f68a5e956707ac51949918bca179c5d389fd03da2aca4bec99108e611d4097812d0bc6179c60e82f712fa3b345c94991825e04b42f285e30bce26447698e9714062aec5d981ed1d0e304c60e8351182a07e402381fd005a074c94f83969d0f178c767499193223a1a769c5e31d9a3b3e17b8c1c9d9b06dc6094d678b0a359a762c1b709c526462f18473020603fc4a5497d8bce2644239897d01fa2ac275bc1c704ee0812756c3e1072d392e1df8e4b07ca46924d5c5e50bc62b7c08289aa9d3b13ac92b49918bc6264274dc1d30991264656285e30bce2e6c08289909d2f178c238810315b1)))) (q (q (q (ReplayFast.packedGroup 6 0x373617382730052084a325c2870c9636ea40cc2e71c320b9c01582871c663722325cbf305cd14fe08c903d06310d9e29c853e85cf36cc13b8db701be008c13982e719b20a0c6dd801f245236bc05b827d1b6a0a146e480291856413c15791cd058a192c0788dcc85cf36cc13e8db504ee36dc1418dbb050a372413980df18563d941b3832d058a36bc19f85712a460b9c40c8daa9ecb0a142d28dc88c97192c2b885d89e63064416c8dba99bf063c0c58cde920704746d546f7805a0ea41b888611b7e372403286f71b660ebc0ec8db5050207446d88dc50762371c66c8225006e3cc42ccc18f0322166237bc1c5075e371c1028cd88d87061481242058a3a0a1410f82050d861c8437b89029ec3159445b8dc69bb30a1422e85251bb13d661f9828721813d366dd8cdb831a36ac0c48cda9dd7037c08e4ee58a4a0e7a6f0c21b011d0b7e16280f105bd355614790c69a7f0b6c90d49b98b2a36e4814922505123892007c00f032206146dd8daf193645b2007c3b107fa0144140806301321d2434b903b0cf21c3c4dc8d3f0a4a36cc91f8db1006e016c6f08dab08ba003c15b4d3f80c60a041fe89b900a20ec434a90990d2e1c3c3848f371b5637843b78db2937301441d886970e1e037c28c87091e6e36ac08e82c501e23554901937f1b61240614082308f17018c11e909289870ebc6de43b1818e336206fccd91a7e037c1d68dbc81bf0ec46e080df1b660fbc3c58dab033a06546dd8dc51b5e0a0c0658cd9098611446e189b90a3e24024dcd2d3043e24061dd8dc68987037c6d9878b1b5606746dd828302fa06646d68061076237040ca8daf0196371402783ef01321cec86090bf099e02cc05884c3074248bc31f85190b5a37223c5c78b0fdb36bc0928cd88f170ec46e083ef01be36cc0c9819719b236b46e28dbb018e11743c543b199b20ec46e383bd1a7d0ec606f8db31dca0ec40618daf032a36ac6e281971b7626e410f851f08ba240400890bc87633b9406f8db3043e05f41d88dbd0a3e1fb41418dbb032e06746e68dae90e7087c14288729dcb37141fd89b99b7a0ec61d88d3e91ef031466c40df985a037a104c5350425037e06f8dc90412336206fcdab016223dca1d8dbd19b204946d78db90326065c6d680df1b8a36ec77582b691ef23dc6e68cd891ef07440ec8db51dca027c6d78193032e36b46dd8db905f223dc4dc4f3187e20d7a4dccdb51b6236dc133823d13713bae34d86a112661c3c77581c503a207646d88db5045e08ec11e92311b6d3bae109943b0a3236f41fd8f369dcb30f40588cd9041204946e48daf1dca064c0e8923501be3714a1d85191b7a0adc22e83fb0d421c3c1d04ee59b6208941108dc71dca36da104c2091a7f370c90d8131032a36ba104c2091dd636ba104c1251b5636e469f8f310412371c0928dab018605f4025819d1b760a1c0cc8dad00c21a5439e8dc50c8216742928f4c9dd73cc41048dc7016206540c981971b5636b46e28dbb1dd636e46d98f59018a031c6db933b1b813d663c5845d1e9b0ed46de42099e9a36bc0ca921b041236e27a6c1311b7208246e14f3187fe3712104c6bf041236cc7758ce28d7f0ff41f98dbd06370ec46e042098a3a087c142817d041236ac0ca8daf018621ca104c28502fa04946d78193032e36b46e28dbb00c2082433586bf018a1bcc18d8db69dd704946d78db9009a027c0588f31018a3baa79bc45d07413cc60cb8dbb050e371432083ff032636b4030817d01321a5c37986f70b361464920911d1b693bae8138db69dcb027c058853122e60ae4920830522c93b560068db5074614649204ead83a2437a74ac24f0569240e142821f07d6100c203859b1b8a37046df80c7120612e42094e4d818e0d7a719c54110c1385e0a98e171c332fcc6dd4e1784f20a1c6db8dc901b210148994e01843e147c9be4de1a47e35546d84ddd81aa45126edc00900164c1a6ecc20b0d3e4b026e8c2db1b9b04946d542a784ea08f41534d7381de54826b6cdbf06e236f26b5cbf31b65357e0c182790e9109fe031827f2181356e1f88dc49aab085c6a2cdb91a7f0b6c6d94d2f86de4822671c2db1b553386076811c99bf36ac66dd1d71b59165e2cb841299af00dc62f4c9b867e36e262fc0c700b51d6e06684128e23286c6d980cd0e221c643ad90bf0e7a0ff402884130b2e146492092351b6a0a5c91b8dbb1883063461ecdab185b0b6c6dc459787fa1df41d08597096a37125f9c2d71b7129760278697208a1c5400883c6945f086c66c4a1b99b2279e0668285043623f2439c51d130221ca4e4cfff1451264616c8db89303000c005909a920701941f691368b3336ec1718daa8b2f001c006827b019a0fbc02886970dee165c2cc85190a4a36cc6e280cd04f619046dd829719b248d41af82211b6123fe47f822719b123fe28d827b07de23fc1cf870d0e7a464a47fc27b0a360fbc47f875b0b2d23fe00380cd0cfa016c66c452d8a5a497247cd48f23f651ea47ac4d309963c5a479c5850b062972475c47308ea2e9a46ccf371a5e04a474a48d7825204bc0988e00919f233c120823d1ba1233e6e6823f1d4d232e07e80ff146522c606490b8912f102c44b46c98bca1b2244bd43b0a8200b41d4489588fe32d2444ccd7198a149464c4887808e0e5a43fc0410bca179c43f4113808a) (ReplayFast.packedGroup 6 0xa2c2cc8709018604f46d782e3056e436a3bfc15300b230ac1d887ed1b6207443008d2e87f3054c66c80df07f236cc34e828b247e36c448187ed1b7a1dfc2ce8dc092073364616813c9203076c10947ed99b200dc1f5805b0cf21c146e28f3718790fe63c48dc919b20a1410583f91b7a0ff496943f999b207fc1fc4205850a33641f5820b25a636f410281cb1b6a48840e38db08f13054c06f828f0f1202da3f4ccd9043e08946d9923f1b611e2606f81530132370466c84091b7e102c6de912b0e1a42641f583b1051e1e243c5cdb3185a36ac6dc9029268d1e267008cd88ebb0d146d7473d85a634ba39dcdb71b620a261448e948e2b0ad411d8900812f36f46d9827700a20ec41f58a1b1b9210246df8dc500ca337c34a8749213219e404b46f79b8a01441d883eb03a207646d88db504ea16643c546a99b6e23dc10981d103b236c46da8223217116766e283f1076248fc6d880370412371c112805b0d021c8420984cb0b39082637b82088d3b037c899869381aa36bc6e88db88a8709dc29bc67d0d7a14da172c2e51b8d130622e890287470a6429892ae85cb0ef46e18cd900b2037c230811d24350ade6dd832f2229082e66c813d03ff0164775413d818636bc47b8db70762370406f8db906a2136c90d40ef830a48b204cc0d91aa901662608dbd0d7601646e240978a863362048c1ff2579016604c8db301de0a5c02c8dab031e13046de845d012236b407a80f3012e0374615813d2162018c0328db51b7e15d417285d8827b00a409e40ef813236cc01480ef11ee36dc145813d8e2a146410940ef9b7603bc2608dbd01ba01646d5818f08ba02446d680f3012e42c41d18dc905da17fc32088c881df13046de80dd00b236ac15b86a10e1e1a7404c8db3031e1174026809701de42c413f8ed481df02446d680f5185623dc6db828b1122146438a4099813236dc2608dbd027a372429280ef00b236ac0c7845d012e037438a8ddb216103be2608dbd00b236ac06e82891b6a03bc15b413d813236dc02c8dab031e13046de845d012e0374147813d074642c204cccd911ee01646d5818f098236f422e8097043602642928dc904160e8e03180651b6a15cc6df420b80b236ac04b818f098244846de4099a3561fa41d140918132082c6e480591b56007c01180df051e04f4048820b1b9201646d5818700c213046de804d012e0fac20486971b7e3714387836508ba0e7204ccdb711ee0262105c6931b6e23dc10546938d5213046de86931b6601646d582891b6a072c6ec8dc4841713046de83fd00b236ac0c3809700c2013434b870f0d2a42643498db30a4a082c008839e8d5313046de83fd0d2636cc29280591b56061c030809701ba1aa438ac4c11b7a01646d580dd003e008c06f80b9076202dc6e084011b8a1e246df469380521a4c04c88f726ce36da04cc099098236f435dc3fb1b891a4e5f98059026e552434983b111ee37046db828b22fe0b141768cd906a2030c6d746938d26371c29884c11b7a37241fe80591b56061c030809701ba42c422a83bb1b8502662608dbd00b236ac030818701311aa6a1490b08d2704dc2608dbd00b236ac00f802301be154434982990d520fac1f782e7016d1aa602c84c1026e15443498299027a36ac0c380611b7a0266026809701ba026481d869f856e3712349d5490f6a15142e980f68cd7100c6e0464b81e603d429d459d875a370a2a1c53300b514de10d8de10a670014101452d831e3712260c05919b20fe61d6921a85f31fe41af4233843e260433540ef8d3e4af2048c0b701aa1fb202cc09100b2372414c8db301de0a546da828f1b6e28bc84b40ef812201646e482991b6603b46d6829b1b760a546da82f90396025c2ce4059898202440768dad00c203c40778097185614b46db8289051636d46d982330d76016428c86b919b2087c6e383f90a6636f21fccdb3009e0ff434780c3137236ba02cc2330d7602442968db7051636cc02780ed1b5a0a246da81cb0982018404b83f90d1e14dc6de92cd00b2336229bc091016a00ac1d4423381da36b4048852d1b6e0a346dd82891b6a0be41458db30396025c119452d9a8a28bc47b8dc507fe336426080ed1b5a018404b8091016a00ac2968dbd0a4a19aa296c3a90a3244da260c0ed031336b40c58dc4812302444c88dba8123024409e80ed1b5a06246168db300c203c407780971856130428c85370a5a36f46e385430c9636d42b98dc51b7e0fec2418a5c8c97025c0e582f90d72167635d8233926608ca2a1c21f19b11306048813d01da36b40308097031230b46d9804f0056150c34b87151b8a16746df8483078e0d94260459d9b5a013c2b986931b69150e6e283fb098321846de41a58ae636d209ec01f0046037c05c83b1016e10146e0409181da36b40c48c2d1b66025c06e801f0046037c6e4854301720ec405b8dc1080636f46e285250c8202443ae859c81230ec46e08dc5080236fc24180910d521cec09e84c1029e131c0d2903f1b5d150e6e4854301da36b40308097031230b46d9804f07f21a5439e8dc50c96149428e8dbd10330ebc6e3464b8c82025c2ce43f987fa0fe46b645438c0203c40778c2b09e6176229dc53b0a861762173d2170fd9025e3258dc9103236f4173809701ba30ac1628dcd0a320d9c0788dab1b8a0adc350870f1e6d)) (q (ReplayFast.packedGroup 6 0x1a641d6869f1b79062666c82210307001c05c805a827b07fc6d582e7000d037e0ff8dab031a336400380b9013a026c02c8c2b012236dc6dc82d305ba025c6d8803704420d7a04bc1d11a5d0246003869319b100c60ff8dab1b76063400380b919b204946d780d51b6e086c0488003001646046f0400f8a320e82003c097031236d4035813d006236f402b800f000e36cc13b8cd9043623dc02580df030643040328dbf080e02dc14a8dc9034a14644c041a5806236f40038db3075e23ec28e8dc6831304f400780071b66336410d88f72151060e66c800f000e150c6d9413d99b207fc90d80311b7a37141f8831a806300c404bc05901be04742968daa8063003c0038db304ee336410d88f70062146435d92d2806300c46e0800f000e36cc66c82e50a3e23ec8038dc480630e6400780071b6609dc66c821b11ee037c4f3809707de37240188db500d60a5405b80531b5614b43cd8091809643041af86bd0a6500c60038db319b2003c10d89e71b920e6404b80311b760a6c048852d1b5645f403481888123001c6d981cb00c60fbc66c800f04ee086c47b804b214d00c60038db30396018c1f78cd9001e09dc10d88f70096336c8534007800e0a646e4800f030637041488db500c60a5c6dd8273014e23dc66c81a51b6204f41f988f719b202440e8805500b200c4017837f03f904f666c800f044e04f46e34183800e003c66c818304e60a446da82971b7623dc66c80df03f60814369878d055636e46d7832f09b634fa102c06311ee33640258cdb0e9107ee14c8dc907fa0eac6de41a5806e088402d867f0db20a9a09eccd904423ab46d8409198820d7a003c05501be001c6e090b51b7e04f40488dbc8307089c172413d800e370402a80df080602dc0a983b31b8d02466e280071b820154172800f19b2037c0a980b7080a372428d827b19be402a003c055001e0a7406f80071b8e054c05b86a91b8e02441d38dbc8123003c47f85a11b91001e0078cd9012236f41f7813d0a3214c46e4827b0306001c1108db11b721c4416b859b1b7619046e2400791ee336462f8031000e00dc3be8db10e1a144c0e886d920ea07ea0c1c3ef19b223dc33c86810e0a1c842cb413d812236f40078cd901be48d46d8822104261bdc95740918a6a0822007ccd91b6e04f46e3800f030637040488db3051614d42ce4091830637046db800f00ae037c105809107e60fb46e48dbf051e01b405b4091846606946da827d00c633640c18dc1076236dc102804b012108ce6dc8db722d63d32105c1a51b6a072c13e8cd91b72060c6e083b11b6e003c02580b507d6102c6e28dc904163cc40c78daa8417018c34a86cd0e29069666c81a5042e1cea0d2c1831b820ec46db800f00ae081406f8db9041644e40d283eb080e102c6d88dc51b7e37240e38065259e0a1484c824f2089082e6dc81831b820ec46db800f00ae081409e8dc719b2012c06f8db500c609f435c86bd213208cc10580b707d61a546e2824f9e624afc6d5420b80da082c3fa42339b6a018c1d88cd900960a3c1468dc91b763d347ac420b8a5214bc2bf41a5851236da0c1c2331b6d003e09e82e5001e36f410280df1b82060c6df824f1b6a01ac89c91331b6606940298dab19b2082c3c8828304a5082e0c0818d0415093e6de820519b237040c18dbf22561c3484c824f257a36ca127c22d0306003c09e8dc701be14ac1d1857e830736f46e083ef19b20ec4007804b01be01b48998db3030606946da82b9227e0a346e48dbb1e9a09aa0d2c0df25e244e20c1c00f01be01b48998db31b7a08140c18dc9034a0fbc66c83b1009636e419f8dbb1e9a09fc35e92bc83070fbc66c83b100960a1412782171b6236e41a8833f1b5e36ec0c182891b6a09ae13f86bd0edd094e64d8dba849f33641d888fc801f02d400782b5016a3364127825f1b62085c3c5424f816a0ae4615824e801f08146de8cd9185608cc6e0800f22e644fc2048dbf22561c3c3408c5f006e36c412f824e801f0fac6de8cd9040a08cc6e083b10cce412c05a8c2b1b924b346d98dc5001e36d412982b9049f0d2c6dc4233827a0b92105c75d1b750816105913f1b9208146d98525046636f2105c2051b6604f46e3820b22e6372429284c2841704f46e3820b098508ce09e8818841704f41028db305ca37041d8823b19b2016406f852507de37246e2820b1b6a15cc1278dbf1b62085c01b805b0cf21c142608318841737141d88cd90096018c13e81cb193636ec0c8909e83e3085c0e3803718be07c435b867e840b146409e8dc7051648fc92082051b8245fc15a830504de16447b083bd20e1081628c92411b6a037c1028dc905164abc1058dbd19b2003c6e24205851645cc15c83050b1a212209eccd902a604f428c87e9040a36cc34e923f120636c401b820b1b7a146c6e4805b081219e46df8dc50e0a0c646dc845d19c5082e1458cd90b3a19aa102c13d02a6037c28e851f1b9236f4147826a827b336409e80551b66087c3f98db9027a08140569106840b1544aad413d82a6336402c8c2b027a087c1128db31b6236e40e882dd0e7904f63c48dc902a6336406f813d1b660a1410280b704160a346dd81ff1b56486c0c686bf046504f61fc87891b92054c2a880df22660fac1d38dbd0f6a1dfc6e084011c2e36fc6e28cd906ca47fc38586f300ca) (ReplayFast.packedGroup 6 0x50dc5fa4de5a4f218126f0d42513b228fe0f581ed147d1df6255877c8d1b0fcc34647ff8ffe00126edc06304ea43026ecc5d10baa151a6e8d36507d129662c2858314b1373e0f68cf90aaa51926e6c1e32195372e20492c29b9317fc4a24007879a001a6e3c3290b5504ce09b81329b8b072435c4a8f8c4a189c5474dc3a0ee41aa6e0c5db265936fe2cf919485ff0c4417f4dbd8bda155c3034dbb8abe4bda6d7c3111b5d36e637d809320cd36de11190e4826704cc19a4db588120f52679ccf30252382a6d9c8d7025a339e0938ce69b63019c1334daf866a435c8664dad8426490414582669b57008c0854da99602160c5934d6d849e4cf26b5c5a32329356ea9f929c9aab04e4a65906a85ff04e424f82fe9aa3092414b88189a8b03f407f8a8a9a7f4ba49394d359cee03fc07e8aba9a3f128c25589a29a1338d4ab18e9e99c712a4082924a99bf2eec2508bfa99b706841584cd9858a4a7264dcee31d1a049468f470b8e16473a620cb0d12b2041454a4c3d83c61daa616c1512a591e3e188878e8c9f26a456e8bb1282a3002270c5d50ba2151c170864e87370e6c2704bed97c22fb2379c4f30de51cf62c1873c827b035c09e4c2b8be6508a5fec5591c352fce18393b497ab12a48e14bcb894a46ba5e1c21b1fe52eb63308ec49737131c1274b9384ae41a25aac067226929762798b5491d300cc47448fd8c0623f2517c65d2751165e32c8596898305ac260481d80be20720a6c1990299286e2ef91c093cf0b14a9149b98bb646ea4c8c5df28092606254940a920703148cf48ff824634d247ec5eb17a923de161945c91b312a4a0b48cf808641b2447c23f111d212605f93328527066c149433b86760d1c31e48198b9e4dda3fac4790fe7197426f47ed8212041c27a47e9894611bc6a8479b896647ba3c6c213247e13c428b478ba19e4d023c4c5ef08de1284aae905c8eff4e14a1c90e68efb17744d3476f88f211323aec49f0272529a39ec4a723bd1cee2ed93a28e2b17947a2413d880a04f2388c1a120021c2e86b952c8e13129c22c450f83ae143c8d14445820a1112192c3250b4a4f6237bc1e903d62b72379c59f232a15fc36cc58d0da11b4e2ff82eb1b960bba35fc57d0aee0a5614a85ac8d7705b41a681bc8d73018c84f45438a86233c6e746b7814602841b385ac8d5303540e0469fa84247d234ec2ed05de0a5c48046999e3a3ac40928d588c4311e431046958bbe4742349c5db21a519fe26994728cd707b4333c5e10eda18bc3a886e51d9a14122fac4e90b624a342bc45c3a4f2473a2d4c4692681167618886468b3713ac2fa85c28b330afc99b45978bfa16a432642ffa0f21e4c374873129ae0bfa2a1c06f119e3a941228eb88a6702848b8452d816648ca295c177007a05d2294c043007e05e20dfc09b014a06fa281c7670b6e140a261c58d27dd1306067803d01090fe626b874109090ec62be826f08124b121d1cbe117f90e662c592e2872300b411c829526d50d760f68289059d0c6e23791b885cf13ec0e342e585ca0b9c69682171e350b9e11082151a510b967878d2704363c3216ec74d0dba4aac28242b783da0afc85642ab8b6e4052153c30902e90a2693f8506849f2f0c95a8bde8297052c07f81031291052e4c280fd1571051e9b1814708e611d45c94091812237dc6f2823d1bdd05264d980fd15cd051e9b18bcb26c611c45cd402b8296094c0a5814702924a6c23f85e700da0ba402a82492a8a0dac1c5802b2a52093a126cb790b062f8a104c4af1791052e0a5816104120c1c1ad820506b218cc0b380e702924a6c23f81090499052e073814a84ff2f7ca448bea849b0ba414583072a8a09fc15a809f049909fe02a8849041e4fd2015c14702924a6c059819304fe0d6c015814b258a3d6a13fc307029600ae01583d5070611fa0a3c661028e064c80f84e4828f0824aa282e9028e0b141768601049d09ae183817a849b093c300920f05d905261749545049a0bb430085ff0292064c1274253aa9e094c704812f1a11094e094812319e1093e9209083005200ac109951b016a48620a4d54505d20d64145814924820c1c1ad863300623d5a126c06d05d201541629083029602cc0c9830704120d6c32f836b2a1a0f541c8847f040909262e785d705d908cea8d857884173b7c6d481211d150826330830723a905260a58149005202c4109409780aa025a102c8b311b1080e2c38071095609320ffc249201a0b220fdc0c92125071e1e69176834b5244a458bac8313164ca8741838baa1734175413d8536489a06fc30706b902460488fb104823daa048c245047e3d7202cc04127e900c62d684090af9002e00280d104a2488a004c45d1d01001e2c59194800b07fc6d58cd9268e001c06a8db7000a09e46dd82771ad500160028d5b027900160028db317e60022002c031000a36c40e39181000a36c466c80370062060a002c007013a016400290990016018c0328db51d3636fa005c00703fe36ac05c92bf1b890016018800703fe36ac66c81251b5e485c0058679040633640028c5e801733640ff8dab0062001c05c804b214a002c29687488017002c101403183fe36ac0038cd9043636dc06a9346801336ec0188db301be01640318db503b201946df8007013a13246d88009000607fc6d58cd9012236dc90d81890cf2))) (q (q (ReplayFast.packedGroup 6 0x400f814f0216027402a869b010a164c8208c0f042e311234dc58d00020c1402a8053208209c42e585c521f114fe2f2853e840b0814341c187004200548cb800103fa14fe2c89040840b053c67f80550002014c00f801505d20d140859308830f02b404e82b5029e007c00a8021107a07dc085818701fa06020c3c83d03d220420c0c0551c6e33ac10d8e3a8233390c67782171c7502be000801500a6094c00f80af0409038e23e9070815f06dc085404988ce23ba000c001015e43746d98048815752f472d404980921fdc0558d4d118a4bc46bd40ab81561fdc10d92f11c0102ae02487f7015a015498d8f5521b623147c740498fee02b446a8db321b60124700821b04423fb2024c0ad11aa1fdc6d990db00aa014c0248d0700af341410a8d02809302b446a87f7015636cc70590db013a06e40b58161029e222c02a804900ae355c68e8cdd1fda0a8c14f8061030e453c3418d650e91015e05688d50fee02ac6d98e0b21b602740dc816b02c2015c68d82151aea348422a80e3030e015c6ba87f7023214fc34d86a11a9224cc387922f1b0215cc3ec81811ad1346e05688d50fee02ac6d98e0b21b602740dc81611116015c6a38d411a361154151829f00c2061c07190b107f6353a705c7f7015a014c98a8e1721b6382c10a931e9c2f04bc09482171c05381e09781291c0d382e02988dc9b67008400a81fd015e382c00048d5815e000402980211c36385c6d988d49c374bc43fb805500a6386617288a10262049c08b82151a09385e8d18e0b8ac60bda704cd2d1d2604a47974e018fee015470081291ed2085c7c74e0180aa014c7538df7842e3aba6f1c7d91bc604a42a1482191ca11e42e7844c8fd3208478c8d39042e3c9a057c7f7015a027402a82b90fbe4b64000809d015e015c17b8d190bf60efc22f87e89b0712041ea4d6580ae01546b283fb1ab935ae21384409a3f16446ea48d580a6235c680812319d1231602a8221042a358a459c5650fbd228e3129554913b11a43c5486d89d60d72414c3090102164c1384819861216449ee47e9870a108a369c65929591aae2c187e889b7160c275903880031aac44580ab00ae014c00f80150da610e408882532612136c0008843118a040c7048e6308ba39aa000c053002a007c21c811104a6118402a881902064f1c72284a7000120660298015003e10e40889309033e015441446d391160154029801f002a206436981112612067c44e88a28da72064a7f888b10da014c12980f91166015402986d3105320a444ec2e920020c348e246d380aa007c44e82cb057a1b4a44ec05500a61b7437d8d1e903353fc35588af103221b623b80129033179c44586ab27c602ac04e805500a6081412988b3038206e40b6816122aa16041748819061a0e0c249886d113a235431394e49a3f46fc1744cf18896542a3f0ccf11ed91aaea7f902b0d5611f43f04d1988fa004a67fc05525c933c62928f7695a70e642e991d295a308846b14ac988da473a55fc045293129d67af86171ed126464c882cb0b7617049e148cf8bce542422488ce89e313c40e88516943729d456949798c6a05d24b6cad1157e2b22013c0272a4d251e2328bba87fb2a0c1508b5c87430ff41d0468b85422a021f6c3ed07b6103c345807690e711542298fc290af10ac59f46c381961b0a2d5c6590b551a9e2ec864b886a10cc017459b874a192c017453792d625e44b68ddf143504ee353813a88232d5ca708b5a87870fcc209434781d63ba218cc4ef1ad61afa09ec659128a138c09e84de859b17840f682cd0b3500fe01f81fc85e3128ca2542938c46189c599427d97e22f342598c028397112c0874181839609f4118417f82fe34640c08cfe8507163427d82370af109ce0948f4a81ef04a479140ef85e2360a006cd1f12ee12945c04003886a03da000c00d1cd6399c0018000801701848614003875a002c72b80d519e2031c1f8804f189239a4265840f05261c7438c8e3d0cfa03bc139913b11d2000c0028749219209744a38283050a4d347308e6f068e45d2139ccf1043e0ebc73640ef82fa063c0c58e0919c2387a005ccf1018e09dc00585370e39002e1f884108003399c1f88e6319e2031c000800b1cae09dc42b80ee8017031c1f880d504e6103c26383c3063242fc0058f43230a3982005c06300be002c72843c3898e0354027845d096a12b4704910b032a461c06e80ed0376398470f814f050601848514273809e1c7438d8719217e1c4c18c845d1c12442c01180ed1c3e01840c5874904e60a146ee8e6f08120f0c73243198742147c077c3bb1cd9000667880c707e239a422884cb0002103c89d871d043642fc72b922f063239bc7328253051e01b42048ddc801b39ac73383f11c564e6c065840f0e3a1c6c33e87130d0a003413e82851ca239bc0778e630ae639941b283c4852700dc10b913a81df0a1473782831cc209dc72b827d1ca2015c2058cf101de387c149922101a238f4002821711d103be678827d1ca201ac1418e6104ee395c1398e2b01de45f40688ed7000903be6788e2b024a3822006ce67273639ac1f88e2b0196103c38c871d217e061402780ef0e9239940068df71cde3b947318e011cda21cc6784e01876a33c40988e689bef018c2b98e5081df0fb406580ef224d206e0cd881a957f2b6c25d8abe9bdf) (ReplayFast.packedGroup 6 0x2242775c5ff06561942774c46d08e62e52772c31127ed3b8e1be8d188e67160c3994edf89562d926f7cdef17b93b5e2538ba69dab06b418381410a56021c43e4ecd8942129c4f84ec5893a25fa757cf85041e36da74dc5e7085a176256dcaaf09462b6a6dbc5e710a234726aac329016d33768198e1095931c9466e47ed8ba61fb422647a39d9604946c4403f84d200fc1364725808a113227fc5eb093212bc8264487a79211b45584411890e180c20891f70ab2283480087730dba1dc423687690e4a280423b84ff13c50bfe25d82fe8f1712ec96b4769a56a53aa27fc5db250a1da427f4725884e040c9a087730e46110227fd0cb09fe5582208c603082222da280c4990f15104624385590c06286450684110e4a28048fb85591a2228ac4f1862308d215642e185012a860e0c4f94411890e156450c84690c06054c208900103561de43a3879f14261e8c7578a008f47121c2ac8a190e4b180c2348e9523ed1c4631392908b2f11d42368bc88aa710ac2a944878c0622dc388848724be300a2a9c49f1aa9121e5e685970aa611b44d4872517c6127c21584bb15921dcc398848702722c9a392c60113522b7439280fd0f462ec2388cbcd0c02165c4d4855316ae40040d0877b0e020cd418689450b2e2f344d48b5718061c4459347258bce11dc8f1886901ce1c94a8445aba19647ec87245978c06165c45b413d8cb204f22cbc1530aa636dc2d58597035e18047524db7979a17bc2a98db715ba3a6c34d8bb09b6f287c800877b0e0211b45ab8c03164e2b746db85c29d73014c4f04ea5aaa6251419584208e570f4424845538aa62fc232ac20f1f09154e56e8a1f0aa6054c5e685ef08d216a459387730ee21de431382bf250a1b743958747059251ec1118a790caa2d5c0298bb10bce3a9413e8eaf17c610aca63879e9d5f179c216838b06fa3ab62798d1c9d4b203c8218b870b02550a32ac5a90ef61c043b89003164e16741998c03061a195274dc053164d3a56250942e9d1f128c2508b649d1b0c448024321864202da745c4b308d24d4a73bc1e3285907ee13d81fa9cdf126c21494cd20d539a61e985769ccb02040bb405388e6014a731c4af2651398609b936e81bf19840db80de9ca308b42fa45a3894e1cea2d0c5a10b4602da203c5a12592101c8ca4e4384da40d401f4e338bba495a70fc1ab0efd386e07e8dc29c2f179c80c478b88d21e2a3b4c4250ed105760ae848a9c270afc99e413d827a1932705c659085a478c8c6849282b322ec0ac92b88cab17f42cf86549a4f478c2268431015d045e08b8d271e2a04a47474d27822e349a701d19106b5380619193e8815f02bc0bc4db383c6360607c8d649ae71d646dc45ab865216aa6b4c5f7027a501a3d2c3cd0f4935968fc941910511bce18486f29ab7453413447f1a3ae1fc26abc19b290119d696886750b51233e2f786928003000446746a780021a9a2cdc0010b35192e000864a827b000409e4d4f8002356a66cc00119b11fb600087ec864b00041924d4980024aca27ac00109e934be00090b480b3000402c4d21800234ba264c0010991026600080989a3b0004a944d1b8002555a22bc00108ad34660009510882f000420b4cff80025432677c001256d1056000841499bb00048a34c5980024fe246ac00127e92316000929c915f0004953488b800248a2437c001235106be00081ae816f000405b442180021082017c001005d21460008ffc90874e5c9c5478b895a1e2a41ec727087d1f960d080fd0fc920468c58494901f164c82147f7866608b414e929e8b6749142d991b48fa3164c9f746ab894e1aac2d885b30ea64d7a39ec73d27391f2e67c927f27091ee6279954c8d230c1c34847a98b16384a3d2c58b1b7d1bce2c9808104dd1b066988a5d20421bca350d51d21f51a261e6886f092914f6000864b0cd200ba26cc5d30b9a12442b79206845f17640e4c0010a79061e0008e1d027a481a0c0c59f2559044683784d8815f54ec0bd40ad8706043a01dc03b048207240398689045d027606a939e802b083ca7140139ae60472000c01500020bd404e80af0025027668c8014810b3f4c7ce85251fc9005600a87f680ab198418386c080a7040c9424021842a305a00fc58d0af10056009805500420054042805303ee02b404e82b50fbe007c08888430fa2040c40788ae8223007c02a8021002a07dc056809d056a1f7c2a881110f4a1ea43dc8d6707121f2a088c0f900aa008400a81f7015a027415a87df0aa200043308307036e037c0ba82e5107a1a841868137025a11dc42890551071007e02a8021002a07dc056809d056a1f7c00f8187101e04440c0883c901f00040db866108ee08161dc84e68303015400081b705ca0c1c330809d002a54d40c081751022021c407858f2ac9061e010801503ee007c3d2810b0f5207a40c040538002061c330805500a608142c690410b96171499782f306820cfc172881180aa014c411870f18b2086c608470f824a047c60746a180aa0b9402988a1022e384410a93148d3711dc5d6420580020c1400a8021232e4c4a0c3c0010cc2061c10283050d07163431e4205815a027402a801500420ad40fb92e4830f015402985cb0b8a0bba042c187040a00043418015003e053c08580530d3602140c08e0319d60d440928e228d3703f441e4085802a)) (q (ReplayFast.packedGroup 6 0x2e9e2768f14968f2e9ca5c849b17b91f8e93187e2933f2f7424f899e9473129c5c84a339466128451c4941927a12744a04a91951612845484961893625822fec5fd0ba2176242bcb4710ad3f960d08b509fbb0a845354f61905202743794ec58b9e2512518c8d5031126ee4dd882703d628c24a1c1a1128525be762896e96a325940d589a2911f3d840d093f316a11aae23786aa878703341e1481b8176223a155c5af055517462e8881a9f8719848294e9588923a5200ac4f700293bae32c8eea9f6312849ef46a5894247221d8c3b10af1140e2ee85028ab3188c35242b78ab20ada1fcc49907f10c6e250831a8d1b09ec346478d85161e32155c6290555357e0648d5e9eef189c93d4f758b1251620dac58d03693d962c294be9ec3258c0d5899e928706ac4a14aa7893e2a9a7aec47308da2c127acd46128ad206e2eb881b09253d361b78f4b808a0e5a7a1c1af02e9212602f88489db7048476d4f37893212944ca4f2f88c2139c0a34ba7a9722e9a59ec47f1fc5215e42b8b3c9e4f128450a4f158bfa1a9a6efc6330c6a09a25bbcbc909462dba3aec42b09761d72590cb7709562c822abcbd30aae283248ec8ef123914de6ef85370956127c5b04ec5893225c2551c49f13dd24fe551893f094e24f2551c4a909562a8a29bc62b1bbe3b1429b443f820a10fa76fc9250aae26ba76bc4ab13513b562368ac29d4b28642348a0c9d1f3a3c4c284a517553a3e25084a9134537be56b846f15712e7e89e884a95cb2b945b384ab13092dae9f88dee962f0efc1d28396928f251c58b4b65a87a2d9424e8b9e92e725cc5b54bc79d1e3b5c5be4b6b9dbe260a4c4cb8b094e2ed24bdcb6b1312129c4bd4b6b895212ac5b5495d92ba12a4253895a85e30bc44f884a5123125ce25484a712e527e65e384a913f1268625589a09037206c4a24b77932a12744b94b21893e2dda57fcb2109462bfa2d9ca5d0b652e5e9ab8acc95cb12a4253897694bb16e421e483da0f6041441e86e28ceb19d4001491387023462430c5e50a223c52208c3090e29100e430864c85c707348b185a507a9055e9208b96821b5424086400382ae17fc20885e50c06054c2a88ae503c63c9c186832306523cbc171800328fe3b542018f372a7e54bc4dc84ef05ee279a201c5ff030e3a94230921c80073cbc0ab8f2706462b9420885e50c0613b400184028b37310416744038bfe054c84281f719fe074417b8da685c7100c208891302ae3c9c7978ae5000715442c884ed2a7e17fc2f281531b7e34c452e84c90b360b8c1709509070a000c360491382ae3ffc7978ae503c617fc20885e503ee40d42128f4328fe244c7fd843d1e8b28042ab8bb69e872b9479781f703a2055c2a88a5c9e7f4d045614f2782ae17fc4a28f269e6f469c84281f7086e40d2793cf2708053cbe0238ae49e4f104457281570bfe179430181530aa2011c92f82f71e4e54fc79792031a423cc607882ec9e5f10440a98cd89e4f07dc879820f05d53c8e92f82f69dab27a42ab8b589d9b07a45304e8d952a2ba47468aa08cef128c33b8c2a99bb198480c4a07940e525c5d54a07894252720abc1570ceb0e2420845c380620732278d357140e27bc253804882af055c2ab84f1176e301c2f5855715c6014c59644f18822162420886750822154497b84ed03c613c45dd8b9908da170c58644f1a9d61544239810309e119d655c8ae915860e143848aaa89e3514428b415782ae337447e8ae503c628044ea8411070a41743b986dd0e460b242e08f3f19ba19d20abccdd0822055c2c083850ce9055e57284110bca15440ab86031d9a0bdc3309041008e18040fb84f125ba0eac1d684de84a7542407882529d9b2b94208804702a63b3446281f708223b540a9837f19fe13b430081570bca3474a8480f105da094c0cb84dd0c7a4104184951f03713b56208837f02a6104427686010bca3474a8480f126113b360a9837f008e33fc27686010bca15442788da69d2b03aca854cdd940211945064bc793da12ac48d49f9894e246233ac9d513e628ac50084a72801055e208838902ae100e4fc8403143227545008675141924868da934912412e5e109828b04d1289e2f68a2692270d0c2ab8bb709422fda201c55715c62edc74a8bf6868728642508a008683028405a842282af10441c484110bca13b42018153071a0dfc67f8fff0c0611fc2a88b970c02369c68e82f702ae54fc6a786a701e20bcc1a08cdc82af104427686010bca3ffc301847f02a60e341bf8cff1b4e0bdc2a893790b120efc1d38d1d070a51648d383d5091e542c1a583431c5a04740ca809f1daa48f40ab891302960bea5cbc4110806180c23f8551077e225c1c2860109da17941c6815306fe33fc10786a72042405a35bc3810d6d2b96208855126f10d0e19c83428f3b3b3450046b789da0e546db4403882218042f2860302a61544201879d2a7e0e146a78389075633641db842326ea4b7406b86b701d603c40a38e108f3b10442c4879c8807100c20293748f3b18042a892f707560e343ce92dc8467490411949b982a62312490c9b90b6a17b437282c915c9244e48e8921123619d448949f9978e27e42348b96978f11bc2328bc70aae282278dc21303052ea6109951b23e52e5e5d4855713f927e65cb855713f13c663138b0e9e2b111c2ec4f0d8516) (q (ReplayFast.packedGroup 6 0xc8e2c48dbb211e0c8c92f8b6309de4de42c4867519da02d47c79241212e4164192935b144d0c8e044830726f216246dd83bb211e13bc7c986750bca18f432d88fd064642a4192c79d0b4d0c8e1c688c505c7192ca824089871a0dfc2c48dbb09de0224191951d07ee44c415a809f021e0b8c92f8cec85c73e4c67f84ef0b1217941718029023a4c22171c2e30d4d0c8e044838d1f260dfc67f85891b7613bc2f283230b660cf4192891b005227bc2ff8dd693df162427793791b760e347c9837f19fe02242d98323067a0c9448d83bb1e6d246e11993cd16d116ce04493790b120eec84785e5064a18f432d89ee864b423ca09838d1f260dfc67f93790b1236ec1dd84ef0cea1794192802904661a9c56885e90b4f416482a43259f264de42c48dbb0776231492f8f36864702249bc85891b760eec2778359063e0c8c79b8ec8811316242f2834b01110b8e2ff8ec8811302241c68f9306fe33fc27785e5123617fc32982e30bb2169c6ba40898b1217940448355069a18f2044cf930b6623140449379077216246dd83bb01b63cdc2ff83249e6f13bc2c48675216116ce2f28f9309de0dfc1c68cff0b1236ec9bc8675005208cc3538f370bfe16ca858c5b321532b443688fb9841a3e3a4f7c6751f7227bc305508f871253b41c485890bca410484783231b91423e84785890bca337433093790cea16cc1dd8205069e3ee2847c66126f2423c1a6820587760812847c5890bca423a48dc58926f236ec277867519da02d47c786d1212e246a4ecc73b13b1272e4e8831b1395429e251873a974b286425189f2972f1dcc3918b9693df27bc82c87730e461dd42ed8ba492270e5448950a3a12a2b344518aaaa13f2c3476288ef162542761dc83bb09bd426e58d93571619425e67683bb22622b425cbcb971571425651d85871555401608292a9278a18127dccf711b1608847dc4a0591de40124e7cf711f3a3f6c0f88d8a8b67182c3b9872320b216ca48dc60b0ee61c8c48d8a0126ae11144e7491b923e4d5c48d45b393f216cc5025005a00a2dba6e8c3cd07321afc80884051ba1297652e8758a00b41f42c390049ab749041068d5aa12708dc0da407980f201fc2d08e68877b2eb41de938c89e313c450045c389de4de42c483bb05662b449208233041a170a48bc4ab122d423e330863c8e7b11cc39e508988d651c283cd079149135d6a508238995b17fc65643b1846e0ec24e0d4bb14ed26f64e084a113791a2e3458a2899cb189c586409180d60242505c5ef0bda282a048c15300ce0242336c09b014e19b21a4c06b00ce026c0538ce4812302443ef83489abb167c0e64d559f26421a4a2c32b1aa90ca61948944995b0cac08d82f2992f0d048bf49c588fe0efa493c92713ea01c44e24c279ea2357410a8d74973b32b4613821b192d1a2e3458b5a8a5314a45ce50878b4e169405b49ef93de530a83ecb670b0e298283cc5871601418e8318a1ea0ef08b41e091628bfb10b426c85fca0eb07ac79d506f8b062d9a836c583160141a60d38500a0c7160c4f950599386161c4f949ef8932128c4f750558c0a46e43b986270b721c8c21e89dc9e6f0eec5684d2d9a5a2a024cfcf37133d414e2cf858d1cd1405680a8bf0a09b105c1f44b699d9202d4676498794c62da40388986a0974bd49824e93832e1942714c3bb23c534b62c38b8e9047208c7148d2d02423a4a812cbf10b062e0271cc7ff1c71375e1b78dd691e723cc8124e698af601ac0e48e69005d41162d88f3a94ab2954254849b133140f609c848aa0772c9c2c28a489d8b2c042538b0c8d13474c3448ec4a0732c942508b0ca063162c8aa5029a9465312813ca510b0a2d5a25bc7d7096e4d4a088c1ab022140965c5858714f92e963b385b317493a762ee8e9ca03f1654569501b9ce202da803c4f324221b442a347d9a9da53ba2a1c54302421f625f0cbe11501217e42f900719f540562c28a76a01b161449a44f9a01a30021e5c76d248a1d44951439189f20e441e550118142028c2d64ba58c4618945d2500d8b062e3a7c8cf9104d1266e4cd8ba3093e261a805c65d0c392dd62528b749e7717749fe4edb970211bc5b34be5a1da2f92764c2391f1d0f2e1e5917686af0d5c43e4e899b1e3cec0928ed097db189c5954a5994b229e42c38b8697c3161460043a397c20e8c5f684ad17b5368e2c58f8e81df03bc7644d099d123b6c6d1485f9a1204ac42f4ceda5861afa675cceb042a33b2803d5631a293f5e7ce81291d610d7e726835f017637ea28ed0070a3a147c7eb50079f2e146c7d14f8f806215e27aac3cf0aed0fde06a83f68af715e42bd806d03913ad67a493391b452b4656893271a9a086c7b44ad19f1e2b447aa410d808a0432055ceb5043602aa75ace4902423ad2802c8ef14d53ff605080b1037528169ad8a0484ff3ff413f499b8952126c4cd427f97922fec25d827e9ffb5224a60827e9ff7035c2114aa78d8a08aa52acba1093e26120c3c5ff030d264e251849d0956264a496c92d0956295252bc46d17a125064a084ab154d24be52b84ab093a24ba52bc92b093e295a7f9c5ff240d25c624f849d12e113d690284f51a3930b6a9c8c2d20d53fb62c1873a8a07181c3b987750e9a140a2dec06b00ce4952221c5bd08851a9621386a492c312a44b04f1589461a4a29bc62d0a6d) (ReplayFast.packedGroup 6 0x1204810453d845a0bf2281c5db0a0616c42d7925689ff094456e44df935a295c70d8b2a896f24b425384a912550fde6e085af0b764cf21e7c10310850ed621686688737264c4b743198b120c621a5c4f30f510cee24c8970804f01a4013415d893e0572193c4a910790c6e70e853c863302d418c43158be61e6a170c0e707350b761618cd88057497c01542518b062aaa0d4cd671385053651d81eb055501562cf86d2805719d402a802b029a022c6898a2a81bf344c4fb408b8b062e4202ac02b0112300a015c14d011200ac1fb8055214e0cec4f94055829a00ac02a8b2517fa2862015c089170e0b74251825101be015486687790e8e1dcc39886dd029a022c1828089164e41ac39d80f908ea00ac5f191e709fe067c1ec8175026e1222015d0cd0ef21d1c23a84b701f223b4478858d1baa1eb411d832f04fa38a499a93a709ae0c5418b8595035204ac01590af1afd0b7602a808917e1037e02a85eb0c46053404480df07ee0b74170831b07690b7604483f70bd6188c78a8623219a1dcc1938fed1f4a27f206fc05501122f1c5d884591799015604588f3011205341a583f704a217ac045805505c2037c02989da81bf43343b981ed05b901565a585c90b1a2fcc86687750ee6188c1938055055a137c1e740559696163486687730dd20c1406f8269061a0154116915f13b90d665c3873b094e2ec21a5c251029a022c044858d16962fcc2e48359055a137c5b2834a89bf49dc395901a86b32d2c2c690cd0ee61ba418280df04d20c3402a822d06b10f3e2ed8d13114627ea1dacafd17fa27c2193c4a7076909460a6808904a20c9c1e783f78b060cec8314327a8921cec81284750bd636a419389a8879f1cec26f82f0877b504c2c18edb12ee40145b34359a2be2782128c08b11e60534044835904a2052c7d543b58b06510a1acc08912e60d2ea4a8bb086772ff45804251a0c60942170caf917fa27b2128cd1313f21cea0a6c14d15d107269d68692829b022430191f71556022c2c683bd0f3a22a4044891b1baa1eb4170802b0b2a2b5c7458ac28057179c2c6833b069e0d2c1568305050600ac12885791c4a3c6a015c17702f6039c08481c91cd215dc0a6802a85c316346ea87ad0b062fcc182826904e208d411b807f10a20b842ca8573274e12444b642e1a14e21442f3860313a20fdc28c84f31b6e18048ca83b50bb20f3c16982e1016e06b41ac43f7a48222ca1dacad50c0213cc2a78547232a0ed462c43bd81161e7455588f30bd61cf202ac05501be0b5c1de83f6915322a455594451fd9246e56b86ab157122a645488f38bce2d2a454c93f1fda2aaa39ec73d15711e760448adc811702243ce808b115223cc33a8d671a26271a155c2ab208a1a4a454cae901171e7404488a914b219d448789c3219a1dcc3a6808a91531e744ea8a3b0cea43343b9874d11511e760448c03011229e456e80890cea43343b986dd143e1adea928b2685bb040c16e45c39f4a24fa26fc73b1a2651121fbcc8b1932085c614435791ee1ada044c08903e3157c9bc40898712170c301808909be19d41ab83f7061207c417b8b3c8b4f07a47af43f78712137c7ff86750c161dcc39184df0b4e281c2ed90d107ee33922e1c4df1ffd16ce73681211da107c62c8823b09fa0eec1dc82f71ee2362c7ed81f11f3a055e6ad815687db03041f644df89be11149bc44df8712137a1e8c3d1238d137ea76860306ae4de404484fd09be08ec84983bb07720bdc5d489ce89bf02249bc86030cea182c3b984c70b66137c83e9495212916ce1dd83b9075e0bdc2e18fd31ee23f6c6c583ef006e44ec2538a0089bf176c26f935b1e321d622d3c62d140a41f21abc38906ad13c65808aab185a25da26fc5db07ee1dcc30285af29250fde3918a5c86af0fdc1ab8b9909e211a42308bab26f219641dc84de89e30fdc5cc85ef130a2ae41938b0c87ef0d5c33a937907ee5044222c65921390fde1fb8465088a1dcc30385ed17a50fde30587730dba1c8c47783f686af0d5c47e86750112181c3bd87010ee61ba436e8bbb1686261455c8c2d16190d5e1ab867508ca23f43038773088b1b741fbcac3162641ec4c7435786ae022447e86750c0e1dcc39186e917762d0c84f898515721c2ca9c8151279d0d5e47e86750112181c3b9872306ae2b94477435791fa181c3b9835717b22b9439186e9088a0fdc21e8137084a124a1abc95d06ad0fde21e88ef0b8254dc1fb4445a6ae23bc55e900513150fde4a9900515190d5e54e900512bd0cf605a9080864b083c17943238032042405742e394722eea044c389211e3ffc2778f930b1236ec1c6837f19fe0224182832317e60b8c19e83b1118a08cc1928653195a421a192c2e30112162418284ef26f236ec191833d1f2617941d88233118a0eec33a88fd0c0a0c943b98b970e46546416f83511c2203e445d909a867b1624277951d060a3e4c2f2871520863e3c11b8251118a050c1ab42e381120c8c182838d1f264de42c48dbb077619d413482372482231456882e314160c9630287730e4613c2171cf9305c50c8e0448305071a4de42c48dbb0776423c33a85e51f22490482188fd06462b441a59518864718143b987232826275450084451239022619193790b1244c404483071b760eec84786750bca18f41a5865b11fa408c1928f572a31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc0918d0a925305ec494817892a71aa405890da929f0bec4a78953024604bc683821d1a09254e0558d63043a35ea4a7cd09024604bc68a471786ee0f52146c28d0e2d20b66138f629047208c42f82fb105a089c10e811f1a0925367178d3302423a624a0c5fb201524fe20285ac927b3e5c1fd8f9e8f0b19d43c249398aba186a49bca1f054229e2498c461175a051a04ec26f013a09c2497c47b20e124b6a97951b0e2d24ae2b1929a8c9f3544327492983261aa248ec5e31239247e79885d8923b195c3e0491b89b21744353443f895210fa48cc3cd1ee9210e2fd8842922f163c2778dd0922b162466e491189de3e3a47ac5f123e123c621685e7008e51e2476c4ef0731233e846923505321c5a459d4fb12d922a64548212913b26b444e8ae091535284480489d820a2ed23ccc5df0bc22ad2399c5dd0e65191e3cc86468e8343bc3a0879e91332fe443ec4a1177121265318105126d210e32e9388907b07b455947ff8ffe27f424d8a108fff1264a6a407d80fa036a3e6c4b30be6188c9ff91b1134d1edea698ad68f5b2d4c2508b42879717741e547a9854228ea3d3c4fd14361284a6e89bd03da28ca3cec79d2156270a3cec1eb03de27523cdc5d705860b14392844d1dc6042a3b2c5851385001600287ff048a393a3a9c62327fd1cf637887f08dab18cc31d83608da7540ca4346bf97f2128c5c746898142162c344807b079a413226dc5dd094e136a339c7251dc514262c281ef1e750f2e1e585b70b721d4c284467195b24cc455d439b93260e6a337c8f51ef90e6e1cd833b16e919a66f68a1c8a9f2d342a7466589fa26ea191c07f0645193e19682488bfb01ac6d845c38c6a51f2281c6dd0dd210ea0bbc081061247e428181768b6343c4474454f967e12645a0431ba9f60c6a1f1c3e319b913c62c983070cb6407404091f910fa039c27891d32741140e073950a89e34edc32841418b160f341cc81410b421afa0a0c3cd0282125226fd433157112de07294b2896b00b49dc44b189662b0a21dd06b293e20e21fbc1f900550ef62c29074876b25242548ab8861f407c3b242f18b0a28ea0c2c1850932127c4d1418597be12944cc40df8112037c5c3808901be3b5c04480df0cea061417883b50bde1a4c313830f15250ed633a8ac1061f03f41fb42f18cea26342f786930c4e255a0c2c08901be19d40c289a905e217bc30387730dba554459342f181be02245e642c197a217bc26f42ab8ee61dec36e86e90e0230b2151c6031dd2193a0fdc62317d9056632c814d9dd617fc843864c81bf053406f81590cea07ec68982f10a0507ee54494451552189c9778aa482b3053406f818512ee0534015808916760564812824d20d22dba0acc62d029a056433a80891b52409444c8b6f034e17bc2d48469113a4eec3b98de5257212d425886af03da0c3c9b78849026e2f2a0c2c08909fd037e0a68159030a07ec33a82a31a26246406f85ff0cca2a8c28140df829a05640c281fb01be0a8e33a8a89155e189c2ff8665154a250446741fb811225dc27f86750546181c3b986dd03f50a8e95a8b9083f755446d441858cea05340fd8675005624f46b3818483f743343bd87010ee61ba436e802b09e22a6c57581c981fa4f3a0acc159282619d428181590cea02241de84fe82b3053433a802b039224fc4ae8d67096e16340fd897b0546127c2548b6115f237240c3830d08c20562151c62d1fe6167c397897483f743343bd87010ee61ba436e81fb095230b457c41fba19a1dc480185eb0c56176c4a7896b057e4f3c151843b0cdd07260a68089039219d4281867512ee13fc5b38b0117224ad40828e1283cf04149b441c98cea43343bd87010ee61ba436e873b0b0a0534015818509e22cd454d93d715d50616866877b0e021dcc36e895b129e24f4872952d27a22ff486580c90da905362c181c91a2605342d884ab093a27e417885ff0cca247a0a6c1c90cea160c33487cd03ce344c0a6823b0b6212ac24e84a7030a07ec39783b50556511c16089a0876b26744cb82c1a7a20c4411687850b2a3892155c5831a2607ec39785e7095619d4931842d076a11dc103872501f24f3c75689b085474f441888e5083f712ac48a418592f625443db87bb0bd64f441888daf0ce609d411893350f0a032449983ff030a1a3a0e4c14d047619a433a81fb039216c415585c28393160c369873d039212ac4a087ab0f4e253421690cd062236bc3b9877b266a1e14374870107fe0614872849305460a7c09b868f2a6e477449982c104610726313873b039107ee0a686690cea07ec39e85b1055751144a084771c1507ee11d85830cea1b4c15584ab0f561e9c4a690cd062236bc3bd93350f0a1c041ff818503f64392155c5830cea27620a6c5830cea153c68982ab0bfe17f40a694451282199626c85d11d3505362c18d13029917f62c185c30a050aae2c18d130f36253451f84ab0555153e2c18675011227546b387cd0cca1e742f3872f0a9e128c255892f126217f4338479d8cea359c2c184b70a05199633a85831ace1994313879d095624423cecd670e76422c349466592521994526479b8b0619944a4473d8b0624fc28146d39272199454c4669805619a42c186751a2624ec54384ab0c4e1a4c2f78a9c8cd300ac33a89170a9d16c62c186750a05153e2c185028a8f) (ReplayFast.packedGroup 6 0x1c643a4800b031e06ca0e3c09b1f2e3e7c0e38f9f1f3201940678f1d01a23e24028834b1f36095c7c382750d85095e02080d106963e6c1a184a104ae4dc42898f74894335649728cd71e9d0d0e1a58f9b07e202e476941c781a23e241a58f9b07e21d6c067805106963e6c1f880b90e3212fc06881c71f1102f67c480d51e3a092c6ac409b9f3e026c6ac80bd1f32071c7c480d50685071e13d827507223e8a05ec34b1f360fc404f84a10e3a1c6c33e868509be3e2406880d51bce3c741ed80bd038d137e13c8f9509be379c1d78d590a9f2f0c47444df819e356478e812b0d32458472244a186963e6c05c840f07b6379c068875b1f11026e1a58f9b1f3e0fc404d8de701a2033c7c484a11ab2012c1a58f9b07e202e438c84bf8016137c34c44a186961d6c7cd409b86963e6c7cf83f10172017c04d8eb1009a063c3a486970e321cfc20783d707b63e648108481097e114c1ccc3ad1f39026e1a58f9b1f3e0fc405c80a30142026c1cc8f1d1bba35647c4804b0942002c26fd1d71de1128601980b90cf2016c1d78bc287db35640198f8906963e6c1f880a107b60fb489d823b047e4b9490f8f8687330eb47ce81311ab10e462b98f868697356406b83439e3a092e04f812b038f1a643788e4483673bc48eb8eb0835b313c31e41a5836e0e0c0bb414183c64de208ac1a520520d0c66f9039035a15440d98a070b1604540a0862d0f5a28cc6fa831103d61bec37c874d0dd2400c2fa85048367281c1e68115028223b48b18595045a1eb41508df506221bec97d86e90b6a0bf20d6d03906860e640a082a1140e08ec48c81ad19be16ac3db41a5834a3a3c5038141047640a40a98551022a0acc1a1839112320f341c381f914720b9c0ec87de834b1edc0d29039068613bc5038115028218b40f495250dc21b3c81481c7045a092c15087ac834b06cc3db8a33034a05020d9c7b7028218b425081ef069616640d9434ba07205040f790cb0dc21b3c50381150f4a0d2c2a787ff045a3d92250ca07168e1e9426f4399822a1eb2115c1e90ee61dec36e822a822b045450341ad828208ec3d38a1b0942263a08ac385022a19d492f8141047618ac3168399035a19a42f589cb1ace4b7c793898e87330e141cc417586aa05d2278c3cd0631137e5f784a1175d0e6608a8a331f4a1eda08ace8f060e0e6408a88988733162c50341b39616128459141ad93be12844ee41a583de18b48fa87550dca432c81c41418fa205040d28a07070a137c5a341419d1e1f4c50389c1070a0f340a181ad03123874569840509e206cc0e38399028113c62e491d2873308dc9df41418b262fcc0a041b38baa173427d85711a421bca0d6c59309e2203c92d81b3035a171c84383988fa3270450387d10fa71f4c503487d82f208b49f047d38fa6293c43e8a4c949f293c52644df8c5a137a52bc60b2026295a527ca4f094218b455c8d13068529363e98bf9149a1eb226fc4df1a261ffa526ca4f0c5a29345488d1313bd29363e989c1149e3a3c526862d15ae344c4e487f694af18b428547f7857e182c45d92950fee1dea527c3851465293633a8898947f41ac36d90bb057e0c243798829045a0a7418193bd026e067c7324a398c96545c0174a0b8cea4cd2281c19f0a051f4e50589c08287050c21a87d294173a3c503891d1d1e0c243d69039147212845fd8a0b15ad28e61848ab914162eea519cbb109422fc2363c1f905663daa115c2cf05421c0436390e7025608aa516c5f90c31289e6aa85ac9443357c8934a1da0f61b6c82b90bb235a41dc8db47f783c61c046c04133826603e483586db0dba42ec37d87f722bd04ce040830923f205e40cf81329423067c21d4a0b8622020450586fb0dba1ba483593db1071282ea9690e5033e0a747328829026e30f24c8c5df1321281620a8387146127f620a818888871c9c22149158bca24523a0c46b0e8127ee2f0924e905b20b45684799893655749a045438bba1e62002c543000a38e200dc01b22f527e604c84e49093212451e48c783f2322c45fc8c713f222fca2d8a3c93f3288445f8a7a93df46f45ea49ed8c5e50d434949398bf224e24f5c1ab2a0d276e250810308e24dcc6dc49d98cae347a1a9c3530b39079e39186dd0952079a4e8c1e30055273e07e81a30d61271e3b989bd83c6389a4ddc675121d24de49b8b56934f15844d343258bae173c19249b194e60a8450949a78b9e23940de84470c3218d469349a38bf60bda4d0c9eb13ca0c44516499d853222441698366904f09dc99f46658cca209c54f81e9149d265e5a881a31fca2d4a4c9c55d1a19263e52f94271569262e033806d07d125ee6c38d8d0906348a4b9c97316d62f423cbc127025234e22fac5bf0a7a17d218cd1630632487a396c463096612842138c2b0e5a1e4c3cb87230e8e52a493649778bc24d0a05fc0bf1bb508ce9208fb9046525d60878e2a92e72dac5f248739f9221cc76384511d8120b6416897312ea085461384551a0925d66a384551a0525ce7a8822104363a8a4b8c19727d123fe9659011276616b246bc12f263a04a4702412d9c22235c4b888ff025a34024b8c8d719ce33a2201ca6105422d0a1b9c373080520b641684551d4e37dc683496f9c322b4212fc25f056525b672a8d6f02423af24b5ca0d12bf3f745a4495d816a44b24adcd9319e6)) (q (ReplayFast.packedGroup 6 0x1c420a2c14507122b720a2cac307062aac0a28ad708d24d043b98a950c4e1cca0a2ced5038a2b340e381eb028a4dba101c311152907ae21685e710820d5a0a2c5db07062aac0e28acd038e02240f58ae90462080c2ca824b00520f442d680b10b123a340a286611c2d092e0e28acd03d6071c57486230706022402381e315560c6c4a48e8d0956248447990948407188c02381e3039a08b40e9831b12922a541018311147623cc550423183d62ba48e787730dd2071456681c70f0a16549b78137039a08b41808a9483d719d40e28acd085a13642498dc90bfe182c09b830d1d362a543b982bd2ad1071e56e81c5159a10b433a81c71542182c3b986e903d62ba426c84931b9217fc09b830d1d3620bc54a41eb8cea07145668383155650342df8a951cc254da0e3c3830bce00ac5a581f8838b0e0c5558625093a071457485eb038e13fc8da41c7838a2ba48e781eb122a071a0f5c1c515d2473c3ba84810706176c0f588f3214507ae4a481c515d22a840d0870b152907161c18aab093a18942f392b5158610ac0f5894901be41748da87730b0213fc39881c522a907ae32c92b509020e0c2ed905d0eea07ac56e8411214507ae1c18aab0bb6094445141c78ee2400c5508ac30f162a520e2d049152a0f0481e41c18ef61c0419a830d280506ce32c8ad7036619646f78ab915ae19d430586a5158506ee3d489d483672b0c32d8aa10356140462a8acc807b00f407381670215063e23d888682fb0c24040887d0de505560629201006e1b2a09ad32b0e1903de6c8821b1f7d03b68c48d9081c30c443c240c181ee34a204dd1f50eaa1b9416485bb0ccd02564e681eb146902360fc808d14f22b7417b809a811b030404a879d011a28ec0708f250ee5038630385ef14d5023604a80c101c21e740fc82b301da2a843d4808c81db02540608d6681c306a44ea40c18cea025204dc2b3126e169c50f409585661a2c0fc88bf011b0bdc7af4083aaba16a203ac329035d01ce2dd9280807318ec3198e030da90066050828f1db100466f78670801f026c78e8d5901da003c1db8f9a801f01d401c809b1e3a003c0418d590032004403a809b1e3a003c04181b900e6023404a8661065e324401c823b26c2098c1308f8925ca0a94250408381363c740ca8eb100ea35647eb81211c8a11dc0874073801e01d401c809b1e3a06c46ac8073003342440418e450032048408e8eb080e73244008809b1e3a00e403a800f036235640638661065e01cc7cb83ef00a2098c9b08f4f04b20984060400f80e63e5c04d8f1d002201d40dd81951d623e7c22e81931de201840cb8f9502fa40fc0de8ffd07de014401c8c911ab2031c0908e450982424473d83d7101e3e2434682791f4643042d690bf001d01d60398f9707de014401c809b1e3a00440a7816b02c6391477880e11ab2048401a8eb1032a01d40e0813503163e7a09ac32f1ab2031c0308c91026a0b1c1a78f951f12428413c8f871c9a20d49728513172504d6020801121920f9c7a7923d05760964060cf8925ca20547c340758072026c78e816b1c8a35640978f9d018e058c778816f00e63e5c1f780510022324426e8f9f0c7a062c02090c907ce0aec04384a11f12096433e8ddb1f0d01ce6ac803901363c740088c9100e63914097839880e713040b5909107ce4d840ca81cb1fad00e601c807500e502f685f83a080eb026c78e916f05d100e66ac813501363c748848e451bce475c778815500e6065408e8023017a00e4008812f1f3a0eec7d0867500ea3e64060851d0a9230143b191870da501d61ed8074826b026c78e91091c8a0eb47ce812f1ab103061478409228901ce04d8f1d1ab203b409a814f1bce35640198f8900e63d3c972914f21e2317a039c135029e379c6ac80331f12030402383bb0a9e19ec342881b00e63e1c11d9100826b356409a8fa107763e747eb812f1c8a039443441359f12379c02f840d01363c740088d5929ea00cc62f81350d020eb4390893d0eb6131c0dd817d032e0d7c13c8f94826b356404d8f1d01db3e747eb812f2212391203ac0c1109e01d205fc6a3026902f61f88f9e813735640cf81311f3a04ac7228699009703946784011813600447cb834b1f363e7c26583988023027c05080a306963e6c7cf84cf1e3a21bc6f38d59006603547c484cb1f3a02f47cc804b07ae00447d192c304f602fc3d083bb178502fe7c4823b048a08fc0388f4f1f0e011c0e993710636144c41a8924809702f47cc809f0142028c1a58f9b099e3c744378de700be356402580d51f120fc405f823f1f0e15cc7d1827b0d1a40bc25c91410e3d02fe04f80a101460d2c7cd84cf1e3a21bc6f38d5907e202e44278776817b0d2c7cd84cf1e3a027c05080a310de379c1f8836506963e6c1ed80b9078a1c0c839409b9f3e026c7cb81c71bce06cc78e80d5017a0fb47cc40bd9ab203547c480bd06963e6c1f880b90022103c38d86850eee08fc1c8401181aa3e246ac805f00a20d2c7cd83f10172028c04f83d70ae63e1c9618275002224cc366868f257e062c7588ce11de1004611f827506d601441189201038a00447a784c9086a092c05f818b031e3bc40768eb0849742fc33e839d0a9e11748c791091d6106ce6ac819f049502f67d181b30179095e24092c28367017c028834b1f360fc405c827b0786) (ReplayFast.packedGroup 6 0x432c59244d99072054483544cf89d61422264c5f929b112fe30c89a3205912e61848682888712a408281ed059e0d7422186e2894b07b40ad44a18b06128c33544738e9a07b478f440da5ca056a1fec4791ad10ec623e94ae83530f54206415b87aa24940d48a19034627541d880f907fa0ec407c81a914321b8c393815b08e628020adc3b101f20f5449281a91432129437186b302b604dc9b78a130272278a152c2a507ab278c0d484b9174a0ec407c89d50c4e0afc25089e920d6417c36d906320b242ec1ea8a2b0a7a06d21eac4bf145212e40d48ba5076203e44ea82bf0c4e286482f905920c627641ea44a193aa189c0d484b9174a0ec407c84bf1452178c32f84a10b0240621eaca010202283204ec633013a3d6a152c9e9124a0a944ea43b187aa12fc51483b1142611ec8f143b187aa12fc51489e30992249450681a914320ec425c8ba513aa178426c8a2b099e27a426ec1ab06a5133e32f830705ea133c3e644d9835228641ea84bf1452278c2648925141a12b41d884b9174a275431385e10cae133c909925f13d1133e2c08dd520b113264ea81a9139e28621d8c46109720f541c49063143e478c50981a9174a278c4ea87fb1eee078c3ce84c9124a0c8c184844d1dc6174c1d844c989720f541c4906303522e944f1862713aa178450c878120ae365c50644bf8972278c25f81a9174a275433a862721a2182c8318773137a022225fc1a91d4912e61c183d5835204541ea8a0088e7416c506415584420552191c309064511162f39040888313dc32a442189da264a1f3c08315cd0f8e0cd920e80f31f8c08a40278b1a01e2011c023004d0ec62c683b087b717945d343438c4a1d72182c6230ced06a64ea81c1124a06a44f482a581fa10820e0c9e3060a1ca437281c114020a9483589d4860b0d0c5148305038228044a08a0d084e118415284408687070450082a50cea11cc506842726890a9608189d483830d0c51485e70ff611dc0e08a13085a0e0c8f1838b0712418c0838a1f0e5e0a945124343860a210a0e0ca0d038228ac25d81a913d20704515846d0f1e278a0e0c65903820d0c9438a0086870c141a18a2913aa4ad403a860914250f5650683e713a907060cf8659060a06a44f48a0d068628a40e09000868711f4815430587aa28041a189d507c628a41828a2b020606a44f489e30562067ca35430580ea284c24d8304868727541ea8a0107b627cc2539059068628321f3d26913c50f8e0d490f487ab0f541edc80103520bda1eac1a913aa0bdc1ea8a1f0f3a1d942fd88e50aa216644f143d58bf6158c47243278cba138a0d4c3d507b628a4193846113aa06a450087690cea18143b986e913c6370c6f280f903c600ac1c7817d07cd0c9e1ed8a290ed228341ea8fc313aa0c9c0d48a010bce11b433a86050ee61d341f1802b03c633742858515143d0f6e8388479140206a44ea43d587b610320d4c327088a0f5451481a9143e24544928ce313c50f561ea89f30d222494254830487ab129c182c3d513c506a619386750352497c1828a2b0b4627ca0d4c67503510c1633a8661060a497c8078a2b23a61cec24d8a12864f18b41938a1f0eca130c4798a29292a2802193c5810bca14fc66e905913c6249492f84b91426246448b838f0aba28345008327145112e64f185e50b0214fc66e9059124a08c41c78a008943417c15f89e2888b188c92f8a2a884324940d0842113c60ac43588a2b00ea284a210ca19081a17ec4f1892503421034158906b14561b7432b8db8881b249451489d501fa19d42068a1908ea22ec4f1440d945210343b990cd0c0e4ad4515440d93aa1b741fed06b13c50fb607e84a528cd0f9e3ce8a1e87b724944228a0113c6275425483d5a4d228321e8c3110be90f0e2ed89ec8743432c0f1830e873319d4866439182721ef48ee435f8e464d5a1abc0b507a90d2e1fe8a2a8687506c2dd87868653399c30b8e7e863707b415088b9154d06e65d58115079d033e605831116b5002673a80091c1d01d603a95531c3a3bac2ff8329084101d62228ff30bfe387406785a500e9061e9cb8440819f061c7f986591dd6497c0dc881101aa033c18d85730ad2446c31e85e501190c6e77588110ba23fcc2ff925f1c3a18e418583770ae6099c26c86891d36176421a8d4f110d061e23e8186861f0e3c04442c78aba28b2152c79b09e909d6a8e914a84b30b5c9f44251804a005c94181f68497011c28b4231827228720f5ca4b150a0c4452941c7842e1f820d9cde1144629f40f48ae0828b12a48024083828a020c0d98def172e3cfa0d9c1b3256a051455c808308e62e5c82e41c58cea181a0d9c14515724f24574814501062e5c8e74181870a0222041c1450366020c5748ab915561c245614083829a06cc04485e51082020c32c818103e607d420885ff12350606041865903024ad40a28ab903662aac2539095152a189ca3f869281072b0c0a28def15ae2ae40d98aab094e020a0d9c385029b07ac56b81c7038a2a845618145157211949a087730e46557c555867510822a541188ae903663bac344814c84630c4418741eb958605143c48ab8838f2b0c0a28ab908ca1e6456641c5828a2ae4561846526821dcc39181c5022a23ba0e2cac3028a2ae42328add26821dcc391955f155619d494c8949034a28ec54a879d14ae))) (q (q (ReplayFast.packedGroup 6 0xc0603281e10ee60c0202ec06503c21dcc0e285ef07320de446485890bca01940f08773038a17b447d84f30bd201746ae8dbf046e157c16e83850496101c1ed871686f301940f0877306f20712180c399060207121bcc5ef10150c062f788c882d302c4a73415f80ca057c1cc830102d2211a180c0650cea057c4468d110c0e17b447d416986f20c04032815f07320184031880310e241840b48dbd03c616446dd88fa86f301940af839906f20f74423437982be22340328d1106f223ea1eec06100c6200c438837383da4182180c06502be19d418085ef11790c06303806483c31ba4032860310d635dc1f3415f90d61dcc3748d77010601920aec1e902b5047e150815a81ff03f41674065823e019418080ff02ba1f0c3e287ab0f7e057c7fc415d898622340ae80ff120e238c8d981a70d661bfc22d415f8e6e1bbc6bb87ae81ff0c0408f80ff02be07843e1849b0f75078624f84a9114d057e02e890707fa057207fc90702ba17dc02e80ff08f204f207fc06100ca03fc35690572176057c18088311aee217207fc11f01fe1f3a0afd1ad091610ac45240ff81fe22b20aec15f023e1f5426188930602236c030806500be2324215815c82bf0fb447181e1120e0f74030806500be018c1b9849f08ba123442c91dd07221bb421286b302be03e43b788ac891b0dcc030806500be46b439b86b517aa20fa22ec06100ca10ac02f815d834205721f6c3dd09860c04030806500be0fb446d8893034e057421588c887db018403281e123661ab482b848906e72344180c373121a0c0403a8b25120e195c2fb83ed0602130c42691b30d5e36e21f6c301023e1eba180c3dd06e6241c18083ed08ba239c8f680f90cb5117603a8ad70ca601d407e8ad687db0c04030805f07da01d456b845d17550fb61b9806100be22d41f686ed0d662f5442343ed86e61952180c37307da018403191b30d5a42ec6bb8301061a0dcc48393e9108d0fb6240811f0986018431587b3103e35dc37686b307d90dce2618373111911764f78d7686e70184031837307ba46cc35690bb23ba21aa1eec11f0f9d0dce483811f0986018402f83730f66220c426881f1aee1bb43598bd510f247b462a80f910ea12ac0af437390d60c4441f811f0fca1f3a0f0c4c31119047e08f8906838311dc771411f8986070408f41df82062eaa0b4c06100c6205c42394f11005047e08f806100c605a4486888d10d6438c2f988c082d3047c471890d0966230208fc11f290605a49f49407272615cc195806100c6207477a886f05b2326a0b4c11f02d215cca034169823e05a42fb85e300be018c9f4940703364d2c6f482d10ade17620b4c6570bc605a431e8569280d047e32b85f7091a178c032806308ba4fa40ef816902ce058c0cd863d07ba0454aa0873d10ca3aec729811f1e51077ea03806500c2018c77b848d27d2413c0e98eed03c2077c3688ef30cae11742f1856b0b3e3c149a686a11dce3be410a8efd06e63c0c26687ee86e723ec32b85f70bc6018403283730c2e3c0428f8f0688bb4fa432b85f700be01940318deb0bc6413c0ef8dff18a237e41b982d91bfa0acc6e9845d1be2257c3f5465b8ca6211a32acd77108d1236246865711c60184031888d121a21ac8ee83111182191e3778646891b178c25c41c1900220fc32f865b0caa070402e806100ca202c4038d770ca61bb407c873523da113440685cf091a04f440b41c190d60184031906103d2070232fc4790cb61954412465b907e040c329886a8cab0184031880910a641840f487e681ff12a4030805f01fe057a329d1d91aed130e483886b107e35dc15f86eb20a2130c409947b0ff11936298951a8c572204449807511050c8e218842d085e00b4191802e8c0b180c04645f58c0619d46b383e68bab2aec2338ac48ba3395c75f81211ae10c8600b8daa863f0c7c190404d809a2b5a054c06b00da029c054841c8b7f412c4a645a79c8609a22d1d10d04e100b6016858d09f6168a2d2c06b0af1168e11b8578837f49940df45798af236d42be458ba5be2bea0d1cad71286068c49d45718f3a29e228aceb50f2e145226fc4df15ad1576317905f0dca0afc16789e503d2292a1dec4eb0aaa0ef22a7d0f706c11526624863c8a7b1334337452f88ce11ac5d5451d8bc617dc1b9451783d207b453c45159a2a04c474f426584ca4d32285c1ed0aaa1a7a207c55527010f8e279852f204215da028c051012a2b02028c1ed00a10f8613f8e6a869b4dfc90a431588d60c5219cc4f31d5d0a3e445865081b7268c472405183d229a2026d06b1649002e2ff838308360f5c32c8075098e0a3c02885cb0baa004c328864d145e13941f1916f05a20a6c45b85651dfe3ef47688fdf1fce22a4066804d07e2003c207827700161c6202bc05715a2056a02bc05702b50146517841b0cb2142c31c83730c76262c1478383098e22dc2b2851502963a0c73c8e6d00a20fbc17b935106720d343298e5f1ce638d41f080db210d0f861eb83e119f639f406380651441145631c863b06123374046450ba06228bc45b85651e4632e2147c6591d26554a055c0ab11ba35ea055ce070155015e08c88d7051e048c02b4119823233ac110821b1c6d0a3e46b88dc851b0a3c14645098fbe056a280c2a114ed13d653b82a116a503060608e9084e734ec1398ea089bf) (ReplayFast.packedGroup 6 0x178c2f38c6303fe30e22d7c5c50b96444229bc5e50bc6231a273cc1d024a31a2246c5e3116d11be2f184a507cd0f565fe83d4887734bc2bb441f81663d0a0c4c1b701020e141848189079a3d849bf9215015d0e66188911682fb03e40be43338c5a01940f6932481b7036c310431d9b5e067c188843a80fb0acc7af404d80fa01340e287730dba06040f183c301050a8e82786d1252d01f60e287730dba01f492f804d0482020c15281ed19f231042a642418cea05164758144845701ac036917681272b5c592902513f5013611583850456497c0268b43012607143bd87010ee61b740418b0d219636cc835409394c217d45d8404d8c060f9c11581c50ee61ba436e807d022a09040f182a30126405459280630099024e92f807d045609040f1831d01f2024c1848081125220a2151c1c50ee6176c4fd8b250eb216e433a8fb0848307143b986dd09be07143b986dd0cea0904164422b854607143b986dd00fa08ac0f184df08de1c8c08a80830592170421e422b854601f408a8089066608aca4a84fe8457189c115433381122c9458086750d562c9a151c07d175633940e287730dba180c1f38b0d2196078c0448b670e662ec2115c1c50ee60454a424159aa4a056a03ec07d04560c249388eeb00ea0de40ac422b838a19d403a925f0546020c199839904562d3a1ccc1c50cea126c5a1822b8456056a199ca61093629ca151c093038a1dcc03a85db05462a3c3ac838521290a8e04982a304a707143b986dd0cea02240f182528547024c03e8f930cb2056405080a3083e3522049d25f0c0901f632c925f00fa024c151830b22a50a8e0e2877300fa0ccc3168083054640342c281e714c10cce03e81c500ea1dcc2ed8a550eb218941cc4093810601d430185370125094e2cb8252812701f404987730389024e06f81e30bb61b7416485970b761d6203ec1c50ee601f430183e701be078c246407d80ea196433a925f251205642ff81c50ee61c8c3bd87010126180c03e819f06660cd45a24333a57216ba03ec41f09ce11842d78333053a01f22d7cb4312c2215c21e44179fea3fdc2418f0a836306c420b91da86bf2f741af8baa8b53037c0f186dd0bb61d6427f859ba1962c9a0a2c9a9010605145d84597a12a432c83c456b8e461d0c26b93991165157e2b1845e8a8317846b94529a0be170434a432b86564fa228fc14b20d5130e0e2849f8ee6123636e83c3a196166a0f9c38903e612340c0855f070a020c0e287730dba078c865849f1eba0f0a24fd0cb14822bb45758aef0592161c2dd8804878707143b986dd03c619d48d382c9242a16d49fd81e3059216ec8658a43160a2be42c382cf2a8635145d58951060e06dc29491d710bd07ce2af867509da0dfc0c081f307860e242468083038a1dcc36e81e3219607c41c285e50c063e4c7568d4f0c9640cc16f86c1093e3d74684853f08fd127e5768aef166e116457b448d865e43d40f8448b838a1dcc33a85db0eb21cec58f41c5891619d430581c5256a165a245c675219a53a40e243c383ea0e4c0444253878616bc2dd90ac821b1794086405d80ba1a5a125c05d218107c612581530abe13b42f2860106fe0e3467f9203091611047c289b9042203c448f950903e24a6c45594fd261107c61bf824b02a60e3467f86010bca13b42af848b08821a9c0f893751f0a084490189b901e2247ca8483851b96094c1c4838d0b3e458c880847f261214fca7e424b8916157c2768d8f0882179430085891f26092c1bf8d1d118a03c4a8485b28917122c27685e50c0215047c982dd1b4d122e276855f070a18049ba80150bca3e4c80b838d05ba1a9c810445d8206153222dd3ab0425101e4508e0887fb191c8af43edaa4a2c6a1eec9b1169d0ec68658b1a849f2fac126c24f17d209341d88ba111a60ff21d8cacd049a0ec45f194db17ce284c0f6810307ba0b3c31686e10ea201921eec24d159a0ec45f18a1303da0f3c5df424d8cae17dc5668bdf049a2f8c1c48ba113b624ac5a7424d9c0231445f38bdf163609345d08b4f0cae17dc4ed8acc849b2b3427e8a131b9e0e0c12640738c5201ca056cacf17822c749348ba2801702b4005424fa4be093a1edc8d91741093e1ed8acd16360fb45cd8659049e101c5f183dd1599101e04481e321961b943bd81c4849f2e6c5bc824d0b0e022453981e30712104433a824e87db2c6c5668bdf07da093404481e321961b943bd85a9177d0fb65bc8bdf09463ddc0f1808917c60f7668982a487b70e145668b1b169e0e6415f867507062e841ed899929e61fda1edc8d9020a35b21ccc675159a29cc6b38be2849f181c3b986dd219625541278b0686f302840518cee82fb05f43738d64849f041446c82cf049e490a1b9c10326e509062e08fb0847f08fc1208245193908fe63c823f18f50c06a59810e83ff19d469a41e1906a056a048c251012103ee07d82ce82bf1a6c1f38bb902062cbc83586e30e4e4e3434d8bd7177249b420d84a7171d01c6330928680cb1554a04406381f205f2030caad129601c451e405f84e6049c0988d1680bb019430183e7060201940f0877302be07142f688fb00ba1bec1b98333061a015403086750c1616d402f806303fe078c0f4830f0fde11bc3f3437382be047c02ec05d00c301940f08773038a17bc030806310b21fac45e83731055)) (q (ReplayFast.packedGroup 6 0x88c8a890f1229d019e2f286390bce0dac0338f4b02a9024602980110756016c09c85e50c72179c0488c2106d621fc1ef80671e9603140aacabf08ae05ea09cc5510b8e171414c8545027102460488011076e0eac15a81530aa218c40aa80d31c96108c0d784e282ab02441d58c1f00a6305400b8c1b002217942f18c0d018a053c8a78687217e046c42540c5982a005c60d8c0d048a18dc31c82710bca179c8a485e30226037c4248c0e81230eac60f836507ea014c60a801718360f5c1f28c0d26b24b52047c1390021016e00885510bca171c2e285e30a9500461db85c70c6e0ab418082790322014c00883b900b501ae110808e80b7005c6588c8b0442031401b805b0cf2429475b8c9902aa0a5c00b86390c6e076403580d304e2413a035c06b22fa22bc28a4011875606b40298c8b0a32064400b85c50c72004420d887b2a5e02440d2813d22b106b628c81ac856b171c31b82ad880210142bb419180a606441dc8c8a8323064413cc3b9185106461d582f90a32005c01b8191194a331465d8221018a09e402d8679214a3adc6498531198e0ab46614191806e005c1dc8cb1197a0884062827919aa064415a433f8442056a180c3b919a50be602981ad19aa32f40c88c29191600dc00b8cb1044209e406282b5075633120aac155193d0ad61fd82f8855f005c06280bb194a1304228897d188d0ab60c883ff05f107fe11085b125a902ee00b80c5017630c20d6c5e50bc615920d2c85b1111067600b821f043a306a09cc5e50919046e28c88b6815b178c2f387d8814700fc0fc40678bca179c1b583df072d014e02380170bca18e42f3863703f212d48cb839707ca168a012c22702b5005e029801700d600940339259248d02562f181a8802317942f185e70022272442a81ed11d62f3a029c6390c62179c31b8053012a043c04c83510296152204cc0d5222502560298099012a3a1c2f182f7077632d431c86310c6e04a40978c5d2212152204ac5e30bce0d4408d4053834a04e40298c1518ca02b432d4053813206942f185e700a606740ff8095014617520cec099034a178c2f28053117e06742378094814717942f184f90bce07b450189f50206129c9e989e4812b17942f185e7179e2e245d98adf094e49a459440538272178c05182f70bca179c026802b012a07fc0ce8053035a06ca0ffc6310bc6179c2309293028d06b62f585e50bce274c75c89fe80a717942f3804d036617ac2a881ad1d2e243c029890a835b17d44db40958bc604e405182f70056179c31881ad090e0674156809503fe20f2156c5e50c62179c5608ab503ff1e241028ad6835b179c02685510bca07b4774819d1d2e06cc08193cf0b6506761dd91f918e230940ce812518c104e631c85e71d9e3022051c139014506960d285e7021e052c60741a58bce043c2f181a508fe051c638812b1899069604c86310409067631c85e723ae12da09ccc1d18d218e431885e70c6e139c09581990a92039418040a398d218e43188637183a139c09586f10a9102662f180a321fe04e404c411b836e24c444a40a38146026433a8c75033a18e431886370de206b40958c288147179c04c86390c6218dc87080a30cea046c087814b0359046e33a8c750c72179c08d94b30332067208dc67518ea046c0cec5ed18c504e633a8cb8814702cc05885c50b9604e204cc5c50b96026405880b321c2028c09cc351068a377417640ad98ca18e42f3812b0c0a310c0cc811b0601028e04c81ff21c2028c31c8631056a02b41ad819d09cd02b62f285e30bce2ee48fb8103116e43842e5833f027238b4156810f0c16191c83586e30e4e02b46298c13044a04a40d240ad8bc6040c323906b0dc61c9c0568c11044a04c40d2cd6b141d02b62f181030bce172409381251a7e309423f81a51ce22dec05642ad8bca178c2f38bb923ee040c61f870f187104e62f185e50bce2ee48fb81030c7217240cc811b2966124c597810f0876266c61d8139015907fe2f186390c62179c31b8c750bda318c0cc811b2966043c69a81ac8133178c05185e50c6207fc45f82ad016e0ae4157925f074e22dc04c8cd50c5613941d143a78c62178c2f383a7285610144fc89c4855f178c2f285c50b9618e431885e70c6e0d441a28cb923ee2ee4081854922120bb20ffc5e30146179431c86310bce18dc15782ad057207fc1a88cb918fe47dc5dc937f0b6907fe15782ad0bc618c42f381ff08c2138c0a342ad8bc60a2c15682f70b5d07fe2f180a30bca18e42f380b70c4243549bf9215181204740ff8d350bd118862f286310bc6179c6458c89116e11fc1d389f928550abe15a80a38bc6179431885e7013e028c06a80d91e5e194c15786210caa22fc6328c150cb7181409586f11885195633a86390c6218dc6148c7519a604ac09281ad0096318a329c0d5013e178c17b8c691d0e04ac27386f110cd152e2a588b68c8f17942f18b29152e07b44f2443b8bc626ca15ac5e50b8e17142f1912522620ad429b8019116d026605980a3016a171c31b8099087518ae2e4872a8c5307bc4d546218bca494468d81f88c1717943058c11182630544b4870e8c1717943028c5318ca04844b48c3e8c0b17942f3812b024a30e41a68c5689cf139c62e45ed824a30a22f4cc0f024a30fa2dad215020615222d9c5e5148e27840f48a9283ff) (q (ReplayFast.packedGroup 6 0x18f2063c0110bb1002ea6d800a818b12643b0947709ad030e78b8ee109063c4205ec2d30e7102ee7f08d8d02623ce2056cf9324a1028e0088b4a80ef17ec30d40679e7a1242010c07700ce11f48388021169d01de5df8021169e019c497811517422c6c9348acc80432b3403b80a3035600840ad81ef0b0a439c3a786fc814701dc010806703de2f7c0518ba102060b3c37087510bf6117c2a888328147019c23c802103de13f411d832f0bf623942a881f907ba0acc45c8f69012b1bec19b81311a8100860108bdf0356093c5df835316350086539801100ce197425c8020812354ac0ad407780ee29cc0338be301222064010409197c6008403b8a73049e18fc5ef832f036a08b458d831107fa2efa03bc24d17d608ec19783dd02b607a42d58b1a80df43343bd87010ee2400c3b986e92a724f446d792d721ca03840c5828101920ffc35c406780ce2f8c5f481c50ee61b741c2808903c60ec4566406780de019c03b408f8716070203bc2a503da2b32037cacd17d207143b986dd0761019e0338be924be2fac0108acd07aa2c6a035c4ef0b1215e490f83570631019e5f18be9159a0e1404481e324be2fac33a92df1635018600886011d5a542407a817880bb05f451f405b8ef61c043b986e92a5a439445882fc80a7158c01ac5fb08bd00864cc8acd01fa093c0108b4f03420ac458d4021959a00d40108be9038a1dcc36e8a7307da06a201ac02117d2497c5f5867500b6014c01a80df03c63c242c5405380b6014c0108be924be2fac33a8b190392265201ac0110dea00d202dc02101062fa2029c53f006b2f7c263925f04fe00845f4867524be2fac9d38a0b050e00d411d84c7038a1de43a387730dd217ac5668b1b133223345df8185057e4f3c96f831708d250fc3a287d702a2032c6e28302806b131c0108be9038a1dcc36e925f00a600d406f839b03c6165c245405380422fa492f8beb00a6016c5388a4517fa26fa02dc4c700422fa40e287790e8e1dcc374925f17d619d44dd899f163226545de848b057e4f3c96f8469275e0544121830280a728dc2fa8aca806b2b341c7802117d20f6c4cc403386e61d0a010c0e3125e043c56682f51c020f8407e810312fd005e390805c8023178c0d48053006a00cc0088021002e016c6118c17183209dc06685e503f208ec28c8e87065e4af435e86d70551016e2f285e7044e086c64c834d188a04bc1dd8c94802f005c01980211836323c0ce8cb1077632ac00b85e50bce04bc1a68c4680a7014c0e98047232d014e01985e3035200860298021182a086c63b402184420082029c017183631ec10b8c8e806b00cc00b85e50bc6159445b8c291962326410d81a88067005c2f286390bc618dc0198565116e49046148cb1006a014c64582690442270a029c0170bca18e431b81d1014500d62f2823b03f2005c6588c8b047a327a019c5e50bc600d402d81f90066305401bc3e70a2e056a019c033006a016c02980110bc6179404681f90a32179c03085950a623344662853719160fbc026802b044200dc0d983d723323a2c89d40618bca07e42e385c50a8a0eec0ad8221015a322201ac053006614d4614815b044200d4645405b8066005c2e386390c6e016c6148531006a09c443f857680b7014c02d815b044200d4641405b80a600cc28c8011002e18e431b805b0a62334401a8271191621fc01b806b00c2333202dc0530a32004400b86390c6e00d4138887f00b6321c6648037173e01aa02dc05b191a333c01b806b00c344f4895405b84f6056c1108c8518fe1e4416b82db1902063462b4053806614640088017196232a460d85350a623294659805b1862328416b82db1946316c143818d0f22014a02dc017196232a4063803518f600dc2f286390c62178c2f3863700de09c404688bf009a00ac0d983d713160eec655805b048e08fc39d8291022a06c42a7405b80ee1a1c23680bc806700d400b80331836178c63d82250351014e43f8ca6806700cc0ad8223182a00d602386c88067089c04a4011876e004402983ab00b604e40198061006a332a030c0171956322431c863710fe0f7c0338271186e037c0aa4035876e00cc61280171956014c64480370756330400889030a32023a019c3ab002e024403080c5006606440618c67055e32ba019c053006600441d583b701a617942f380c522920184048805b0272054c2f18035006e046c05d8863026231ac8a28419028d02ee2f3950a806b0eac2f38c83023600d4a858c4280670314030809100a600441d580bb0322044c6418c2f0066046a089c637002e18e413885e50bce45242f1803700d619ec342811b186609148a7814f0226037c4248c4a823717942f1811b120506460298011002e17942f18ca518f6089401b811b233903162f185e70836051a030c09100a6005c03083d707be0f946428ca703fe30d2030c09100a600441d5805b02720edc0a98551002e17942f3806101a6392c43f8041197e32146538397006e01ac1b186790e0a47fc6678405084606bc0988c6c80c317942f391490122014c00883ab00b604e400b86390bc618dc13880c50226037c0c88c7b1862311c4c380610c5221220c8c05301be18dc00b863904e217942f18191117e30ba0c8c011044e014c06f85e3124d05562f182451501031605d8017029e019c6428ca7186a) (ReplayFast.packedGroup 6 0x7c013925f00aa167c32c807503521384046858d00c20f8a013c1f3012600b402d81f3003e001c3e3809303f60b1416182bd038a1dcc37486dd09e6009c16f80e109fe0b2416581e301f200ac06f830904d202bc116823500fe0c0c67f8137083e027a070c021038a1dc480187730dd21b743ba867500b6176c3ac88a3164206245c58b390612046a04fc7c7013e16342798cef0b423d52013c1f3003e001c3e3858d01260b1416182bd0bae07143b986dd02a2053416481e301be0a04738802706120b2416581e301f20272062c05b176a2d0c55a831d1305007e00f8093800e13cc11585d706f60e1c13140618706013200fc1f3005a07143b986dd03e6016c00f802b03c6166c0a6401f83e6016c0e28773003e01840fd85a906121634301866301910186003801f038a1dcc0f9805b0b1a0b1416182bd1c2a36fc11680c5164e189c2d486e9060604dc55f88d4803f001c16282c3057a07143b986e903e613cc02d8603022a51247ac8aff03124efc00f858d061237541348663045a414c1818137157d007e0f9802c800f07cc00f8007005b180c1fb808c800f0e0c026801f09e6180406381c50ee2400c0f9805b06f6001c2ca8c03005a4c0a003c4f32422001ca50843701e20a8a016c1f30706013402d84f3045618040638c030f0a0c345e684bb00420f3424a83870c96475c192401f803e0e0c049801f03e60134154805b0f8e13cc30080c706f60e1c0ff8021086e00b460189a9179a2d5c17f8b26805b1f1c27983090102018200fc0e1003e07cc02d802d1dd1038633a81f300b618b4016804d0602262200fc01f005b1f1c2798601018e10c474d8275005a070406f401f80b607cc04984f30c02031c21281c50ee601341a881fb0b1a07143b986e90cea13cc02d815121a2090400f8595164e03845ab424182a2016c11684ff164e0afc17e8b56818b095418480de812707143b981f300b60314120811511d60b9c04984f30c02031c21281c50ee61c8c0f9805b06a212cc21e8b9486a301340f9805b0e4610f45da42e7818a07cc0e284f30c02031c212858d0482013408a805b11d60d4421a82e7091e1dcc049805b03f616343bc87470ee2400c3b984d7033e300c9818595050639a42d483090a550b9e3b8900300b60b9a1a8c77120061dcc398805b004225cc24283c105cf46542ca9303180509062798601018e07143b9805b1d3609d40108f590c4a16a2062c1f3070613cc30080c7084a07143bc87470ee61cc402d804d11d6090418480d305ce00844b9835f20660312173c7c709e607fe17381fe8483016c120434f838a1dcc36e808903c6165c33a8253055d0d2636e851f16190d160e287730dba432c598432f92b20e844c2431d85562c2218bd0cd0ee61ba436e92df00c62742180c05b06b10b7e02d8b268023011c00842b7871e013213ac42d085e174c2c685a50645016e02d85830106344c0ad42698b1a09a413a826e83134efc015411b8f160c7455240e38236098a02dc05b01c62c045c8808317fa056a02dc05b01c6497c59d405b8312016c071808306020b7c5b985ef056e27da180c0e301be271c0e242df85be1634041867501c60c240d68b6f170217bc23484a51bc9016e33a8189010643345fe82bf00b64b7a0c4c0e31601050e0a88114813f027c1bc40e385be0e0c1808083038a1dcc37486dd00c60c2493880810ef61c043988593062e0cbc2a680f9020647e40bc81370326038c94f85a3046a28144fe841502860f040c4802109122c92071c19f053a038c19b8b42865f07143b982df06020e0c04186e90dba018c18b85eb061249c40f181ed0de627743048021070e0dec11b8143005d0c5e04181c50ee61ba436e82df0602018c1c1804d061249c43918b0f128e040c9398021070e0dec1e682e714710c061c1814b010607143b984a50a9907fe1c381fe85f349441a442e7846e0b9a122c30704890b7e2fa81c50ee61b743ce8a492196020a163c49100410ae69b78020856b400c1e842af8bb61d6439d8fae855b3d047f8405d9eee078c02e42718b4609c4023937f14610aa62c98150827b354c6a38525081d03560058b91094e2f649348b30801711f444d83af27d2002c838902b05ae0b6406a85f702b60acc41688c30279035644d911f0017501c005847d064d002e23e800b080a035432e897101ae4e4c6b49251058e289a005c47d01aa011c44d8513096a002c3fa839681b3086c0ad400b81aa11f444d85130cba063400540d588fa0aa415680d901aa1ff2156c2a9051a11f483882b8855311f42fe8d6880c7432c83581e300c50a96a6d8bd2852301d40104011802251e2143c0110b4d099600882648503004425c427f8022267213dc011123d09e6008890084c70044756424f80224062117c011045d09360088f4c848f00441bb42458022448a121c01105bd08fe0088da680270044009423d8022203a0ffc0110d4d076e008869c83a700441ba41c9802214ea04bc011012d07060088d20836b00441b341b1802234720d7c0111e1906b600891548353004469b41a5802222120cec011112106460088876831b00443e0418b8022279a0c2c0112a1105f600894b482ab004447b4151802241020a3c01103b504e600892388237004490241138022098a071c011069d034e008836e8197004481a40c98022))))) (q (q (q (ReplayFast.packedGroup 6 0x40481b8149009a0f9c0ac806e8293024c32c828101260a44070849d00de0f9c080814927a505d615b8d4e820301bc1f382f504620a4404981c5020205d402d42f587ce0bd411881c502eb009c1ca817484630c6402d81cd038a0f9c183865905020314118806e860f0f9c03782bf01260c1c18cc389038905d60e284ef02ea0e041804101820205a218bcd431d52048471e430f92de056a01fc03f03a2377a0c4cd99090636720c0c18903010b96380943084d306f444782e504d10a4e49b8665143606ac9de8292860f49d402d43018bfe33fc06342f58206016a036c06d05bd0b262be82c18812360a0f7c5850bba07bc129950102990aae298840c85530b0416482de84c3415c80184f3012605a418083c10aee36fc2ca8c2b010d06de7bb806e82bf06dc15488b70456000c01c81ad02bd06de00181c502b608ac01c850b07cd057e275804d289a0f9a068c039018a01bc2a9816880e313ac15584ce807300e4038814a807303e433081b7060e54d401c82f502bd00e61b080c901a2098401c407180e221140db814886072b8c5fb89af139e2cb213ec27d02a615441c5837d07560ce2180c0931ff205a217fc5dd23d50bf600181ed07cd09f613e8389116d09f62a8929b05fe0bf40ad8383076e0e242aa94ab11362f345f88b5708d606ac13e8f4685ff154417e8bd308f64a6c44d8c0717ee2d640d58353165909ce013844c80bf017c1398edd024a369217ec3890aa200d445b40db908a036a06fc499093a037a17bc2cb058d0086165802085cf120421b42e38902420a010c49500410b7e24b802085970f3401042c987a60082160c43300410ade21a8020855f067c29e401981620062011c06d00450a8632b851c8033029c00c427b858a09ea120c5e104810a6e150838305350aae316944c8543038425580c48537016c25480c48527291c0f489e084d7043c0de888f106e38c2134c92313a628544e789e084c72b5c5928a1b1eed095606593be84a703fc0f7811a849f1ba436e90cb1cee457a001c0031801057e001815e8483000c2ae40cf8006033a11ac0030d7d07ae00181ea8457000c60241ff800626820fdc00329bd07ce00193a4839b000c69641c5800613e20d6c00317c106a600182928293000c0a44189800613120c0c003113d05d6001890882d3000c5eb415180062c520a6c003158905160018af48287000c5ad411b8006296a07fc003155903c60018b7081c3000c5c740df80062e0a062c003136502be0018a96813f000c2ad409380062fe2044c00316bd021e0018c0a8107000c599407b80062f6a03ac003160501be0018b2e80d7000c4b34067800629b2030c003141d016e0018bb880ab040c9e9404d80062a02016c493004100aea7d8020804f10b40104007970e128c5f840038106000c1c48006800700ac0018027000e0e1404481e325be2c32015c007070a02240f1802b0689009e33a8439000e0e1404481e300aa52540414007809a00b40158027000e016c30188b718062c9c18b83e6809b016c013802d061200ac0038603116e300c59383e716ae51541888daf0a061dca016c02d009a00ac01380071f261624277818104660c6403084f10792469c0338307048a4854057807b22060c7c6d180b1210605d4a43406780c20e4c0038181234e00ac030858909de08cc3019101039a368c14d816880c300ac0c081e3009a19d41a7805580563b1404192df05c50136026839500590136026802d805a020a026c027038a1dcc36e86750056001c2c484ef061e08cc1c781e3210a469c03591010b2e10b40e6891100ce165480880b1010e013448a824f09be521c23a835504d603e402a8e8b28d22b6c1574055838a1dcc36e808307422c4a026c5890c0600ac277830f000e469c11994e68057180c92f804d005617fc02a808d0b1213bc18782b7210a4404478857880ab00ac92f8603011a0e54026402b809a0e24026802724be0c24336838306460e2c30182f70bfe19d42c681ad000e056c2b2802b050e490411b81fd107500ae87086a90e7a3a22013c08300aa07143b986dd087200ac197808300c2037c0f1802703890156003804d00c2037c0f1808300de3b7c02a406f809a001c47e806101be078c04183c300de1b944c0877b08ca155c303406f800e018406f81e301063d1402694550ee6389c5864061870a00aa02ac49f28a900ae015804d010607143b986dd0706037c6e682de80570154015858d00b607143b981fb00c211141c194490b51018602d8055010600ac2c6814300c226b44c18459131901860e287730e461b7433a805b00c22c2486581e301be0aa40a2406180b610fc83d8b1080ab01540e287730e46020c02d80c500c2255c21f8b1080c3071406287730dba020c02d906b20f62274030896280ab07143b986dd0cea016c041805500de2bc486581e30706037a037c1c500b6020c03082ab164d01860e287730dba19d4041802b0476056c02d87c912ae432c0f2806e80ab020c02d82c08057020c015802d838a1dcc36e815b00b61adc53c402b82b600ac0f4802d071e07143b986dd21962c044ac84ab04a500b60ad802b03d2130a015c00702b600ac0c08a7f126a0e3c0f18dbd11964f02015c0df03c6001c0ad8a7f126a36f4013c7730dba03fa00fca7f05422d62003c1f309e6180c30080070bae) (ReplayFast.packedGroup 6 0x2a2a0a8c0a316910536289824d203a07e20a2c0a32305050e0a192e71f51050e10c92e0827304c40978e2e81a32b5c001847d01a1039605181568053000c05182c5005217ec10982ef2a2a540a012c003014636240128f35026204ac3d18fdb1cce11f423d80e522c24854a5881390de23f2c7b78dfb029e43847db82211349009600180a3004a06546c491d72212399c0978fdb08fa06f400180a31b12399c0978fdb08fa0eec2e18076804b362476581291fb60eec00180a31b123b2c0948fdb08fa254c7db80251fbd04e60518d89037a043c79a812b1ccd04de4a08002826706347a5411b800613241b8805a80fb028c1a5807c8217000c0518101097e009c01b810102360c24084810b000617ec01ec633004e095401e411baa7e244a080c003004e0c2401b81010c66183408d89130a2600f691d803c8237009c184810904aa00f409c810b98b2016a01ec26f007a00b2080c003004e042401b84111dc600b40b385fb0146475c0138037034a04e40a382670f3643ac17940ff81462fec0d58b5c81e3028c0fc81b306960acc63e40e1814607e40d9834b05663da2062c0c515d2000c06f865720fe000c23d8383071213fc001889b0aa206845718add294a0cd437d874d261d037e0518aa081a31fcc00140c5800611ec062844d0e4a037c068810b01ce00b206fc389070613fc3118add15562b8c0ad84ab0aaa3a72062c00301460e241c1847b004e03445508093158612ec10180c481a3000c05194db15ae06f40d180611585031627f8add0efa2aaa057c00301462d0c0628bab001602bc55c40c581462d0c0d380c50df61d0c19a830d0146000c26381bd021e2d0c0d385fb1732052c03d852f211238c45dd86150ca103161a48ab881870ac458640bf8146100a057c14b1776336c586407b8146052c03d40a99eee2c32051c00320e20eec94d40938be217cc5e9409189662fda047c1df15ad02360dc8bc8810f07b41e7407b837a265c4ba407582060dcc05f406f89ba2a52036c4dd161901ae5d88bcd16ae2b744f58c0280d313745934067a4d22c92032c06117f5018e001907112d6000c83881bd02b6265c001907109ea018623584ad1e8d01763128e3309fe409483181ed01860abc1568f8109063bba02ac4ad095e2b1a026c15b03da2c9a01cc327000701541c48002806f01a403640038006018c02680870072019401b849d04a6046c03a806101fd00de043803900ce00dc032808d009a188c02e80030bba4fdc77281eb29a202ba033c065011a00e4026808700c6017400180f100f6019c0a8814d093a07bc7bb406587ce01bc046803900d6000c2ee803700ba01bc04680870c46013414d876d0ea21e0482b9003007201ec25d938728c616541e0858d232a08ac03281fe80df017401c806300aa01bc2c680a9011e0df427d8283046e0b22037c309011a00e4026808700c6000c2ee80df07ce0244037403980c6071401c805500c6024c14d8181014603140478234818b01540138154814708ac037800307ce373c0ad409380de0314049804d010e000c2ee86230f02400c051830901220f9a051c055004e11dc1038087009a0c4431180030b1a022413e82e1014605a2062c06f009a021c00185dd0c461e04801859d02d1023603181c48113177431787811c661bbc15a40838b063a7203dc07b06220542035c05d03520a6c00185dd00d60314046808327ee0542035c05d0006177401b8b4900d602241a1814480c3015486586db20060afc188876b11f204dc03080a38be6419425d82b8811b18bc377876720a2136488b4087810e017602a83830201013601b81428073023401bc0391a2200da01cc0d103520154051802700ba00e402683e701c2056c14d82f703d207344bb40e1806e0154051802700ba49dc0aa808e81a30154479805c81470174051804d00ba0344330824501c103461f3816900ba021c25d80d081c3038424e85870c4a017401c824107cd01760ad805d02ba163c2c88235035216041f385e10265057602e858100c60f9c11a81ad036d0176031805d038a4fac0d4815d01be057a0d6c2fd02b5057e01b82610f01057602a803707160df42798159804e06c403482b880c70e0c02a4037806e01761c4805480b7009c1634037916e0174080823d006e0f9c115800309d6040411e81ad00b50176043862302be22dc1f3800300aa024c0ad84a10706038202dc5050eaa1b94865806e80ab0f9c037805b00aa0314313823119c50156037862700ba045402a805b0bbe08c431786e50dde056403183e682b301740ac800300de045411883e703f63dda0acc38500a9017602a805d00b601bc0ae829b02b205a20aec6610489015602d80e1094e08c41f3805500dd04ce31786e5009a5494037405d87ce01740f9805b053608c44c840918622188c31783990dca1bbc508405d8462016c0a18091010e040414883e700de0174048808707ce016c14882311eee0f9c0ae804c812302441f340cf85960fa2048c1430c7e016c118806f019e024407084a700a90246037813301220132148c11509360a42118c16900de016c3168159a4d20f9a0a4c0f505cd00be15482df056e00ba080c149098e040408a806f07ce0afc02d941b02d104060708149094601bc08083e71eee0e242528002829303840498291093a0f9c2f0806f0c4e)) (q (ReplayFast.packedGroup 6 0xcf21aac0a312d50d4e051953c86a3028c49441bf814606fa1a7c4c900050276051809c8697028c1a5418f831e000a1a4c0030146269a1a3c0a313450d1605189368687028ca5543398146254a197c0a322950cb605186c68653028c4ae4327923a000a191c0a312bd0c7e05188fe863b25c400143198146438218ac0a30c9d0c2e4968002860f24e400142fd81461cf217bc0a30d510bd605185bc85df028ca7c42e18146325a164c0a31ec10aee05187f0856b028c81342b38146223a157c0a329f90ab64108002855329d400142a5814643a2150c7f500050a6e05185328523028c332428f81461ec213ec0a30fb50986400800284bf028c4704259a056000a129c45f00050946a818002849b51ac0014245a906000a120d4af000508f60519264846f028ca3e4235a80e000a118d3e9000508ae05190da843f22ac001421d9136000a10cc0a32595081e051864883ff41fc00141c38386000a0fdc0a3061507ce23e800283df40b400141eb8c32000a0efc6130005075e32b800283ab197400141d38c22000a0e8c60f000507362fd8002839717e400141c58bee000a0dec47b000506de0518b42835f028c4b241ad81460cb20d4c0a316ad060605181bc82f7028c54f417181462d620b5c5610005059e05182b282c3158c00141578c2e000a0a9c61f0005053630e8002824b028c52840eb81462d4a069c0a316b9034630a80028087028c5794019800600ec4b48d4b1af2088c6cf8561003225a49208267225205c4087403b8006158c1c4803b01a207446cf89b901d603a40219203247d034605180031b3e352c1118d7905160acc8a5953f084236b201dc0030ac600ec0a18d4a8077000c051856301a20acc01d40d18006054c2b1814d0077367c6b0821d1af100060048001007603440ad80d3024a05343c181538712043a0a6c0a304ba009418489a3029a3a540d2414d8712000c051825f27ba254c604412582863d4c10f8f7e81a7028c15980d181a200ec7c6800102ae3f1a01dc00300020344004802501a617ec16d82d708be3b0c0a68fc1024a185423d8f2d021e05ac0b086bb029e03248d08df31df61b647d6803b1ece25a42c890c481a7000c0518001001200942fd82d302a63a54069920303920efc95d86150396063415940d98146494c0228e9501c5000600180d10012009430b85610002036416d814d02a73a540d7414d9f8a04a476140d98006009430b814c80030344004815b042e000c051856302ce0be4012861700020d340a98f6712a603620b3c0a3056607e47b34001800600942b186110c2e0002086cdd514b1000608684b50a1e00020a9c00308fa014c1a6810d9ef6036409491091d5503667bd81311e25034606c800901a204340ad8003071200944b491a303ae12d492882271f521844000410d81a2056c1108f530006009423d810c829b3e9c09881291e4244247594147828e116a068c00301a200940ad822704423dfc7a98617021b3dec16d81291d550346004815b0006009414e822700863ea430886132616158c0d281d5029a0d1a021c00303a225a4862851106fe010c2fc810d030a0c2412888c48087000c0e8804308b617ec0c24009800600242b18153277e33d40a981d101a2391a09cc8cf000503460c08cf50146000c0a980d104b6002412f832902724f744a94153800638fc012815302b6059c67a821704b2391a0b3ce590146000c00485610fb603442c68f571c8e085c67a415382b638fc1108cf481a3028c00180090ac60acc72c893703f21e7471f4019814624dc0f687a90cc9002605180091d060acc0db40099d0606dc05180030032195c0048dc729b617e40688e8302a60a3c8a58e2f00920c240bd40498146265a00cc0030012536c00c8e83004a056c0b381ad1cb238bc7408bfb099a39fc30a804903470c240c6817b019201fc15d4035806a000a004c0d100323a0c012800903463a140d481c51cea146c60341c583a60ea20d4c0031d06056c74081a91c1e114c73f847d035a16fa004c003035200949f4816905a20a8400441a381a23a0c0ad902302ce39620b4c00305b24fa2068c0a31d0625740db4049814606f43ee8e2e8033000c05180250032268c22f40198346034402481a9022a3a0425981691cb200640ad808717e105a60b48e82836f05a472c41a981463a0c0ad81671cb200640d484c7035a38bc0d58b48835b028c0b389531cb106a65e6855517920a9400141a7834e08245ec41a7897612b45fd41a399ea000c23d844d086239fc09481392216383a0c0c0d91cb105a60ad8167844e33d200cc0a30006059c27685f91d06054c01282b312ba353c00c90db048616fa0b3c0a319ea3a0c15985910f1a391c0abc21f02b50266051809881a3044400180d117561974140815701a22eac0b3858514c1055e0ab80d11756059e00180531761057640c800282af03445d5804902b6000ca6d8bb71b9e2c32088c0af1309034605180d1098e04545a1811106222c32068c46b17310126068804902ba028c06881670092055c5a18feb06222a2a0abc0a3168606ac263811508c2472c0ab874a8093028c0688471098e04540b48b49096613543a18723009105a623891cb0e861c8c0248ac282cf0c3406884c7022a0c5405184c7022a2d2455884710221057e238815d88d62ac20abc7012a5a) (ReplayFast.packedGroup 6 0x13c0188013041e0142009c1cd05d2060c009405180ee00c402781cd001e084429c827b03e206f408e950b05c6092402888d5058d01460278249039a011c020809d06a20644002831701de242c0d983110521013e018816b00ee18d402782fd00ee06b410382111bb2507a027c03102d601dc1478635001e06f40cb819b296614ac162900901c5012e31a84b712f100c600781bd077601dc31a803100960aec03d4031801e0eec03b8635037a00c474a824900f6355c18a4031801e0eec03b81bd009e00c41a9805105860b14678807b0c6a52cc1718f5b00b20b1a028c1cd03b500c600783bb00ee18d40de803109fa0734028808524e201d41b58091070e01f2048c077039a0e5c0208f5b04f203d2042c00f037a01ea03eccff03b501d6028804f001e0eec03b8635046e01d410c930880eb003c0de83bb00ee18d49388633076e00c427e80b7058e4ac48a482e280a3003c0e681bd2a1603a40ed404f801e0eec05881cd063209e40f040318062003c0de807b02c201dc319800f037a18d493882dd039a13bc119823e807f005c0ad403197e2003c0de806a804b0c242c9808104e1005e0d592d1079e01d4394822105c9003e09b8017001e02140938161076607e40ad802500523db42288f7280531bdc2b8401f803e056a012c00f03f2059c02883551ebd005e0e68153075e003c0e6815302c2154409b8167004a005c0d28fba802f003c0fc808502ce132c50d8f6d01ca3d7a007c07d0c4600fc0e68137001e05340a980850aa202440b0809301c202cc1f5832901da1654202840b004a00a4018801706ca02d43218cb71f761e4c3ca82770e9a013c227820705d60af43af8523039e04d41cf404f819a09dc1b28093009e05445e9839d0a461c1c38690bf0e26426412583c5078e209c189850707b2398c5e240b588a205f2014c1cd029a096404880e1016a18cc31a82f5007e0e1c1bd8cff0052443a076c1cd02a60ebc0708259067a07340a680e1065218cc09b803f030615dc1e083c9006103860e681530772038407681cd02a60584048814d0c6a18cc01f825922b20a54482828681db03840e6815302c200fc141815b277e4b92070c09106d209640e6814d012209f4012815302c218cc01f800f02b6038407681c726fe011c950857a81c307340a9816101222ffc14e8091039a054c2a88137010a2b8c0b88bf708e619fa01fc0e1007e0c641948b54807f03dc0e6814d0c6a18cc0a98161007d03de0e680f702a503860e6814d02a618cc31a80e101ef05ac92040e184de09b40b5923e81773cec33584eb15c501f6093809104b2301c12c813702c21544070815b15d2300c5fd8bd903da118c5dd838300fa022c05d809a81c304dc042407d84b2056c01282e10682024449f80e100fa04cc0078127076603dc60380ed0a4a4b6a070c161024d01f612c81f9036601f205dc4d1010900c60a18031068214b47ec8d2f01ae02ea018c2590122050c0c480e11fd23f642b4856f0ae600c2070c259012203840588fe91fb215bc79e81cd0317062ca4340e1812207340a980e11fd106260428091002e050c7dd815b033a070c00781c90266062400f41c9852e3f3a0e1c52517a611ac5fb419d812209640c48171180e0c445964189804a062479c851b0a4a003c0ce81a59fce05840fc83450f3a3dca0cec09106a604ca0c4c09104b202142698ad717f62f240758bf70bc2024c22783310a42156415f8b248287005c042845102863ed40be802508023fec79584cd1791050e0488017010a11445e98355028600940bec4cb1791050e0488259068224fc099800f0a4a03dc0ad4133a48248d40e68ddf0299005e0428017004a0d0429681331fa234bc06b8d8502623cca099c09107820d0412c893f077207bc0a986330b9a15da00bc085002e132c7ea401782b63ecc066825917f62f2407588df053e3f541f884bd002e104a072c45106a90216042809182d6070a042cfe104b202145e98091180d02160998fe3010a056c12c80e104fa54c2070c2592482193414c81cd03ba00c4319814c810b09640a1808501c23f34a9781dd039a0534319823281c304cc7f1816101c218cc07240e184b20384072c1cd0299038631a924101c2039491f803e828704cc1d78fe282671544093c1cd02a503d615782e881e703d407980c681b3023c5928ad71cde2eaa062d01504c5029e062894881470b5c118403b8356018200cc50905a60722004c513034900060ad80010012006405182a107060364687803b014e34ca06cc02505aa1bc48eb83470166349415c8189048e360a053c1bd024e366a01dcd61007600941a383391af208546a584490349028e00c80090002358401d8025069a043c00e8d4b028608540ef8d790266059a00cc009000200ec01289691a9600640518d790446367c0e9816b004a0b4c92080011af206f46cd838300120b6c68780d9014e028405a820d02fa365422a804506aa3b8c8d2826681b3009400484490339028e00c81bd1b36009414582db1a1e08ac0938d3280330064051802505a60362051c28b291a084a035c0a300d509ae051829284d3028c135400b814609a2001c00b00050a36146800280a7014c00142f981460be200fc0a3003d035606a800280ef01dc00143578abe000a06dc0db00050cae195800280e701cc001433d8146))) (q (q (ReplayFast.packedGroup 6 0x72c0f581d50c6a18cc19c82f503020d4c011802f05920e140408025069a05e40c98414805f072c0f581d50302008c00c8635033e0d0c1df83a5005e2c5c4438f4b00fe0272017c00f039607ac0ea83bf074a053c31a863305ea146427e953f1b7613b40fa88c5036203740798243056e061404b81790a8e355c881821d01b2256c017841712da027c12f875702761d02012c3850049008e00c81cb03d618d431982f503aa06043f683830f3609d40634019839607ac0ea8635003206fc0c087ed07061e6c0118e95018d010624c849d170900de0db811f14c100660e581eb03aa0604147821906a618cc10e8019077e0d0c06b83df228a0514aac86d1083900660e581eb03aa060431a801902aa523400a82bb064a065c103402f8a5e11c45cc4019801e072c0f581670c6600bc0fc8019039607ac31a81d51d2a0aec1d2816702b6253c44b800f1d2a072c0f5863503aa0aec0b3894f05ae256c319802f03f2045410e8029006e0e1c0208a590546031412f8de300d611ac1e58a60806f072c8038396805f0e340fb8dba80471134a4d8163069100765dd801183ae00441a7802f00460074008821d000600dc1a9821906720c744378047089a10c4693811d0612447c02b4047806e000c19c801d0022011c56b815b00e6057c0018115043a15445688b9d03c6090427f80bb15b901ce017803702b6000c19c801d002208740eb818d00e6447c5684073806e067c023815b00062b5c008847114c2090455a81b70efe2ada023c15b005e00dc0018339008e0c9c00880730206000c08a8241176207b483780a880e700bc01b80030672011c193811500460074008821d0aa204640f1824100be01cc5d8906f01362eda039c00308e22c948128f7680bf33dc72d821b1c91011e011801d00220874023810302b6447c08c4047801e008c00e801102b605a405f80aa806f008c00880ad025900be007823105b200440018181025a008e008824103ae0d3c0018023022a00bc0ad80c5006e28ec5718add1c3e037a01bc02f0006008c08a8011048203140ad802901f2153437d8037056a40ec0d58077066d00de7bb8977164e16dc039402f8046043c0eb82808047004407c801d043a154400181d7039a0cac3788023004e1c9401b80090712046c1be83b90f36275c180800105e608bc27484fb020e039c0178181048a15bc2ba856d128a032405c81fb0476045c02f83f3014e056c0c0835d03ca0acc0608217050a05fc35c8d2a80473a5411a800f002208740eb81cd065608c4168801d018e143428784e90de203e4001856701921aec011828102ce0c3a011c011043a1544001815b014e01241ae8bcd00c22fc200ec0a3001d0046007815700224de4007815702b60044048802300fa011c00e8e951e9601ec0bb81670fbd0246007800306720242023c00f02ae056c0088047046101f60018181021e01f2056c169001d01f60a5807d1c6a33a41128e22812f0c2411b409181461f7a011c00f0022056c0ab800303ae111c225807b0045011e007800303ae0b5c011c7df02ce0ce40d180908023003c0e68011088e095443082d10461004600881d7076e011c1b68023070a164c9bf82e70226033a011c00f0022011c0118e9506da055c0c78175029202d404b800306720a341978172812f003c00180470022055c1b6818f004605d406c8097016a0c242c88e9502b6075c0e680ad04ca08c418682d705f6040c0db8db9049e2c32056c00f075a011c008815706da063c01185d31a9e090c74a80ad02b502d60078003075a011c2e9801102ae0db40c780231a9e090c74a815b03ae060438a825b015b208c6988138808f011c0e680cb03fa14441bf8f930601025e007801102ae0db40c7953f1d2a174c2128003075a04540ad8461157210f439487230e021d0c69880ad061605d46a7824304620c3411a82c122c64884411819f066a1e7c0a8401183c6073400881f9234e498421285d7088e3a5404b832b046204741868385001e055c0b3815b05f6000c08a846103ae0734411808f033e02d408181b720fa15042dd86de816b425455c92450c4e2a52048c0490fd102160d58ad680fb000c024407b801e0b5c13f93d480ef047c03a8a83000629dc0eb81c5057e276c53081bd03fe0e241c1821d003e0d140148a590aa20ccc04d4075801e0d1c08f807714ee0d5c03a407789ba0c8a03ac11f068a33e436d900300ea29dc2ce832280eb0afc18880290dbe067c02cc1f30071014608f8a48809f068400180af0952056c02781e703da1bec1e7825f0669013e0d0800309522ba454a952d0df65324561404b80062b746018cdb164d00c607d815080270a0452c400f8026087c1dd800e8027004c0f9800e8027003c0de807b0026013c01881cd001e05ac02591d705da0eb43da404b806205ac03b8635001e06f4027804b00a2065417e4051809e00c40b5807700260734147863304920bb401687b5074a33fc1c385472329012e31a81cd2966012c16282ec802700c40098635061201dc183816703f20aaa009c04f00a2094417480130062442c00781bd02d6012c03b4051802600c402781cd001e083c29c827b03e206f455f950b2966442c0fe88d50672092416f897b062e0cfc2e84013801e004c0c98199027e06f4a859308802700c402781cd0026149c298818a8027) (ReplayFast.packedGroup 6 0x16042bb400b80160a0c88f401b803e060400681cd037a07ac2a8838307120c843c1879b08920e2c9f6904700360bcc19e802d0676095c0108319018e002c274805c80430604152830e80370e2c82393ed001a06f41c48783003606041c181ff04264904050828b234a099c15c8063080d007e00681cd037a0ee40f54015801a054450483112a560a04533400d8706075401780210712056c0068015003e0a740b38023007a12ec01d80df035203ac0f6846b00c23e04024825504ba3a547ad403d803e059c1c48635005e008401382730572016c01e8ac88047075c0ea802117222ba46018bfb01a6022c25185e1035611ac6399474803f003400a801e801b075c0a88ac3001a2f6200fc04703ae0754010801f01fe019200fc04702b6075401084bb007603ac2358023003d00ee0ea8021001a00ec56b404782b60e24022802f0042009c13982b900b6095439280e706d62b243ef814709ee056200ac1d50432005200fc045004211ac2598ff6801b00341c48bcd03aa01a2006c15b0c4607b4023800d0c46056c0f6801f008f07545b78b770b060bfa00fc15b03da007a00ac04503aa00840028ffb06d20efa006c6230b2a001c00a8583001900560ea8b8109ba2c02006c04503aa008417f800d00f2128c24e8bf7004e0054339401f8be64f2c58085830bc207541828b24800f007c003815b02c200a40fc8167008e01140378053025e04c40278a59070601c471d8f0f021e05b40644071800e058400f804700a6013c15a812f02b615441a2886d0375014e0ad8161005207e40b385511a820d140388201075e014a038c2292706103c3628a3b14b21534081838314c101be2c0801f000e056c0b0802903f2059c2ca804f1a820d141d7813c809f007c003815b02c200a40fc8167008e154409781310252013c7538e3b22123c3a027c029068a47d43aa86e5059e1ea406f4047803e001c015859502c2056c0b381f900522b440238f78803f001c0b0858d008a15440388a9500862c4c027806f13d6007a027c043152a0134593814f01fa153416787430dc242243a88b2523ea013c1c1906c80e3001c0ad816100ea01c40d48bcd06221f944d484dd04c22fc2038c0070aa213ac0f6807080eb037c56e8ac309ba2b5c13080a70296013c4a440718512432a037cb0d1baa2562036c31b0efe04ac03840539a7a14946a3400780f601d4029800700fa2b5c0378ac2800f01ec029800700ea2eac0368b9880fb01ec0298075000e045403d807d179205040dc407b80f6001c03a8bb1039a2b74129811517e201f60d5847100660dcc320920a80f700d40ad800700f62b5c0f6808c80f701d4003811500f62ae40d584710962080c47a407b82b601d4003811503da06acaa5807b161a00ce0d584710066466a03dc6410966419c5cc845d0df5001e03a8595000e0e2406d815b050601ec2aa8bcd00d301a45f8407b81b60e2417c807d0302012405381bd00f63d245e6846b17e101f60de838304ea19ca03dc15b01b60e241c1807b204a373c592407b82b607b431181ab0942552c580400780ea188c06d815b07120e0c0de8a5900f62b7453c8bf1000e1784a0e407b82b600a40fc8a590a32155405d832d1f062ddc235850080eb056c0e6825301be03ac03d8075071205440d484b308d615547fb4075839a094c03a407b837a01d60a881b7022a49a4021401f92b209845924019803209cc1c1838b06fa0e24002807500fa086412b801f00220c7a00fc44d0b9e175c2e98005003e065c0ca82f3248215fa00fc44d04e608d40c082ef1a320e0c1a184310c4a001408e82f7077e154403d81a70102020c5c084990ba601fc13a857f08d6007c0ec8fee810735f472e81211d8d0206139849d05ee1134218811d03021894002807f10e6020c0408283003d020e13a8344810309cc24e8625010501fe5e9815b179a0ef413a8a6a80f709cc11a819f041601ec706848300fe2f643a08bfa80ff12ec104407d803211342e781d5213a094a03dccfd1a2e048c6d240778126190a03ac37d000a0ea41d782ad043100661be800500320ea41d582a10431003e16d800e808f0b5c007404583be003a017c1d1001d00ae0ab800e80430344007401987060df41c48021001e112402281d303be0ee400c816d020e00949c7823c804b1e6c1174021a57607341298342800b05ac002401985420602002c047039601d431d80770f72003c00c802f06a6011c9188075002200940c0816f0d7601dc05e821926aa06d41a48115018a109431d8441047245a41e082db00d605940fc8461033e00140108a59248a00aa002c3f9095e12b40028a6e80ef0eb400c4075801e006406880c900ea003c023802503f200bc1a992310a1101d600782d30032072c03a844700f501d6007804705a6160400c802f004a072c0cf81150a8601ac03b807500f713cc063407588c201ac212924480a30044a3a8051069606ec03a815a80ef06dc01b947480d7004431180f08057004400e81b71756150c08a802b02b601ac039cb0d03da552a023c00f003200bc0c080d1050100ae56b84ff0ea62b0a012c00f003200bc01284610396067c0de83ad017a11049bc81e31f2600440e0802b022a03640238b0d00af06dc55c954b1775011e2b59356805f072c12940258396094c0c040239b42089c7e440198032)) (q (ReplayFast.packedGroup 5 0x400c800d008a00142ca800715c6008454a800f031a0ed2007c0010b262ae4006804501be38848ca818d045a0f04165800f129100860008ab9001a037c311855109fa13fc55584a70b1a022454a400580320084002800d0056008c01c8ad68047000455c872d158500860008019152a2ae406f8623001a154457185f109b61914555819f049a021200fc001157100760b5800c80370584006401580560032007c42907210036000801d001a052c130800102b6003400d800f020600540db401d800200340078103036e023c0d5801b002200745d88b0d0282015a00ec00102b601cc0db401b8002003c0068103003900660088ae8801f2a540088ae901be07341298ad709ba2b0a006c001001a004401a8ad715d22ae406f81ab23fa2b0a006c001001a06dc0a8842708ce056c00780190249003e000815b001a003c0db815108ce109c00d81a9008649a4254815d035d006e00081b703da061a007c001001a06dc007815b003606a40f680308037000400681b7001e11c408a937903c64e62007c0eb001b000401a8115001a003c0338bc8801b0004007800d17560444130800102b6005601b8a6103d216ac586400f801a003c00084c7022a0034008847106e627ac37d825f20cd003e00081ab01850036000801117760034008800f03aa0054213846701aa006c5989269095206344da401b82b62a0c00cc1e9030d00560088bd8801f2f64000811508ce00fc5fd400d8022034a005c5290b7216ec93540098222000600881bd003200040069286800306f400c800d07120e0c0de800b0026007c1be800f01f207340ff80010042002424c801b00822c94215801480130424083800d03d604040168009028e059c8eb830e804317840068389070606f40058013001e009407c81cd03d615440ff876712ee00848f0810104d5008682f85c1003500061c481bd0016003c012800d003e0424083838303fe13fc01180210016003c0838109003e03e400681cd037a07ac1dc800115ae0e0c06f81ab00460e2427f802500aa132c0808c6f00a10096312810b00d5008e1c181bd039a01e4012401f8016003c07c8383001a07fc1c48425004e189400f801b15ae126402a8021952a2b5c01085dd0eb21e4c5748ae3000e01da010cae102f61374560401b8042006c592402189324f4c312804d12ed007e00685810219006e8359051057e17843129025114627c45b68b7f059a2df2007c1bd0706113400c838b086204b48eb811d054e4c32005c00d039a06f40f58551070607fc1c48181003609cc226862506760e2c2e98431025a003c08e80a5016202cc18c88510b5a095c00583031d3a) (q (ReplayFast.packedGroup 4 0x43a006c001176d00260008b0a800f000c0d4815b001a000400781ed036e154422181af0086166414082b4800b0014003801b0351001e000800302b60014008801b001204540038bb117ea11c400b8bd0800f007c003847117e1001e0008007022a0dcc3c9922b06222c9a004c01b0032002400282611351007e0008bb0803300040a7800d005602bc002801b00322fc42388268803300040028003029e006c05781050095002600280090022006c601400982b6006c00c8009000a000c1a28103001a059c0fc800300520b3c15486dd0129006600d8005035100260ad8003001200047668002801300040db80070be24f2c5864005800200140db8019000e000c2f8815b03da4f2c004801f0b062be200fc001000a06dc00c8007000617c40ad81ed2796155400486230cd60004762400982b6003c002801f031a002200fc001000a06dc00c8007000617c40f693cb0c4600042aa81b700da290a00cc005000600240ad80190022000453287cb161d00660078280800b000c0818004801f011400640058006056c2aa886c8007056c001801b15b9000e007801f000a059c27e81f901be06ec006802b00522ba47b4800308e22b5a007c00d008a00ac1a78001001a037c00284fd005228ec31182f1008a154457180bb0efe04540cf8204800b) (ReplayFast.packedGroup 3 0x74002800d000a2f4c00d8009000a119c00181030002001c126800f0016129c5c640078036001c0018011033e0ac40028b2c8003000c08184670012056c0f98001002e004c04c829b1cb6017c11092351c81004e02c8009800a004400f8bd30012004c00d8bef0012007c0018087142d004e00d84b3000600cc00340098032008426e8008802300140088c06800300040028461004600342338bd28003005400d815b0046000c002801303da00346a680011f15004e00d802317fd003e0078012800300041a64023801e0d3a010c0011755007e0008114803300040db40178002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30714 : (runProg 6 (evenMask 217) (s30714,get4 s30714 0) p30714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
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
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4186 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z5154 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨(R u71 Z2007 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7038,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z293,Z4439,Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3359,(R Z7164 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z454 12),Z4706,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1471 u30 30),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2573,(R Z6749 u68 68),Z2573,Z2573⟩,⟨Z3619,Z7377,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1746 98),(R (R Z5735 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2772,(R Z6838 u68 68),Z2772,Z2772⟩,⟨Z3873,(R Z7561 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4264 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R Z5181 u84 84),Z982,Z982⟩,⟨(R u100 Z2074 100),(R Z6006 u68 68),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3123,Z7064,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z321 71),Z4550,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R u62 Z2360 62),(R Z6494 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z7201,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z548 12),(R Z4914 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1585 91),(R Z5566 u93 93),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2625,(R Z6768 u68 68),Z2625,Z2625⟩,⟨Z3696,Z7418,Z3696,Z3696⟩⟩,⟨⟨(R u12 Z770 12),Z5037,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1790 u36 36),(R (R Z5765 u56 56) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2863 117),(R (R Z6878 u68 68) u111 111),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3923,(R Z7595 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1082,(R Z5222 u93 93),Z1082,Z1082⟩,⟨(R Z2160 u34 34),Z6111,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3231,Z7091,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2425,Z6638,Z2425,Z2425⟩,⟨Z3505,Z7241,Z3505,Z3505⟩⟩,⟨⟨Z629,(R Z4944 u90 90),Z629,Z629⟩,⟨Z1638,Z5610,Z1638,Z1638⟩,⟨Z2658,(R Z6795 u68 68),Z2658,Z2658⟩,⟨Z3758,Z7475,Z3758,Z3758⟩⟩,⟨⟨(R Z809 u76 76),(R Z5066 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6896,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4088 u107 107),Z7700,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z5274 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨(R u126 Z3306 126),(R Z7128 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4662 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),(R Z5407 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6720 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3568,Z7293,Z3568,Z3568⟩⟩,⟨⟨Z679,Z4983,Z679,Z679⟩,⟨Z1658,Z5709,Z1658,Z1658⟩,⟨(R u100 Z2700 100),(R Z6813 u68 68),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3824,Z7513,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5109 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1957 98),Z5821,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6948,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4138 u84 84),(R (R Z7763 u28 28) u111 111),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R (R Z5158 u84 84) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2019 71),Z5868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7043 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z298,Z4452,Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z5329 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2319,Z6386,Z2319,Z2319⟩,⟨Z3378,Z7168,Z3378,Z3378⟩⟩,⟨⟨Z484,(R (R Z4724 u56 56) u120 120),Z484,Z484⟩,⟨(R u126 Z1546 126),(R Z5545 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2585 u34 34),(R (R Z6754 u28 28) u68 68),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3645,(R Z7392 u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),Z5020,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5741,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6843 u28 28) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3877,(R Z7578 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4278 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2089 57),(R Z6022 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z7071,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R Z5366 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2367 62),Z6514,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7205 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z555 12),(R Z4923 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1597 91),(R Z5575 u93 93),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R Z6780 u68 68),Z2642,Z2642⟩,⟨Z3715,Z7428,Z3715,Z3715⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5044 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1817 u107 107),Z5769,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,(R (R Z6882 u68 68) u111 111),Z2868,Z2868⟩,⟨(R Z4058 u90 90),Z7625,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z4312 u90 90),Z88,Z88⟩,⟨(R Z1097 u30 30),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u98 Z2171 98),(R Z6130 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3246,Z7103,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z342 7),(R Z4619 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2458,Z6654,Z2458,Z2458⟩,⟨Z3519,(R Z7248 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1642,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1642,Z1642⟩,⟨Z2662,(R Z6800 u68 68),Z2662,Z2662⟩,⟨Z3763,Z7484,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5075 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2952 121),Z6900,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4097,(R Z7727 u111 111),Z4097,Z4097⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R Z5279 u107 107),Z1124,Z1124⟩,⟨Z2248,(R Z6310 u28 28),Z2248,Z2248⟩,⟨Z3319,(R Z7133 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4674,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2507,(R Z6733 u68 68),Z2507,Z2507⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩,⟨⟨Z686,Z4990,Z686,Z686⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5715,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u117 Z2748 117),(R Z6818 u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3835,Z7518,Z3835,Z3835⟩⟩,⟨⟨Z875,(R (R (R Z5124 u56 56) u84 84) u120 120),Z875,Z875⟩,⟨(R Z1974 u110 110),(R (R Z5835 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7767 u28 28) u111 111),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4242 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R Z5165 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5962 u68 68),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3106,Z7049,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z306 7),Z4466,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6410 u28 28),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3385,Z7189,Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4904 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1557,(R (R Z5553 u93 93) u107 107),Z1557,Z1557⟩,⟨(R u98 Z2596 98),(R Z6760 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3661,Z7405,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1756 98),(R (R Z5751 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u126 Z2816 126),(R (R Z6847 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,(R Z7585 u111 111),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u90 90),Z35,Z35⟩,⟨(R Z1046 u53 53),(R Z5195 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2119 121),Z6058,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z7078,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4584,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z5373 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2406,Z6526,Z2406,Z2406⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z564 12),Z4930,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1614,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1614,Z1614⟩,⟨Z2646,(R Z6786 u68 68),Z2646,Z2646⟩,⟨Z3735,Z7442,Z3735,Z3735⟩⟩,⟨⟨Z794,Z5050,Z794,Z794⟩,⟨(R u100 Z1849 100),(R (R Z5776 u56 56) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2939 57),Z6887,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4068 u93 93),Z7641,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5244 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2194,Z6173,Z2194,Z2194⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7108 u28 28),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4639 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1368 91),(R Z5396 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2465,Z6682,Z2465,Z2465⟩,⟨Z3533,(R Z7255 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z653,(R Z4969 u93 93),Z653,Z653⟩,⟨Z1649,Z5632,Z1649,Z1649⟩,⟨Z2666,(R Z6804 u68 68),Z2666,Z2666⟩,⟨Z3780,Z7494,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5081 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),(R Z5806 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2957 121),Z6906,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4114,(R Z7748 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z267,(R Z4419 u93 93),Z267,Z267⟩,⟨Z1128,Z5286,Z1128,Z1128⟩,⟨(R u12 Z2255 12),Z6334,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3328,Z7141,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4683 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),(R Z5515 u93 93),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2542 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7322 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z695,Z5005,Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z5723 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2758 117),(R (R Z6829 u28 28) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3858,(R Z7527 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z887,(R Z5141 u84 84),Z887,Z887⟩,⟨(R u7 Z1986 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z6986,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4166 u84 84),Z7833,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4258 u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R (R (R Z5175 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨(R u100 Z2061 100),(R Z5982 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3118,Z7054,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4541 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5339 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2351 62),Z6442,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩,⟨⟨(R Z519 u27 27),(R Z4910 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),(R Z5560 u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,(R Z6764 u68 68),Z2613,Z2613⟩,⟨Z3689,Z7409,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5033 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1765,Z1765⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6869 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3886,(R Z7591 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z5201 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z7083,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4594 u107 107),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2411,(R Z6562 u28 28),Z2411,Z2411⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨Z609,(R (R Z4938 u90 90) u93 93),Z609,Z609⟩,⟨Z1633,Z5602,Z1633,Z1633⟩,⟨Z2652,(R Z6791 u68 68),Z2652,Z2652⟩,⟨Z3753,(R (R Z7450 u28 28) u111 111),Z3753,Z3753⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5059 u84 84) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R Z5786 u56 56) u120 120),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u57 Z2943 57),(R Z6891 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4082,(R Z7693 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4387 u93 93) u107 107),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1112,(R (R Z5265 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨(R u126 Z3293 126),Z7123,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4646,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1373 91),(R Z5401 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2480 u64 64),(R Z6713 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3550,(R Z7287 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z665,(R (R (R Z4976 u56 56) u93 93) u120 120),Z665,Z665⟩,⟨Z1653,(R (R Z5644 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2681,(R (R Z6808 u28 28) u68 68),Z2681,Z2681⟩,⟨Z3818,Z7501,Z3818,Z3818⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5087 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1927,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1927,Z1927⟩,⟨(R (R u121 Z2964 121) u125 125),Z6932,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4124 u84 84),(R (R Z7756 u28 28) u111 111),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z287,Z4431,Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,Z6354,Z2280,Z2280⟩,⟨Z3351,Z7156,Z3351,Z3351⟩⟩,⟨⟨Z440,Z4692,Z440,Z440⟩,⟨Z1461,(R Z5532 u93 93),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6745 u68 68) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩,⟨⟨(R Z703 u110 110),Z5010,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6834 u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3863,Z7535,Z3863,Z3863⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5148 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4187 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z5155 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2010 71),(R (R Z5861 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7039,Z3071,Z3071⟩⟩,⟨⟨Z294,Z4443,Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),Z4708,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1472 u30 30),(R Z5540 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2581 u34 34),(R Z6750 u68 68),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3620,Z7384,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5736,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R u62 Z2789 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3874,Z7562,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4274 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5182 u84 84),Z983,Z983⟩,⟨(R Z2080 u120 120),(R Z6010 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7068,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4554 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R Z5363 u90 90),Z1199,Z1199⟩,⟨(R u62 Z2362 62),Z6498,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3433,Z7202,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z550 12),(R Z4915 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1586 91),(R Z5567 u93 93),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2629,(R (R Z6769 u28 28) u68 68),Z2629,Z2629⟩,⟨Z3708,Z7419,Z3708,Z3708⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5039 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,Z5766,Z1791,Z1791⟩,⟨(R u117 Z2864 117),(R Z6879 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3971,(R Z7596 u28 28),Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R Z5225 u93 93),Z1083,Z1083⟩,⟨(R Z2161 u34 34),Z6114,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3232 u64 64),Z7096,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2426,(R Z6642 u111 111),Z2426,Z2426⟩,⟨Z3506,Z7243,Z3506,Z3506⟩⟩,⟨⟨Z632,(R Z4945 u90 90),Z632,Z632⟩,⟨Z1639,(R (R Z5614 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2659,(R (R Z6796 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3759,(R Z7476 u111 111),Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1893,(R Z5795 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z6897,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4091,(R Z7715 u111 111),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨Z2243,Z6226,Z2243,Z2243⟩,⟨(R Z3315 u120 120),(R Z7130 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4663 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6722 u68 68),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨Z680,Z4985,Z680,Z680⟩,⟨Z1659,Z5710,Z1659,Z1659⟩,⟨(R u100 Z2706 100),(R Z6814 u68 68),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3825,Z7515,Z3825,Z3825⟩⟩,⟨⟨Z864,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z864,Z864⟩,⟨(R u98 Z1962 98),(R (R Z5825 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6955,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4140 u84 84),(R Z7764 u28 28),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4219 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R (R Z5160 u84 84) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2022 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7044,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4458 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z5330 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2320,Z6394,Z2320,Z2320⟩,⟨Z3380,(R Z7171 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4726 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5546 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2586 u34 34),(R Z6755 u68 68),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3647,Z7393,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R Z5021 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5742,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3878,Z7581,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4279 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),(R Z7072 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4578 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2368 62),Z6518,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7210,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z557 12),Z4926,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1598 91),(R Z5576 u93 93),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2643,(R Z6781 u68 68),Z2643,Z2643⟩,⟨Z3716,(R Z7434 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u12 Z777 12),Z5045,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R (R Z5771 u56 56) u120 120),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2869,Z6884,Z2869,Z2869⟩,⟨(R Z4059 u90 90),(R Z7627 u111 111),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4370 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5233 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z2177 98),Z6142,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3255,(R Z7104 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z343 7),Z4624,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2459,Z6658,Z2459,Z2459⟩,⟨Z3521,(R Z7252 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z650 u93 93),(R Z4950 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1643,(R Z5623 u107 107),Z1643,Z1643⟩,⟨Z2663,(R Z6801 u68 68),Z2663,Z2663⟩,⟨Z3764,Z7485,Z3764,Z3764⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5078 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1903 117),(R Z5800 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),Z6902,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4098,(R Z7736 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1125,Z1125⟩,⟨(R u12 Z2249 12),Z6322,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,(R (R Z7134 u28 28) u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1389 91),(R Z5510 u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2509 57),(R Z6734 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩,⟨⟨Z689,Z5002,Z689,Z689⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5716,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u117 Z2749 117),(R Z6820 u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3837,Z7520,Z3837,Z3837⟩⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨Z1977,(R (R Z5836 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4155 u84 84) u107 107),Z7787,(R (R Z4155 u84 84) u107 107),(R (R Z4155 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4243 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5970 u68 68),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3115,(R Z7050 u111 111),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z309 7),Z4467,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6422,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3386,Z7191,Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4905 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1563,Z1563⟩,⟨(R u98 Z2602 98),(R (R Z6761 u68 68) u111 111),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3663,Z7406,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),Z5029,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1757 98),(R Z5754 u107 107),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u126 Z2818 126),(R Z6852 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3882,Z7586,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4286 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),(R Z5198 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2126 121),Z6074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z7079 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4586,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5375 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2407,Z6530,Z2407,Z2407⟩,⟨Z3456,Z7222,Z3456,Z3456⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4932,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5586 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6788 u68 68),Z2647,Z2647⟩,⟨Z3737,(R Z7446 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z798,(R (R Z5054 u56 56) u120 120),Z798,Z798⟩,⟨(R u100 Z1850 100),Z5777,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2940 57),Z6888,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4071,(R Z7690 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨(R (R Z3261 u111 111) u125 125),Z7112,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4640 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1369 91),(R Z5397 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,⟨Z3545,Z7261,Z3545,Z3545⟩⟩,⟨⟨Z654,(R (R Z4970 u93 93) u107 107),Z654,Z654⟩,⟨Z1650,(R (R Z5635 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2668,(R Z6805 u68 68),Z2668,Z2668⟩,⟨Z3782,Z7496,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5082 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2961 121),Z6911,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4118,(R Z7750 u28 28),Z4118,Z4118⟩⟩⟩,⟨⟨⟨Z268,(R Z4420 u93 93),Z268,Z268⟩,⟨Z1129,(R (R Z5289 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u12 Z2258 12),Z6335,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4684 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6739 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3610,Z7326,Z3610,Z3610⟩⟩,⟨⟨(R Z700 u110 110),Z5006,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5724 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2761 117),(R Z6830 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3859,(R (R Z7528 u28 28) u111 111),Z3859,Z3859⟩⟩,⟨⟨Z897,(R (R (R Z5145 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6987,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4170 u84 84),(R Z7837 u111 111),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4260 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z5176 u84 84),Z976,Z976⟩,⟨(R u100 Z2067 100),(R Z5986 u68 68),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3119,Z7055,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4543 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5341 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2354 62),Z6446,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z7198,Z3424,Z3424⟩⟩,⟨⟨(R u91 Z531 91),(R Z4911 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1578 u27 27),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2619,(R Z6765 u68 68),Z2619,Z2619⟩,⟨Z3690,Z7412,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R Z5759 u107 107),Z1779,Z1779⟩,⟨(R Z2850 u56 56),(R Z6874 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3903 u84 84),(R Z7592 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨Z2143,Z6106,Z2143,Z2143⟩,⟨(R u126 Z3208 126),Z7084,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4598 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5380 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2413,Z6574,Z2413,Z2413⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4939 u90 90),Z620,Z620⟩,⟨Z1634,(R (R Z5605 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2655,(R Z6792 u68 68),Z2655,Z2655⟩,⟨Z3754,(R Z7451 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z806 u76 76),(R Z5060 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R Z5787 u56 56) u120 120),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u57 Z2944 57),Z6892,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4083,(R (R Z7694 u28 28) u111 111),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4388 u93 93) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1113,Z5266,Z1113,Z1113⟩,⟨Z2206,Z6190,Z2206,Z2206⟩,⟨(R u126 Z3294 126),Z7124,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4647,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1375 91),(R Z5402 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2498,(R Z6717 u68 68),Z2498,Z2498⟩,⟨Z3563,Z7288,Z3563,Z3563⟩⟩,⟨⟨(R Z675 u30 30),Z4980,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,(R (R Z5650 u56 56) u120 120),Z1655,Z1655⟩,⟨(R (R Z2687 u36 36) u56 56),(R Z6809 u68 68),(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,⟨Z3821,Z7508,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5104 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5816 u107 107),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6934,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7759 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z288,Z4432,Z288,Z288⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6358,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4699 u56 56) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1464,(R Z5534 u93 93),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6746 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3615,Z7348,Z3615,Z3615⟩⟩,⟨⟨(R Z704 u110 110),Z5011,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u100 (R u98 Z1739 98) 100),Z5730,(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6835 u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3864,Z7557,Z3864,Z3864⟩⟩,⟨⟨(R Z913 u84 84),(R Z5149 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5851 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6996 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4188 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5156 u84 84),Z940,Z940⟩,⟨(R u71 Z2013 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3092 u64 64),Z7040,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z295,Z4446,Z295,Z295⟩,⟨(R u7 Z1148 7),Z5312,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,Z6378,Z2316,Z2316⟩,⟨Z3373,Z7166,Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4722 u56 56) u120 120),Z459,Z459⟩,⟨(R u126 Z1541 126),(R (R Z5542 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2582,(R Z6751 u68 68),Z2582,Z2582⟩,⟨Z3642,(R Z7385 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5018 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 (R u98 Z1750 98) 100),Z5737,(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨(R u62 Z2790 62),(R (R Z6841 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,Z7563,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4275 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R (R Z5184 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨Z2083,(R Z6014 u68 68),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7069,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4555 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5364 u90 90) u107 107),Z1203,Z1203⟩,⟨(R u62 Z2364 62),Z6506,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3434,Z7203,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1588,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1588,Z1588⟩,⟨Z2632,(R Z6774 u68 68),Z2632,Z2632⟩,⟨Z3710,(R Z7420 u111 111),Z3710,Z3710⟩⟩,⟨⟨Z773,Z5041,Z773,Z773⟩,⟨(R u100 Z1794 100),Z5767,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2865 117),(R Z6880 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z4054,(R Z7615 u111 111),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4310 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1088,(R Z5227 u93 93),Z1088,Z1088⟩,⟨(R Z2162 u34 34),Z6118,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3233 u64 64),(R Z7097 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4614 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5388 u90 90) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2427,Z6646,Z2427,Z2427⟩,⟨Z3509,Z7244,Z3509,Z3509⟩⟩,⟨⟨(R Z646 u93 93),(R Z4946 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1640,Z5615,Z1640,Z1640⟩,⟨Z2660,(R Z6797 u68 68),Z2660,Z2660⟩,⟨Z3760,Z7481,Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨(R Z1894 u53 53),(R Z5796 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2949 121),(R Z6898 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4095,Z7723,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4402 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z5276,Z1121,Z1121⟩,⟨Z2245,Z6294,Z2245,Z2245⟩,⟨Z3317,(R Z7131 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),Z4670,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1385 91),(R Z5411 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6724 u68 68),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3570,Z7296,Z3570,Z3570⟩⟩,⟨⟨Z681,(R (R Z4988 u56 56) u120 120),Z681,Z681⟩,⟨(R u1 Z1672 1),Z5711,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6815 u68 68) u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3830,Z7516,Z3830,Z3830⟩⟩,⟨⟨Z866,(R (R Z5113 u84 84) u93 93),Z866,Z866⟩,⟨(R u98 Z1963 98),Z5827,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6957,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4150 u84 84),(R Z7765 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z954 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2030,(R Z5954 u68 68),Z2030,Z2030⟩,⟨Z3102,Z7047,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4459 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2321,Z6398,Z2321,Z2321⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4727 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1553,Z1553⟩,⟨(R u98 Z2589 98),(R Z6757 u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3649,Z7398,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R Z5023 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R (R Z5744 u56 56) u120 120),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3879,Z7583,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4280 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5192 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6031,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),Z7075,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4579 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5371 u90 90),Z1210,Z1210⟩,⟨Z2402,Z6519,Z2402,Z2402⟩,⟨Z3451,Z7211,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z559 12),Z4927,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1603 u93 93),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2644,(R Z6782 u68 68),Z2644,Z2644⟩,⟨Z3722,Z7439,Z3722,Z3722⟩⟩,⟨⟨Z787,Z5046,Z787,Z787⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5772,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R Z2876 u120 120),Z6885,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R Z4060 u90 90),Z7638,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5234 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2185 u110 110),Z6154,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7105,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4637 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2461,Z6666,Z2461,Z2461⟩,⟨Z3524,(R Z7253 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z651 u93 93),(R Z4951 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1644,Z5625,Z1644,Z1644⟩,⟨Z2664,(R Z6802 u68 68),Z2664,Z2664⟩,⟨Z3776,Z7490,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1905 117),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4110 u56 56) u120 120),(R Z7737 u28 28),(R (R Z4110 u56 56) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4414 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R Z5283 u107 107),Z1126,Z1126⟩,⟨(R u12 Z2252 12),Z6326,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,(R Z7135 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4681 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),(R Z5511 u93 93),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2535 121),(R Z6735 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7314,Z3595,Z3595⟩⟩,⟨⟨Z690,(R Z5003 u107 107),Z690,Z690⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5718 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u117 Z2751 117),(R Z6822 u68 68),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3841,(R Z7524 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z879,(R Z5138 u84 84),Z879,Z879⟩,⟨(R u7 Z1981 7),Z5837,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6978,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4162 u84 84),(R Z7824 u111 111),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4250,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5172 u84 84),Z971,Z971⟩,⟨(R u100 Z2057 100),(R Z5974 u68 68),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3116,Z7051,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z314 7),Z4524,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6434,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3388,(R Z7192 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4907 u84 84) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1568,(R (R Z5557 u93 93) u107 107),Z1568,Z1568⟩,⟨(R u98 Z2605 98),(R Z6762 u68 68),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3670,Z7407,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z736 71),Z5030,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1758 98),(R Z5755 u107 107),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2825,(R Z6864 u68 68),Z2825,Z2825⟩,⟨Z3883,(R Z7588 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),(R (R Z5199 u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7080,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4587,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5376 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2408,(R Z6554 u28 28),Z2408,Z2408⟩,⟨Z3458,Z7223,Z3458,Z3458⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4934 u56 56) u120 120),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2649,(R Z6789 u68 68),Z2649,Z2649⟩,⟨Z3739,(R Z7448 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z799,(R (R Z5055 u56 56) u120 120),Z799,Z799⟩,⟨(R u100 Z1852 100),Z5778,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2941 57),Z6889,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4072,(R Z7691 u28 28),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z5258,Z1107,Z1107⟩,⟨Z2198,Z6175,Z2198,Z2198⟩,⟨(R (R Z3263 u111 111) u125 125),Z7114,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4642,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1370 91),(R Z5398 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2475 u64 64),(R Z6702 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,(R Z7275 u111 111),Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z4971 u93 93),Z657,Z657⟩,⟨Z1651,Z5637,Z1651,Z1651⟩,⟨Z2670,(R Z6806 u68 68),Z2670,Z2670⟩,⟨Z3783,Z7497,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5810 u107 107),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6920,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4119,(R (R Z7751 u28 28) u111 111),Z4119,Z4119⟩⟩⟩,⟨⟨⟨Z269,Z4427,Z269,Z269⟩,⟨(R u7 Z1132 7),Z5292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2261 12),Z6342,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1427 91),(R Z5519 u93 93),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2547 121),(R Z6743 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7333 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z701 u110 110),Z5007,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1701 65),Z5725,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2764 117),(R Z6832 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3860,(R Z7529 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z909,(R Z5146 u84 84),Z909,Z909⟩,⟨(R u7 Z1990 7),Z5842,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6988,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4172 u84 84),Z7838,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4262 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R Z5177 u84 84),Z977,Z977⟩,⟨(R u100 Z2069 100),(R (R Z5990 u28 28) u68 68),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3120,Z7056,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z319 71),Z4546,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5343 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u62 Z2356 62),Z6450,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z7199 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4912 u84 84) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u27 27),(R Z5564 u93 93),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2620,(R Z6766 u68 68),Z2620,Z2620⟩,⟨Z3691,(R Z7413 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),Z5035,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),Z5761,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2851 u53 53),(R (R Z6875 u68 68) u111 111),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R Z3911 u90 90),(R Z7593 u28 28),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5206 u90 90),Z1077,Z1077⟩,⟨(R Z2157 u34 34),Z6107,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7085 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4599 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R Z5382 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2420,Z6594,Z2420,Z2420⟩,⟨Z3501,Z7234,Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4941 u90 90),Z621,Z621⟩,⟨Z1635,(R Z5608 u107 107),Z1635,Z1635⟩,⟨Z2656,(R Z6793 u68 68),Z2656,Z2656⟩,⟨Z3756,Z7470,Z3756,Z3756⟩⟩,⟨⟨(R Z807 u76 76),(R Z5063 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1861 100),(R Z5790 u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2945 57),Z6894,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4084,(R Z7695 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z194,(R Z4391 u93 93),Z194,Z194⟩,⟨Z1114,Z5267,Z1114,Z1114⟩,⟨Z2207,(R Z6194 u28 28),Z2207,Z2207⟩,⟨(R u126 Z3302 126),(R Z7125 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨(R u91 Z1376 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2499,(R Z6718 u68 68),Z2499,Z2499⟩,⟨Z3564,Z7289,Z3564,Z3564⟩⟩,⟨⟨(R Z676 u30 30),Z4981,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,(R (R Z5651 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2694,(R Z6811 u68 68),Z2694,Z2694⟩,⟨Z3822,Z7510,Z3822,Z3822⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5105 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1949 u34 34),Z5817,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6935,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4134 u84 84) u93 93),(R (R Z7760 u28 28) u111 111),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z289,(R Z4434 u107 107),Z289,Z289⟩,⟨(R u7 Z1141 7),Z5302,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2285 100),Z6359,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3353,Z7161,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),Z4702,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1469 u30 30),(R Z5535 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,(R Z6747 u68 68),Z2560,Z2560⟩,⟨Z3616,(R Z7356 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5012 u107 107),Z705,Z705⟩,⟨(R u100 (R u98 Z1740 98) 100),Z5732,(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6836 u68 68) u111 111),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3866,(R Z7558 u111 111),Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5150 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5852,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7016,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4199 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R (R Z5157 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2016 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7042,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z296,Z4448,Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,Z6382,Z2318,Z2318⟩,⟨Z3375,(R Z7167 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z473,(R (R Z4723 u56 56) u120 120),Z473,Z473⟩,⟨(R u126 Z1542 126),(R Z5543 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u34 34),(R Z6753 u68 68),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3644,Z7386,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R u98 Z1751 98) 100),(R (R Z5740 u56 56) u120 120),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨(R u62 Z2792 62),(R (R Z6842 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3876,(R Z7568 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z5186 u84 84),Z989,Z989⟩,⟨(R u57 Z2086 57),(R Z6015 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7070,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5365 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2365 62),Z6510,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,Z7204,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z553 12),(R Z4919 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1589,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1589,Z1589⟩,⟨Z2640,(R Z6779 u68 68),Z2640,Z2640⟩,⟨Z3713,Z7421,Z3713,Z3713⟩⟩,⟨⟨Z774,Z5042,Z774,Z774⟩,⟨(R u100 Z1797 100),Z5768,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2866 117),(R (R Z6881 u68 68) u111 111),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨(R Z4057 u90 90),Z7623,(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4311 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1095,(R Z5229 u93 93),Z1095,Z1095⟩,⟨(R u98 Z2164 98),Z6126,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3234 u64 64),Z7102,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4618 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,(R (R Z5389 u90 90) u107 107),Z1296,Z1296⟩,⟨Z2454,Z6650,Z2454,Z2454⟩,⟨Z3515,(R Z7245 u111 111),Z3515,Z3515⟩⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨Z1641,(R Z5617 u107 107),Z1641,Z1641⟩,⟨Z2661,(R Z6799 u68 68),Z2661,Z2661⟩,⟨Z3762,(R Z7483 u111 111),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5072 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u53 53),(R Z5797 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z6899,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4096,Z7725,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R Z5278 u107 107),Z1123,Z1123⟩,⟨(R u12 Z2246 12),Z6306,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3318,(R Z7132 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),Z4671,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2506 u110 110),(R Z6731 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨(R u1 Z1675 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2746 117),(R Z6816 u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3833,Z7517,Z3833,Z3833⟩⟩,⟨⟨Z873,(R Z5121 u84 84),Z873,Z873⟩,⟨(R u98 Z1969 98),(R (R Z5829 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4151 u84 84),(R (R Z7766 u28 28) u111 111),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4230,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R (R Z5163 u84 84) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2052 u36 36),(R Z5958 u68 68),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3104,Z7048,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z305 7),Z4462,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5332 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3384,Z7188,Z3384,Z3384⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4730,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1555,(R Z5550 u93 93),Z1555,Z1555⟩,⟨Z2590,(R Z6759 u68 68),Z2590,Z2590⟩,⟨Z3651,Z7400,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1755 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u126 Z2815 126),(R (R Z6846 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3880,Z7584,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5194 u90 90) u93 93),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7077,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R Z5372 u90 90),Z1222,Z1222⟩,⟨Z2404,(R Z6522 u111 111),Z2404,Z2404⟩,⟨Z3452,Z7216,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z561 12),Z4929,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1606,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1606,Z1606⟩,⟨Z2645,(R (R Z6783 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3733,Z7440,Z3733,Z3733⟩⟩,⟨⟨Z788,(R (R Z5048 u56 56) u120 120),Z788,Z788⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5774,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u57 Z2938 57),Z6886,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4067 u93 93),Z7639,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨(R Z3259 u125 125),Z7107,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4638 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2463,Z6670,Z2463,Z2463⟩,⟨Z3531,(R (R Z7254 u28 28) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z652,(R Z4968 u93 93),Z652,Z652⟩,⟨Z1646,(R (R Z5629 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2665,(R (R Z6803 u68 68) u111 111),Z2665,Z2665⟩,⟨Z3778,(R Z7491 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5080 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1909 117),(R Z5805 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4111 u56 56) u120 120),(R (R Z7738 u28 28) u111 111),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z247,(R Z4418 u93 93),Z247,Z247⟩,⟨Z1127,(R Z5284 u107 107),Z1127,Z1127⟩,⟨Z2254,Z6333,Z2254,Z2254⟩,⟨Z3327,(R Z7136 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4682 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R (R Z5512 u93 93) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6737 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7316,Z3596,Z3596⟩⟩,⟨⟨Z692,Z5004,Z692,Z692⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u117 Z2757 117),(R Z6825 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3854,(R Z7526 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z882,(R Z5140 u84 84),Z882,Z882⟩,⟨(R u7 Z1984 7),Z5838,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6980,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4163 u84 84),(R Z7827 u111 111),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4251,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5173 u84 84),Z973,Z973⟩,⟨Z2058,(R Z5978 u68 68),Z2058,Z2058⟩,⟨Z3117,Z7053,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z316 7),Z4528,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6435,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3390,Z7195,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z497 12),(R Z4908 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1569,(R (R Z5558 u93 93) u107 107),Z1569,Z1569⟩,⟨Z2608,(R Z6763 u68 68),Z2608,Z2608⟩,⟨Z3677,(R Z7408 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z739 71),Z5031,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1763 98),(R Z5756 u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6866 u68 68) u111 111),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3885,(R Z7590 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4290 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),(R Z5200 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2131 u107 107),Z6086,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3204 126),Z7082,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4590 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1232 u120 120),(R Z5377 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2409,(R (R Z6557 u28 28) u111 111),Z2409,Z2409⟩,⟨Z3495,(R Z7224 u111 111),Z3495,Z3495⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5600,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R (R Z6790 u68 68) u111 111),Z2651,Z2651⟩,⟨Z3741,(R Z7449 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z800,(R (R Z5057 u84 84) u90 90),Z800,Z800⟩,⟨(R u100 (R u98 Z1855 98) 100),(R (R Z5780 u56 56) u120 120),(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨(R u57 Z2942 57),Z6890,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4081,(R Z7692 u28 28),Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4386 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨Z2200,Z6178,Z2200,Z2200⟩,⟨(R u126 Z3291 126),(R Z7118 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4644,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2477 u64 64),Z6710,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3547,Z7279,Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z4973 u93 93),Z663,Z663⟩,⟨Z1652,(R (R Z5640 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2675,(R Z6807 u68 68),Z2675,Z2675⟩,⟨Z3794,Z7499,Z3794,Z3794⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5086 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6928,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4122 u84 84),(R Z7753 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z270,Z4430,Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2279 100),Z6350,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3341,(R Z7155 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z436,Z4690,Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5520 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z6744 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5009 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1703 65),Z5726,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6833 u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3861,(R Z7530 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5147 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6990,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7849 u111 111),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4263 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R (R Z5180 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨Z2071,(R Z6002 u68 68),Z2071,Z2071⟩,⟨Z3121,(R Z7058 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,(R Z5346 u90 90),Z1187,Z1187⟩,⟨(R u62 Z2358 62),Z6486,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z547 12),(R Z4913 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1584 91),(R Z5565 u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,(R Z6767 u68 68),Z2623,Z2623⟩,⟨Z3694,Z7416,Z3694,Z3694⟩⟩,⟨⟨Z758,Z5036,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5762,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2862 117),(R Z6876 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨(R Z3919 u93 93),(R (R Z7594 u28 28) u111 111),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5207 u90 90),Z1079,Z1079⟩,⟨Z2159,Z6110,Z2159,Z2159⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,Z6630,Z2423,Z2423⟩,⟨Z3503,(R Z7238 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z626,(R Z4942 u90 90),Z626,Z626⟩,⟨Z1637,Z5609,Z1637,Z1637⟩,⟨Z2657,(R Z6794 u68 68),Z2657,Z2657⟩,⟨Z3757,(R Z7471 u111 111),Z3757,Z3757⟩⟩,⟨⟨Z808,(R Z5065 u84 84),Z808,Z808⟩,⟨(R u100 (R Z1869 u68 68) 100),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨(R u57 Z2946 57),Z6895,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4087 u107 107),(R Z7696 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4394 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z5271,Z1115,Z1115⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z7126,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4661 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R Z5406 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6719 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3566,(R Z7291 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),(R Z4982 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1657,Z5652,Z1657,Z1657⟩,⟨(R u100 Z2695 100),(R Z6812 u68 68),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3823,(R Z7512 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5108 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1951 98),(R (R Z5820 u56 56) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6942,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7761 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z290,(R Z4436 u107 107),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6362 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3357,Z7163,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z453 12),Z4704,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1470 u30 30),(R Z5536 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2564,(R Z6748 u68 68),Z2564,Z2564⟩,⟨Z3618,(R Z7360 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 (R u98 Z1741 98) 100),Z5733,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6837 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3868,Z7559,Z3868,Z3868⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5151 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7024 u111 111),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4184 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30714 ok30714)
