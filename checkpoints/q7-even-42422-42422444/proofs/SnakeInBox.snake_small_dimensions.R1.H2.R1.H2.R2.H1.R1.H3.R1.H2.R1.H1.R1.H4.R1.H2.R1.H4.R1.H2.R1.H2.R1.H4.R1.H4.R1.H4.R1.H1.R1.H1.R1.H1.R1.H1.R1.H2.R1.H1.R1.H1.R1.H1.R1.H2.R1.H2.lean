import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776899422322716) (lf 127555698065428) (lf 90117)) (node (lf 87046201075363972785569808) (lf 918820093004709916) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4899512329) (lf 136347898544182) (lf 4899512329) (lf 4899512329)) (node (lf 16712130791) (lf 1130493676758532122) (lf 16712130791) (lf 16712130791))) (node (node (lf 900803498022609030) (lf 9060565044) (lf 7305766421785276301338) (lf 900803498022609030)) (node (lf 164929764360204) (lf 123158724870216) (lf 164929764360204) (lf 164929764360204)) (node (lf 14698569923) (lf 1035940071327039564) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 1130514568553513002) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 7114227723) (lf 15571026096) (lf 10403111059)) (node (lf 136902151184537) (lf 94566456393772) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008928926708908190) (lf 9150593986731289870426) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 792714907404632072) (lf 3473723) (lf 3473723))) (node (node (lf 85232590831888008332066826) (lf 837753097467363352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194305118384) (lf 1117015860944044084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136355080077512) (lf 1130512367248523272) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 6124985642184786214924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 1105972) (lf 747680004065984534) (lf 1204359)) (node (lf 15235080355) (lf 85770363551772) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 8486484160886587736122) (lf 50032947060803) (lf 50032947060803)) (node (lf 9445854496202495295672) (lf 16845766688) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95118293082253) (lf 123151745204235) (lf 14497021984) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 15033172052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930377) (lf 1026932873683042380) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162391) (lf 138001461477438) (lf 3162391) (lf 3162391))) (node (node (lf 702645114753925252) (lf 1008926172358901850) (lf 127557845893182) (lf 702645114753925252)) (node (lf 103916399583387) (lf 109955995058228) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1117015861346893920) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 693629111553441800) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236557) (lf 83571340115992) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 900825483422728246) (lf 14161584323) (lf 14161584323)) (node (lf 8523702375) (lf 138000521592844) (lf 8523702375) (lf 8523702375)) (node (lf 3375485) (lf 972862191302819852) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 891813891356016662) (lf 2483134469)) (node (lf 125355399856260) (lf 15435874356) (lf 125355399856260) (lf 125355399856260)) (node (lf 5167996997) (lf 8412697187890150195264) (lf 5167996997) (lf 5167996997)) (node (lf 2105533) (lf 134702523777060) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 102261695397899) (lf 101166882258980) (lf 1187975)) (node (lf 106114751783085) (lf 125359358771296) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696388194831515674) (lf 119855223881812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211553) (lf 1130525565012131902) (lf 3211553) (lf 3211553))) (node (node (lf 86871620378758) (lf 1117018060974129252) (lf 86871620378758) (lf 86871620378758)) (node (lf 1564735) (lf 1008916274136809524) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 16845766773) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 1044926382142177288) (lf 3391829) (lf 3391829))) (node (node (lf 990895282651873428) (lf 10469425180) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 1026932871938015286) (lf 46734412128261) (lf 46734412128261)) (node (lf 2023669) (lf 138000521658388) (lf 2023669) (lf 2023669)) (node (lf 112159246352395) (lf 7305766414088694906892) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 188423) (lf 9060139060) (lf 765696601867157530) (lf 188423)) (node (lf 90067113590792198824411146) (lf 109963645616186) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 1026930672914825288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3162371) (lf 1130507971215212582) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 1008916276754251848) (lf 7305793449980110340134) (lf 2214731789)) (node (lf 12550824083) (lf 94566456131628) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 1117012562409111638) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 16443572440) (lf 3440941) (lf 3440941))) (node (node (lf 119307280490633) (lf 10200989720) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935583406) (lf 7114227764) (lf 105565935583406) (lf 105565935583406)) (node (lf 135805324288199) (lf 1103473177297993736) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277151) (lf 7305766411889671651336) (lf 3277151) (lf 3277151))) (node (node (lf 12819095707) (lf 774704904928591900) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 8456421430) (lf 56630687899719) (lf 56630687899719)) (node (lf 991349) (lf 1130493676490096662) (lf 991349) (lf 991349)) (node (lf 83571944095768) (lf 101165002129428) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 155659) (lf 85767544340491) (lf 1044942875622146068) (lf 155659)) (node (lf 6644080675) (lf 85770363371548) (lf 6644080675) (lf 6644080675)) (node (lf 128107668906183) (lf 9150449853951027707962) (lf 128107668906183) (lf 128107668906183)) (node (lf 206716307161204) (lf 138001058578458) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 352267) (lf 8456142859) (lf 8191246166121964421146) (lf 352267)) (node (lf 130304007577771) (lf 13422805064) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 981896874993303628) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244301) (lf 12349472891) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 119855827861590) (lf 891820490707484740) (lf 14161240211)) (node (lf 136352328261784) (lf 94566456410156) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510338081) (lf 1035947768177016922) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 7305577260705321746440) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 981868287690719256) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231119024) (lf 126452293746740) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 58830516477995) (lf 1130525561388253192) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 7010429357724455305228) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 12482723851) (lf 999881586956828694) (lf 1335435)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 12175328511995280900106) (lf 1035930175990972474) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1007707) (lf 134703328296992) (lf 1007707) (lf 1007707))) (node (node (lf 112711552835717) (lf 8456159243) (lf 118760006991904) (lf 112711552835717)) (node (lf 3154468903) (lf 16643981396) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007624) (lf 112158642618444) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293463) (lf 138002266783818) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 119855223881739) (lf 1044943978355015748) (lf 85771907383428)) (node (lf 102816351084699) (lf 123151745204276) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 1117018060370149476) (lf 7181459491) (lf 7181459491)) (node (lf 3293511) (lf 101164196823048) (lf 3293511) (lf 3293511))) (node (node (lf 1279039888305635340) (lf 83571340132376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 1116998268757737526) (lf 15235342531) (lf 15235342531)) (node (lf 958563) (lf 1103490769752735756) (lf 958563) (lf 958563)) (node (lf 3473789) (lf 118756651302924) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 7305766419586253045782) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 12482723894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 1008911876761583680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941725) (lf 1130512369127571492) (lf 1941725) (lf 1941725))) (node (node (lf 1302667) (lf 105562176651328) (lf 1044942876695887908) (lf 1302667)) (node (lf 97318457409680) (lf 15301689444) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 125351439925332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 134704671522884) (lf 3178789) (lf 3178789))) (node (node (lf 13745439023113) (lf 126452293746699) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 112155823800372) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003056068993060733092) (lf 138003608412254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 882802293115224072) (lf 3539285) (lf 3539285))) (node (node (lf 1302559) (lf 10469670940) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 112158642372662) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007219) (lf 1130507970007253012) (lf 2007219) (lf 2007219)) (node (lf 702645113813434392) (lf 972886380558991372) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1237127) (lf 105562176487476) (lf 7305649328194964455450) (lf 1237127)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (node (lf 122059683872966) (lf 981894677043822664) (lf 122059683872966) (lf 122059683872966)) (node (lf 3227907) (lf 1130512369261789222) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 109960223506504) (lf 999917875672891430) (lf 270353)) (node (lf 11363716796102272647188) (lf 94566456148012) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701911) (lf 123152416637014) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 5682227753418909384712) (lf 3391797) (lf 3391797))) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015844126878) (lf 123151745466420) (lf 105015844126878) (lf 105015844126878)) (node (lf 1108013067185963174) (lf 138000521560072) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440993) (lf 1044942874816839688) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 85770363109404) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504451858438) (lf 119853881704502) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2040053) (lf 134702523662358) (lf 2040053) (lf 2040053)) (node (lf 981868287690473483) (lf 828752501322055700) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 548899) (lf 1008892087498440732) (lf 1044943975133790228) (lf 548899)) (node (lf 3422904355) (lf 8265123215508996046876) (lf 3422904355) (lf 3422904355)) (node (lf 119310502109321) (lf 8043699252721969889338) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905775456473) (lf 1130512368456482842) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400971) (lf 109955995058183) (lf 101166210138144) (lf 1400971)) (node (lf 103915728511141) (lf 123158993305676) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470535) (lf 8265123241897275113548) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 134703463399494) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 125353386082390) (lf 909835988728627270) (lf 46731190542357)) (node (lf 34638576115739) (lf 8486511174787770613804) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214564942040) (lf 1117012562812010586) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 1044916486537379848) (lf 3473729) (lf 3473729))) (node (node (lf 120409073868947) (lf 900803495471939608) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 864793387331960886) (lf 5033730115) (lf 5033730115)) (node (lf 15906480301) (lf 1130484879725854732) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 972858892767887372) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 13691314252) (lf 1044925283570057238) (lf 1597603)) (node (lf 55528894341157) (lf 12482723892) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 900825487046672448) (lf 120410416455883) (lf 120410416455883)) (node (lf 25502367860) (lf 138002265882656) (lf 25502367860) (lf 25502367860))) (node (node (lf 7527046280383705464964) (lf 102260219002891) (lf 118760543928352) (lf 7527046280383705464964)) (node (lf 385063) (lf 15301640278) (lf 385063) (lf 385063)) (node (lf 1117015867454455960) (lf 7114244180) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195163) (lf 16443572408) (lf 3195163) (lf 3195163))) (node (node (lf 47832447049751) (lf 123154362876000) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224218816401005428890) (lf 102260219002932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 136347898544234) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 127552475889672) (lf 3244363) (lf 3244363))) (node (node (lf 103914386186389) (lf 981868290106933272) (lf 103914386186389) (lf 103914386186389)) (node (lf 42336097181763) (lf 981894675969933366) (lf 42336097181763) (lf 42336097181763)) (node (lf 974899) (lf 1130525561656688652) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 7010528436916257636364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 1044942875756363798) (lf 10000375941)) (node (lf 95668720124038) (lf 704566) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886871693) (lf 1116998268758081600) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800671) (lf 1130525563267301412) (lf 8523800671) (lf 8523800671))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 891809494383247398) (lf 1433735)) (node (lf 1466419) (lf 15436071014) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 126452293746772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559))) (node (node (lf 1261021641035644936) (lf 85772107743256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216672815) (lf 1026932871938015284) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024071) (lf 666607519896076296) (lf 6913024071) (lf 6913024071)) (node (lf 3490135) (lf 127555161096200) (lf 3490135) (lf 3490135))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 125351037141046) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023603) (lf 1130514567077117972) (lf 2023603) (lf 2023603)) (node (lf 83571943833624) (lf 999917873928060940) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 9739988966106397196292) (lf 112155286732811) (lf 8191102050933888303130) (lf 9739988966106397196292)) (node (lf 837765199746654346) (lf 109964048269376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 794697) (lf 9150611991234194735176) (lf 794697) (lf 794697)) (node (lf 3416479) (lf 1130525563401519142) (lf 3416479) (lf 3416479))) (node (node (lf 1204243) (lf 1008918473160097803) (lf 7453376411968333201450) (lf 1204243)) (node (lf 30239992635415) (lf 900814489246040108) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913288357932669026334) (lf 125352782102614) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3522869) (lf 828739306377019400) (lf 3522869) (lf 3522869))) (node (node (lf 972878684850651272) (lf 123155503644696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 21475368992) (lf 8456421428) (lf 21475368992) (lf 21475368992)) (node (lf 136904835916005) (lf 138001058430984) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 1044943974328483848) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293661) (lf 85769020948508) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1117015860944044086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147495) (lf 1103490770423824406) (lf 8121147495) (lf 8121147495)) (node (lf 1116976279532273688) (lf 828753600833699860) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 6125012669280108625942) (lf 1204357)) (node (lf 12013838499) (lf 1026906484061798428) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 102263037788218) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835801273) (lf 138004279803930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 80999653353768227677749252) (lf 9060401206) (lf 108863462883360) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 136353133035596) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 981896877409255500) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 14496956539) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 7114244107) (lf 15571026104) (lf 83417800140907063963435012)) (node (lf 11585104751532957909018) (lf 1026915281496997932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668568) (lf 1035951066711900256) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178821) (lf 7231799291609604079624) (lf 3178821) (lf 3178821))) (node (node (lf 8043618171440365453450) (lf 918817895323631640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5570650179) (lf 1035930175722176566) (lf 5570650179) (lf 5570650179)) (node (lf 876591) (lf 1130493675819008012) (lf 876591) (lf 876591)) (node (lf 3506553) (lf 972859992279531532) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 1106006) (lf 891809493309505558) (lf 1409359877)) (node (lf 125905692565667) (lf 704564) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 105560230494272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056381) (lf 1130494776941264932) (lf 2056381) (lf 2056381))) (node (node (lf 385035) (lf 1008908580172857402) (lf 122060286967840) (lf 385035)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 1026940568519524436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 1130512370872401982) (lf 3473693) (lf 3473693))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 918844280247222324) (lf 12953559213) (lf 12953559213)) (node (lf 1603345245797105700) (lf 16845283360) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3244369) (lf 828753600028393480) (lf 3244369) (lf 3244369))) (node (node (lf 103914386137229) (lf 83571340296216) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 109959619084342) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 1130493676355878932) (lf 811091) (lf 811091)) (node (lf 3539327) (lf 855785093665898508) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221666949) (lf 94567060389932) (lf 972888580253368342) (lf 13221666949)) (node (lf 1035923583015338118) (lf 15435874358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 8265060189303468556360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018081) (lf 101166210785318) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695919) (lf 105561572507659) (lf 909828290939273254) (lf 1695919)) (node (lf 3959873587) (lf 94563637559340) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 1008926169741606998) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 138003206455370) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462601) (lf 9150287705672744402968) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 119852807913524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7986798631) (lf 1130488177992351752) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 909828288926007304) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 10470015004) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 119852807929910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859795) (lf 134705744871444) (lf 1859795) (lf 1859795)) (node (lf 864774700399067160) (lf 972859992816402452) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 684626317392527492) (lf 5771788299) (lf 882806692369694746) (lf 684626317392527492)) (node (lf 24741897609229) (lf 12885934144) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 109959619362888) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 138001058709546) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 9060401236) (lf 118760007925822) (lf 10134659219)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 136347898544214) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 5682263782215928414216) (lf 3522871) (lf 3522871))) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744825) (lf 1117012562409111604) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 1130511267736879112) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 5534689831825006821388) (lf 3539301) (lf 3539301))) (node (node (lf 87046200935750735069642768) (lf 8043618171436002656284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 126450951569462) (lf 1646665) (lf 1646665)) (node (lf 8523800631) (lf 138003206029334) (lf 8523800631) (lf 8523800631)) (node (lf 85770967089180) (lf 8191120062033862934548) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 155653) (lf 900805692213133323) (lf 7305766418486741418004) (lf 155653)) (node (lf 1335331) (lf 918820094346887196) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 7379562422871689527354) (lf 119310502125765) (lf 119310502125765)) (node (lf 16645021926) (lf 1130494776270176282) (lf 16645021926) (lf 16645021926))) (node (node (lf 900803498022609028) (lf 9329000500) (lf 7305793443383040573466) (lf 900803498022609028)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 112157300260940) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 138003206193194) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 136348502523988) (lf 891817192172601406) (lf 12013723795)) (node (lf 16644571321) (lf 981879282807259180) (lf 16644571321) (lf 16644571321)) (node (lf 123160269275294) (lf 1008926171754922074) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 828743704423596040) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897477251082) (lf 83569997676568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595545776) (lf 123153758814260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459531) (lf 1130514566271811592) (lf 7181459531) (lf 7181459531)) (node (lf 3309935) (lf 6272559594774731063308) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 425995) (lf 101165136347158) (lf 1335431)) (node (lf 12013887651) (lf 11543167020) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 981886980462428218) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056315) (lf 16443179040) (lf 2056315) (lf 2056315))) (node (node (lf 112710479126669) (lf 9060565046) (lf 122058139484192) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 15301640276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622395033) (lf 9150621000632472748108) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211543) (lf 134703329247300) (lf 3211543) (lf 3211543))) (node (node (lf 702645114753925252) (lf 1008926169741606923) (lf 7453376426261984362564) (lf 702645114753925252)) (node (lf 105015911276715) (lf 112155286749236) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806307) (lf 1035953267077333092) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 828747002958528520) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 981868287690981400) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 918839882200645686) (lf 15235326147) (lf 15235326147)) (node (lf 7181492271) (lf 138001058463756) (lf 7181492271) (lf 7181492271)) (node (lf 3391869) (lf 8191048000041778364428) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 118759605059606) (lf 4630618117)) (node (lf 125355869642884) (lf 868404) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167996941) (lf 981890278997311552) (lf 5167996941) (lf 5167996941)) (node (lf 2007277) (lf 138001058660388) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 102263910383674) (lf 118759068303396) (lf 1302673)) (node (lf 106114751766673) (lf 15033253984) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825607806998102042) (lf 123152416637012) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244321) (lf 138004280098878) (lf 3244321) (lf 3244321))) (node (node (lf 86871553228934) (lf 125352782102535) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 109958276907060) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474179749) (lf 138001460928574) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 828755799051681800) (lf 3424597) (lf 3424597))) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042021381) (lf 1035940071326974006) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056437) (lf 134702523645972) (lf 2056437) (lf 2056437)) (node (lf 9060401163) (lf 7453340366678639755276) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 319495) (lf 3624304651) (lf 101165404782618) (lf 319495)) (node (lf 90068884478223274941366282) (lf 112162668904506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 109958277005384) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1103489671985922086) (lf 3187075) (lf 3187075))) (node (node (lf 139277) (lf 1008916274136809483) (lf 972886382303821862) (lf 139277)) (node (lf 102266595197074) (lf 900814488306368556) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690034775) (lf 119855223881814) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 134705745477726) (lf 3457325) (lf 3457325))) (node (node (lf 119309428007061) (lf 102264782405656) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565935583390) (lf 136347495596084) (lf 105565935583390) (lf 105565935583390)) (node (lf 135805324288167) (lf 1130494775062216712) (lf 135805324288167) (lf 135805324288167)) (node (lf 3318163) (lf 972881982243979272) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 837755296490618908) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 1008926169741606966) (lf 56630687883331) (lf 56630687883331)) (node (lf 958565) (lf 1130494776001740822) (lf 958565) (lf 958565)) (node (lf 83568521052171) (lf 891794094777696276) (lf 83568521052171) (lf 83568521052171))))) (node (node (node (node (lf 286731) (lf 85770967367708) (lf 7453376399873705295892) (lf 286731)) (node (lf 2886000675) (lf 1008892084881113116) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 864793391492759610) (lf 119310502125705) (lf 119310502125705)) (node (lf 206716307161204) (lf 1130507970409906202) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 614411) (lf 102258474139659) (lf 101166075904032) (lf 614411)) (node (lf 95119232770189) (lf 13690896460) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 1026932871938097228) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260685) (lf 138001461411902) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 119852807929867) (lf 909834889216999492) (lf 1220629)) (node (lf 136352328261784) (lf 981879283881033772) (lf 136352328261784) (lf 136352328261784)) (node (lf 193520556818464) (lf 1035947769519194202) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 7453151213295266594824) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 83571339870232) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096901296) (lf 136347495776308) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13355992207350703931434) (lf 134705744773128) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3424627) (lf 7231790286609372577804) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 12886007872) (lf 127553415413782) (lf 1597579)) (node (lf 29140078338083) (lf 136350985551916) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328519691929477130) (lf 1035930177333149754) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1007675) (lf 138001863180320) (lf 1007675) (lf 1007675))) (node (node (lf 112711552966797) (lf 864793392096739386) (lf 891820483057057824) (lf 112711552966797)) (node (lf 4228243499) (lf 1032276) (lf 4228243499) (lf 4228243499)) (node (lf 123159866572952) (lf 1117004866230616140) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326231) (lf 16443441336) (lf 3326231) (lf 3326231))) (node (node (lf 85772108734596) (lf 1026943869403299936) (lf 127557845942340) (lf 85772108734596)) (node (lf 9224227824150620029098) (lf 7113982004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 1117019159479009382) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 882780298318970888) (lf 3342663) (lf 3342663))) (node (node (lf 1279038238836817932) (lf 8265123213309972791320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 105561572507702) (lf 14161633475) (lf 14161633475)) (node (lf 1007735) (lf 1130512367516958732) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 828753600296828940) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 972881983183503382) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 13422362678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 1026926275271098432) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941693) (lf 1130514568150859812) (lf 1941693) (lf 1941693))) (node (node (lf 1433739) (lf 105562176667712) (lf 999917875538673700) (lf 1433739)) (node (lf 864788446912544912) (lf 136354743648356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1117018059967332436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 1130525565414785092) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768329) (lf 9060728938) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956087) (lf 112155958018100) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 1130480481410842632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 891809492369981448) (lf 3359063) (lf 3359063))) (node (node (lf 2214846491) (lf 10469687324) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 5772050486) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056439) (lf 1130511268542185492) (lf 2056439) (lf 2056439)) (node (lf 702645106632753163) (lf 8191246158425383026700) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 792724804217389082) (lf 1368199)) (node (lf 102816082649251) (lf 12483117114) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510190665) (lf 9150566955237920948296) (lf 6510190665) (lf 6510190665)) (node (lf 3252619) (lf 1130514568285077542) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 109959619084299) (lf 891809494651682858) (lf 9731940489)) (node (lf 1387172460461588500) (lf 837764095804915756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 1117015860944044118) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 630578716770140168) (lf 3424565) (lf 3424565))) (node (node (lf 972878684850667668) (lf 10201235480) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 125351037157428) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 101164197519368) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 7453376393276635529224) (lf 3490145) (lf 3490145))) (node (node (lf 999903581552459926) (lf 837755296490635292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736550504384708614) (lf 1117012562409111606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007269) (lf 138001058545686) (lf 2007269) (lf 2007269)) (node (lf 1008889888475185176) (lf 7305649324896429572116) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880637963) (lf 972888580119150612) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 8486484144393913319452) (lf 6644129827) (lf 6644129827)) (node (lf 128106595131529) (lf 8486421110491804434490) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905775325369) (lf 1130514567479771162) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 109955995058187) (lf 891803990382395424) (lf 1663115)) (node (lf 97318390243469) (lf 125358016593996) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 8486484170782192386124) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 138001998282822) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 125351037157387) (lf 118760544862278) (lf 46732801155093)) (node (lf 34638576050203) (lf 1008900881645305900) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958095064) (lf 1026943867457142880) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506497) (lf 675614713043927048) (lf 3506497) (lf 3506497))) (node (node (lf 6862900449933387776138) (lf 918817892505059352) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 900822184887795766) (lf 5033746499) (lf 5033746499)) (node (lf 130307430383788) (lf 1130485979237498892) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408249) (lf 8191020978444014092300) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 13690830859) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 13422362676) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410282221763) (lf 918839884214009920) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105595) (lf 16443441184) (lf 2105595) (lf 2105595))) (node (node (lf 7527046286980976582794) (lf 102263641784378) (lf 999907975236206624) (lf 7527046286980976582794)) (node (lf 516143) (lf 868438) (lf 516143) (lf 516143)) (node (lf 1794139) (lf 136347495612500) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 1103489673596534846) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 123152416636939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559227) (lf 981886979388424244) (lf 12953559227) (lf 12953559227)) (node (lf 1035953273856082082) (lf 137998105485324) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 828752500516749320) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230805) (lf 1008889886529028120) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734143692867) (lf 1008916274136809526) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007715) (lf 1130485979774369812) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 7453250294686092181516) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 94561624227851) (lf 972886381230080022) (lf 11074117765)) (node (lf 1035923583015338118) (lf 14630469686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 105561572851776) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800639) (lf 1130496976098770982) (lf 8523800639) (lf 8523800639))) (node (node (lf 1695879) (lf 105560230330379) (lf 855785095410728998) (lf 1695879)) (node (lf 3691421747) (lf 16643981418) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 136347495776340) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 134704671539270) (lf 3227943) (lf 3227943))) (node (node (lf 84122774184073) (lf 6346382606463792283672) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672799) (lf 112157300195380) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913024039) (lf 1130484879457419272) (lf 6913024039) (lf 6913024039)) (node (lf 3359067) (lf 855785093397463048) (lf 3359067) (lf 3359067))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649893058) (lf 7114227766) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056419) (lf 134704671129620) (lf 2056419) (lf 2056419)) (node (lf 83571943850008) (lf 127557845483532) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 79791760533807327459983364) (lf 9060384820) (lf 7305676349792728727578) (lf 79791760533807327459983364)) (node (lf 837764100167843978) (lf 119859653066816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 598033) (lf 1035937872572366920) (lf 598033) (lf 598033)) (node (lf 3449251) (lf 138004279902246) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 104465954111550) (lf 1543675923)) (node (lf 34638307581975) (lf 900814490588217388) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357932668993566) (lf 126452293746774) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3359031) (lf 7231754255613330292744) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 1008926169741606964) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608659657) (lf 1103486371437723656) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424613) (lf 972888579313844232) (lf 3424613) (lf 3424613))) (node (node (lf 35736342700049) (lf 85770363125788) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035937878814244998) (lf 123153758814262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121147479) (lf 1130512368188047382) (lf 8121147479) (lf 8121147479)) (node (lf 83571944439832) (lf 7305658332095684329492) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1335429) (lf 85770967695388) (lf 828747003898052630) (lf 1335429)) (node (lf 15235063971) (lf 1035913683316555804) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 1026922976333447226) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9445854497302812360920) (lf 137999715434528) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81000833945388945089052676) (lf 5771804683) (lf 104465953177632) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 13691240524) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672326) (lf 1008918473831350348) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178773) (lf 16846094512) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 136348502523990) (lf 127558248497246) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 1116987273641803820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589652184) (lf 1035951068054077536) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195205) (lf 7305586267904576503816) (lf 3195205) (lf 3195205))) (node (node (lf 8043618172539877081226) (lf 981868287690965016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644392003) (lf 102261695397942) (lf 6644392003) (lf 6644392003)) (node (lf 1040487) (lf 1130494775330652172) (lf 1040487) (lf 1040487)) (node (lf 3539321) (lf 7010456379322219577356) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 14630838362) (lf 118759068188694) (lf 2483101701)) (node (lf 125905692565637) (lf 14630469684) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1116998268757901376) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105589) (lf 1130496975964553252) (lf 2105589) (lf 2105589))) (node (node (lf 385055) (lf 1026922976333217803) (lf 15571025952) (lf 385055)) (node (lf 11745452199) (lf 14630600794) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002698) (lf 1035947767908483156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490077) (lf 1130514569895690302) (lf 3490077) (lf 3490077))) (node (node (lf 711652314142883974) (lf 123154363039840) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559197) (lf 109956800512052) (lf 12953559197) (lf 12953559197)) (node (lf 13134604253569890156580) (lf 137999716098084) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260753) (lf 7305658325498614562824) (lf 3260753) (lf 3260753))) (node (node (lf 121506572181645) (lf 1116976278928293912) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 112155823800374) (lf 55530505183301) (lf 55530505183301)) (node (lf 811059) (lf 1130494775867523092) (lf 811059) (lf 811059)) (node (lf 83571943604235) (lf 891813890684928012) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 13221798021) (lf 94563771711499) (lf 999917874599149590) (lf 13221798021)) (node (lf 1400875) (lf 868406) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 9150503904843137646664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018049) (lf 134702523793446) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842271574581133446) (lf 918844280247222283) (lf 118759605190694) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 94563771777068) (lf 3691405347) (lf 3691405347)) (node (lf 15101305037) (lf 1026940568519524438) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 1130525565817438282) (lf 3195179) (lf 3195179))) (node (node (lf 119307280507017) (lf 702645113209454616) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691405487) (lf 123151745450036) (lf 106115691405487) (lf 106115691405487)) (node (lf 6912794663) (lf 134699301470216) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 118759604944904) (lf 3539291) (lf 3539291))) (node (node (lf 6375596055) (lf 774704901304713244) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649892996) (lf 125351037157430) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859763) (lf 138004279754772) (lf 1859763) (lf 1859763)) (node (lf 900803497418096664) (lf 1044917586854330388) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 7379382255801213173892) (lf 119855827861556) (lf 891813891624452122) (lf 7379382255801213173892)) (node (lf 164929764409380) (lf 112163608428616) (lf 164929764409380) (lf 164929764409380)) (node (lf 6107603027) (lf 1117002667207360584) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1130507971483648042) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 5772050443) (lf 127556503601220) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 918828890439909420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373646) (lf 8412724223781565628506) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359035) (lf 666607513789169672) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 10201579544) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744817) (lf 119855223881780) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541542600) (lf 891787500862357512) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391851) (lf 5682263784414951669772) (lf 3391851) (lf 3391851))) (node (node (lf 87046201075363972919820312) (lf 837755299711893532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4899528773) (lf 126452293746742) (lf 4899528773) (lf 4899528773)) (node (lf 7986798679) (lf 1130525562327777302) (lf 7986798679) (lf 7986798679)) (node (lf 85765396856843) (lf 891809493175287828) (lf 85765396856843) (lf 85765396856843)))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 7305793440084505690132) (lf 286725)) (node (lf 2617548835) (lf 981870486714220572) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 8043645209526441345082) (lf 128106595147973) (lf 128106595147973)) (node (lf 2039929) (lf 1130496975293464602) (lf 2039929) (lf 2039929))) (node (node (lf 106507) (lf 8456142855) (lf 7453376403172240179226) (lf 106507)) (node (lf 103915728511147) (lf 13422641224) (lf 103915728511147) (lf 103915728511147)) (node (lf 119860928987282) (lf 1117004865827668044) (lf 119860928987282) (lf 119860928987282)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 9060728916) (lf 999903583229689918) (lf 14161207443)) (node (lf 136352328261784) (lf 94565114232876) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610177917086) (lf 1026940568922259546) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 7010429355525432049672) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 1116976278525083672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231151800) (lf 125351439925300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459499) (lf 134704671031304) (lf 7181459499) (lf 7181459499)) (node (lf 3482023) (lf 792714907673067532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 1105974) (lf 891795194289324054) (lf 1597575)) (node (lf 15235113123) (lf 11543412780) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 981886981804605498) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040507) (lf 16845832224) (lf 1040507) (lf 1040507))) (node (node (lf 95118293049477) (lf 136348502523958) (lf 15570763808) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 15435874388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930329) (lf 1035940072937799756) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 134703463465030) (lf 3227927) (lf 3227927))) (node (node (lf 85772108734610) (lf 119853881704459) (lf 972886384317087812) (lf 85772108734610)) (node (lf 105015911276699) (lf 5771804724) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1117018059967381604) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7305604282303086018568) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 1008889885857857560) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 981890277923356726) (lf 13624729795) (lf 13624729795)) (node (lf 8523702319) (lf 1130507969470382092) (lf 8523702319) (lf 8523702319)) (node (lf 3416479) (lf 101164465258508) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 868363) (lf 999900282413105174) (lf 4630683653)) (node (lf 1368103) (lf 16643981364) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007261) (lf 1130507971080994852) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 102263642112058) (lf 882806693040783396) (lf 1433745)) (node (lf 864788446912544912) (lf 15033417824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350171) (lf 1117015860944044116) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 1103490773510832196) (lf 3277089) (lf 3277089))) (node (node (lf 1253401) (lf 125352782102539) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 1117002666804314164) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041039229124) (lf 138001997799494) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473749) (lf 972870987127537672) (lf 3473749) (lf 3473749))) (node (node (lf 8117414155484147122316) (lf 109961632350236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 112157300195382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007267) (lf 101165002874900) (lf 2007267) (lf 2007267)) (node (lf 123154362793995) (lf 7305793435686459179020) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 581639) (lf 102263641554996) (lf 891797393312579610) (lf 581639)) (node (lf 90068884532267570048622602) (lf 12482936890) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1117002666804412488) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 1130511269750145062) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1117002666804314119) (lf 8191246172719034187814) (lf 2214731785)) (node (lf 1387172460461703204) (lf 94563771793452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701915) (lf 1026943867054456918) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 5460866824533992112136) (lf 3522861) (lf 3522861))) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 864796144299262110) (lf 8456405044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608413863) (lf 1130496974085505032) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342687) (lf 7305793433487435923464) (lf 3342687) (lf 3342687))) (node (node (lf 12819095703) (lf 981870486713958428) (lf 12819095703) (lf 12819095703)) (node (lf 12027664485213765386246) (lf 1026940568519524406) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 958549) (lf 1130496975025029142) (lf 958549) (lf 958549)) (node (lf 83571944112152) (lf 118757188173844) (lf 83571944112152) (lf 83571944112152))))) (node (node (node (node (lf 286739) (lf 85767678558219) (lf 972886381095862292) (lf 286739)) (node (lf 3422871587) (lf 1026906483659030556) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147913) (lf 7527172404258653405242) (lf 128106595147913) (lf 128106595147913)) (node (lf 25233924212) (lf 1130511268944838682) (lf 25233924212) (lf 25233924212))) (node (node (lf 1155211) (lf 105562176487478) (lf 891802890870751264) (lf 1155211)) (node (lf 103915460059277) (lf 13690912844) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308434414017740820) (lf 1117004865827684428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326221) (lf 134703329181764) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122323) (lf 123154362794070) (lf 999906881764573252) (lf 46732801122323)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 1117012562409242714) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 972858892499451912) (lf 3408193) (lf 3408193))) (node (node (lf 120407060603027) (lf 837753099212242968) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8456585268) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 138004279656456) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 7305577262904345001996) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335443) (lf 13422878792) (lf 828752501456273430) (lf 1335443)) (node (lf 55528894275619) (lf 11543756844) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328519691862294538) (lf 102263037968442) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056411) (lf 134703462531104) (lf 2056411) (lf 2056411))) (node (node (lf 6346382602072256233604) (lf 864793387331960843) (lf 118760409694240) (lf 6346382602072256233604)) (node (lf 385067) (lf 14630469718) (lf 385067) (lf 385067)) (node (lf 136354476007576) (lf 119852807929940) (lf 136354476007576) (lf 136354476007576)) (node (lf 3408153) (lf 16846094520) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 1026943867054456843) (lf 999917877820375110) (lf 1237015)) (node (lf 9224227824150620029082) (lf 136347495350324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789635) (lf 126452293779558) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 891787497707929608) (lf 3162443) (lf 3162443))) (node (node (lf 1279039888305586188) (lf 8412697165899917639704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 918844280247222326) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 1130514566540247052) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 7010510422517748121612) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074084997) (lf 1106046) (lf 7305793441184017317910) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 13690830902) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871749) (lf 1026926276613275712) (lf 130305886871749) (lf 130305886871749)) (node (lf 1810621) (lf 134704671260708) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 105558888153099) (lf 828755801064947750) (lf 1695883)) (node (lf 105564995960976) (lf 15301853284) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956933029675210) (lf 125352782102612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 134705745264708) (lf 3227941) (lf 3227941))) (node (node (lf 18143619751945) (lf 8456585227) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 981896874993221684) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041038983332) (lf 666607519493423112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408215) (lf 909823890879496200) (lf 3408215) (lf 3408215))) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 119852807913526) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651)) (node (lf 10201653272) (lf 1044943974596919308) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1630343) (lf 109960223064116) (lf 828753601236353050) (lf 1630343)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 630857) (lf 981894678385999944) (lf 630857) (lf 630857)) (node (lf 3318163) (lf 134704671277094) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 112155958018059) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 34638307680295) (lf 837764097147093036) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364418591) (lf 123153758814294) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473717) (lf 6124949611188743929864) (lf 3473717) (lf 3473717))) (node (node (lf 7969822186296669536392) (lf 10201251864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475369022) (lf 7114244148) (lf 21475369022) (lf 21475369022)) (node (lf 1108013067185733798) (lf 134702523547656) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3514795) (lf 972886380290555912) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 864776894657511452) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486189767) (lf 119855223881782) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023543) (lf 1130507970141470742) (lf 2023543) (lf 2023543)) (node (lf 1008889885857349643) (lf 972867689397911572) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 999917874464931860) (lf 1106053)) (node (lf 11208532131) (lf 981870489130188828) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906121) (lf 918836585679126586) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956185305) (lf 1130525562596212762) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155085) (lf 9060384822) (lf 999890383049900064) (lf 1155085)) (node (lf 130304007577765) (lf 126457528238156) (lf 130304007577765) (lf 130304007577765)) (node (lf 65427317907527) (lf 981896876067078220) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260687) (lf 138002266718282) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 126450683002891) (lf 127556637884486) (lf 46732801187861)) (node (lf 32439015923739) (lf 9150593961442522431532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942040) (lf 9150612004428334268512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 792716006916276232) (lf 3522881) (lf 3522881))) (node (node (lf 8043492070650799079562) (lf 8043699234030272217112) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 918836583665713206) (lf 5570617411) (lf 5570617411)) (node (lf 876647) (lf 1130488178260787212) (lf 876647) (lf 876647)) (node (lf 3424633) (lf 1044916486805815308) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 1106004) (lf 8191102048734865047574) (lf 1089541)) (node (lf 10773132750418740527108) (lf 13690830900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 918839885556187200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 138003608223776) (lf 2056429) (lf 2056429))) (node (node (lf 7527046286980775231620) (lf 102260353220619) (lf 127556636950560) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905947) (lf 8456421460) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 1130511271360757822) (lf 3277083) (lf 3277083))) (node (node (lf 84023517438318590189256710) (lf 1117015860944044039) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 918839882200645684) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 137998776573974) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 1044925282630533128) (lf 3178833) (lf 3178833))) (node (node (lf 103914386186381) (lf 1008889887871205400) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412128323) (lf 109958276907062) (lf 46734412128323) (lf 46734412128323)) (node (lf 1007699) (lf 1130488178797658132) (lf 1007699) (lf 1007699)) (node (lf 3441023) (lf 8191120057635816423436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 837764092583575563) (lf 8191246163922941165590) (lf 13221601413)) (node (lf 126455045701766) (lf 15033172022) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886822541) (lf 1116998269160849472) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523604031) (lf 134701986922534) (lf 8523604031) (lf 8523604031))) (node (node (lf 1433759) (lf 1116998269764829248) (lf 882806693175001126) (lf 1433759)) (node (lf 3959857203) (lf 1032298) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 8456585300) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 1130525565549002822) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462613) (lf 6862891440528599253016) (lf 101715094462613) (lf 101715094462613)) (node (lf 96111964126363120197550110) (lf 1117004865827602484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 56631493189671) (lf 1103464381204840456) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 882806691161735176) (lf 3391835) (lf 3391835))) (node (node (lf 4228112411) (lf 10469851164) (lf 4228112411) (lf 4228112411)) (node (lf 918844288368394372) (lf 136347495596086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056403) (lf 138003206012948) (lf 2056403) (lf 2056403)) (node (lf 837753102634795032) (lf 828744804740546580) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 9740205138888510980100) (lf 5637570571) (lf 8191120065332397817882) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 123158187999296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513262256455483408) (lf 1035937873914544200) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3547567) (lf 134701986955306) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 112157300195339) (lf 891817191635730494) (lf 1812111379)) (node (lf 65425170161703) (lf 9150485875051465343020) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913288357382577635358) (lf 136347495776342) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3408183) (lf 7305541231908302716936) (lf 3408183) (lf 3408183))) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421873) (lf 1026940568519524404) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835915977) (lf 1130507969201946632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 999917873659625480) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293657) (lf 7527109337371195686940) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177416278150) (lf 125351439925302) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121147447) (lf 1130514567211335702) (lf 8121147447) (lf 8121147447)) (node (lf 10469212171) (lf 8191102047635353419796) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 85770362912779) (lf 7305604289999667413014) (lf 1597573)) (node (lf 11476983971) (lf 1035913684658733084) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258696) (lf 102263037804602) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9445854497302812360888) (lf 137999849668640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017446539126980612) (lf 119852807667723) (lf 107764488110112) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 704596) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 9150593979034708475980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195157) (lf 138003608895582) (lf 3195157) (lf 3195157))) (node (node (lf 86321931657363) (lf 9060728918) (lf 7305793463174249873470) (lf 86321931657363)) (node (lf 11585104749883086422042) (lf 94566456573996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 1117015860944126048) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 972859992011096072) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 83569997938712) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1116994970222805046) (lf 13356277955) (lf 13356277955)) (node (lf 843823) (lf 1130496974353940492) (lf 843823) (lf 843823)) (node (lf 3187075) (lf 7305604284502109274124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 855785094336987158) (lf 4630585349)) (node (lf 94569074278532) (lf 15033172020) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 105560230510656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105581) (lf 134701986906148) (lf 2105581) (lf 2105581))) (node (node (lf 9961448981879765155846) (lf 1035930177937129530) (lf 828753601907441700) (lf 9961448981879765155846)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844703002650) (lf 119853881704532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522845) (lf 134704671473726) (lf 3522845) (lf 3522845))) (node (node (lf 711652314142883974) (lf 123153758814219) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12684992669) (lf 109956934729780) (lf 12684992669) (lf 12684992669)) (node (lf 1603345245796859940) (lf 137999850315814) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3342673) (lf 972868788104249352) (lf 3342673) (lf 3342673))) (node (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042054213) (lf 981896874993221686) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 1130496974890811412) (lf 679987) (lf 679987)) (node (lf 9060122635) (lf 118759604977676) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1105927) (lf 1008900880973791243) (lf 127557845565462) (lf 1105927)) (node (lf 58827026571307) (lf 16643981366) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097464460) (lf 918844283602698312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248821441) (lf 101166210834470) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187857) (lf 109960223178824) (lf 999900283486847014) (lf 1187857)) (node (lf 3691405331) (lf 94565113954348) (lf 3691405331) (lf 3691405331)) (node (lf 15101304989) (lf 1035947767908483158) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 134705745313866) (lf 3244331) (lf 3244331))) (node (node (lf 119309428007063) (lf 94568200896536) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115691405471) (lf 125351037141044) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 137997836353544) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162463) (lf 999900281473581064) (lf 3162463) (lf 3162463))) (node (node (lf 6375858207) (lf 774704903452196892) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 7114244150) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 1130488178931875862) (lf 1728691) (lf 1728691)) (node (lf 918817895927611416) (lf 7305604288900155785236) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 900799099506311300) (lf 119852807651339) (lf 999900282681540634) (lf 900799099506311300)) (node (lf 164929764409356) (lf 13422461000) (lf 164929764409356) (lf 164929764409356)) (node (lf 6107619411) (lf 112155958083660) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1130511270018580522) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 119852807913483) (lf 118760544796742) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 94565114216492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 8486511200076538052698) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 6051198663690790535176) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 774702702281457688) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 1035951066443415604) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129425608) (lf 1103490769484300296) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 666609712812425228) (lf 3457387) (lf 3457387))) (node (node (lf 87046201075363972919820304) (lf 837755301054070812) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 136347495776310) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 134705744887830) (lf 7986798647) (lf 7986798647)) (node (lf 85765531074571) (lf 882806691967041556) (lf 85765531074571) (lf 85765531074571)))))) (node (node (node (node (node (lf 548869) (lf 85770967351324) (lf 972885281584218132) (lf 548869)) (node (lf 2885984291) (lf 1116978477548601372) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 864793390150582330) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161204) (lf 138000521707546) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 9060728884) (lf 972886381498515482) (lf 221195)) (node (lf 97318390292621) (lf 136352864600136) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 112158642438220) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 138004279935018) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 8456405003) (lf 127556101013566) (lf 12013756563)) (node (lf 16644513944) (lf 1116987273641639980) (lf 16644513944) (lf 16644513944)) (node (lf 1843297) (lf 1026940570264436826) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 7231790284410349322248) (lf 3244351) (lf 3244351))) (node (node (lf 102815008792731) (lf 83571339853848) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231151792) (lf 125352782102580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181262891) (lf 138003205914632) (lf 7181262891) (lf 7181262891)) (node (lf 3359091) (lf 828743704692031500) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 442379) (lf 118757322391574) (lf 1204363)) (node (lf 8338730055520019054755) (lf 11543429164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256454401242972170) (lf 1008908579568877626) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1007723) (lf 138001460477984) (lf 1007723) (lf 1007723))) (node (node (lf 112710479093893) (lf 9060728886) (lf 891817184522125344) (lf 112710479093893)) (node (lf 1433647) (lf 868436) (lf 1433647) (lf 1433647)) (node (lf 136903761928345) (lf 1117004865827848268) (lf 136903761928345) (lf 136903761928345)) (node (lf 3277079) (lf 138001998348358) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 119855828156506) (lf 8191246189211708604484) (lf 83572884127876)) (node (lf 105015911211163) (lf 119852807667764) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024035) (lf 125352782151780) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 96766150311944) (lf 3260743) (lf 3260743))) (node (node (lf 10477894764999764770828) (lf 83569997955096) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 105560230330422) (lf 14161600707) (lf 14161600707)) (node (lf 1648386739964526638) (lf 1130511268005314572) (lf 1648386739964526638) (lf 1648386739964526638)) (node (lf 3441021) (lf 891789696731185164) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 1138794) (lf 127555698081814) (lf 4630814725)) (node (lf 56628540203047) (lf 1032244) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947789) (lf 981890280339488832) (lf 5167947789) (lf 5167947789)) (node (lf 2007229) (lf 1130511269615927332) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 102263037575179) (lf 891813892295540772) (lf 1695889)) (node (lf 105564995961004) (lf 126459138850916) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066907) (lf 123153758814292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326241) (lf 1130512371275055172) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768341) (lf 1117019159478976519) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 109959619084340) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074085041039229092) (lf 138002266234954) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 101166882029576) (lf 3490133) (lf 3490133))) (node (node (lf 990895282651824268) (lf 112160655638556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 1117004865827602486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007251) (lf 138001058529300) (lf 2007251) (lf 2007251)) (node (lf 136348502523915) (lf 1044942875085275148) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122439) (lf 102258474123275) (lf 118757590827034) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 12482953274) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 109958277021768) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 1103490771497566246) (lf 3219847) (lf 3219847))) (node (node (lf 139273) (lf 1117002666804314123) (lf 1044943976341749798) (lf 139273)) (node (lf 1387172460461703188) (lf 94565113970732) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034719) (lf 1035951066443415638) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375413) (lf 5534653800828964536328) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935485086) (lf 119852807929908) (lf 105565935485086) (lf 105565935485086)) (node (lf 1108013067185963206) (lf 134701986676744) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3408225) (lf 972885280778911752) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 1116978477548339228) (lf 14966579351) (lf 14966579351)) (node (lf 12027736542807803314182) (lf 1035947767908483126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 958517) (lf 138000521674774) (lf 958517) (lf 958517)) (node (lf 83568655269899) (lf 127553281196052) (lf 83568655269899) (lf 83568655269899))))) (node (node (node (node (lf 548883) (lf 981870486713761803) (lf 8191246162823429537812) (lf 548883)) (node (lf 6644097059) (lf 85769021210652) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906181) (lf 900822188511789114) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303956300009) (lf 1103490770692259866) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269899) (lf 105557411676171) (lf 127554354970656) (lf 1269899)) (node (lf 130303739125901) (lf 119860458373196) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650685190164) (lf 112158642454604) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3162383) (lf 138001864065092) (lf 3162383) (lf 3162383))) (node (node (lf 29139004497941) (lf 123151745466379) (lf 127556503666756) (lf 29139004497941)) (node (lf 34638576115755) (lf 981879285223211052) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490649) (lf 119855224012890) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440961) (lf 8191020976244990836744) (lf 3440961) (lf 3440961))) (node (node (lf 120409073885339) (lf 837753102030815256) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 136347898544180) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 1103463281961631756) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 13690830855) (lf 972867689532129302) (lf 1597587)) (node (lf 29140078338053) (lf 442420) (lf 29140078338053) (lf 29140078338053)) (node (lf 113813212455107) (lf 1116994970625966138) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056379) (lf 138001997414432) (lf 2056379) (lf 2056379))) (node (node (lf 7526974222789667537028) (lf 900822184887795723) (lf 127556502716448) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 15033172054) (lf 4228243495) (lf 4228243495)) (node (lf 136354006106264) (lf 123151745466452) (lf 136354006106264) (lf 136354006106264)) (node (lf 3162395) (lf 138003608961118) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 1035951068658057312) (lf 127558248759390) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 8456159284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789603) (lf 1117019159881777254) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 118756382867464) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 981868288764755992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 109956800512054) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 134704671064076) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 8191102043237306908684) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 1032203) (lf 972885281718435862) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 688182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1035933474525855808) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445858999802391134396) (lf 118758262661156) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1302663) (lf 981890280943468608) (lf 101166882275366) (lf 1302663)) (node (lf 105564995944592) (lf 15435907174) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224371956933029675162) (lf 126450951569492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 138004280148036) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527685140) (lf 136348502573176) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823216705567) (lf 1008918473160097844) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 1103463281693196296) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 118759068073992) (lf 3424599) (lf 3424599))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 123151745450038) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023635) (lf 1130512368053829652) (lf 2023635) (lf 2023635)) (node (lf 774702701744422923) (lf 8191264172823892541452) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1122313) (lf 109955995041803) (lf 7305658335394219212826) (lf 1122313)) (node (lf 783720904639398026) (lf 12483280954) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794701) (lf 9150593976835685220424) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 138003206160422) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 981896874993221643) (lf 8191210146121038413866) (lf 11879456905)) (node (lf 34638307680279) (lf 864785693569187884) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913153249393756520478) (lf 125351439925334) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3506485) (lf 792710509358055432) (lf 3506485) (lf 3506485))) (node (node (lf 972878684850667656) (lf 119856968712216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223028256) (lf 136347495612468) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 101164197568520) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 8191246156226359771144) (lf 3375461) (lf 3375461))) (node (node (lf 53328528777241) (lf 918820090991263772) (lf 53328528777241) (lf 53328528777241)) (node (lf 927851487757353094) (lf 123152416636982) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523817079) (lf 1130511268676403222) (lf 8523817079) (lf 8523817079)) (node (lf 1035911486239457304) (lf 1044925283435839508) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 85769020735499) (lf 127557845549076) (lf 1138821)) (node (lf 11476967587) (lf 1008892085552283676) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258756) (lf 918836587021303866) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141303956054201) (lf 134705744920602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 42334217805837) (lf 5637586955) (lf 891806189405683744) (lf 42334217805837)) (node (lf 103915728511117) (lf 13691076684) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 16443441328) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 9060565078) (lf 122060287705182) (lf 46732801122309)) (node (lf 11585104751532957909034) (lf 1008900882987483180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752589668572) (lf 1026943868799320160) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 828744803935240200) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 8265060162915189489688) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 981886979388424246) (lf 6644359235) (lf 6644359235)) (node (lf 1040491) (lf 137998104789004) (lf 1040491) (lf 1040491)) (node (lf 3449251) (lf 7305586270103599759372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 688139) (lf 972870988067061782) (lf 872488965)) (node (lf 10773348923200854310916) (lf 688180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927853687049044106) (lf 105558888316992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056413) (lf 16443572256) (lf 2056413) (lf 2056413))) (node (node (lf 253969) (lf 981886979388424203) (lf 118760812396576) (lf 253969)) (node (lf 11879702695) (lf 1032278) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 1008926169741606996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 1103490773108179006) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279848181766) (lf 1117015861950873696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107357) (lf 105560230330420) (lf 12685107357) (lf 12685107357)) (node (lf 1603345245797105732) (lf 137999045009434) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3211601) (lf 792724803009429512) (lf 3211601) (lf 3211601))) (node (node (lf 121506572230797) (lf 1116976278525526040) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021443) (lf 1117002666804314166) (lf 55531042021443) (lf 55531042021443)) (node (lf 1007667) (lf 137998641659924) (lf 1007667) (lf 1007667)) (node (lf 3506559) (lf 891809492638416908) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074183301) (lf 864785690750451723) (lf 1044943975268007958) (lf 11074183301)) (node (lf 126455515504774) (lf 15301640246) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062970472097464516) (lf 918844280784126024) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 14093884496544902398014) (lf 138000521805862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 105562176995392) (lf 891813892429758502) (lf 1695903)) (node (lf 3557187619) (lf 16644030584) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 136347898544212) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 134705745281094) (lf 3309863) (lf 3309863))) (node (node (lf 119307280507029) (lf 8043483061248158040088) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251527134608856825886) (lf 112158642372660) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7986798663) (lf 1130485978969063432) (lf 7986798663) (lf 7986798663)) (node (lf 3440987) (lf 891813890416492552) (lf 3440987) (lf 3440987))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 8456405046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056371) (lf 1130525562193559572) (lf 2056371) (lf 2056371)) (node (lf 837753097467133963) (lf 7305586274501646270484) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 9740205143287027277830) (lf 9060401204) (lf 891809493577941018) (lf 9740205143287027277830)) (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1117002666804592712) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 138000521838634) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 112158642372619) (lf 909831590145245246) (lf 1812127763)) (node (lf 65425170161687) (lf 900814491930394668) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195727) (lf 8456585302) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 5534689829625983565832) (lf 3424567) (lf 3424567))) (node (node (lf 50029725442067) (lf 10201415704) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 119853881704500) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835899593) (lf 1103489669972656136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506533) (lf 127557845450760) (lf 3506533) (lf 3506533))) (node (node (lf 87045020344130017658339344) (lf 837755298235498524) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 125352782102582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523800663) (lf 134704671146006) (lf 8523800663) (lf 8523800663)) (node (lf 774704900767711243) (lf 7305676346494193844244) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1138823) (lf 11543085067) (lf 972862191973908502) (lf 1138823)) (node (lf 12013854883) (lf 1116978477548781596) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812229816) (lf 138000118136864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 81000834017453136398098442) (lf 123154362794038) (lf 108863999754272) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 14630469716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419007622332438) (lf 9150611993433217990732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 16443572400) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657349) (lf 8456421387) (lf 7453376422963449479230) (lf 86321931657349)) (node (lf 105016045559963) (lf 1116987274044571692) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 123153758896224) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 1044917586049024008) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236565) (lf 1116976278525345816) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 102263037575222) (lf 13624713411) (lf 13624713411)) (node (lf 1040431) (lf 134701986709516) (lf 1040431) (lf 1040431)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 15301927012) (lf 882806692101259286) (lf 1409392645)) (node (lf 125355869642914) (lf 15301640244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 105561572687936) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 138000521789476) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 102261695397895) (lf 972870989006585892) (lf 1187979)) (node (lf 12819226791) (lf 14630764634) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844702937114) (lf 1117012562409111636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178785) (lf 138003206357054) (lf 3178785) (lf 3178785))) (node (node (lf 83573018345606) (lf 125351439925259) (lf 83573018345606) (lf 83573018345606)) (node (lf 864795044787617948) (lf 981894675969933364) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108474425541) (lf 138000118751274) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 8191102041038283653128) (lf 3375445) (lf 3375445))) (node (node (lf 990878240020267148) (lf 10469408796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1008918473160097846) (lf 55531042086981) (lf 55531042086981)) (node (lf 111830139851395718072385586) (lf 134701986775060) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060139019) (lf 127555697999884) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 73735) (lf 94566456066059) (lf 747682203089240090) (lf 73735)) (node (lf 58827831877675) (lf 1032246) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1008916274136907848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303889002688) (lf 138001058676774) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1140957193) (lf 981894675969933323) (lf 127555698212902) (lf 1140957193)) (node (lf 12550824099) (lf 1116987273641361452) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 119853881704534) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 138004280197194) (lf 3391789) (lf 3391789))) (node (node (lf 101715094446217) (lf 10200973336) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144299262110) (lf 126450682986548) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608643239) (lf 1130493675550572552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244383) (lf 127555697967112) (lf 3244383) (lf 3244383))) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 136347495612470) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224480056518695862450) (lf 137998775877654) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918817891967762443) (lf 972862191839690772) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 900803497552822404) (lf 125351036878859) (lf 127555698114586) (lf 900803497552822404)) (node (lf 1351104630041640972) (lf 13422477384) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151123) (lf 981896874993287244) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1130512369530224682) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 123154362794068) (lf 122060287639646) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1116987273641623596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269373598) (lf 1008926170412744794) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440955) (lf 6124985639985762959368) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 774702704428941336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 123152416636980) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080093896) (lf 891787501265010696) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 6051198665889813790732) (lf 3539307) (lf 3539307))) (node (node (lf 87046201075363972919787536) (lf 7527172387765978988572) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528713) (lf 8456585270) (lf 4899528713) (lf 4899528713)) (node (lf 7986667575) (lf 137999044313114) (lf 7986667575) (lf 7986667575)) (node (lf 837755296490422283) (lf 891813891221798932) (lf 837755296490422283) (lf 837755296490422283)))))))
set_option maxRecDepth 524288 in
private def p34230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ba95cc0fb23f1475e06180c923ad36d695c8db51b22067c6ca4db5834a06846da52b99b6e37fc0d18d96a56f18bc1808360a56b01a40f2813aa567072470f81cb039a38148ed8de4a483490403192b18d2a02f2957c263255b02f490586da8db31e7436c52ab81d601e2954c0d701b20da2953c14b00e14a963168e81230e39fa951c20b0ab6093a950c78f0da54a7e6f28dbd1aca4a760a48132a537056403c52998d864a5e3c7867ca52b18b46c191871b014a4e2c38e6aa523018405e924702714a3e31684970a0a39c237dc7b10df54a365ff928b8b362fe2944ce6b0ab63b42943c79f0d0d4a163168e031c26156c8c38e10a29716fc318914b0f0d19de33b8656a507178433b91c2a50314e48f6c5bf23da1dba93fc59b24fb1654687527b80a602b293cc79f0db5491692286d2a4ef018c92f527588ce496a939c1cb034202f404d92718d1e1e74342526f811a0124056526d8c5e30ac2cb8c28a47f01a431c86370d9e01ec0a981c08d9f18e431b804900960712331c0370cda01d412586790022198c39083e68cdf1cac05e866f0d3119b636786d70cc619b433c8729247d19ae335926b8d2602f2934c0bd0d1e1a4c331866b0cf21c9491fd23f00e9499e05e83e70d2649963c78724a4c7018c0328e68a4c3080c13a525f8416092a92ec393092e0faa92dc62d0a0949662ad83e6a4af00b413a52559d2a461c74952538b0e0e4c25b842ca3b7023c8ed5251a30e3b524efc6a50265091612289dea49f01c40018132a49b012c03c49dfa42e47ac15f806b0c7218dc317862d06d2094406480d703d207840188215038610f47108e071b4238fc73b8e9d1d2a068425b827913bd492e92380bca487490c05e52498f1e1a92923c6a5248b1e3c34952438d2a49068be8132a47f001c1f3523d8b0e37d291dc0870112381291cc79d0d4147f603091fca46f018401d80e5029648d603880bd23b3476433c4245848a48ce15f923180d6094235ac7810d6919c67238d5f07fa3922122c031057e023491882450c5e18b41a0836901ae07a421e8e771d2a161c52d862f0c5a188c2c38a6b15762b5416c85f905f61bd433886fd063212dc74e52318c5e087413a522f86d607da916d20f0d7d48ae317837706c148a615e8368a44f0ae48fd522586d60d82911c2bf06d147c68f886cea443074c099521f8ae6090290ec79d0d9d486e0338078a4331e7c35852178c7218d431782a1054a024415e9212a42b0a94909c21704e948462328504a41f1e74390520d80ca075c05e868f0d26198c33587350e4a11d427183e4a4171e7c34852098d7e07e2333c0f700c2199a903c1f7240b02f48ec86bea40718bc3169201811e065a8ffc36905720e2a8fec0f7017a199e34786910d26198c333866b0d7e1ac435281f90302138c09a51fb8c5e0da28fcc1e1239547de35387810da947d6099807123e71a848f8c79d0cf147be3cf869ca3db1ec43c351eb8c5e090e0488242a2db024c8b651e98cda1b5a8f3c04900f11dee3d2877aa3cb0ae407682c8a3c71b5c05e866d0d2d47863178360a3b718bc31691da84870af4138423f847e006c12151df811e476a8eec20b0491476e080819aa3b31e7434751d780a202b28eac62f019e03441b451d38c5e474606180c506d1473e10a825080ff019c03f47af80da0e741f946778f5e19dc3d0c7a10c61473607782c8a39718bc31691b3811e066a37cc4670a090d8e233851086c30d8c06a83608ceb19d437c4221a3661bea10fc21f0442177a8e4c33b2335471e0f7850aa38b028c23051c38bde46da374c7a50dd119ce3ca86730e1e0db28e0c5e508f2122a8dfc5fb07c2126a8dec7670a1546ee2fc86568de71ec437947678e821e943b351b983e20dba8dbc6250cad46d63d791b38f621b9a8b9c2e70dd718c48b986eaa36311e48cb51af825e0bf23c5c78b0b7d46b635b87438f2e1d0a8d5c73f0ea71ec43a946f78ce61bdc17e51a98b7e1d5c3cb878aa34f126c8d2c73f0e971ec43a551a38c5e0cb419782df04dd468635b919f8f2e1baa8cec02d005e14ca8cdc4df2333028c0e151978bfe4656097849ca2ab174c2e29154a3270cec3275191857609ba3b4c7950f2e1da28c7c5e508f212228c6c019005e0f5210cc219042e46128c5c32d230a024410b82bd04dd462603380ef00f1456e1d2915aa30f024c23183a50879188632c8620866318bc19a8330a30b18bc19851838186031c27e51818672193a8bfc06d07dd45f63c086a6a2f701b4231917987e215762ae85610bbd45de06680d3006545d6318877322e71e5c3d3421b8432086c2ef517180da118c1f7516f812636248b6c465087945ae07f8484a2d3136c22e51678cb618823aec79d0eb9459626d8460a2c718bc616516180ce03bc03e515f80ce104c03e515d88ea1c843ce8734a2b7024c231843489ff360c25b8d8889f713fc06b84faa2b318c41b687a30f4a1c328abc4df067a193a8aac33b22a7137c32751518c52108c8a7c4bb229b18c43a9914b8f621e828a4c21d04d9451e3c987718f4a1dc28a2c62904f6450e31886e30f0a1ea28a0c4db0c9d44fe3148423098144f607f8109038144ee3d887ae8c1717842f9860aa27317842fa860aa26f178430585b105c944d610e82bb04b144ce31484e308fa12ea303c5e10c0d44c623684711939) (ReplayFast.packedGroup 6 0x674735808b26c61e7c34380991b364d9699e8e56a6c71a4436080bd069207da930c0b903c2398499781730cae072402f8089055602f4349878f0e4a498494952a7806e00e46cd92c31b75498605c825901ae032402f862d230e10f4734838d073e125c1f283fd1cc91c869b2803b26c61c843ce86792652096402f92611c3e03949535261a6ca05cc32b858724c14d969b187250f1e1a4c0f081c900be4d4c9b38e451c36022415580e501794d8e12c80d5019e4d8c9b291cf0ce3035c064805f00de18b47259187087a39241c6839f092e19c41f25367a6524d4c71d5365a6c64986994825903c2072406b80d5019e03243168251006210f47188ebb1d0202249305363a65209640b9865703c2072404585871cf6387c159935326b348dc71d535381aa033c8e75261855648da12cc0b902e6195c0f091db0392017c6f18ddf1bda4ca40728de501120aac05e86930f1e1c9491e80d701aa033c064805f0c5a461c21e8df300620e341cf82591bde153c8fac3fd07cd47762a782528d530dac16640b983c2476c0e480d500be02e43548ddf1bda039415791f526a602f4349878f0da60354064862f23ba09249308de4a3eb476c6f386a98d5247d4927c0e51c4147d605c91db0392017c9ac82af0d024c0c0a58db72586365c04286d7a3c60354064862f23ba09249308e1e8d03017c34087630dae0924006800523e91aa605c81e303920354064805f0c5e4d64157936526c638d40a586810ec61b5c8ee824924c23a12340c05f0d021aa49275365a6b20abc05c81c901aa017c07280df1b2e4b0c99e8db71c3e052407991dd23ee04ca9b1d3590172195452f5245a48a09329acc0b903c2078c0e480c900be18b431792c51c4e3b04072814b00e219e433e867f0f3a1e3c3c086a10d864d7c099813717da03c42749358a6c318b43178bed068e2e5a9afc6c50d4e0724064805f0c5a18bc0a58133026e03c42719359833206740fc53559c3e4c9470d53518392032402f862d0c5e052c09981f701e24d4205cc0b903c2476c9a691db03c237b41578ddf01ca05cc32b81c901ae0354064805f0c5a18bc9a980bd0d1e1e7434293551b2600dc9ac93031b6603ec0cc819d0136026421f827708724b249aecdf526b7161c6f25359a3b64d546c9803703c237b41578ddf01ca072402f80d526a648d29abc27705894d568ed81e11bda0abc6ef80e50392017c06a9353017a1a3c3ce8679258636cc01c814d00e14d4e04480851bca4d3e99e8d928173078406a80c900be18b431782f3258a389c072814b00e219e433d879d0f3e1a3c3508687269e02e41548e8b1cf64b2499e827504ee3694016809926a306740cc534f83c2389c0a580e503c63b040e4805f0c5a4d3c6e480f3026a125c75c91871d76022c05e534f83c2389c07281c900be4b0c6d2808501794d3674582f31bcd48be0e480c301aa18e431a82a31c3648bc162534b839a18b4317808f033603c4154808924854d26317934785724aea909cba7180d482e00980bd2416199271fc62f1c7e39dc0489212a68b03e49a15325842e4c929a1c06903ce04f2598c111021e2cc238ec78f0e394ad607c92b4a68301a409f472b8e161caa99fc37705994cf6046862f050e09c299dc605060d4ce607c8126a66f49c405e533580a60a2c10b823ca6671e7c998c69101791a7601c805f01ca067c039869d02314cbe0728e1ca65b03d40798e0323b6378a995ce7706263a2a994c09125e51c3e3878370a64f03b41624da3833a068493d8da2a64b18bc048828304e54c0e0a49302a6474a640fb5321862605fa98ec05f01be4c7298fc037007236e46c8927b1b814c7604c807326374a5c344531981ee04ca98bc31304c14c5623e84e309794c4e03592dca603035498053118112098296dc5e125b5065e04786390c6e18b431782b7058a030c0768197261f472c07d81c6a61b023c31c86370c5a18bc00c805700a64b92985c34706d94c2615a8274a5e718bc97953078f661bf63d286fca60b017c07281cd03ee04cc92486c2a60705346ef530181860b3297fc6370c5a18cc97ec51b09f54bee39e870b0d194be61ce83eea5ef015c09352f5856e0b3293dc08d01da0a4c93d470f8f2a1c3a979c21d057609d2978c50709f54bbe32a8dfaa5db0a4c16452eb856e0942304c60925d318c43c987a50f45476605e91d900e54b9e00c804925cb071c0cc52e38c7218cc0af8384a49b030c067924ca5c301a407c813ea5bf18e4319815507094b7615b91ce8ed31da428552db8bde182296cc08f0c5a18bc0cd81970c7218dc016801901f608f414981c6a5af1ecc3aac7a50ea91e563cb87948d2f1a5c05e52d59c16476c6f646578c5e29ac56a8657069a296a95fc7510eda1eda32bc62f14d618b455d8ad50c462acc2fb84eb0cae1ecc3d286fd257d1d063d28740a5a7179c16a82e6a59f10f475d516384ea39ea5d3c36b0c5e2e9c9679162a5a318bc6038ba7974e0d0c1a68c52974f2ffc1a38ba6a59f0d2c5cd52cd8bee13a432b52cb85aa0b92964c08f0c5e09cc138802d01aa472a963c0fb0335476e0ef91daa587023c316862f25854b16047862d0c5e00dc01c8da51b924b0e07d81af03314b0616c834d06314afe18c82d514851a7634e879f0cf54af670285871c2513fe27f8d58a57707841b4526f81d6)) (q (ReplayFast.packedGroup 6 0x199e03b81e71bc6390c05c8ddd010e07a46f682af1bbe03940e4805f0c5a19f41258de70ab637cc8c38df5017a1a3c348879d0f3e1a1436d86671bca0c4c2c382669c870354064862f0406082c13a8de48cfb079c03b8ddf01ca02e46ee80871bc607a46f682af0392017c8f146678172079c6ee80871bbe039406a80c90c5e09c499e82770e42364a03bc0770cce390c33e80b91bfd390e72180771c4d390e03b91e11c4a0ddc7104c0583d2389a5d2c3f107f201d23c4c7a50f1216fa33ec2f3055e19f236bc20b06261a8613b82608cfb021c0e4805f01ce1b5a333c0771c390976316862f26c20d0c1a58c2484b318b43178ba5188e0d34602407784b2097403b86672456397a333c25d04b2395c03bc1e90296039402f86670d42390c361878f0cfa1a9436980710296072402f8003026a052c07280d701aa033c02f807707f238fc74e82a924be125c2a783f51d25390e33381e9029603940e481ff0a123a72605c16302411a86333814b01ca02e40e4805f06aa19e433e879d0f1e1a8436181ff1c0e07a40e480f7026a302c74e4da384ee475a605c62d09c613a455f466783d2052c07281c924563abc3338e4306aa19f43c786c30a1207fa333c0b91c12021c0a580e50392017c9928da31cf2199c996435580be498212ec2590296039405c81c900be09741aa8e0b1d1603dc98c93050d4206740d0879d25f2369433c807324f600ec722435586aa07240a5825d01ca0abc34047078b2e2fea1aac25d025a02e40f582590296072406a805f1c06398498c932f0d4a366c3c7870726ca394c155831306a9097609680b903d609640a580e501aa017c12e8e031cc24cbc6cd9351033a4d9498180b91c06398472983130c7218cc317838725a2165c6055351a65e366c05c8e03029603940e480d51cde0c4c9b28e52a65f02e4701808704b2052c07281c901aa032431781a103ee39bc36283130f02394c345827104ee00dc04c5303810e072406a933d24f6394c71c82ab0626081c737819f1b76475c13b92ad04c139be07b80871cde05fa12ec0b9029603940e480d500be18e431b863305e6382c043825d033a070c98181f7070e1b1499e87811cf61a54996c2a9017909761799163025a4be49964259825a18bc1b5825906c20974179930325f2458c996d32d006e00ec6d28e4524f64d32996c0b91c1603dc043812d03d6052c07280d7019e032402f86370c5a18cc03986790f3a1984009838d087a13ec75d851b07220e4c75a8eb908060fba8b1c0d5019218bc101820b22c54c0e317836105e6052c07281c9033a4cb40fc86c30f1e19f498192f987f2035c06783ff08023ae497c8eb4a65b02e43178361025a07ac31692f0a607052c953c0e5245f017c03b4e6f8c5a1ac43cf86c113fb4bc40fc425d86d618bc12c8361029602e431c86371cc20d0c1a58e5f131e27f412e81c093fb02e4701862f13fa067c6dd825d82c639ba12cc14b01ca02e40e4805f04b2097470193190d421e7433c922f1c72498601d8070a45f039402f8071006e366c93d8e568e4300dc0d0809884b3096412ec14b01ca0724158868084b318e431b80b9038606740a580e50392035c064805f0c5a380c04380f726321a8435386a50f3a1e043c786790d2a1acc0bf818104b239ac8c38439089e39a473283ff007a01ca12cc087039212dc73881e91cc20d1405e40b98392035c06a80c90c5a18bc0f081e301720964390825d265e39847388e1d254e498472992c904ea09dc0168031033210f40ce8e6b011648bc9b08e5726be4cf43c08d9b0d160262917c14b254e4cbc0fb93050d8a4cb43c08dbb0d164b0c04c8d9a84bb09640f1932926ce09744efc6370c6602240458e1f254a125c28b8509121d0976994872104b207840e4805f04ba39ec70f80e502960acc05e8693245e1e3c00189dea45f09649948e1f029603949b387210392030c06a80c900be18b4317868f0d261e743c786850d7e1a94099935101e20dac0cc8e77033a0b149b782770131097612c81e123b60724064805f0c5a18bc073825d2606052c713922f1b6e0aac01b80fb017a0664347819d0f3a1a1404c827704f24db470d425d81ce1c8412c81e10392017c12e8003258a04cc155924a84bb039c39082590392032402f862d0c5e09740cc80f102661a9c3c0869526d1097612e924f03c209749b8819d26ce1c8412c81730cae072402f80bd0d1e1a4c34a936f0f3a1e3c3c0936b0d7e1a94384825f026e388474581f909d20d629b8c2ab1d1509760ce93670392017c12e80e726d24dbe39082590392017c316868f0d261a543ce878f0f021afc3528133026e03cc917935f03f213a45f6522f9b2e4b0c6db425d833a4ca40b986570392017c04a80df26d609dc12e8279017a1a3c3ce86bf245e4db610a930d04794dae06f81c900be0264343879f0d224da615680bca6cf4ca4390825903c607840e480c301aa032402f862d0c5e3b0471a8e8501ca052c04482ab017a1a3c349879d0f1e1a1435f86a526a204cc1b580f1000603cc74e81991bae0b140ce92c304ee02646d8472184b202e40f181e103921c847388ec11c6a4ca4742808905564d4c91b8e50a6c7161c76d472184b202e40f081c901ae0354064805f0c5a18bc390932f1cc238740a592a724c2394c964827504ee00b40188199087a) (ReplayFast.packedGroup 6 0x30c06a831302fe00341308dcb84ee0b226d3cda3017201dc994923b0392017c15980bd0d261e3c352868f0f3a1cd435f80d7019218b470f83ff1cde3a1425b85091d0211d421f84389b4702e403b93292476072402f82b3017a1a443cf86db0d62030c06a80cf019206746d18da71b6a36dc1899375030a003407a82611b9609dc02a80ac9b6f387c0cf8dbc9b4f368c05c8077265248ec0e4805f056602f4348879f0d62369c1898185001e0ffc9b94da7833a02e403b93292476072402f82b3017a1a3c3ce87350cf247d406180c91c3e0ffc0d08d9d24f601440578e3b087e00ec23a81ef00e5368e0ce80b900ee4ca491d81c900be0acc05e86910f3e1b6c0bc935326f2369c002803b263e38ec6cc8da304c1369e05c8077265248ec0e4805f056602f4347879d0cf218dc3198e2b0a2e079c6d3937f1bbe36dc1ff814900e54dfe0cf937f1b65369e31986371c56145c0f3850700ee4ca405c923b0566072402f80bd0d221e7c36d817926a64de40ce868f0f3a1cd406180c91b4e37849bf8d9707fe02bc9c0c43f08e94dfe05c8077265248ec0e4805f056602f4347879d0cf2052c1ff80729c5718b427d8e2aa6fb052409a4de19bca364c6f091d70d43081c350537b80be052c09a53798342387c70d820704f20982715c0b902f206741a081eb1c56067c0d093791b4e03e409453798c5e375c2848655184d369e03b9329056602e491d81c901aa033c02c805126ea369a715c07726520acc1a080b92476072406b80d5019e03243168e1f1c6a4dd469a8e2b073e10f29a9d35300ed125624a914aa6ef030c06a82c8a6e702e403b93292476072402f82b3017a1a4c3c7872501aa033c9b9537580be02f4349878f0e4a0ff41c7937387ce4dbe2a78256a6db0dac162536b80ee4ca405c9367a57a195a9b2c587085939be05c8077265238140e4805f1cdd285603b93291c3e02e470281c900be18e431b8d9d0386068450a8e851cdf079c6f2814b263239bc9b0c34303ed28563168655096e28529afc6930f1e1c941c6803100be0ff48ee83e6a6ab052c7375351980a38d29a7d22b1d5d4c0e9158deaa59f4a5c39c51f580ee47d4934c2451d1549461098211229510961558313001e00440c2842504cd47d605c8e0700ee4ca473b83130392035c06a80cf019218e431a8e2123ea3a740f38de7029639bc0ce819f034237046d09353053e475a8fad3291cee0c4c316862f0caa309425b8e95087a00c41284c1d892e195460e42f780be49a2177c2f705de452a5d2c077265239ec05c923b01ae032402f862d0076081c0098263071a161c96746679d82079c6f6413f8d1e02f203bc07703ca04fc1acc2b10566398209fc0e700ee079433380b9027e39c47608e1506b23a141898ba49d97494476d4ba586b23a1410580b91c2a021c0e480d70192017c31680bd0d221a4c3cf878f0db61c9413385871db6461c21e8ed5071a0e7c2ad91f51d950d6605c8e15010e072406b80d5019e032402f862f04ea00c410182171ca200ec8f080bd0a9e156c3478ed50f3a1c8209fc0e700ee072402f813f06b22e9404380bd0d261e3c39293031cae4d3c06a82051c7d4d3e0e4805f010e18cc31c81e5070e47842ad934f0a9e035c06a80cf019218bc75c8e7b04ea00c41fb534f8caa4d449a7825ca6a318b4623934f896e3a525d2c0b91c0d0d6609f80b906b2381a09fc0e70172072406b80c900be18b409f86571c062e9491d8e05257a02f42c39187087a1a4c9428e11071a0e7c3c78e0d0e4a47d25d2c0b90392035c06a80cf0192017c3178275267a00c41018d95010a00dc05e91e10d1e153c2ad879d1c221c8633c8ba4827f039c03b81c901aa033c064805f0c5e021c05e868f0f3a19e41ac87211c3e4d5413a8355005a051409f472181ce072402f8087017a1a4c3c7872506b24c0c34a87810ec21a3c3ce868500ee079406a80c90c5e4d4432a934f096e3a04138933d04ee1c846d65351810e0354064862f1cf609c499e82770e4236929a7c1c9265f1424278532d892a12448a553058c5a39ec7408655096e342a981c0d701aa032402f862d0c5e107c21e8031071a0e7c13a8e7d1ca64964952435981ce0d62930c55b24bd49662ad91f486b3032406b862d00ee07940e4805f010e02f4348879f0e5e1a543c0870906b210f41c691870d261e3c39292611c3a38bc1ff9258a4c3199c03b86330c6e145c064862d01ae07940e4805f010e02f4348879f0e5e1a543c0870906b210e421f91870d1e1e7439a862f24c2195418992ad8a12309a930ceb90a120ffc23a4359810e072431686230c5e0bb46a18ebb096e161c6118d0f085a0bd618a865124c10bb631686230c5e19541898c2506b230b425b84b50b0a39ac6a382f505da452a69ac62d0c5e34d47134e438b0e308a69ace310626161c25b8c2280ef01dc05c81c901aa032402f862f1bba378c0438e431a6a379413a803105624ab48f080df269e379a956c0d7019e153c2ad83f71be547868f1824a9a6b01dc6f182a90cce37ec05c8ddd010e34d40e4805f0c5a188c31791e11bea12dc2c38d0f1846194418a8ddf01ca02f4348879f0e5e10b4930c3990736452a8f0c0b91bba021c0e480d70192017c3169187087a37cc1c6839f0ab637bc1fe83e70e4a1e3c34980bd01ca377a33ed2ad04cd))) (q (q (ReplayFast.packedGroup 6 0x2cc8fa80b9265248ec0e4805f0c5a02f434786910f3a1e7c33c86b10db61cbc35091871b6603dc0c283131c4e3aec97c814b26ca001c0394db39bda37d421293648d433ae418986a0931f01dc6a481e913fa079c4c74d4980ee4ca46a489fd055a47d46d3d22b1cf1352603b91f502ea02cc05c93292476072402f80bd1a9248ac0f28db31b4e38943169187017201dc994923b0392017c05e86910f3e1cbc347879d0cf202cc6f5814b1bc24d947544de181ae033c02f838d000e0fbc1fc80729b6705d47534da780ee4ca473c4d498d2a1e043b086910f3e1cbc36d86b12476072431681eb1a92060c0c0800f1b4e0c4c75c918726ca3aea6d3c6950f021d8473d931f1c3d35260e480c3019218b40ce8d491b4e3ae47139187033e068475d8dc91b4a161c028842b087e02ba6d3c62d0c5e0c4c3508c251846461c32a93629a9318b473d8e1f1b6e3a1432a84f103e207bc62392df13611a6634c80bc984f0c4c311862f0b0e12dc25c8c2d04ce352432992508ce337ec25b8df4816701dc33881e9016627f61569329056639ea059c0b30ce2079c0f48175017201dc994923b0392017c31680bd0d221e7c35886db184e461c69a89fd02fe003407b923d04cd27f633880b31a6a1a3c3ce86bf03d213840e4862d062627f269ac6930f1e1a94347879d0d7e07a403b93291cf639bc70f4c279be639fc75c80f7264128561fc83ee816719c40f48077265202cc177c2b326e902ce33881e903ce05e40ce817523ea02e403b93292476072406180c900be18b405e868f0d221a4c3ce879f0f1e19e435f86b10db61cbc352898f0d42461c1778c051c6210942c3842904ca10fc04b82770166365a177c17702f206740f381e923ea02e403b93292476072402f862d0c46067c0d08a1502964dec98c847d09f6141c0ff8c270b0a161c75d8d4705dd309e0a580b900ee4ca491d805f04ce2e9c00292f900e528566d98d9324f63782350c19d1c5e067c0d08dcf1b5649ec8eb86a11c91263e05c8077265248ec0e4805f017a1a4c3c786a50d1e1e7435f817523ea39ec9528e1f1bca285493d93588ce305d405c8077265248ec0e4805f0c5e16944c781eb055a02f4347879d0d7e19c46138dfb244a38d2613c67100ee4ca40ba85a50172263c156923b039218b425b8d35230e38c46138df49a6b05d405c8077265248ec0e48e2f1be6309e0a591fc8ce302e403b9329247605d40e4805f0b4a0ab405e86910f3e1b6c316819d02f234d40bc819d017201dc994923b23ea05d40e4805f0b4a263c15680bd0d261e3c35287250d221e7c36d862d096e309c8c38e311bea067c0d08dd11b5a49ec8eb82770ce1309e0bb8179039218dc319862f1c5e37cc9bd84e309d6145c613498f80ee05d499485a5017248ec0e4805f0c5a07946d18313055602f44c786910f3e1ac436d817f001a098413382771b4e3b548c393629b4f02e403b93292476072402f80bd0d2a1e0438491f50186035432a936d06ad263e0ce8077265205d42d281e51b460aac18980b92476072402f862d017a1a4434a879f0f021b6c384898f1a6b3b5471a9187033e068476d8dd71b62161c8eb827704c9263e6d182ab062618b432a8357131e38bc8c38d34931f18dc319862f033e07c40f68c27131e14540ae81571b8d368e3168eb91d82461c25b8eba8b4b4a9425b8e8482eb02e403b93292476072402f81751c0a369c9b441758c5a05d431785a5174b308c2cb8c248b4b05d49298da3039216945d281e9180a4d546f64ba5a4a602e403b93292476072402f8ba5017a0ab49b980f71bc92e966f785a5a4a605dc5d281e926e64bba0bac17524a6368c05c8077265248ec0e4805f26be4c0c05e93790c5a1692981d2531b4647d405c8077265248ec0e486910f3e1ac40c080f7260637b29afc17524a6368c05c8077265248ec0e4805f02fa4d7c05e937326f307a49bac2ad1cf54dce03b93290392035c064805f0c5a0ab470f8de51d0a125c25b937b1d021a9c21e8781071a0e7c39383e507fa39f29afcda3039218b4347879d0d7e37bc27081e913fb3014333814b13f937be347879d0d7e494c8fa80b9039218bc0f5922b1c4a37bc912c14b244a07da6f7d25300ee035c06a80cf019218b46fd84b71bea10f49af839f1bdd494e6d180b900ee4ca491d81c900be04b40f286671cf60ab405e86910f3e1cbc9b992531d754dce05c8077265248ec0e4805f1b4639ec15680bd01ae035406780c90c5a4d4e21e935f073e3ad20bac17902ea2e940f48ba503ca01dc994862d25de16961568de51d0a125c66f85a519c54bbe5d281e523ea01dc91580b9265248ec0e4805f017a1a4c3c786a51c4a37ac9bd84971d5d2e960ce8da323ea02e403b93292476072402f8e7b1c4e0ab40cf81a1017a37246d2869124f6475c3cf8e4504ee199436d8ba49b4702e403b93292476072402f82b3017a368c6d34e2ba47618b43178e2b184a061407b92ee9c570c4c6f28e850caa125c27a4671817201dc994923b04c209941038e510b0e19c26d3c0770172035c06a80cf019218b49b5843d26be0e7c7064da3817201dc994923b0392017c15980bd0d2a1e043b086930f1e1a94347879d0d7e368c7158e1f1b4e39bc98fce850caa4cba715cda3017201dc994923b0392017c15980bd0d221e7c36d86b123ea) (ReplayFast.packedGroup 6 0x10f413380c70b2e0d5a45ec2ad1daa01dc02f85d30b9618bc738856f0416156c12788bd07ce0bcc0038dfb00e619ae0a2814085ef027c3168421230e3b5404980871d0a4bcc73882b10ab6039c3358ec103aa3ad4316918705ee3b5275ac62d230e0ffc76a4421813e10840728e349bdf39c42e985cb0c5e3b542b78de18ab630a260ec2b52679108604f8edb084230747604c279ce24d3c1224c1d813e3a7403b862f057237bc1b2466b80ee18bc9144421813e021c02f81d5056602f4348879f0db610849948c271d09108604f808703aa017c15980bd0d221e7c36d8e7108423a142c383130416099a210c09f010e075402f82b3017a108474e45598b06452a2a9c5590aa6452a24ac5ff2295108604886910f3e1994347879d0d0a027c043805f0c5e0ad499e827104ea36c413b8203006e05de9288099084204ee0bb8012813f039c04f866b1bc249a404381d7013e04ec3358de1055a017c05e86930f1e1c94347879d0e6a0adc24a862d230e18dc319862f183a30b49568d398b2a12d61ff809300be18b475a4495810e075c15684b502f20c5415b805f017a1a3c3ce86bf0c5a461c03b92df00be02f4347879d0e6a1a4c3c78725056e307424a85570aa230ae31185952296179466a449587fe017c05e868f0f3a1afc349878f0e4a188c615849507d20dac27181fd1a71378618986551bc13ad673283e9071a138c9c0843a9857017c05e86930f1e1c94049862d1cca0e348fa843c8cd7039c09d809f185647f4049862d01b210f41cf838d054e461c0eb808700be02f4349878f0e4a3ad415c8e930cd649662ad8e569d6b017c6d18e6124b23ad28fec62d230e0c4c8fe525381ce02f28fec5cb0ba615bc31792529857039c04f862d0276461c6158e93010e075c156805f017a1a4c3c786d324c2395a615c08703ae027c92f82ad00be02f4349878f0e4a1a3c3ce87350b9618b409d91870ba615bc3178c1d23fa30aa956ce2f0a2e4ab28fec08703ae0ab402f80bd096a05e418a92ef23f93076316918700ee18bc60e8ea79d720d941bb8ea6a5df1a3c3ce86bf00ee4bbc96fd2df0a1238ba8fec0770c5e39848fe8364a5df1a4c3c7872500ee188c317855b092a0da46a152df8c5e3ae41b2836b03fa38ba92fc5cb0c5a04ec8c385d30ade027c317831324a719546155225873e03b42304c1d80be0ffc60e4de18c5e29ba60ec0930c5a13ac27283e508ea0e3421f843a813f01dc317809f183a4ca49118e7a983b027c60e8de1057a0ad47454de1983a04ec03b862f01ce37841ac82b106ca395c8fec3771cbd378631680930c5e09d4018843b087e09c413b85cb230e174c2b781d7010e017c05e868f0f3a1a149289225089e02ac9298db38b2e166c93681791435307604f8e7b1bc2394c15885a50276024c31680d91b65027e09d80930c5a027c06c82a7087210f421f838d23fa4ca460e51fd8276024c316809f01b210f4018862f23fa09cc2e5862d0276461c2e9856f012610f41cf84390caa494e31b86350c5e11840559253143947f609d80930c5a027c06c843d071a10e421f82a7183b30742d2409f8276039c04f93290b4a0acc04984b50c5a1aa40638db28d534ca404381d700be0acc05e86950f021c2432a91fd1cee0d5e15986a906ad47f6994808703ae017c15980bd0d261e3c3928d3f0c460c4424a854f04af01ac12b409f86820d642e5862d0276461c2e9856f0126075c043862f0caa47f41388275006210ec04f925382f230ae61685951855494601b809c813f10fc13b805f017a1a3c3ce86850b96174c2b7809f244a02ac50eca210b2a2872912cd9b1b560ffc906c55b05ed47f632a808703ae0d041ac805f017a1a4c3c787250b9618b409d91870ba615bc25a86230c5e169469f8e530ab630ac188849580be0ffc73283e9072e12528fac0c705990bb62e985cb0c5e47f209dc4b703ae021c02f80e702760a9c05e86950f021c248fa8e8105da3aec15c8e9485db12dc17682b71d2947f62b79289185547d615a8e94827712dc07381d7010e01dc317813b0e423a046a491dd8626475e32a8e6f8c6e18cc3178517255a38c2390c05f0c5e024497982751cd6008c0188203042e0ac472580bd00761a3c8f0879d0a9e1c84944413b896e039c0eb808700ee017c31780c708d20f7409d8e81055a02f434a87810e1239bc1b48da29cdf12dc15681d7062619541ab836b059a3a52176c1d7055a0bb209dc0d3019a12dc0eb808700ee017c31792f304ea39ac0168203042e0ac472580bd00761a3c349879d0f1e19e436980710492051409d83690ce20bcc75d46dda52e1b72712c05f07263892732c05f1c4b0ffc1f34def86ee3aba6f0c07723f5263e02f862f25e609d47388217055e263c728466b80be19ac02f87250da60f9c1fe925f1cc936ce21c843d087e0e3460e46a18d4202f26a4c3691d7534d602f82030022082c1f391dd1cd5307604380e707fe48324c7c0bd00761a86349929700e901de073807682eb18b473d8de51d0a125c32a8ce2817318bc60e40b3889e106a03bc0b90c5a05d403b8e11230e4daa03bc0b3017201dc994923b0392017c6a481e903ce27f4350898f1a6a4ccc3584d358302060c07b83131bd9263e03b81e913fa02e4994923b0392017c69a80bc8d4306744c7807702ea35240f489fd03ce)) (q (ReplayFast.packedGroup 6 0x27c04381d506b202f48a786950f021d84928898f07f21a4c3c786d301a60e3400883f30a9e092a928c1d51ce2195427885091c39263e31691870d221e7c397809f23ea263c32a8d0f18da0fb4908c5951a15263e0ea80d9019a027c043898f1db64d9474244f58caa13d28fac68f0f3a19e4615514f813e18b476a8655157d3b1e73f8c1d04e236ac13b809c8daf0abc06380cd010e10fc22084431d8e36ac60e80551cfe1b5c0584c2b80be001c03a43e3813e18b42e985cb07ba15bc1f18d491cc10f8e6158359010e017c0ea83e301793a9e9b284431c93394c60e8d9a9c57195468543e380be0ffc1ee86930f1e1c946db86910f3e1cbc358868f0f3a19e40ea85cb0ba615bc04f862d07c6024c21e838d24fe39921f1c6330c6e145c1ff83dd013e021c1f18e652512165421643e3813e021c02f862d000e003c1c983e300e6060471881ef19f936de1ee83e507d20e341c98c15251130ae1ee809f0c5a174c2e58c2b1cc2369e2b78d498ab6342c2cb8d089a7b369460e8e7a98570ffc1ee808700be07541ac8469017a1a443cf86b11a7a3524069809f00ee30aa6a4c08703aa017c05e86950f021d84348879f0d620364066809f02e618bc715898f04ea125c1018eb51bc534f6349878f0e4a1a443cf86b10d1e1e7439a867903aa03341ff809f010e017c31683e507d20e34003800f087601cc0c0843f08ea07bc2ad8e1c9a77034c615c14303aa036406680870c5e00b407880f904ea06140c083131b6d027e073809e827702f49238134813f027c31680770276141260bc62f03960da47134c158c5a08d6049843c82ef18bc60a413b813e119c09d8e9300ee03643178235013e119c753813b846a05dc934809f02ee04ec156846508ce021c02f85d30b9618bc2b78e950b0e155c05e817b182b49b42cd8c2c8aaf1a4c3c7872524b238920bbc235013e11940bb8ebb24563aa20bbc17702760ab406380d9010e18bc2c38c2d0aae166c61445578a9e389439182c90f3e09dc36d826482ef027c23280d9046a01dc3178d49010e04ec156805f02f602f4349878f0e4a0c5425c8e250aa2155c2cd8c2a827708d409d81772652091473d4177813e04ec23284670ba6172c2b78e7702ee05ec92c926c82ef1a1c0bb8e948d0f0ac472b413b846a04ec9948da71cf504ee04f846508ce021c02f85d30b9615bc3438d45182604ec60e8e53056247d4959866e827704ec0e58d96982718dc31a8095088611743178c15182e16846094687846a027c06c808700ee18bc0bd81791a761a1c09d8c1d1cf60d941bb8e788277027c2328d9d0276366a69dc09f08ca3a04735813b856204ea343c0370886026c343879f0e6e1b2269ac2f31a67161c5cd423581ce08d2461c06b056e036a2a9c3130b0e18bc535400d8d621b6c397800c846b18b404f8077242208d2212c40108e90986049862d087a0e7c01284390c6a0adc06d80ed22c908d611a82ab03aa027c043807700be18b405e86910f3e1ac436d872f04c200342a942f783aa021c17b4261813e01dc31682610a09099e1ca914e84c308d4155808703aa017c05e86910f3e1ac436d872f001a34f403586930f1e1c9418980d907fe34d413082771d2a084e063821181b20b22006c3130556075404386230c5e12e421285870852099c4618265185a10fc00682070426084413b865302fe067404b914b1a6634ec02980b49a7b0f7411a82ab010e075402f80bd0d221e7c36d83130ba6172c2b78d3d1a8b4a249364d3d8b960f742e9856f06260aac04386230c5e12e42c382671852082c10982110aae34f48a546c98c5a0ffc9788474846b027c11a862d00ee484211ac2b303aa027c043807700be18b405e86930f1e1c9411a93291d024944126d329049a39da335c07724b5093615b806b26de389211ac09f00ee18b492f824d046a154e37c8ed0846b027c0ea80870aa612e411a455380ee18b437c8e68846b0acc02f80bd00ee18b4956809100ee18b4317827104ea09dc10182170df21a4c3c786d30d1e1e7436482b300be188c6a28e49007608d4125824905a6154a126c0910566021c0ea805f017a1a4c3c786d30d1e1e7433c80770c5e0f740bb8e6b2512092c1268203000a0bcc13a80711bea03443354177810e017c05e80770c5a0e4c0bb9261255b0364282526181221a443cf86650d1e1e7433c808700be18bc13a801b005a080c10b8e390076004c03880f5028a049c6dd41778122017c03b862d0c5e156c28280d904ea080c8f0413b8122021c02f80bd013e01dc31782b5264a3074138827504ee080c09d92751da21a443cf86650d1e1e74342808700be39246d5803b02ed04ee043805f017a1a443cf86650d1e1e74342926100763ad47358d9b072604ea75ac05f1d694986348879f0cca1a3c3ce8685010e017c7258d99072600dc09dc13b0131497e159808703aa017c05e86930f1e1c9403b862d1d02394c8fa92518df239fa8fac55b1c49309e179868088430abc72b42f781ee0bcc948409f8c5a027c21091871daa0bdc07388bd1d82309c0e58e34984f309c156808700be082c75ac55b23c122f6073808703aa0c4c74e862d230e3ad476a82ad00be02f4347879d0cf21a4c3c787250da622f403586950f021c24348879f0db60adc8fa91fda6de39928fac2b7055a024c316838d0022) (q (ReplayFast.packedGroup 6 0x12d61ee85cb0ba615bc15980e700be0d5c04484b486af394c6f2865505e62fea187c0e7018e036404f865700be188c69b82b30cc64ca491d8e05257a161423285011c2a02f432a868f0d261a543ce878f0f021cd439287090ec234e41ab84f5061e4cb2331c09f05660ffc1ee80e70cae18b42e985cb0ade380c2ad8663257a119470a8c251c55198e04f805f183a198c6ca4c25813e380c2ad83dd0b96174c2b782b301ce017c28084691c2a19544a484b5817a1a3c349879d0f1e1cd439284b4982f0abc72949fd811e480c0cd802101f627f406d4ba5833600b497549fd81da071a45ed20f0cf11cbe04f80770c5a18bc7058e7b0cd7023c33546a9813e01dc316862f1c2219ac73f466f813e01dc316862f1c263a04335d257033514060ec81dd1bf6476c70a43e380be022c3378e24813f039c04f425d9cc218b42e985cb0ade3ae42ad8d0884b3097412c42f58c5a3b2a126c62d24a9027e17a824d07c63a4c03b862f013e48a473b409f8c5a461c74a809f0b0e2aea1f1c24d05ea027c3168e8b1d2614048c38e950d5219ac74e81d5010e017c15980bd0d2a1e043b086910f3e1cbc347879d0cf2027c32a84f108e211bc1f146a9849a02449798e570566075404f808700be18b431780d908ce09d474e82030caa49f48f042f5849a027c31685d30b960f7417a82450ade352472b42f585ea4ca404f824d0a010bd612682f5013e01dc316850507ba172c2e9856f0c5a3a2c72b8e9d0aaf19542ad8d0a85eb093404f82f526520914280c62d0c5e4cac5d243159d3a125c6f342f5849a0c540ea82f51d150c5606c80770c5e0da41268687062a021c02f80bd07ba172c2e9856f07fe1aa42808e711cc2119418985571a891aa61268687013e14041308e608a03021c9064315849a03640438e571c7e081475a42f580ee03648fd42618c5a18bc354424d862a0adc03b824d03aa305a126c24d062a01dc15b91fa849b093418a807704c20bd42808ec124ea3ae2280d329013e01dc3168505092318b43178ed51d0a461c1898e431db50bd6043805f062a09844fe80bd0d221e7c3979329013e18b4311862f0922350c73d8eb9230e0bd475d4261849a0c54994809f010e01dc02f862d184a0bbc05e86910f3e1cbc45e8e7b1d82263c28082611d7522f6348879f0e5e0c5499480770c5a141404f80871d0a22f44c78eda984b093418a82b7265201ac04f808700be18b417780bd0d221e7c39784911cf6263c75d809326a5124634a87810ec20c54994809f0921093618a82b700ee18bc1b4824c931f0e4c9b2424d849a263c0ea8a1508ce3ae24c7c24d062a4ca4177809f010e017c31686230c5e02f4348879f0e5e30946a18e7b1d72461c2338ebb1d820bd62c3898f18460bd46874c25862a4ca4177808700be02f434a87810ec2093404f862d0c5e30946158313174930ae74284671cfd309699484918c5a18bc32a8c2509e20c4c2848e1e849b0c5403b824d03aa074c6158dec849b0c5499482ef013e021c02f80bd09221a443cf872f049a3b042328ebb0726263a126c31526520bbc043805f017a1a4c3c787250d221e7c3588491056e01ac04f824d0626061400791fc849b4ca474284650d261e3c3929329049a3a02248c3ff062a027c043807700be02f4349878f0e4a1244615862d1bda125c66f83e90b42338a248c08700be02f4063809f0c5a18bc24886a98626195461244918d2a1e043b08315056e027c27a84910d5130ae03592eb005a050a50ac1d503ae3b02390d24501790c5618a86d780ee489a1cdce610c5a174c2e583dd1b4d0c561cd8e61062a01dc3168505013e021c23384651d723aec2ad83931c4a263c39186d38f3e1cba1cdc31500ee18b41cd85048d93024415a80da8ca3024c21c442b80be0ffc6db439b83aa0c5404f808700be119c2328359017a1a3c348879d0f3e1cd4397839b1cd239ac1c98ea70d910e6e04381d500be02f4348879f0e5e1b6c347879d0d0a119423380d9019a027c317839b07fe3b4436b842b084e161c0038ec68737021c0ea805f017a1a443cf872f0db61a3c3ce867908ce119404f839b1da21b5c1f1cc2b084d0e6e04381d524190c5604f808700be18b41f1831507363b0475c81d700da461c75d8359017a1a3c348879d0f3e19e4397898f071a2854615439b862a0f8c04f8359073618b48c3808703aa017c05e86910f3e1cbc04f862f0ca21b4c92d86950f021d84348879f0e5e075404f808724b11b4e1fc806d071a0fba328c62d230e1a443cf872f013e021c31791f524b618b48c386950f021d84348879f0e5e075404f808724a219542788c6d0ca20ad4390846f084d19469528e83084e100c2208e7c873718b42e985cb1daa15bc32a927d1a150e6602f80bd0d1e1e7433c8075000a478218ac3e3013e021c02f862d0c46033406c86d31d82350c75c81d7230e3aec1ac80bd0d1e1a443ce879f0d0a1ac4397898f000e003c1cc839b030a453c73d83150b0e343c328914aa29f18bc60e82711b4a09dc221809c931f4d942138e7b088630746d246d387c6027c043805f0c5a18bc0ea8359017a1a4434a879f0f021cbc3b0914f230e263c369925924b70c4c9b28c250caa3b6a92cc6370c5a18d4928865509e211ac2138c99254a307422e52519db63a142138c1d088636c2369c3e300be) (ReplayFast.packedGroup 6 0xc4c2ad80bd18421a4c3c782670e4a0f9c1fc8ea902b20202353c5cb0ba648ec04184b50a0249d42b79263018e093431786a71cc23ae421c83930ab602f42c3869304ba30a43c781790e4a286c1f383f9247d1a9e316862f0626390c18985cb0ba615bc931862f0b0e0034614879f0d2202f40748e1d0ab638ba280c46907ba140475d8695a3ba3b6a280c6330c6e145c12685011d8239c471a849100c61a3e074866fa6660032280c62d096e098471385090b0e33fa25ac0770c5a174c2e5862f1ac635d46c183130b0e308c27f92750ade37846c0443d81d238c221cc0e91c4d0fbe03b80e91ab90c3e2e985cb1cfe15bc27a930481073a0472980631c0a093491d8e1f01060c3c04f43158382054e0a98078861f18b428286950f021d8470f8e7b1d0a195425b932e8107387c7408e5300c60934041809f81d202f2041ce5300c601dc6b280ef0d261e3c392809f18560e4c27a83e707f20fec73e8e83009e056c041409f8d221e7c358809f1cf5093612682ab05523982126cc171cf502e625b8eae813f12dc69d4077813e024c03b862d0c5e0c3c0cd802f087a036418a409f813e195c12680b9062a0af433143158c5e01dc1b480b8861f1a9c126c6d7017105d615c836881730c3c745830f07de05d4994841f049a18b404980770c5e10e43539203033600bc07d843d087611940ce809f0cae3a746f383151b8239dc32a80b90072052404483ff04be4c7458480ab1b4110e68ed86a682eb0c3c1f7841f049a0c3c1f7862d012601dc31786a7033600bc0ba843c87df027c32b8501265212d48ed8c6d0a024ca425a862d0c5e023c03b819b01f600bc016830f249e476c159843900be19bc7688df51ba23a0401c814901120fbc05e46818a0a3b6a1f7c06b00be1a3c3ce867907dd19be2809329096a18b4317808f00ee066c07d802f005a0c3c92791db056610e402f808b017a027c32b932926b601ac02f868f0f3a19e42c38e7f1b7a00e40a483ef80e60fe412880d907dd140621c830f013e01dc31686a723b619bc0ec85010df237ca337c30f06b21a9c316862f011e01dc0cd80fb249e476c3408359061e1a9c045862d0c5e023c03b819b01f603c492791db00be02f4349878f0d4a017c6f38dc1184a395a21cc30f013e195c21c93290cc73a542c38e7688730c3c353843902ea198a21cc30f06b21a9c316862f011e01dc0cd80fb01e200b48ed924f0cde14141ac830f0d4e023c8ed924f0c5a18bc03b819b005a03c407d866f00be1b5405e86930f1e1a9421c830f06b21a9c8ed862d0c5e023c03b819b01e2493c35446d58b960f742e9856f011637d476d9289092e2452354ce95269a379c18a808b252119be31780d904ea19ba353c09f1c0d1a067358df51ba20bcc0a486808cc7027c03b862d0a0a140221ccde31b764a3c9be4357a6e239da187c09f0cae01dc02f862d0c5e0c3c70592d5011e066c962802f01f637240a4835701120ab42c38ebb230e10f475c846501ce3b041ff81db23b10d5e187872f056a39ea187c0770c6e18b431a830f06ae4ca415b8663096a024c21c843d244a230a1abc30f013e01dc316862f06ae1a9c0499187087a3844017819a8d4f0d5c1ac830f00ee18b435486630a0a0ad4316862f011e01dc0cd80fb01e2476c04f865700be140438492a51cd637d46e8820b05e6052409986a70f021b542ca824e8e1318b4317808f00ee066c07d80f123b6027c32b805f0116161c7298dbd1bca052417981330d4e1e0434a80bd01ca387a354c09f0cae01dc02f8e111c06384c25a808b264a307493a8e011b2a140410280df0b2a47821abc30f00ee18b4282835688570bcc9a543578b96174c1ee856f06b20c3c04f807700be18b42808357083e024c21e802f071a0e7c8e58e0d1c2a4a141fe865507ce2524392878f0d26494a1abc09f0a020d64187865700ee017c316862f01ce1aa404791db0336198c07880fb056a0d5c3848089017a1a4c3c787250856125c91e46a981ce027c7018e130ab60f8a331c6390c6e18b431789fc896b027c9b343578b96174c1ee856f1d0a13d41ab430f81a6033404f80770c5a18bc18786a90a02198c1598ba50969198e04f830f0d5214041ac86628d530364066809f0cae01dc93a84650d52161c768466381ce0364066807700be18b431784b523b6066c01680f101f609d4337841f230e4a947348df30cc6373a337c09f0cae017c3378089017a1a4c3c786a50b0e39ac6fa8c251ba119be06c80cd00be01bc3378e531bca022c17980bd248e4a7a25ac0e701b2033404f865700be18b43178e11230e4af47099325183a09c40458e011b2a09dc05e803b088649c404e430f861e05d4069862d0c5e033403b8ba482eb18bc06c80cd0c5a01dc0cd802d04ea03ec07891db013e195c0ba8465096a31b60ec935c896b0acc04f8657096a13d42ad9292984b0bcc94e44b581ce0364066805f07c639ac3378df50cc637420bad1db0b960f742e9856f0c5e0364066862d00ee066c0168275056603ec078802f07fe039c04f865700be1404234843b087e1c2425a8175011202f4347879d0e6a11d42ca862d1a1613a466e4709813e1404159805f1d0a39c46fd8dd70cc702241798149248112d615980e7013e195c02f84b509ea022405e868f0d261e743c787350e4a34e227ac55b1ca5))))) (q (q (q (ReplayFast.packedGroup 6 0x32403b862f04ce360c73582ed1bea0bcc17b8e8104ea1b5c76f42f78c5e0c4c5cf859717350bb613380771b06020c06a80c90c5e079c76d865505da0c4c740827507363aa2176ce6f1db5099e317808301aa03241768275005a006c13882770c7218dc60e81c3264a096c2e58491013e021c0e485d30c6a099c22e86d70ad21be417b850105e6304c72442f78c7218dc0e1834d143a05e46da825925c6048a176c083061e124404f82ed0186033c2e985cb05ee012436a85690aae0c4c353430f861e124604181e706b2027c1ee81c90186035406486390c6618bc333849104ea0e6c1c282cc8923021c31784b5062609842488e350b0e0034074879f0d2222fc05e4261896e0982333c6330c6e145c03b862d09fe36246ae86538caa142468145a5a3ce059497e45578186033c03b86370c5a18cc6b2804909f601e403e84f58946146a17bc6390c6e18d4317845d038613d4189812d0a020bcc70e82f71b3514063178ddf05ee364a27ace1f1ca636746f2844303420bcc4f744b58c6618dc28b862d0c5e387c2d28e850a122f8c681834d183d0bde0d0844313e909762848c1e825b18b43178b9b172e108c5ca409f810e020c0e4926306b2027c75d8e611d72458c1c9855b025a37b407b825d0b0e39ec69e93251c8a010400986650f3e1a4439180bd24ba03849a8425d8b96398475c855b00ee35d42e9856f0c7218dc317825d185205e450d8ea10382057c926412d9cc23ae42ad85cb0ba615bc31c86370c5a04b43338e27096e09742c38e7b1a7a30740d081c31425027e2e580830ba615bc04f8e6b25120bdc6fa82f30e0e2fe217bc6370c66079c71885171db6142432a8d1a813f020c1ac85cb0ba615bc9318087039218b431782f7096a025460e809f09ea392470e83130b0e03a43378c2289eb0bcc27a83131bc9027e317809f062634ca176c0771aca0c4c17644b58b96174c2b786390c6e18d422e81c3096a366c70e8443182606844f7834d140512d631a863708ba1ac43478652861f07ac04142f781060d64931808701aa032431c86330c5e079c2ab86a9061e4c9413a839b070a096425b8e511c6a307417b8db0861f0c3c74242f78886038c0209272810701dc317808301220ad413a82f71ab212d436b8e18896b020c17b8e031c26382c60e86370ba6172c31a856f1c22156c25a8ddd05e6117432942f78c5e020c04882b504ea01dc17b8d750a02156636b8ec28a03020c12d82f71a7a4c9472280411cc2018c75d808706b218bc04882b504ea080c75c8393096a37b407b81d3002619943cf8691017a038471342f7810e18bc0418091056a09d4011801b04e209dc60e932503aa0bdc93a850101de12d406d86810dae3b7c31a863708ba156437c82f31ce51be6329859525191b5e077802300361b56206807c8d0303bc1f6807c8a0301dc6c1826780ee358c0318266873703bc1cd42f786b2020c60e86370c5a174c2e586350ade12d428084e108ba1a046a38e6b1bea4a246d682f317ce2fe45e180e305ee11f48a846818c6a18dc60e845d264a021c2e585d30ade498c12d86810d62392471c844301c601049398e1c8d6318d431b845d05e6364c6f984431826156c1a68ca48d03307412d86530d1e1a0472446538c5a194c5f3468f8ab636ac340c443178a16845e4465397f2108c5e145018c5e020c04882b504ea008c9928c1d04e209dc04381d50a0203bc23480da86230c44329914a8a03498c28046718c5e27cc4f5834713d912d6317808301220ad425a82748aaf172c2e9856f00ee18b46b18d8109fe155c6c445598c6a18dc22e862d0c5e19c46c98443182232641a68bbc8a0301dc1338d82896b00b401181428737008c00d929a84cf01dc6b18d5f1a960abc020844301c6093699b809c8107174c2e5862f01064d9c0ea8a151d76398473d92750b0e15bc75c825d0ab605ec6144083a47618b4041936704ce09341cd8ebb0b0e140428282f587ba368c17a439b8c5a18bc189839b1cd637d41798b9f0caa1be476d439b862618b431785011c860e6c3168505096914062338500896b12dc33882f31ce10e6e189839a849b099c9b385cb00ee174c317856f049a35d475d8e611d72019c077855b0b0e097461484b702f23b047508a1b0d9e01e40b292fe849b172c2e9856f04ce4d9c041862f062609347358df525120bcc5cc424d84ce4d9c041824d247612d227ac62f05e637cc9ad8de0896b0c4c316862f1c860c4c931839b096a1a3c70e44b5a4c6082c1798ddf26b603a433e439b8c5e34ca176c0770c5e358c69a8d5684cf4d9c041862d1cf63a047298de505e6027c1ee86f90c5a3a142d2865517d9027e69f862d0ba6172c311862f1cfe15bc27a8b9917ce2fec5fc83110972194c2ac408381064d9c13382ed24ea0f74126809f1d76368c18ac58705eb3b0471386370c5a18cc28b850919fd027e93a83dd26ce48ec189809f23ae0bd204fc31324ea18b43178587117e308c25b800d1c6a1e7c348809e85db172c2e9856f096a03bc03486390c6e18bc1768ebb1cc23ae41cd855b0b0e30a40bc8a1b0d9e0c52176c62d06261ac417686550d011ac631685050d530c4c3178587185a19546f746a78b0e05da133c083096a031c034824d247618b42e985cb0c4618bc28084e124ea498c2b786a71d76351c7358ed1087a) (ReplayFast.packedGroup 6 0x6c0cd842b06b205dc32b4359801a474c8ea82b90c5e0da405c91eb0192097400d808b039207940f49325183a09dc0cd842b0c5a0d64130419b80ee066c6ab4359801a0ae4317836903d248ac1ac40b9884202e43168aba8857174c2e585690daa15ba05cc4210cae003415c862f01711086006922b0b0e39e21cdc4e9160502e61b481e9245602e21acc0b91c1105de316831502ee05e46d98a20862b343c177c59b1a1109862cb921084a301348c441538096054a0cdc0771ab2357427f8d5f1a9603dc02081a101c202640c080bd8d0a020e3ce86ae80f3478c127400d85de3aa41778ea1001a020c1778259033604b4033817323b6195c31986390706023c31b862d0c6a18bc05e932904c2472c0cc80d50186094403c8215053e02c40e381611d350986096806723b6174c2e5802d01f6094412a831502d6031403e841504c1066e006812d00ce0bbc8ed86370c6a066c061807d00f20e6c961835902d50e6e31b863508b9066e006812d00ce0bbc8ed808f0c7218dc31686350c5e480c0cd80fb038e0c540b580eb00fa0d66208845685df020c00682f505de0c540b280831d350c5609680670c7218dc03c92ab01861082177c0fb02be49348e5419781e6051c099408381060adc994806b001a18e4319863505de0e140cb92dd05460c4e07682cc85df0034041806b25d600b48e581730cae0c5400d80c300f205940e4862f011e18b40cc8ed900d601e40a2819d056e4ca48ed82ef26b60184166836b0626022c0749206862b020c99480771b06161c6b243138b0e387a188c02f07b10976317930884b301dc6b84083801a020c03b8d75025a019c07780791d4201dc6ba81651d7d02f618a825881070034041812d01de019c04786390c6e18b43178079017a307415a8275005a06640e392e3059902f6006808306b205cc32b86390c6602f41c28311010603bc12e412d809604b2188c0ef00ce476c31c8635059e0a8c9618049255605ac03e84a709210976047862d0c5e0b3421c80d5258d04b604786390c6e18b431792e6817b020c189814502ca057c077806723b60c440b986570c6e170c2e586330c6a097405e804900fa12d4181861b08260b3422b80d5025a39ac7188e81087a10ac6fa412d84b24d6c211839b025912d61898301092102f631c8637038e02f490144918092124476f85871d0d1246077806700fa170c2e985cb0c6a1b54209856f0a9615e221cc6390c6e0b3416780d5052610860e3920284bb020c189814502be03bc96c80d525da02f60f181c902e6195c8ed808f0c7218dc316862f04ba071c0cc80f1017a39ac7188df51ba23b6c6d682f30caa06944f940bd8622022c9ad80bd0d261e3c352813307370bcc2c38e52862b108c6f5812d05e6397a096c12d17450c4e0778067011e18e431b862d0c5e01e48f3801900964b92188c06100c6378a041c1730cae476c04780770c5a18bc6b18d831aba355c03182af0116073c17985871aca4b249928c1d056a09d413b8d5f1a9600b40708041049a472c21181e317da19546c4400d801a4ca40419366861f01ac8e742618816159a041c26101063a2a130c08304c23a5217bc21504810986006808305ea4ca473b831305ee0984187862d0186031c282430fa65218cc130806b0c6e18b403e807925fa18b425184fa84c339dc1308e9c85ef18dc31686350c5e012c02486cf009e36d422f89f913f6108c4fa42f580ee35a2041c2f5001a01dc6ba82f701050bd604182f500ee360c17b800c85eb020c00682f505ef03bc15b932900d618e431b862d0c6618d416682c9070a4c4c2d282a285eb01dc99485531ac9097607480e31b2d020e006932901063aec73d8ec1096e0c52041c00d2652020c34a8e808107003450a932924764c4c12e8e3501d218cc31b8517056618bc041825d1d0a0c4c2c38207117e19f212ec6330c6e145c31684b704c2194c70f40838c5a18bc71d8e511c360c4c25b825c801b00340418e06801b00340418e8a84cf17e48a541eb80ce013403e412d825a0d1c5e4400d81063a5400680d5019218cc31c8083070e18bc13384e103ce0bd413882ed04b212e43178e571a824d340f58ba722a20bdc2cb8b9e85ef09640bc83470ce202ac5e441eb84b212e4311862f03d64b4217ac6330c720e1c31786632656484a133c6330c72020c1c38266801b020c0068e94813f14240fe400d8106027c00641eb8b062e441888baa813f18cc31c83870842075404380770c5a35a472b81eb1d3a0bd402480eb0a0a018c03b8d6900ce119c749809f0726156c349878f0e4a01f41fc83e685eb18b495682ed812218e431a862f242a09c2006c6330c72020c1c384210c5a18bc3318e571cee4cac45f8c2d1846301c32a834b001a3a743cf86d124ea4a8c74942679d3a07ae25b8258813f02f40748e20810718bc04180c901aa072404f8e0b1c26380c0458063055e4d9c9928c1d04e238046ca82770082110c12680e11bfd027e04180d5019201dc317809f04ce35d40f58e7b0ab209d20f5c08304ce027c7308ebb0b0e0bb42e581eb180a0d648b1806300ee35d404381c901ae030c06780c90c6e174c31a8439017a1a443cf86db04c609dc17a804901621b5422b8569073a101c1f842f59d7618e431b86351b4a11740e1844303422802176c1e705e9099e04f808301aa)) (q (ReplayFast.packedGroup 6 0x373e19a864e9b9304540d54dc18e3e1b526dec163038136ee31885ab0c0d0c763d082d50df60c726dbc2d5063936ce04580891b4d06a6043808503e206a26d8c6a71b571d5c3ca86069b4f14842c54da588f613026d1c2bd064e4aea6d0c0190479366e26f91c90676036c04681c29b2f135c2694d95873a100c8bf4c1f83ee307c04c4d9380aa02ba6c6c651046a0e7c8b24d8980ae09026c3d2870e45360e1f388bd917a01d26c0c5eb048135e626e81c69aeb00f41fe83e71ae322f40394d6989aa136c0ca8019015d359602480ae8a33164422f45138a3218fc2894d6385720b226afc0ef1abb013c8af4d5983b20bcc099409d81c6010c223809c9aaf064c90081090999354e02881269a97030c1644d49807601d26a3c4b309f935161bb83669a8712cc28245338a66177a1d4c3a9074e177a6a0c3a307a934fe3a88757097534f61ba82ca9a77138c0fc4249840a0d548f882489a73102c03d4d37880a0fc269ac06903ca036a1bec37d0c9d34ce01b8401088e01cc98d809a9a1303bc5094c6d8032486a509c04b142530ae90c86c103ed30a61ae80da984b0e3c1f24c2381f2050a610c1f90136307e94386c0983b119c1fa4c178d3e1a22609d29903f13046233917e980f00b40934c0585aa0c5a5fcc44701352f0e208807e97570314061835e974f0b945d2c6e90e1a0db25d1c40522fd27ae2a189ea973f47dc1274b9b8e7a12ea14ec29d0536193a5ccc3790c9d2e5637d87a0972318642574b03892e04e250ec13f241128560ce81289427057c90d4a0383d213f24fec023047927ee2a7835893f3030c1b449f38cd21b9a4f7c04d243527b61c783e693d70e7420283d693bf1cd423a498f879a16348aa85449293150c1eb491586d60c0a45fc1e502811ec694b922e8f5b4a5c03847ab8396067c01c84208f530e741eb46dd8dba01c23d3c6310e2a0dba1d1c3a30742177a3d2c04b24351e8e07c813c8f3f11ec1dc84888f3b10241fa479782961b3a126c08504991e3e03191e08e43018c39046778c4a19da3c6c0e124e51e2e03691788cdb01943364787839a48da3c2c3a522f51e0e0449316884b039c212478189c2277a3bec08b131d1a7607a869c8eeb18949414773810a4c723b6c62f2315065e0e681968ed707349bd47658c564b0227fc07709fd1d8e02b823c8ec318948dd47598c5a45ba03ac05f00e901c602f807080e7017c039458b8c4e162a261c629098512fe31484be897718a425d453b8bc614ea0bfc08702fd09260318248813b021404e42638112098a0c0c08703010616043818487cf01941f34099810a0262214c08b08510f9603283e487d701941f543e980ca0fa20c1c0870305093e031824e8497018c125413980c204e209ac061026904de03081368267018409944278116109a04dc08501350ba62f382e885cf179c17342eb8bce0baa247c5e5091d12362f2848c8917179424542e58bce0b92216c08b08590c5e3158316898318a426044bd8c5212f218ec62b06390c6e315831a863318ac18c460d8bc21832244c5e50911099604482648a7b178c29e45378bc614da29cc5e30a71054e03481528ea31e5c3c5474f8f2e1d3a396c7970ee51b5e3d286d68dbf1e9436f40138f1e004a366c78f0d991a7e3c7869e827f1e7409f46618f3a198238bc79d0e591c5638b87148e0b1c5c38246f18e2e1bc2372c7170dc91af638b86bc8e8f1db43b5473d8eda1d62399c76d0ea11cbe3b687468e4b1db439946bb8eda1aea38fc7850ef91c6e3c287748cd31ec4334470b8e161d92384c70b0e791c1e385871e8df31d8c3c146c58f021b12332c79f0cc91b8e3cf871a8d971e7c36546318f5a18c236dc7ab0c611b5e3d186308dab1ea431846d18f4e18c22dfc78d0b7d19a63c385be802719a400946658cca004a330c66100251086072805f08411b3e07b806124410fde0e583f68d6303ac024921a8d5f01ac97546a98bce4b2a353c62926291a9631292cc8d2b02448c846218bd21882349c5e922cd10d60498434816b023405a40b1811a02c22a3c5eb0a8d10de04984368877024c21d425580d60952129c06b04a509d6048827484db0244136426f812209ba138c09104e11a46048914884e70244139432d8c5e0cb230dc5e90c35133e31684ce89a318b426844d38c5a134a266c62d09990fc603683f0828701a40a1407b80ce01ea040c067010102be04680ae815b0234056413d80d204f22a2c5eb0a8915362f5854c8a9317ac2a4454b8bd6152a03ec06700f918762f4861c8c3f17a430f432f8c5e0cba195c62f0655065604781948327023c0c94199811e06621f9c06d07e50fd603683f48173107c05c425d81220972347c07725291a061d291708cfb01348b0467180d644d2337c0771b11199e03b8d868cc701dc6c1465380ee3602311c0771af1169603b8d648ab301dc6b1455780ee357a2a9c0771ab9140603b8d56897301dc6a944b580ee352a258c0771ab1124603b8d74887b01dc6c644398b1a193a0aac15525c110ae0a292e088434c8c03843f7810e03d40cf817e837f1e14371414180d205020dec1bf0c9a06f21c4c591053d0e062c8845686b301b41fb419b8c3212c20bbc3890c820e0205cc00d2692003415c808b0c7218dc317836923a6475406481c903ca07a405c9325183a47ac12e81c304ee) (q (ReplayFast.packedGroup 6 0x1d9c2474005802200146c1492b819e24ac93680d300d24a7c2819028a4eb24ac936806900ce49d494f8f12a4eb49d493650b5925649b485a9293250a4b04097928ea58301a40338f1ea16b01b403483ff20ae052c85a529380ce3cc2936d26d24e311c441e526d907e1f34253882ca34b0cdc949492ba4da24ac18087cc92572384960911a91c349c441f92cb105a23842b8927102164694495847111fd24ae238892aa34b100496b4ebf88f246fa495c90d125e11e48df91a5091923860128015107e49c496583d70216019c96388e111fe24ac1de890d08f212343a2873f0e361d2c29b8ebf07fe3d52963d2c72597008400a84a7024d49c641f92d924e2129c0368025002a4b2c1eb92d510594b66936883f25b2129c3e652d9a4da01a403392d902ce1f6a96cc067004a005496b8f5525960f5a96bc06d00ce0fec7ab4f0780da3c1c1ff840120093c1e03680671e120fec78352ad80d2019c95652d587fe100488452cba59620f22a0c025002a15041eb526d904a49b441c52d18b1e193a966c113091d20fe960883ea59715dc963c471105920fe036806900ce3dd482d912d07fe01b40338839105a124c20e84190aee15d41d7883f1082147c29b8777232220d25d3c2d3174d3d2e1668f4a9aeb0e3c6ba52c58dda0b92960c0d3019e140a938d27110714af60338f74a55b3f849568f0300d2019c959c1471e2d4ab60348fe12557019c7944fe19fc2052c0a68fd49fc33f840a490228273093c8fb8138a54b008400a8126a547052c851529f907a07d4415456d80da01ac300856ca53b0dac914529b86961d841b692958e2a1ee2724c33d1c914a4e26c818f03814a3e44f81f511194a3637482e6a51303cc09d5285921a07d44655283a4e60f5a940c4df07a948a606880c105990b1614182c48fa348a43e8527f89b2193a89ad13525a549f6036806900ce41047ab814b213d1fbe3f787db07c21f9293ac839025e2092939c06d00d615ae295856aa4e320943e6926d904220d4934c47924c646948cb526382264702765c6471d95498620a80808e4f19fc39383ff07ca497e0038072849719b4125524d83be056c09e40bd81c6075c0d184b717f202f4926525d89b2071a92dc20524b30ac41255257809203ac03d4bc3809e2f0a92ac71d0e61494e15d828905914946227924f873e10d2926c0f503460602263c4c72365492e10f9230a2a70cdc8a9524780c2076c34b5245875a177a920c4c922b548fe154824e87b301641ec523d81d601f291dc173063148de034806702d11f463e487e1022a1f42914d2290ff2044c40352298222043c43952278c5e0ccc32751818cba4602912c04b00fd0f6e1de83db091a16e42de853b0dda0b9a1edc7450e921c6c37883daa4430ef490ac5210a6d484e2d785b12291484626e8516a41b192c32481c30382014405851d98a56476270ac5470a8a016c70a520989ca12ea903c33d0b2202ac150520387920f3c019431180320c428b2c5e722c947f6866858721b147d630091f18cb618728f5c6d1233e0b928f3c5e10c11478e39f91e18e9612728eec111238147662b985448bfb17f4292914aa3af042c24551d58126023c26c84d0a39f0aa409f51bb805248c2739ce730a1546be2df91918e5e12228c5c08d004e005c0478127038945ee39785bea2f3137c22e46758cea0b9a376c71b0dd945c6169810f05cd45be16982e69dab0cec76a51678216071270dce1b0c61459637586a8a2c7148429c516188f6122a8afc5ff235d4556377872f0915453e2ff812f022212748d2848aa293122c8a3c2e7226b1bc43a44fa9811a009c00b808f024e06f2765cd8105451ed636a871b0a6d0bf62fa82fc8def1bdc3da46758de23b2a17ec2fd0c0e19d43cd4edf8cfa0e2a76dc2d522e53b6627284bc9dab023404784dd038502fe06580bf059137766ee86d09da3382c24445b38bc2181c3c987710dae16cc29c4ecb8f36181a763c1a31f513b0e02a80b09d832a8c54583bb14f93afe2d685b90935088e11182250bbd34de1ce8d369d77022c09f4eb981da0a1c0584eb583c20c9c0c94eaf88023ff2754c2b5059109b615a8283042e09b2753cfbf007e4002750c47b09793a768a386069d37148429d4e958bc23a1e97491389ae335c41f24e83a5ae12f273fc0370886026a73ec401209d39ee0e980f702fd39e638a875a9cef4c6c04c4e738e8e1b6a738c091057a036a737c0f301ee3dea735c107236504ee030813a816b152c2c6858f016939a60ef8101028538762318e1c9cc3073492581369ca707841938dd69ca30a64167c0ed01610b1e16780c5058d392626f8e458156071a310c4a50c41390e28f85389c7311e471c4e3f8a3e4a0271cc6a509161d0c3da4e35894a38c626e85148257196c3274125825600640924e2f86820e12715c2bd06cd389e32d8e1f8602187a70ec3a507e1386e35e81aa87b70ba42dd853a87a70f4c00e83da9c3301542278e15873e0f52706c2d30de20b92705c72f0db538263a087710a6e16e424444c389d6130a6ffc741091137ee1a3831a9beb1b5438f858a9be717642a3854500b60e841ea46ff8dfe467c9694def86820cb26f6c4d9031e133a6f5c52f006512fe27284be9bc71cbc6f0c7990c0d377e043808b1b4a11ec3ab8ddd8e86122a6ebc2bd06c93746297852d0065) (ReplayFast.packedGroup 6 0xfec7aa4079849e144c036806700f224ac784407980f213842898309072a13cc0f943958042005426e8c0b1e0d07ce03c8309049e0c2c24b81f2861701a403383fb1e3107ce184824f0a26216403c891112920c2c3278f070cba185c0e8891d1236178431288cb0f8601740b187e503e60e52488c4e101a6033c0348067004a00843168501182a472c24b84ff121121660338021002a35346a744f38c7a192428b430b80d2019c2798ef71e3e058c7828619061513ce033802309e621647888f0f1ea1216632686470c72192c00a80230c3208f48c0830289e7125c32583f909e6192c0338f111e6a15340b18f0110b221dc11889109293093c289806b00ce3ce44958efe9283052c2a0cc1300e113ce30c92d8849f1004036830907fe4424289900502c601a4826824f21550e5e295854486130fe4012801507aa0e5c2898021002a35341844473a5ae0dfe914837d86fe0df2184c07906120e5c034806707fe3bdc78884970a8211cc2848efa88e7019c4a085431dfa11cc2794941810a022c772844f1e1513ce033806b1dfe08144a080691dee076c02e86990e1613cc2cd878e8a830c241ff839700ce3c4428986190a810c261cb8079142a11c4036901107f23f8c184806d00d23f5c0338f09029635ac0ed80e700ba35bc7c6844f20163aec33c894906aa3faa6b7c06d00d23f5c0338f09029635ac0ed80e700ba021495886c503fe4a747fd4d6b80d601b47f982af1ff6400c6a8c377245128561cb892b0a251f06067802123660cdc0ca46158de20baa1cbc079142a0fe4012801507aa10fc7a380670a261384035806907fe360c79c8d6b1ade3c5c3e081db092e3ca407485091aa2145c30a805d072d354603380691aa23c5a50ac07900da3ffc84f850900ce01b47ab927d142a427a7a3c06704b20fe409d807900da009400a86490c7e0f5426d84d708963bc47a383ff222241ec25b89210a12427a7a3c06704b21924012801507aa18fc09d84d71de2112c26d8f591e4612dc49085091e51144e03c84e100da144c7a390b11fef142441e4f4789c2144c7a34fdd81a2033c32e83669d8b10047624f4787fe01a40338f2f1e3a14246a8c497121901e66a883ff00f13c060108015067a048269ec20b0f1d14f611882eb0dda14f203cd27100f23544780806d07f2100469e91249e870aa493b4f0f85221d8a782c021002a04a2780c3ff00da444c32c865d0605354603c927100da019c7b6806707f20fec7b386cb0a36019c32e92291e9d34f628d86cb804a005426d83d4850b3c940d8c335032504ee01280150bd60f5a03cc6cb00f2019c09d892b1eb904ee03c92710d9635441fc80d1018201ac03480670a1a143c1fd92a5028a058c12c8f391e2e35b47aa8f291dd6193c0d88f2301ee04ec15482af1e863d4c7a382851a7904ee1fd80671eaa0fe4012801507aa10fc3e0806b1e723d7c4a48f33040a03a40348f17039a04ec1f0878e9df3034406082c8817302e43314d518d9601e4036806712563d5a365c07908e201b43658d511df2058c96a8a15802a0fe4072806d00d200841ff9041222a07344a490c706aa19fc3628a1503f13be695280789dd7009400a83d70b1a0f526a8c06d12560ffc84f4d4d82c6049a495c16325491b2e0108015028a049a2a0c3f90b010cfe2d882e6864301b403590e280f311c441e807900da019c7849011201a039c7838dcd201e01a47eb806b1fe612e423883f90182009400a850d0a1e3f8c0e6814b129215041eb8feb0c9e14d401d820506aa19ec33f86cb0d8a08dc0fc81ff04ee06741b5833f015a3e340d082791fba0c847fb43099e0e0fe4012801507a901e61ff8078849f052c3e6407980ce3c3c238807900ce01ac77f80691dee3c0c069805d1df607347868f0712560fec07486191dd60f8424984990612250412780850116021c7728f0b1df21324928494180ce01ac77f80d101820abc782933f1e01093e0e692b10d2e1b148f4824e8613019c7868f030c3235440358eff1a9a0814107820d1dfa1dbc3c885430a76181c4a0424f839a093c097830906d607fa106c20f041a19a2775c0671aa201ac77f80691dee353402e87c3072f246c1cac55b056249ac93283eb001e0e5c1ca929105f20bc43dfc6070cd21e4203cc0671df6019c0358eff1e1e01a477b8d4f1e0612e41fc805d039a05a4936850d0a1e3c1c49580e91292150477e864f040a156c1588eeb1e0a0bcc3df8078a5bb14ac2a352d98b0215fc295854aa5af034406085810b1e0b223c6c0870f190c2e19d830aa5970abc61352c78dd20baa82fc1cd20bd40fe81f814b213925260128015129106c60108015036204a294fc03701364a3e3d6868891bb069446e5065a51e41940d18fa6a51f06940cf8f9ca50b01b4034902502923f8a730c2f3055e398293ac59101561182936c3f9216b20fc2544f218726109a778c0cf004206548a991b29dd70344067837306cd3ba63c986e905c9305e60b8eeb03463c8260bc1a5033e3ba2470c2310a79237604d8c1702351f06033808501161f04778844f1eb120fe41f88dd0c322382814d2d51ead360e0338f5e9257019c78848dd925649b446e92750292052c0a2883f00da019c255841b075e20f441a8479237a123246ed27524da24ac0a4814b216a01b403388dd121a106c47c83af0a16)))) (q (q (ReplayFast.packedGroup 6 0x398436181ff0ce6183236ec0bd072a0fe4238890d092e42d2226c43f07a9112e27983f9004a00541ea83f909e600940698c1502760d54225844d06fe10840338f2709e6113c21f842100ce1b7477747ad8992065236ec1cd028a01e401f80e108e21f72355c23d0a95185e06880cf23f60032279c0bd0842019c2798421072a0d540a280bd00f20fe4033892b10b2073430c92d71df248a496c827706d60a4c30b803f0a830694287c0e1183d10861ff80bc872b01e40859237072a01e40a487cc876706940cf8fa08763045447c4395872a019c03c810b00d205a4797806b1e7a0d541d882f31ec6019c03c810b00d205a405e83f907f611c47b387eb0d963f7428d43b18f760734079805d076203a492143b180d6019c79e82af1e9e35447b1439580ce01e40a38f2e86ab01e408592ad00ce01e4034810b02ce1f32190c025002a114c1ea431f83b6125c09a424f87f212ba0d8c401225102f605e807900da06c484f9099049e3be414c831f01820054057806d1c5a019c329837f10621374235883c863f3be414c806d1c5a019c329837f08a60c82127c06d00d24094079806b2126042c942803907f2017401280151f4e021406f831f072a1a2404c809b04ee10fc127908d06aa081433d866507620f54855439580da3e9c06f810b250a00e43d64321880242aa18fc06d1f4e037c034902500d6424c085928500720674832831f214e0764965431f8042033c0c9830d01a2030403683771d6a425c9ab806b00da424c10582a901be1b7498842f1866e07020d8c06d00d206c4178831f039a40e218fc0bd00f20534072803908e21502178c1b1017a039403c803900da01a423882f1072a4102178c3f900f202f40d8840105e20c8494e831e864301b4033865300d2009400a8df1209a414c82b8619250211ca18fc14d0072073421042f1836202f403c814d021601a403387c902d202f403c814d0f92100414284a5100e202c40c828d88f217cc3038dff0f2506c603c81a5033a02f403680670ca60fe40608069002a10040d88df120823e5c826905320ae02bc229861908e640e20d8c021033a033c03c80bd08020a340ca806d00ce194c1fc806b03620c8473390d721c2439c30c829b08e643420d8c079019e067401080bd08020a340ca81a500da019c32983f903623eec7e28fcd1b523f2430c829b08e63eda14dc025002a135c1ea41b1819e00840ca81b1017a019c03c810b018201a400a80af015a164414d82f102ce1f42178c4d700da019c32983f905e204ec1bf42f180da019c3298ec506fd0a6e18f82f10182005405780ad0b22033c010819509ae0734200814d01ca01b40338653089e132476291270c9e1424613829b223a3f743e2431f85e2033c01081cd03260534072806d0536022404590f1064e309c88f42f180da008415782a921ea3ad4875429b839a0534072803900ba48d2146c19f033a01b4033865301820054707906520f6420c057845308aa0dfc83b41b1817a01e403683f9018201ac03480150c8219349388517063e0bc40ce819f080206c4832906f210602bc056844f051a0a6c842907320d2022c80e82a90f0d0e560e6894085e302f403c814d24e219343208517063e141c072803907f201b40348401036201c433f86c503f207340e5901c8363192c0368025002a1f040d884c905e23f1218fc64d0c8249c428b84e10a36192c05e8079029a042c1fc80cf004a008400a8095034a0c7c19b81bd236613248b4840107aa06940a680e500da448c221929e863f1f2425288071016206423c85f309361ccc6f0428588e220420d8c0cf0182008400a81b5036202b2127c01513f902f6036806700f23d5c05e8f6d1e5a093c283806700da01a478d81cd01e6051c09a92490d861aac3858d7d0ca6033c0608021002a03a40fc8285033a06940cf8ef51e4a02bc05681951ad21644259864f0a1e13bc7b742f9834a038404d40bd80ce01b405e8f6c85e345a41ea420f82d21fc205ec06700da01e40348f1b017a051c79640bd817a019c036824f0a0e3d5c03c8f2d01d20a14033806d1afa194c1fc84af072a186432c84db10b23bac32740bd80ce01b4127807907f2034c06780c1004a008400a84a505e2083c28684d509b613747b7819507aa10d40578f251eca3dac77a804501790bc6127865d00ce01b406880c11e95083e03c806700da3d5c12785071e5a03a41428d7d0ca60fe406080150a2e193c2708eeb1eca083c0ce81a51dea02bc2c880ac841f01e4022806700da03a40348f1b039a093c28380f300d63cec6bf8d7b00ba07e4361869f2492046c0cb847907660bc417c849b0e9a1ccc3c48799041e18343e38012850b019c03680691e360734079806b1e760344067828503f21b0c3609249243235647b0837306be0c3418f83f71e490a160368067034a3bd406780c100da019c0108015033a067c14280ac8fbb069461043958fc20fe40368067004a00543ee83d507723d92184c03f01c22372127c06700da3cb47fb806d00ce49b47b64079849e0c240368067072a0c24127807910b124ae03680671e560fec796485980da019c289cf7103370fec7b440799e0e144c0b1807907f2066a30bc3fb1de513ce1fd8f4880f3093c289807909e6019c4958efa89e701e412792aa80f3093c184806d00ce01e41cacf5703e7) (ReplayFast.packedGroup 6 0x18c2785cb1d17fe08c47854097812e1b6c39284489def045477b47a786961e9a77bd2131ded3db608a86db1eae0b9c39785bd09193dae397848e9ecf12a486d4f6584520b927b0d1c119dd3d5e37786f10e5e18c42da848c9ea3179c3044f4f9c16123a77ccef917193d361d28463086d3d2e20b804f08393d2623d847919b53d1e18181669e83189c2908f3da2ea14e2774c2d31dd13cee08a8dde9b9f18bc6e74f378c0215ba796c0c704693ad675a86069e5716ec2c54f278bee13ac33b4f2589d2336a4a5c339025523a603c88e8922f245c274894a9e3317cc3044f17856a09d278ac02d005e09d406c82349e03035406b8f0086cb0af40f083649e2700bc00e81269e1f11e43a84f0b85a60ba23dfc11305cd009601287be9e1317a432c864e8e1f1c3c3034f07821639223dfc0d3046917c631385250be21efa110c22118093b6e31585e71db53c1611282170a8d3c0613a803104693bfe7788b609b5717bc6d58e789dfb0f348ec4efb83be04040ca4ef986962caa77bc6070f261ba43a08d549deb3ba43064ef39a6234343128ee69de3165c5b24eef8f26183219fc6d70da21e4c8cf833f0c0d3b8e2b8852b1dc53bb628f87b4872f15c41cb4eeb9c161232773d14d1cf13b8e3008566989f166c6274eaf9d5e3c0a667c59b199d3b2e8cf82ea9d8f13942748cac92b70454089895a9d8b44cc6584eb5a58e1e4a73cc47b241139de24483fb0935398623d8da523561222673c4eb19cd386e00e82409c27170432746cd8d9a05ba708c2c3054904ae2f4812a9c1f0b4c2fe4e058b2a3342701c2170a9537fe08a91c09beb0ef48c74de18ade15a42ba917e9b8311c463c4511894214426c1c5e719ee2f743128d829b6f0f4411d854a9b67045423c8a0e9b5317842f28b629b071b448cf916e9aff189c6fa486d80f221b26bdc2b5059935be2f18d509ad7087415d82749ad303ec0944d659c6e14247714d518c4e35426aac48b0b7a0b9a18ec62b063935462908df49a9f179408a8e1a9a9b18942f786089a674ba43064c738bde17d45974c2786063aaa610c6250c4e2e32225c0e10895307e3218eca8e4f039c39343e381ce0f8a5fcc0e317f1305e23c914e898711f42614c0b81c634ca3d5c14d0f551e0e15587828d3b053434e4773806e1dca495c4d9125529ee0f187ac849f03b412742f9807e0be250ac4df24e927f60f2922292230404926475986961d820cbc061032d01de03b87589033021c316808b1c26461c70880891c0a4ca470185d30b9620620ccc62d0c5e0664017920101ae08d40f0800c8abf033c033806d0ca618b406989110a0a19ba1efc1e307bd087e2af821e9293012491e469185761a42147c451051e20c641880b10036007413780d9086d25062ad824a9257063c268490d831e237626785dd2309216604380891b6d20c606280c704de00c421b48198ab615bc421481188ce3652403d1a105cd1fc60d5811512011fbe312862912511f4641187d110891f76118827e8fa31f443ee8db30b2e217c2c789448fbb189c2f38dc08fa3189c2f387c7810a02243e2d14304f91f0e3bf86e504f91f0615b82568f7700b400c824084ab085412a46dda3e601ca366c141184605c2125c00504951b2e105923e8d2b015c0944531877e3a6a1d9c3b31d8e419a279cfe11eb506c61ff81b0898f131c63a859518f1131e2cd859718e511ce07782cc88430efc1de8a7a85373f1c7b4803705350f7e08484c6874703ac6b2424d81c609321cac5df074614c4019437f87221104213435586d20d9c19991848617087434a429b81be39dc0384285937a274411889be843f17342e285d30bb2087c15b8252849f0a1c02a80ac833749941f2416981de498209dc2d3229502f62ad925880f301a405e819b00f204ec033810b02d2409c0a687cc827701a40338f1c817b01a4033819b017a04ec1ff8f12827702f41ff819b017a0fe4012801502760f54127413b80f2066c034806706163b9c0d2829b0276042c142832189be071a185c067033601a46aa850106aa02f41fc824f06424b0430c84731e290a6e05e83ff00ce066c03483551e2a1934323864b00d2019c280837e846f1a2436682368277066c2108355017a093c1fc86cb027601a403385011dd60dfc78a424f87fe0c2a0cdc0bd07fe0a6c1ca807906aa066c0a3824f0c324a4a0cdc3df05360e541aa80bd00ce13cc3f88619033513ce14d839507f2181425743df872a0d541ef84f28c2f11ec24444f380f2185c27981492525185e03c814709e70a6c1ca8355017a0fe4012801509e6184c94187ee89e70a6c1fc84af0729112e01f87dc87bf1864127829b80f20fe40338025002a1084279813b0896185c1ef80950dba192431f86cb05360f5477884df182e0a1236ec44b09e60f7c04a83f90ce7009400a83d51dd611721efc355072a1084279844b0c2e0fe409d806b00ce0f7c7768f41064218642398f3687bf0d5421084f30896185c1fc813b00ce1b743658eeb07be0dfc79343df87f213cc0128015072a1b741ea843f00f202f477586cb094a141c0a280f30ce60f7c24b8493056201e41aa842109e6112c07481cd0c2e0fe409d814501e601743dd808b2662481492186d303fe07e41798427033e0db473c84bc8f77019c1bf8f4c8ce703a40e6850700ba1f0c48d81352492)) (q (ReplayFast.packedGroup 6 0x431e89e8484967311c459c4ffb96da260c5958ffb210b11f48cb50698c52189c5bb506788e22cfa81cc4e316dd3fee5bb84e316d93f8e23285029faf3f5c5bd84e316e13f5e27484e516cd09be068826e9f9b17846994fc596fe3db62cb8b829ec30cb419780911de93c2e0478091065d3bf619b8ef50066062c8714ef585be0b840194ecb811e02340e24ec58bce45ca73cc6290c4e34326f7cbeb17be2f1c5fe8dbb89c645426d9c6290c4e2fa26c1c79b1b7533461cf84369993108c25f4cc78bd618bc16f852f0bbd31be64e846d18dd326e0b9832c987b05cc89f4c339eca152250fc5451fc6153250cc0d503d2468a29dcef30a7527c62cb8b008a77025c8c3853b0b2e16547718cd08a77025c29d86270bce107c4f89085198127c604b853b066e179c20f84bf1a9a32fa4f0c58d1df91b862f5858d208114ee2cb8cc6897f189c3d087530daa1c7c27284bf241205cc2dc85af0b1619dc12d90c685d33b2c370409785de025c29d82e9163a179c31289e1022a1b443a18fc485d3025c177853b0bce286411882e90da2189456a42e9a33e1d0c4f8811505d247041698bdc93e314c44f84a198bce349c50c8625022a1b443a18f60942f18943148d0e8a77179c57e8cd519921894118853a8dbf179c36886d5233e06fc17486df04fd1c460df871106d91b7e04a91668a771b448cf8ffa875708c477a85b285df025c17786df142e287c1d58ded012e107c29d8c3320ce0efc8344c339a4e0efc6544a1789be0bbc04b86df066e285c0c784cf0bba0cb41a081c10216360c8e08e390e92349c3788f0a942f107c04b82ef0dbe30f42f38a1722a52e6e08581c0942f179c31290670da21e84118919f0ea639e42988be88a77025c20f8a170a76343a50bc5e70c4a1e843a98e791575283e2ee8def0d491b7e2f38afd19aa33241188a0f09b2243436f8830941f189420f8ec519791b7e26f8afd066e063c48684cf1962096c2ee832d06821a943d986df04f50bbe04b8b131a3e344c3128231223d025e5cd82ef075e179c20f8c33141e2c4c68f8a171936189404b4c3397360bbc1d783cd1eda30cc6e085e70c4a1b443a183af1da236cc2474f6d8bce330c68f8a170c4a3db2773c5f51ea1318e3149038987b3b9c58e4c3388e2318a50fc43b09b220c448642ef973648141778a0f941e287c510c46f1951287e2f386250da2467c8e3811508de45bc5e24a1b88de30ca507c46f19050bbe1778431086648145cd8a21141e34c426b858d072e0d646e084610aee49bc20d4a0f97360bbc26b858d1442484c2f3862f0c4a1b443a18a0f066604ac50f81151f99283e9028b9b05de135c51092130bce189436d86bb0da21d0c2c68fd7072e286c8e08a0f187a07c40d6809508c1286e08a859b14353f5e50f81151fad484e2c68cd519a60e5c66752059736330c68f8a170bce1894368919f022a45bc5f742ef97360bbc2f38cc319fe285c314847b022a3772510c5e71a9a335477b8a20a40311bc64a51fb821647ce0b981c09d8b1e843a98ec497372e6c779c4d9121a20c42c68fea97372e6c177d1fb230e179c20f91f30bce48047798ee305dd48066698ee3199d0bbe2f386250f421d4c6678e7905dd47ee2f38d4d1a1e18a48aa8608a3e733548a9cd0f08f6454a5cdc5e7083e2e6c67f50b1a16207021cac62f00660b7c1ca51c788de28028e2c4e9238d2e6e5cd8ce88a7718a42f391530da216e423e872d19de2c14118853a974f0d045d38beea3571ba43a65191873e10ea8bac74f0ead2e6e23e86291a3e1b6c2758b9aa2ab17bc2fa8bfea2a718a436d873d2266482467b514f8be63d428a1cc43161634145f4912984622e9a893c33f0b5616dc33a512380a202b27b8c2311ee1447e8538beea23b11f425d4f2589ca3c92889c34b0d49444603e816e945308c45145109961a1c945f550f597d631141a58d10a1e313943ac50eb8462429a873c231145533ae27584e519d5438e8c2832d057a09ba19fc5e1067d43862f08e8717ed43460b990c786820cba85ac7690c0d201e169810f100e06aa858c10b22dd3bd62d88ef4a157470c0b98deea14f179c7b850998696456284bc5e7199a40745804e039c0609ba849d13319654236118834b174d421636d873d226632d2841c47d196541ee1de8777a42a46443bb507789be4712839c1b7054541be8ba92149dcf18942f28b0b1dce2c4a834c6250bca326c7738c94a0cf18942f28d051dce344a832cbc91c1e3292701c52f1c05415e1df8ed0a09b0ef424450418c5e454a81cc47b1da138261df8e08a04b13ac672501d84623d02808c111130d159e2e085c50acd402e12d8da6a00b451c2474f6b9ed61dda801c62708913cae23c91548ef71ba43bd8f2b05cd37ae2a6854707a237aa7fdc53117a53fde31285ef1ea139de399872f0bee39da7f9c4e90ced39de23c84e91ced3fae19b84d7031e133c2ec85dd0eda152c22781c29fc7176c3b64fdd88f245548b74ed18bca3b427ddc5e51f761b6a774c2311dd244e27ebc5e51a62189436887431f9b470467a4fc5a3822c127ddc72f24c53ede8a3926296fb2e0c2d08b7c8e4b08c4298c2d305c911261df85e50db61b446a887250e5a112413c8530921b136419b890c9f4f0eac92246158c2a18c27d0c333025520c641883371f2f063c0e14f719c1a) (q (ReplayFast.packedGroup 6 0x44fc1da915102e6021c273817f0d6608ac50b91d88457251c1154abb994614ac2b98c32926b11ec6f7453f85a20b4c29f8c3d178d0de61d7847b0bce39e4368919f0db61cf40ce830d193a24e449a8b1506f20ed48a8817303ae14fc0bf82d105ca2ecc35948e79cf2179c36d873d198a334c64284232125224e4498abb0c4e3b9c7a885f317b1239631e854c912718a42f38d328f3f08a42a4453f866e2cea1e0c025078214fc3cf8b5508d62d123cfc3c1004a1e7c29f48919d0e2c9a3cfd0691b5219cc2358e87164119ce7438b228b5f0ad41c3453f969e2d045948b8116b62ebc5b943c1804a067429f879f078239e45df85e70c621bc436d873d0e5e06742d7847b0bce0c342458c63021a045c1dc83b5176e239c4728af518ee454489f84e702fe1acc115c013045614c22d7d13118b50f062f38bad078219cc3c991390bce36cc5d886db07721cbc24485af1ea10f065d6847b0c52179c186867318c61b6c3188ee70f260f041dc83b50e5e1cf4378889311222ed4571848b227e454408684e702fe1acc89b8bb38456004a5d6cbad192a2ef43138ee6975b18a4773847117592ebe1dc85f517651e7e63789210f3d14fe5e7853f18ca11ac642453f8a7e31ac773846b175d31ae7738bba979f14fc2f38cc51d0e2f3a5dfcc6b08d6325a5d9cde30c2d1e7e2f386db0e5e3b9c5df8bb30f3e2f8a611d14d1d412cee137876d0a96285e32481c086f332741bc8d01227e34724d9c47b227d24de00d803107a919ce3a086d70c5216d4313867309112486314862719fd23fe137876d0a8d227e3138a168c13360c37882e50b6e16c4304486d88f63b623bdc52f0a5a3bf2339cc95077231a210cc33704de16342a285470796086477e465f96b615fe2388b3a8a7f18a43138cbc8a77137c2c680a707a21182279cccf19a909be2ed852f21c5007e19b832d065e007c16f826e872b03441b343799a0211ec662416d9292059a012c337004a063c0b581eb09be163428180cd01a610c4233816d1b2e0f2c1e683d10b9e17642ee8483006646141858f050ade15fa0f5c0c9143105b6218845682d716347f5892a81970234049845c814711e4768409780f21f6a012c16d079a12a43708097126e028c0128379019500961e883cd0796137c2c68337003e1fac195832f1dea06bc012867281970f44065802100ce01a429f40cb82d6023c06480cb019a366a0b5c3d1079a0f2c2c683370fd63bd477e9185005a39a40938deb02de227c79681ea8147137c2c68937012e05b41e684a907a20f2c37083371d96028c3f588ff06f221b42f8409782da0f3425486e10b1a17ac04b8fc51fae197c27d84df0c5e23fc1be90fe812f05b41e684a907a20f2c3708337126e028c8b5816b06f2007c1ca85d10bda0cac196825b02e606bc04b401f811e007c7b040978146042c2f3816d079a0ebc04b84f31cf23d3c2388c6489e713ec26f858d0c0e1e4c3a0848f0a76117204bc0a30216137c2c684fb02da0ebc22e841f0a76025c3bd87930c0e3984680416b87a20f2c19b816b09e624bc8718efd031639a4033853f82de049a279c33705c2049c8bb84f302ee357c0b780691cd23d82279c35b06ba0c946118d9b044f019c0b7416b8a8614fc1e883cd066e00a401682df198e049c3018563044e05ac0bb89211abe05ba0b5c12709be0cdc1ae83271846466488840a38b1a05b41e583d1066e137c76580a30fd624dc370816b06f20cac2ed82df047a151a0b5c4df066e070473484fb079a12a40b584f28fd73c1413744f3866e137c1e681c724ae26cc85d8509225d028e19b84df1d9624dc27d816d07a20f341e586e10a7e150c27983790382071c3f58187014638641ca85d10c061584195846904d609ba1cac53f072a15fa279c16d066e137c1e684a902d613ca1cace031dfa008424283949c0700b42428cc68fd701ac18585f19dea0caa279c3cd0a8614fc19b84df1d9613ec25483d10796070486381c7030e062c73480a31c32495c27985f1072a17442b0856308d209ac77e8e030fd509ae011822704d6036a1cac5eb072a01ac036856e8be3180c6638efd0be2380e23887da930f13a4934416b838239a40b5426f84de3bf249bc65f0dc124be047802921c5227e26f858d066e1db40d7845c82db227c2c686ab02d923fe27d8fc51fae445a0b6c4fb095223fc37084df0b1a0cdc230808d014e380c32f915302da44f477a92571fae46141958f75035e39a41bc8fe11306165c4c349219cd2050c06a91a291ff459c44fc58d0d56137c4f0860322a6447a2f8c5e7126e23fc4908931113e24bc23d82d30be1447e26f858d08c2447c04680a7198e3bf28b3d1670b1a1aaa8b3c58d09be118404680a722a63bf470183371dea46140b986e10cbe0cac1bc911f198e17b40b6802d2682049c92b84a909e6115c27d841f0a76025c8b385971375459e30387930eaa36942cb89b0a27b05b437084a909be163419b8461011a029c92b8e0322a644f477e5153804a115a89ec65f005a0b7c9a0812706560de44d9c4f3158a165c4d94e039c0603441358efca23f0cdc2ec85dd090a152c0c5876c82db16340b686ab8062007429686aa82db1b8432f84a909be163422b858d09be1184053808d0dc20cdc01282351dfa3bd406c80d7005a380c0a1832b230a0de40d7894902d9) (ReplayFast.packedGroup 6 0x17642ee8481230a0cb4594825b06160d0406b81c1038637840858095160e1f145708e3915b52c1e5b28b610b422d7a50bc4d9031e0cdc4978b291432285a57cc18f066e365c6f6843103d6140a50bca1709a11bb629886ed22c52bd6314862716152bce1698231258a458a55dc6e90d592a5e8a686a694431cf43494a1f9b2e285e22881c29367006c6034999a2ea127227ec46509f9264e11891ea922f2ed45798f71168523fe1de8c6287b731a44d78b0b022608c41ed48e78226045a3a2c423077e185c730874502e61c7c80591848ef711bc54b4777877e028a32fc47d1b7517f62f1901c89cf18bc8719185005a00c4242822287a3178c7a0426f877e1dda10cc01b005a0f420b5c113228d032e0e08d530385009623c91e2803f05ac065818f003e009443984e7043215dc32f416b82d60cdc06584d9003e2dfc2f2818f16d211e4349872f175905ae2f280cb031e007c1378025110217f4370816b0432196c2708c21142d17f600f8abb04df032c0c7801f004a17f40b584e1107e08642b8859704dd17f6065801f0ef5139e19b818f09b2139c0f58b4109ce009426c862f066e04ac0c785fc8ef7179426c818f066e1a4c39781c1021647042378b4a8d27189c36d45db8be636c22bfc105268114fe8ba913289e7470424e81470a1504362f08d4c8197007c2798b7f0196007c08684f3003e2aea279c01f09e62dcc065801f021a13cc00f851d88de2d32279c4f3003e3f12279c0cb003e13cc086c3cd0a76163408683370aee287c2a2808f0ef63f5c41f44f38b2e007c5b2801f0bca11ec5ab8fd722a112fe2328650819704340658571003e2be45be8b7e84df2e342ca8b888197007c7e2801f0afe09bc2c684df01962d4c1d7801f18c6419a137c26f003e2d3c137801f169209bc00f8b4d0bca09bc25f889f003e2d5c59a84e50f4244ec3ac8b2284df007c19b8fc5113e13cc77f846b04de2d0a279cb7b16b22cfc2f286db1cee2d9a25fc01f0cb61b847e28b3908d62d1c2cb8b4284df108c2f284bf08d62d1a00fc3370a7e007c473865b0dc209bc0c784d909ce13cc87185db05e2006c016832b024d13ce26c818f066e17742e882e109a647c42328301086e00741e8c127038109be137846f07a109be29f801f11ce0f4432d86e1113e09bc6548c83178a32542fc82d308f6179c8a587a10a3a1d4c4c9886c8657129c180869284df196c370833709e60cac0b98af5113e245c137859b192509be19b826f11fd245e2ca8ca489e7227c2f3865b0dc21b443a187a10e961d4c295860123e22a3c18084f3122e264e0b988fe922f11ec245886d02262662195c89f0bce1b6c39e8917151e179c36d873d08f60cac8324917990e0cac63f48e7804a007c1e8865b0dc215dc2378a9708e21fae2cb8c5c89e731f45dd822b13250ed602a81c4845711f42719196803f009419b8b07003e13640c784e709c207ac41f821916521774269809311ce08aa00fcb0707a213cc00f89170b2e2afc29585970bce227c36d873d0c621bc419b846f17920ed40b98a208d570ee4768439588de2ef200fc4f3113e2c1c1e8801f0b2e38141ca85e70db61cf431886f1066e16546528bfb175e26ca2edc26f21c61db400d803107aa15221cac46f19310cae25f886d08461684640401f960e0f4419b858d0a76007c047818715f20f3435585450fd6176c3bd839506552d6e11490a696a714ec26f858d22a61dec2a24a218d4e323c4d98cb489e7227c58383d1004a13cc48b8a210bce1b6c39e86310de21b5c3d9852b066e2d4c5ad817311fe0ed45f448ff8bce1b443a186310de20cdc23d88ff0c922eb65cd848a91ff23fc2a382d11ec9245e012860124e614ac2c684df0a76151c2a280cb07963bf410a856889e7227c2f389170c621b6c378873d09e6288419b8bad25162ebe0b9826f0769245e2c6853b003e023c48b8af8803f163419b801e975b21b49004917879a15143bd8917107d2d6e5a9886d18862fa48898cde96a732f461c90f117a52d0659485dd16773f8c2694b29a30a38ac1964b0787a200942bb857115f311c42634af58b2e381250bc5710aee1b5c3d98dc125161d64627467382263eda1e8cac50b2e2b0a1dac2d30a620b9c114810b142e151a115c26f04560ed21bcc5951a35007e50f82190796033c0688367003d086626f858d066e287c1e880cb04310096012853f06f22d542378b8086f3009429f8da906f22aec313846f0ce52aee2378b5291cf0cdc2fec1eb241a031c28143798a7e2dfc3138da906f114fe0128337021a063c2fe88e709b211bc653853f178d251e1b391a2926b18943138d3091cf17f42f3810d031e136419b8d1d0c4e1b448cf90b117e1224e23284368a7f189c169853e8bfb17f408648918772463a2fec18f09b20cdc5cd91268a7f2e6c76244e7831e136477984d08783138449543b59c2a37cc269410d821a36a41da8b7920d222421dac10d076a2d8c0128b55170236a423d8b8b207245421dac025021a36a41da846f20d219ca1dad06906f33c645b442df82264582115c8ff143e0b7c1709202821b00941e08893021a2af208bc2d31d890436473847b0bce39e436d873d0e5e318c245810b021a045c569837904562be42119133160d08ae2f38e790db61cf423d83af0a7e1b448cf8337033a0c3449a85fd1576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c421a4c22f1ed90b7616987be84d708c4516422f845e007c19b819d061a0b74135839b0692179c2248d050b5e33ba224c01f045e0b74135830d033a165c1cd43b78bca19da1cdc89f06d633c46838b8717ee11f427185e70dae1e843a68753232e1a9c4a18ccc84d70b74117865b0bd2007c19b818f09b2283c91384770bb217742c9892f065a1db48c290e323920d74185826b086224ac2338f370976349c5c38bf71a46189c2f38e0e85bb08bc16e83b70e1a165c31285e30cb60cdc36b86d10f66467c3a1888509ca11241a085af19620b7c1cd89a68b5f189436b87b309ca11241a087a10ea6196c353865f02e602442d791a2910b2fa43928b0a8e1b063c19b8a0f0bba461412d832d068213641db862505ba178c36b87b30d4a165c5828bdd084f08c416986de876f0b7411783b7066e0c3444f85e306d606743d086d10ea61d0c2138d0f19ee335435384e324c6250a213c5e30daa06fc3d087530dae1d34368836b033a148421383c30e1a0514442847b1d4245440b989431612323c11884df1645250e3688743238239cc1fb81cb01d230aa442ccb517ae11f43a8470d8e861c3423d82df1352262c3a8c2d30bfe1d42386ccb517ae42144d044278a42178c36883c309c6407458443c399c62fb466082d30bfe3c3a1dbc2dd045e007c50784770bb2177419b818f21c6008c8c2830b065a0d743b685e90cb6136491385e30b2647247388431125613842338f37076e2c7467b8bff19aa34b411882d30bfe49a4238851f229626e463c84a71c9d0ede2f18627066e1b443a181c10216122c84b42dd845e0b741db8fd7160e18942f1865b066e1b5c33b874d0682165c5bb839b1ff50ede11782dd160e007c19b818f141e1774196918521c6008c1ae83410bd2196c26c9227031e178c2c991c91ce210c449584e10ced0b762f1833718422dc45c68b2f05ba2dec7eb847d0f421b448a887530e862d5c35384df158e47ca16ecb710bfe2e342908889110a30842f183370966063c50784770bba46148718b6504b6080c7688d6f22960efc1db83c305ba004c39884268c2b472416444bb803e08bc2c4865b0bd20cdc0c784d9141e489c23b85cf0bba120c196918521c60d0400d84bb0602187c1c581c30382129c75c8451021624ac27091b70f661d04245847118c112ee19b818f09b2032a224c6a50ec22f721cdc30107090bbe28f8788845f0bbc00f822f0736227c22484bb0c2a3c943868a97066e1b5c66487b30eb22fd2386cc8b16a217dc2f3867706962f0230acca11a4e33c45c3847d09c6179c8a844bb9a0e336c79285f716ea179c33b834b17c9112662585971899108e2118448873708bc177889f09760e6c2f1861509ca1c342cb8b050bee19dc1a58ae68e1b185427285e3066e165c36b87a10f661d4c3ac8b2b0462451412d8bdd0cbf1a9c86886a48c2b178c30a8afb163a197c58446158bc618c437886150e1a2e34118853117fd1c362f187a10ea6108c8999003196918565ab82310a622f221cdc2ef113e0e6c4a1859716ee08c4853870c87370e6c58744bb8bc612ec2cb8a1a897730d461f8c470cbe314a140c41f0bc618c43728281012a1b5438d8e9b075e11621cdc5e3113e2dec11886311c1a2fb2117c39b003e0bbc44f822f02e612ec30a801f113e2b6c2cb8cee95b71a9c39e86db152f179c1a44615803e165c68244bb99e2341c353873d0db6179c5c3439b845e05cc177889f097618541cd49438b2e2c2a30ac5e3113e18543d087530d4e21b42cb8cb08c2b178c44f86d70f6618543ac870d8b2e2fa230ac4e90b2e337a1cdc5e307361e843a986a710da30da25dc5e3045e05cc177889f09762c2454b8b0e8977178c44f86d10f42467c3a984bb16f61a9c5b844bb846214c45f686a717c10e6e2cb8c42845f007c177839b045e3c941a485e7097616242cb867706962fd22c4c5f70bf22f6a25dc59718950d262cb8b84845f10fc44f8c4d170e349c58c894319e2341c2f384e308fa1e843a984bd09762fdc2f386d70e1a1b448cf85ff027614c48ac83710b1208bc1a4878d0f890e6e1778adb164a0cdc26f889f07360d04196832f05a2096c30a834b1652165c57346159652165c577439b85de2b6c2f1861505de0e6c33b85f70bf22b921cdc4e50735185630a8b24966b1d648da85308c2b08c419b84df113e07040858614964b2c9459a85971df12cd62cb8b36964b2c1c7eb85e30ced2c1e2fb85f916492b6e2f184df05de2c1c56d4b2984621b7a583c33709be227c0e0810b160d2c8e140809503852c1e30a8231022e2ba230ac5e30c292b6e19b8b8d16e21a4c39781c1158f042c8e08b6485d3139427489a284ff08c4174827e906308c413f87798ef2458a177c2ef03d7063c19b8a0f0bba461441881eb165120c626c818f10621342507c4d9031e0cdc6f684d303d63f8a177ca0f15f22b6c19b818f0bba2ca40c7833715f217748c2830b04b624bc2e784810bb2179c26c801f01ae28642688de1083e0bbc6bf8525158d2b6e19b818f15f2177456d8b2895c3189c83748e18462238413f87798dca1de256dc18f066e2be42ee918504b624bc50785e709b22864268841f1aa20bba507c01f18422b6c5ae85e50dae1ecc00f8b87031e0cdc5b58a0f15f1071608f80a703892b6e19b84d90bc630840c78af90b9e) (ReplayFast.packedGroup 6 0x3302130c3bd0e1908be275822e8433007c32e84dd066e08620f5c2610dca07aa10cd0e3230a0bc40e1801b1d720e2c28d8163043107ae49a833705021c443bb827b126a178c0f5874510d907ae65581eb19191c4614089350e2233d423c886c8e230cdc0c7918504b624d42f1801f09ba070c04a85970f8a2c7a140ccd30b2e335a130c2610e220d7449a85e3066e0a0467a8d3103d634323e1c01f0cba137419b8cf919ae344423c907b18f6484428d84e1094626ec600822f88f217fc097822f093a05cc3a681c10e82475a388c9350bc60cdc1408cf518a234c40f58d0d1636007c26e8337031e0cb48c2834104b6070c04a871104f90a062cb82808d2717dc2fc8bde850333e466b8479163e24d42f1801f09ba1f0c68886930e5e1cf4245810b05e205cc260828104622e3a3e1c01f09ba0cdc0c7832d230a096c15e892109f224ac0e1841f012a1f0c6d3498b8da61cda1e1c6010785139e6338bb509ce2642288c65909ba1442497c01f0cb20cdc26e80cb0a23129428d44e789d608ba18ac47d045d09861308315066e178c00f84e70ef2144447f8c788a23178c47f862903d6319a273c629196207ac66a431584c20c5423d801f20f6139c300859709ba16544428c7489cf0c5425985e9003e137419b84e702e61de42cb847b20f6144457b477989ba2212288c47b20f619642f1892f0a2213843bc492f88f618a42f186930e7a13041408231168d0f0e32c84a10aea186a18ac597155509861e1835d125e18041308314910b1964442492f913e007c4a1892f135e337c65e8fbb16ed250e32c84a51c3d24c62cb8b0e925f165c55f435d866e063c196835b06ba24821e1c01f066e13743178f09142e227c2f18a730786343c84c8be88787148400f862f066e13747848a17113e178c49786d10b2e0f0a497c59716f5248619b892f003e063c871919b0046036c21884f71255168629085e30b4123761de8c5a8893178c5f5844922112216250851a90db334c82b8ca68ef3288425e477799c21ddc64b46e5866e007c26e862f0b263c2236fc5e30daa1c6c7688e9b19a51b6e0b983c1897a1384908427b88f6420a0f5c4eb0db5007e36f801f04f6344c31381eb0dca345213dc01f0dbe2b2436f801f0ef2177450783c1110a21b4168862711ba09ec23c85ef0bc2189c3038dab0f26160c3c4427b84f62f6a46ecb5d1dce2f42436c62712411de636f801f10da0f044428f250bc2189c19b892111ba17bc19b8b5d16d611e43bc492197ca3b9c5ba48dd9dce1b6c5ed48858c4e4382436c01f0dbe0f043138337031e0cb41a090e110da1dd477384e917b521b62f785e11fe62daa3eec5e11e311efe5f48ee916151dfe2f18d830de20b941188af50efd1b6e23e86db1e4e1cf41a08c9b09791d662fb812f0eb24afc24e47b387561dfe8a78b048ef3181c3c987910eaa44ec85584bc89e71e4c3c887990e821d2c3a384f28dbf0f0436f85e31a991db65cd8eb48e5b47843c8470da58a3a6a2d0c23105a6168236fc3c10bc21b7c2d8c5b116391b7e3138a4714be43ac51645b18c122e321e0c1eb003e0f0469485971a490f060f5893507822c545c08231214e2fc21e0c1eb0782109e58f859716350f061e082d103d6178c49a8427132607ac2cb8b8a884f0b442f1893513262e3a1e0c70d03d6178c49a83370782109c2d88d0d09ca1b5c3d087b30ea621b40b9832d17fa0d043b045b183d6165c213c5e3126a2e3c11886310de214c460043c18bc624d419b818f09b20cb48c2834104b6109c1e08b8b17fa08c436f43c1866e063c8c2825b065a0d0426c85e30e5a1b5c5948d510f6616c420f83c1236d1cb619b818f065a0d0426c82f1021638e45b74427971e109c6004725971e1c9460046df89b2063c2fc82d3066e1b7c33b825b09c22372386c1eb126a1c345b144778462178c39282d30bf22cd4373866909c211dc6f6470d95fe08c48538bd48dcb178478c8ce484f73b9c5b542338bc61b44396922104f61f14570823301c62fe41df86a7a5f611d213dc77904f5182611886088693178c699422f8bfe04bc4cc84bc83d707ac117801f15810bbe17391ab093907ae11785e306922c4c5bf823103d62fbc16982ef0d4e24848f546a78cb617a400f84d90b26489a177c22f06922dfc5f78b1304620bbc49082d30617178c8f542ef845e0d246618349045e07ac5f78337031e347c2fc862523922dfc16989310bc633a457c84790bb21774196918506820d741858e71086224ac27084670ec23cdc3d982ef1a3107ae117834916262dfc62481eb1a3e33fc1188ce909d62cd45f741eb83d608bc1a4818f18922c4c5bf8231066e2be42ee8ba7065916be1a0865e8847189c2114349845e0d2431385210b2e178c68185af162d197e2fb847d09d63a0c8db45af97e633b45c1823105a611f42d0c5ff13e614c225dc7510da111262ff82d313e5029e0538320838b13640c783370866071477a434989b2063c11785e9003e0cdc1a4865b244e283c2c985d90bba4724497832d230a438c1ae835b0616008c06d84311256119c79b83788693063c19b8a0f0bba24bc1969185057a0d244a3439b8e5a390a1bcc59706f10d260c78337141e17748c2830b04b624bc26c8349090217642e7822f01ae28646f081c309a2025420f8da70efe1b943ee8b170b42)) (q (ReplayFast.packedGroup 6 0x1a403384ad120a47040858166844f01a411342fd9212208417e889891f3044c47c42fd923a16fc27085ed0b9e0b4c30382fd0f260d3437483db1bda202c1d8916e93e7039c03a49f188f2126a396c77505e61cb430549bb80d20bcc82249b981ca07dc94c80729213242442449b78e4e3cfa4d7c1730ec9242641e89af107d16fe41e85bf09d2139448449b18fe613a43f249af907226a6274884c934f226427488a6933b05240a38f309333125c001476b828e1daa217c0ab085d221626d88848467136411949938cba48424c8c5911b6d260e32c8e34831b13640c6452f8b1e14ba46ec62511b91d4631787508277179c09d445b80c2490a22cc45b0c9211623b5c1cd0ed91c9e200803d00e5000e0a5872707fe45f43b5800f000635c24a3c2c30582036a0b5d26305aa05aa4a1d18d099924ee025807a926b01641ea4931854a0a8c160827481430284708492f809e01fa075c08f0126134a058c0eb016115362a685470a5a0f52495d2190cf5249e19d8d788a5f14bc11c85469243071c0e180fb25ed10de21b8c54922f035c328800c863b097c18e48ff9fc23ca49598f0286bb0b541ae48dd8c56189c61648b98c82071a3bfc0930efd220e0f4832c86bb0d1c18c418d831a0d72440c2b504e121b6327930f0385134628184d09063010c5fc47c5842e09ca080c1df020204f23e1c1e123651efe0168da08abf157c0e181c7011e1d4407d92b900b200343bfc39f00651dde21d852d073e152a3b7c7591fca3c340a58fd88edb03cc09a47598eb23c740a690268eb3051c0a48f2e8eab0af413a42638b0e098a3a8c031005a18b48d991f901ae1d1660a800c8e7b33ac67084e91a011cce2f38da88e4b0afc1294711835e05c221bcc2f068630021b7c34706dd107626c8483031a107444984d2883b136420e84cf086e06348bb46db8312133a24ac4950db51c361a38b928ddb00e40394105820a177a372c1e702dd1b7e03c882c8db730241a68ba88a333b1c28c4693868e46dc983831a8c1306240e045bf9276249c271891c8b6305840de45a1815645e22c9c5e70639146665784eb196d0ba617489ab09d6269227cc9b109cf138c4d444cd80b2049a24ac34b068e2e72245c4dd1e1111de07e80ff0bbd11262f78692885f137c28c441d89b213321edc8b909d222ca1aec483099d0d261ad8c28861745a46c6842f22d90bc626e851a85c3061c2824281883a3d2c90d425b87fa054210cc25b043108ce0c784d28433107c2c541eb818a030c1b341c58502007c0e2865d03d6137419b862f05e2455430387930e821d5410c85dd0b92193c2c9830b069211ec245810b046508668aa8219113e479a119c65d09ba0f6a10cc18f06ba08620e2c1eb04660a0416881c506921dfc31482e115b907162e4801f09ba0cdc31781c50b2611243274281850207aa211c2b906cd0b862f18e8705c10d263df8b7685e32d8457e8ee917a508ce11981eb113e0d22170c60916550a06313834884670cdc00f84dd03d6063c8c2825b0e220254140819d0a0e178c11982e10c4a3fdc3e28adc85c3178c2d842338c4e165c11987dd16110a061408b6115fa335411885ef0ed90a062cb8b6510622c02133c6250c4e3352117c3bf11b907ae0f5822f0b920b442f1801f09ba0cdc31782e10b26193c32e893508920a0421182f108f6318c1df8ca7178e32ac290826688472d545c58adf08462de2224c01f0cba177426e8337031e37b426984f909ee024c21b81c3128e007406280b085e331145868beb21ea44a2170c5c905a2177400f84dd066e18bc170865d0c9e0bc414089350616112458d8cf5046211e436f8fbb077a26dc27a8c76889324d400f865d0bc6137419b85210f861a4c55e827b0cd216fc39f873d0916042c1edc6db03810c2e19b877685e319742f184dd16c62e2c5b78b2d0c4e148423c85ff0cd216fc3b7873324422d1427a9211130a13848ca42e185a224d41e082f1038a0b842908cf51a1a2ff46288d3109d64a6a170c5e3061609ec368914b233e1a4c3928b1e838b0b842ee801f09ba0cdc0c78ded09a613e4049894701a2071406542f1926a2bfc6698bd518760bc466b852108ed0f065c58597171d0c2e670847908910bc673c8cb315fe334c5ea8cbf08fa1682117c22f0dc909861188a24845f007c32c833709ba0b842e8826105e224bc4a1888502e60c940c78e69070a08fc185822f07b611ec56a84e7077a185c39f8753078108be5b68b8d1656260c1178b76861732c457e8b6117a62674118812f205e186481842f184c2007c3bc849505e2245c44f830b1886343c5f4834b22850bc62ee801f09ba220c59b8b6d171a220459582f108f2063c6f684d309c207143ac8982892b30e466a8afd16c242345e9430b88f61c32178d06916da11e43864261803e0b44178886d04c21de424a87450462189c168830a84c31bb43bc8931046209841188627214e2ec2376c7790dd91d1623d85210c4e178c63186d1077a2bc43a88ae2892b11ec29086270bc623fc59e849516411bb629086270bc62d9c5938b3f08f217fc8f6922085e30b4448b89f105e23bc411885210c4e178c3a286ed22c62f2c3b785f708fa19a248bc01f10db0cdc26e862f1e1217743bbc18f143d1d165b28af317ad1c4600f84dd066e070a386c5e31da20ef448b42f18b2e) (q (ReplayFast.packedGroup 6 0x23c2684893a3821794705488d8b22455a443d09b029640f2441c1a103f10cbe048808f066a0cba43dc58d1bd50b8e018802f05c521de2c6854483230cd40c882690be1064601981911ec121ce31391e690d3362c1ff8ed690cb039c6ba45bb94522b02172c5bb05c921862f585e90b0120f60738726907717ac3d44835940e044c4f3481b822a273a27cc2e909f226d21b6c34306d904ee31385210275202e1a188018c5645623fcc56f057e492a3f9c58f0a8d1f960f188828fc3017c03080651e351f76324864b0385008e01880290046006c19b85f08fb30e442149255078d02c602480b08fab1d141cf800c8fa73a7491047c988f2469a18bc34d05b20c5a3dec1cf01d21a623cccf911fbe06847f247919596439c5224775a376036a3b6c03b00e51da67ad814b20851d2e07b81808e5b0cec0e1470f88ca13249274707833212c237bc2af027d1a8e1c983e68d4300dc039431985b20c62346c1e70281182e0d08041013517b686b82f322051766383868c8b670134120823d0b1e151215dc21d057648c22d6c04b024d16ae23183a506b11546089928c8a170ccc26784d308ca0e7c1a48f6089e7178c2d985ad0b563cf21d6c5d9099e134c1d68892895b156c88a447f8bf21bdc3b0424980be1a82107c03901ea067c0728181125601ca098c0f503960602069c1db160501760988861026220f406980cf0a062424107888700ba182c3c8913b0bda092202ec60b0f2244ec35284e905661ef43a587930e8217cc035806700ba051443984792382463c85a849d08fe0734074926b08b64a5c39689b6826315440988909041e142c41e84ad114e182c302891509e512b62a881311212083c30284ad0a16034c0678503107a05140b188a700f201ac034806709d21a8c81a90951e7e180c7fa46a380da01a42ad86a321664154807860381ca065c01c86dc8aa32424107883d0c161e4489d85f30bc2034c067850300da01a4169884d0c4a13a4352911309e61544179855b20a91546036806b00d2439481a8551092619a2279c4e90be613cc41a45eda6762422285c83d0c161e4489d87930e82181406980cf0a06142c1248a0e8a17182c3c987410c0a283c2cb88a2849301ac27485ed0d49083e484810d123908362fb86f70d4904c612480d3019e140c41e806d00d601a44268625026217842f792db0f2244ec10784e90d4a4af489690e920b6405428582af0926156c07981d9029204cc1068b9e841f09240348067246e1c3a098c84d0492034c0678503026201a4033820f1236180c387c76f0fc9180e06880cf0182389c16683670ed243e2107c83d00d2019c274883f257a416c80a8149041d16fe81d849721f90926124891d110e042c0988021002a2414094812723821d2439786f10f32247406980cf0a06034496988c5066e182c4a7883f1c4e16fc1b38ded031e177419642498216034c0678503107a01ac0108015004604a4093819d028a20e427492bd107e43a403c90b901ca180c28582af049243fc865823d04ee0a4c3b98fd08c0713a43ba8e39120517b64dd90dc85fb13640c783371b7904c617e883f0bda253c098860325362292301c83d11aa20fc46b84e9119517b6098870f10d2180c27085ed0b9e1db4465888d05a619d44648115100237b4455862b0fb91db641e88cf09c6232a387c5ed0fa61c3c3148f508e1f20ec3e98605026201a40338021002a1c3c26c81290eda0514256876e8edb008400a81290c0a01a4033876d1dee3d1c3f0476d80420054094806900ce3d1c3e4470f8bda20f43e986070f261bf430184e10b9e133c0b9870f03e21fe43b687d906860ec23b6c1310c06173c270870f107a07d40f887f90c0a034406787f3060a1f246f6835f0faa0d0c3b647f38c061f4c2f681310ff20b4c3f986748ff3269c41e47d9901637b4459470f8bda1c3a3e9c60309c220f42f685cf10c244e43c9879b0dfa1c5443b84e310f61f4c1a188651bda1fe40f8870e8fa71f4c6f684d910ca133c16c923a8fa746e43fc476d80da01a481e8497220511fe079847f0939180e2f686070fa61e4c3a0860302621f64439860500d2019c3b691c08fb317b43e981310c061f643f9c10b0c0a01a40338f468fb3181c3c98741238219d416988948fa7180c09885ed0c0a01a4033887711320b4c33a876d82163d1a3b4c8cb06962262301c1310c06033c30280d300d2019c28183050e8f41149518f5c8c07180c09887d90eea0d2c3e94603826220f42f688d70fe6181c0fa87688a1701ac03490e905e6416a098c2fd104220f4484810d026113ce23c87930f221e64279874122761d2c3a38e772382463c8e1849b0a1604541c781cf0ed904c6302836b0bda247448284790c0623a4453854f07f249a430390b50f261e443a0874b2382463c24e849b022a0e3c098876d81d207dc91683e68d4701b4033855b1edd0f6e08a916e87630b5418c42fd85fa076c410883d121217b42df881b123a26a41ed82d5076226c447c867487630b5425985ed028a181c33a879301e61db41d886fd0d4648640c08765113126a641e881b0b7e138441089090bda173c6f6880b134e0b4c1d88674903720f427489090bc2206c462862b1e31206e484883d0c161e4c3a084e90b7e138441085cf1bda206c4d491c1120926a608a890485fb20f44d482fc941f) (ReplayFast.packedGroup 6 0x3e047ca841f040611a2015c02b1af63e541868f810ab63e342a7845b1c3a3e3c11a8ee51f060d3c3d78f8a869f161c01e840111ae1f6429a857a80570c347c0854f1f2a00ac16480d90ab63e3469b8f8b08b608d47728401098d00ae7ca802b0f060d3c7c6402b861a3e04160802b0ab63e32015c54f001200ac2338f9313623e2432a835f8b2a2b52015c06d01b600ac1f8430d8a9e1f02162c9db1ef90a0e027921a84db0ad414142359f2a229c7c2418587f627b2069c5910591002e0e88eba800325fc2d38f790ce2002c3948f8101a63e240008f8d0ab61ca47c081851ef6158c4ad878f1f0608141938f7f04da3e12069c5a71ef21ca47c082f30e523e040008f8d0ac6156c390800b80163e4c0c28f7b005e022c7c7802788ca132411a400b80161ca47c0400b8b4e3de400582f3004e3e22005c0011f1a156c2d38f7903b6125c2b180f112fe002c94840279f0a00047c6855b004e00246a28f86804f00047c685a71ef203c415a82b91f063e24179802701a506167c281850e523e042d38f7905723e24179897f058906164bf8f850b4e3de43948f81058a3e1c1798f8900023e340e98563010e018434c872b266248642ad80f1005e00241bb835f061a061425984731dca0b3406382351c4a3e3a162c0011f1a169c7bc81d30ac6021c3948f810ab61c82000c5a71ef219c43948f81005e169c7bc800105e63e242b186f90a9e1c9c7728f871f0a0ddc4bf895b1f06394c7bd80870f1e0e6410283f91efe0b148bf4729805a04e2393c905005e00644d44139827248c237cc02f07e6116e22d8f90800300bc7c8800107e6116e2048f94800300042338f930b4e3de40ed897f01e2158c2318f8f01163e4422d814507da3e1c5c88f94800300047c24671839a3df2000c5a71ef201842b1802f00020adc15c82b51f023e247c181d9011219c44bf926a804f47dc36540018b4e3de42b180f1005e008401380091b22363c06d89c301ba3b947be814b039a04cc22d917d010e000433f8f7b00e6041c08483f90f163e52338d2a113f61b2a2d3c0091235158e153802d2462253a1efcf8d1b2a3e421a7c4091f210996159926a84a726847c4421f8ab60f9a003c909055a022410f872701120ab4032897f0d321cac09f867907fe0024003421f80ca25fc34c872b027e19e41ff80090a9e001e73283e9000e3de403981450281080e15b82c904ee087c1ee8d911b1e11943c18f8f1c4a1c8c39492790da61be4101856305763e0c15685870efa0f8c2d38265061a0d3c0bd8f891ef60f7c3fc42038ce2094c7c1820304c70ab413147838a9e1c9e2ad87c11f01002645280090f0e3e3406b84010f063e4236ec40b0d01002600488a481ab007403d40099efa25fc06a8f810e4e021c00080091ef6077c0f08f791f12052c36e8d588e4f1c9c7ca479d8e1211d2393c97f0f0e3e3406a8f8100c6072406b879d056249ac94b87271f160e745d1497f81d23df2482c40b1f211e1e06a8f81120a3de40f28f89055e3df4074878712563b923c3c9051ef225fc3c349a787f630924bfc9a71f21241606a8f8103923e447be80e9120a125c7c981e903c63e247bd8e6f055e0bcc043845b028a052c772897f134f10547ca497f818602024a7c2b11f0124167be80e9000622967728f9101863e5420a88a51f0d1e1e06189048f0736547c546d9844609d206ac0d5129e3b9206ac78701aa27a44bf87871efa03940ef8f7b03ca3e2406180d500e219e436c92310576080c7c187831b963e124bfc0d5007625fa3c3cf7d0f0e3de24a7c0c301aa48c400d894f24351e767c88f7d028a03540a58f790f3a279c7c0479d81ae05147ca814b1ef23e1c30c8a1b1f1a03940e4805f03ca3e2415981df1ef6021c93592650f3a12bc1fc840f134e0f9a50dc409095d1e762a7855b0f3a3e3250cc14b1ef90fa624b83e88f0f0aec7c182ad0112035491882151efe006c0618f870f0e486c0b28f908f0f1e1c7724a17857602247c1428385060b22124c0e70491283e0f28142940f0aec7c149e9828a279e918802d268127761c8842882730adc7c2400b8012002c09c4105820604124edc145029604f47bc49c380ce03bc06d49bb81120aac93548a79f2210544538f86936f351c1bf490983b6075c48449b186ee3e1a4d4d17f018e01f24d3c38f1f1526860e78f7c92ff0c3c7bf497d880e2252162c0c7057a0b124adc0891a79254e7c18e531ef524264848f788023156c93292a107ce004405e494f9f2205947c3492b87fe250248ec4c9230d246e0a08f8702ba3e4248acf7d039624267348f7a920b02040ac8f86892b1bfc1d84437892a10da481c1f5134123e647c890313ba044c4ed4903821e044456c48f992fe254c08a897c8db7136436d48e9a07e3d5246bc44708823e3a17bc5eb05ed2356079845a919f497c732412980a204a2465c059025104d60e9917d0d6a1b1409a8d3b030123262f48c26918b257c4b5811512a122ce2f483031d6120ee02a883a9157003c1f241f592b640444f441ed915607b40fa81ef138507b653a81ed139d22ae4b8896503e22542386c10703251b3e1a5870c82ff03dc34486850d16492404186c50d9e4d840bf48a781de22960b28080914703bc44ac04f00f91e66077808089a3016499c43b3822a3b12066c3b30f31032606680c90126)))) (q (q (ReplayFast.packedGroup 6 0x2132036c06d00d216fc41f492b9302033a472c1d103f120ae0728a1c812f01a4033816711fe025a30fc6010c3d0d9e250805c819f2134412882b01a2033c1b380c1059a0d2c87945ed8bda41221dac059076922662f18eec8a2717cc2fa889882f313ac272817914150af615e892a836306c4289488788e211bc60642e7910e0b9c2db85bd1dd515262bb88e50aee186c2e685488273446c88a90a5208e04e47af45bb8b7628f24f3c3a324de136c1c0498d9fae26345b949a99352006c91880d922fd277e1eb83d50b1a4b7212ac62b22c9002610a804d04aa0022241c3fb09052776042808b1f3d002e284800a93b7165c65545ef8be617ba241c38f13b5095624182548b67166c1af4483890616ca4edc06524cd120e12a804d13b912062418481006516ce4ed8215009a090429585b293bb085490f49db8826104498991008d2b1a54465854a9363114c6c949a180a609024cfc99f0396074c810499fa0be40624ccc9a71b0e0272005c0e90016277a386c1e1064a1c324c6cb8309d62da24c5d0251a2d0026004807c930b09ac52344ad895a437a219c433037922e60de81c709b21f0a219d25d11710fae21983ea89130efc7b5848892ab078c23291cb005e3052481c5e315c1193608989548c831b3c60745738ae64b721b1c64d0c820d8a0fac1f5120628240878b6493031814181497f80b627aa4add18d119524c65988931130125661fc807492ab44d48b0483592aa20d4088810f16c525564cf8959022a26124a9c10f08b616f4762494f9fce26748154931926227dc089895492630454087898c86df067c1b7492b8ba217242eb85dd0db1246e0818a0e922b0d343524761869a1d822f7c5f50bde2f82484c4490bfe3002482c73d1a21209e0e58826841f072c107460b81c2182a20ec02d0839028619d80a08abf18bc2af41c58a6a071246bc44113b9230e32e8e30840b058410246a181be1a82098c19f026122e60ef91de8f4f18943d348a78bca46ba452c3391261221e2f28f56910718046f0441d803210722afc6390abd13d626d84f48c13136430448478d0211721ccc4c90731209e07088828ff31104284837f131610923f2c1e11ce100ae0f180fb036600aa1bac37506f6193a3ecc41314291e2e00f87878b2241023c1c5350af11b5e2f086d6841b04bc106477d8aea47d2106c34d05b208323bac2d922bd1dc62fb834726164a548db42f18cba0bc222dc5e508b51da62c88dce88bf17ac96844338b2e166c69543eb9a5e16546984247910e3d4a09bc4d70b1a10cc1e5845e80e3037c01b80710cf248e4907808500be076c18f8497246a003c09b824707d51ca604492ae8e4f04bc2b145d9a12240cc0a58f388a7317946ee404380860f142ec809a85cb08c43b886e905ca14e2390c15d02011be63128fba86d314140c783688d3307340fc420f829a083a210c4210d322a4a365c3a922fd1b260168031126e21ec1eb46999d8210841dc8a828843108476046978cba489a338d15b083119b61a1834d186118fe0e180510381169e07d81948b4301440574563821e053c55d916e89fb1cf469044c5809a01fa244c3bf0a6d11ce19e81c088b704446ee43e3805e007409043df99ba13a467e439983c613f218ec5e706390d3e32e833b07090c5e3b490a0861b045489a848e858b163c2a5426d866e09b215dc25f062d0aa623c83bf091109b66f682330fca3f8a131c1e90a05094e31485e5184508d62c885a08423113c8c8420b86760e1a102c04b1a71080e31f88b883d703a409f41d9817a000209cc0e5133102f607682871d5100162278ec2800300147c08001055a281a002cf87000a00047c282af1f120ddc0f540018b4e3de411a8ee514323e140008f8706ee04e42d38f79000a3df40e680dd018e08d4772805f027e48d433c803d245e02f47c541398112021c4a940bd87fe0f7a000c5a71ef2001406e82351dca3e240ec8f7d029600049658f80800308d4772800100763dfc10a81388013031491840018b4e3de47c481d9046a3b9402f800501ba02f40008009058a48d205ec5a71ef23e2450b8f8105e6209a035c03d080227ca015c4c5032900167c28f95000a00ac7c085650f8100ae4bf8f85000a01b40158009017a1b24035846708c63dfc7c98f8f040a022c92d82b123d2082c3c740bd92fe3e14002806d005608d4772805f00123e0c04482a91e864a848f48203017a036c23386971f26082e48a92471ef102f67c18093017a3e3a101cf83011225fc11a8ee500be0ae47c4825304c902f62c3884680d709b47c24005800a3e34015800904063e3c0358f8301221b244618f81057601a47bc82351dca19c41f182af042101ae7c6802b046a3b941018f8f041601ac7c082a9017a0f8c48a8f7880d70014004806b056e1dd2105c2031f1e3e3410592f51f01082e01582351dca3894391927904160aa41f1825304c60ae49ab42bb801248a43644203800a002404988c31f02080c7c640bd846a3b944bf805f1f0e0ddc7c4825305e626ec95086ca800b3e3400280bd04063e02108c9b11f11080e15882351dca25fc49540bd84221934324800785764c4c15140059f1a08d4772802b12fe0ffc336800501b236446c780bd1f02080c7c784651f26001c7c19253059a0df47c342039f1a00ac11a8ee507fe25fc002866d017a) (ReplayFast.packedGroup 6 0x2b9c2cb8ae880cf019c55d40a18ef62b0a033c33f04ce0db406481910b1e1364050833d031e019c1d682c5076a0f541d080ea867f099c064801f032317d446e91e68193099c26e85eb0192163c0c8836d0eee460405085d3001a0b143f98d5d05fb09641bb82f4832303242c785eb04ce0cf457e836c819317d430387950bc2032444f86d0819317d4303879504ce0db419f80c911ba29d2064c01f09ba0cec20e818f01961f7431f8e5104020bf4178406789b21074064818f075a0b141e783c90902019c0c885bf04d207a41ad8354867f0cec2f589e915fa174c3bb854b001a157c8e98ec284cf099c505833f23ce17cc5e5433f9416270419f8c7323cd0cfe08a833e84cf17842fa86070f2a275413386d093ab2c042fa86070f261ba41ed887313a92c062fa8c2123cd0936158824c95ff103c254459592ee16544ba4afd8cba2432299c4cb04690b3e23789688437086c299405380a60b3a57dc581080a15ba57cd08f2062052c79a4af78a4219a24edd1ad23b90e6e1cd86d080d32bdc034499d93b6329a4a7c94f133a3c421b1c36307e91b9637286cc8e7b18b493f43df87be1cf257bcaf719960ee41de8c9e95ef0eec1de8c84921b18b448641db83b641f257acb3b099d2b6e8ad8416920b3d7c852814b208d0f7e1ef8d0b09c633ca39ec3df1a3513f639e84fd120a138c67c407b82c201ea3eac6370c5a18d400687d515b52bce0e581cd0962476c280494f929e05340a58fda87af00bc1eb4a9188e211b45484af1a15e3da40a5905095df07a49084ae59cfa3c72570cae115012b8e89584011eed26764ce8f1e932f11c4236899695c313a45444adf95be3ce230fc65b0c3d2b7e1ff90d68d5f1abc919838695bb4aa41fa417182e20e1256dc4610ca12b662b086ca958f0ea48bb86ca8ff312dc3fc4001807200dc0004ac19e8a161c7b94aa781ca07fa329c62307f6194a4eecf5f0802443a0f9c1f320511e6e2cb859519e51c6e527812f153919d62b891f483e74b540f945378bca1b5438d83bd0a6e16e4768417587160e140ba82b91a950dbe31684d908bd0d761ae836f25a50db650c89dd148617d41698675154e277452185f514ee181c3cd871506da17d416986750216469455dc89f1d292a9e4ea8115154d2a5e4a48f38950b00dc2874a6b9292357c152436d86da29aa53ac5e10da127763138e9492830a8c78b82a49213495c91281c6891b285436f823484b7127c12d848c80cf4754033431789be0c5a43bc5f312111b2601486c8813f03a404f400381ca000a2bac52d0ae91076017841c8abf18dc2af452d8a5a21da191c08713b90af619182bc8a17072c70381cd23b6379a12ec6390c6a0a9412e82a2809318e431b80490096071a0eac05f246903ae075850a826b03dc09a417f83aa05fa364c01b0d9107ae0e881ea865f0ac44a0409f83a2027a0c8c32f032117c678585f0843307ec10c842e815302a402c84608eeb0d343ba4a2989ba249c07d872c944307a40ba42cf85260b3a50fc8bf070905c60b78171141d286e251865d0a35045e08a8627022d13d632e84f4943317bc50591e6942f0b4c504417182e203e40b7405da1463e9484e909f00ba408a1efc3df09ca339a505c6250c4e2ffa4c0c6251301282608a9004940f0b4c1d949fb86962a224f9c1151e5527b60b1838493d70cf422f4877879621da02bc05300ae071a4f4c4dd0cba464a4ccc58f230126063138ad486e70dcc5cc40cd820203324a3c62b183115ae28c8aaa880f101c004856a9257045429c490d89aa193a40dc81b1541140e19d925c85531d0415444d38a06078c2694899853e2684150487b8032029445c484d8a0a4842424c1e901b5033607c80cc908303ec091417d82fa315a41fc33d0d9f02ac26f81c288ff04bc275847e8cdb197410546418c822e84320866d1805190632083430d9e2ee241cd04b1ec6052c8544223844609ca3dac5e30f691c9e0f78726905b358c1c24825a15a110485b4821a3661cb2177c5ff05dd07ee19e81fa8fcb04040e047db85c61b2a22dc47908b5005600a87e48d9300543644191802a06423e6c0151ba117c600a85f08eff00544a3450b802a142a36fc0150efd0d2600a83488b7f005477a4575802a21ea240c0152405036e00a80da80670054019413b94fa2a0c53f8a4b150a28cc23c85ff02750d9e368919f1e0e45ba18bc769038908be0368fcc844f16444a541fb8b2202ac151417d88de317a0bdc17b02fa482a082ce091ddd025e19c838a80f30efc44c406d8c4e2a12034cc65045e31c2033c015121a37b4134848080bb125c4cc4021820a04f200ac1fb00da017418087cd00f201b40fd805d060201a40338021002a049c3b7407983f60d9c36f405d80f20c5c0fd805d044e1f3203cc07900ba07ec1b38227012e1f6a289c38f078907ee28981fb2549144e0fd87cd255a0c1c0fdc05d10921b7c4108513104a07ec169810b0ce915b618382018cba0cec1c541fb894648da05bc201016e07ea18bc06900ce0c5a182c479114d089e252822685df04bc16982ee812f05140108015024e025a067c4b3086901b603680790b7e210449588490aea20b2036c83f00da033c2b6830481a30b4c339406d80da1b7a060c33d01561644152406d9072033c06880c1059a0c0c253806d078620fe42085bf8b36)) (q (ReplayFast.packedGroup 6 0x75c1264071850e0bd2004c5d3132218e4316862f004e163c13b8009054602d41c482111abe003405c85a50cc6155c1f7803313fa081c2808587055a018439440098c6e163c2a18461004e163c038927b06ae18b431b854308ae461c0cc881905ea3a4c7108e8f1d160024032838f07f61ef472b872b043d01c631686370a86115c8c3927b0332206412286871d2638842858e8f1cae156c074848280672bcc2a940278bd60cf40558e490d9e03ec0138787111a0d6c37487c301ae1f52013ce49067a1b3c07d802703f608ec11c4027804e18cc724833d0d9e03ec04780ab0bd600cc48183cb026e10bc7d383291e0239aa019ce49067a1b3c07d808f014e0304038853b0f9a0b141e5803304d2157a038c0c1056a0cf436780270c6617ac0c785330db1009e3198e49067a1b3c07d808f014e02ac2f585cf0ba217344c8837d0a5e03042ba82c50c1e357c1e683cb006609a410e86cd031208d401387851b460db40a184370606297412391050bda3ee481e8f5300e2434a366c37d067a1b3c0478e4901f617344c8852f058a0f2c01982690182029c2afd301236514be1be8e49067a1b3c07d808f0156240c1e58137085e14bc78091b28a5f392419e86cf01f61c541bec5cd1322392419e86cf01f607ec11cc2390919029e053852f0a862852185c62f1e02472a053c52f13aa137c2f580ab067a163c0fd80c11c921b3c07d830b014e1f342a583cd079629ac2af803313d2089c1be82690d9a46cc78091788d9b062425486cc8617392419e86cf01f602ac26f858f061514be29789d5812608d2297c52d067a14bc72480fb0d9d17c61a085f0928f39240858ba525a50b9e2f282e6835b043c8b881ef03591cf631290988dbf2b342cb8ac88bbf17ac2a586350bbd0a763dd8057053a1cf4120429d853a08fa357c54307a519064fd8a4a81ab0fe406a87af07e600bc9a08ae48b47168c2144491896613ea11ec05704790b6616a82d9145d0e9632083a5003a24c4316802f00621abc24880b88d5f007449882f48c830e9400e89310c5a00bc0189233001a12468c386df0ca50e9600e89310c7218cc3178031074a48cc24886af0c810e962e985cb098e15bc1d280b905e924c6317894900fa031c8e887d492431374490471584d214ec246422184424b4a30ec6010c390c3e29585710c0215a418780d922fe3b8a000c3ff00010d7638a86f10e0a0d72481c23b047200ca47cc62503ea3712000c00100e51dc6274877091570194045926a8f07111c1fd86890e3a49941c78185078e153c3c1489f838e070c07d85ac90f7196c1054413882624ba3e2c1412682030c6364407880e4762138c01f04e11b567ac8f5d096e3c8a1e8c01f0f8908662f1890307a21b541d782290e3e0862355c4790d551f6e3ed917e8f6717ac3d94821888e45740c243b3876629f23ecc44108491f4e04491ce8eef48e4907849711560c7a0b6c4a702d91b2e3bb86ca87af00641eb47b594aa04bc55747b38b1a450206ac3f507e6031c06a479589b22bd23bdc7af13b918762b8861c8eef119c28b477382021f72297c52f006608ec2ba47678c5a135c113473d8ea2032a374c4df0b1a21b221cc4df0871117636f845c835b46840d646a9822a2aa22dcc6250b7119de8e08767238916e676885b90f6918fe27485f71c5e19da306c969077e25aa287c50f12b90086010919d0279181631e864b0715029e19d80a68bc318944a3450f8462257a27ac5e31c7d0ec62cb8a42804709a401143ab81920db21d0c33d12410dee2b784090ad10d3626f833b06421cb408e87c285cb47fc1c241dba2fe119c4c941d383a6076c80d41d383a6075c822426b81f61332064c3b10192164413380ab09be1cb413585d30b8a0b946d18375240d09ae13383b1019202ac26f872d1c92164419d86050a6a0b946d192b9240e001c1bd837706ea09ac758846115f615e2172c26707620324302853509be02ac2c88e490e5a03ec172830b899a1182172c1451c9202ac13b836b033a0b942c087d907f20d34333830b0742164426f837d240e030410b8d8887433d6c3b98fbc869b103c50a430b9b0a1dcc6d742e5828a0b9488c90a5220e3efc0b081cf0a1e00dc7af42e5828a057c0b190bb22423f4c7bb81cf150903260648267003e0b9429a859707410b9646e87b3148509ae2e58e12814f047c053412d8a1216ea064c26707620324055859113260c2c26f80ab0e5a164426491688193099c1d884df067604b430687930dd21bf417281c509ea1aa41d580c9069a09aa096c2670cba0ec419d86050a6a31cc0e28a431dfe05d43e9812d060d13d6575859715d913ce0188e1a8763041411484f287574b4c8fd83b0853b0a74490425d83c648420d1c23f020904b627a813a809b14d41d5401ba4360124358804d003609740258637009e36e447c862f04e638ec723862d003a18d4230843b1c963664222812d1c02068c500825f13e905ee043817a8b7f197428b44818c5234fa203c413080d107619e887a879f18f457743c9833a24c21ddc1c701f61f0a1dac2d305aa2922082c10d076a2a6c0828aaa876b04340338acc875b03144fc838687570eec09d43a1945a2b341d58a4686df0cec39e435b867a0dba1aac54b0826151a19fc00d06ee09620c8c777001903ae26e8a291041019e0338a188193) (q (ReplayFast.packedGroup 6 0x19e433d92390dc6054c02885a1025235a421f80f120da04cc04385ff02fa436434090d70a26124c29c417d8e2e0e4446b837f078e0f14330852108f6458416d917a82a7050c86a883d0cf64a1c33c87171cba3eac223821d21ae1a0486c84590fd6235a03dc0bb21b604d479c802d21aa050c0ce807b18163eaa09ac161127501ee0ee819d017601440d7906d010e072c03d80fd81d2050c05d8f3900be00f441e89b90cf20dac09f82a7059a433a016d0db01fa10fc255909102ae40cc0e682ed1e7200b486b8adf0006125c86e813b21ae03940a190df0a8642f43b686790cf64a5c9079287026a436470c83991f56182c83641359156167435140fd85da3ce4255909101ca055c81984a9005a435c0328059075e042c0a18e5b1cba397c49a838d073e43640458adf0006125c24c849302fa123c39f875321be1abc30890bd1a8200ec3b682d10cf219ec453920f0e2e082473286650a4a03dc25e842c805b016472d8e5f0f5200b446587af0a5611dc3008f66811f03fc07e839d1cb6397c0a9402d80b21ea41ce83d5004e023c3df811d005a01643d4839d07aa009c0a181350a56007c1398e1d23fa25da09ac0590f520e741ea858d1cb6397c23b85470ac20fca047c059024e436c02c87a9073a0f54013819d011e41b40a180bb102208140ab90dd03a63ce4819909101ca04d411ac0e500be021c05d90cf05920a9c958408f80b21ea41ce83d50b1a023c07d87cd0d2a01643d4839d07aa163426f81af108d07ee3d28f3883bb02ec1fd840121ae081479c4143828642420ebc1012065054e2ae83f28287051405d81431e72054c81981470f4a3fc20c1c0bb2435010e223804282a7051408081431e72051405d81530306436a0c9c0bb030731b45e190d520da3fc40cf934321ba060c1fc80e90a12087c3588faa830702ec040415382863ce405d8152828701bc0a68ff10856176205dc3cd0286437484881d10a120a8406e819308ea1cdc39d92870d8a02ec0fc809b028a010401b90bd1e72094486740bb83063fc484880bb018606740d081fa8327111c11c90d48307050c86e90910a120a8406e803f034a087c86a82390d4e026a083d31b013902ee2598183020e41b405d8fab0342424205dc0bb0966041c8368183033a42440cf8ff101fa04a2083c3cd0176060c0ce870d21a6041c0618193065243340a190dd03ba037486780ef21223ce402f81d71375060e84883cb1f56050c86e80bb0542037428481d10306434c48d9033043e435411a84ef0ebe1c2c92486c70ed607e47f885d9049b0bb486d423582864374063849706ae435a10fc4470d4e20c20c1c14321ba074428480bb01ba030c0c181f9028a433c07785d9020604f20c1c14321ba074428486bf0eba19542784143830643541268f39028620f433d9287043e20c41e6421f843e3eac848823520da067c7f880bb01fa0b1409442358306435412681431e7220f433c8717058a02ec0618107032a29ec11a421f8306435412681431e7220f433c8717058a424405d80c30342087c83690d9020e0654259837e858b06740c190d5049a3ce40a18c0b0799060e0c182c485db10440b092248307060c86d421f834a087a0c1d09100de204486b83cb030508d6259837f21b1087e11a8ff0817702ec86d41fb8b4e41b205dc24d017504de10f83c681770f2c09b90d7017642440c1cfab1e7200dc15080dd1cba075c0fd86890d661b0c39887390d4219e410e90d5030611d4413843f088607de836870f21b1060e042806501ba3964283918309660bb422190d9099241b40d081cb03ee060c09f834510010bb606e80c305f2026c79082ec843b1a8433d86e30cf2483c01b8447134e0be4449851283f7424410e8f38826f02ec0638e5b1cbe437c2048ad9183902ee86e80bb0a12424205dd0dd0176435c1e581371f55075e03782a10186075a09bc0650542037486780ef21223ce40fd90d90726110c23a800b0e721cdc09b86d30b4507ee86780ef00ca0df40fd41d7a52e075a1bed0cf212207440778f3905420374063859d0b3e208486a81370e721d7c23a84f1087e12cc92741378542030c932929707d21a848198145026d07ee84880850542030c0f5867903f502ee1e68389058a02ec15080dd21220df47f8814d034a304c350437d85420374063842f0d061c241be442f80de0a8406186a1028a1e8c2ec438987120f367d583cb81da433a1c4d091010a43741c481eb00be0b121c4c2a101ba031c39a837d88ea111c86a83579b2a436a150c2a121b50bb67f8823521b10a8615080c705da365486a42ed88020b161268f3885432b7c126c0ef219d091e99881cb039a09168368911206508ee0ad90328473031c21f844319a2436211ac19d034241b407d87ac843f14d409d41439e7242440618142843b05142ec814d268a3fc20fdcf392122075e3508143828a050a0c4ce692065050e2ec8137829a1e8c7f8410f8bc61e8205ccddb1bb2193a05ac5eb0871029e32d8577131d01de300861a80e3272451b810f12d500262e98991004e163c00487f30a8a0f34038927b12920bd2038c639087a01f445180c505da0a82004c6370b1e0024038854305161182038c62f001235ac01386390bae174c2e585d5087e163c13b85df079a0f2c53587070aae15640318071054a12d405c804100ee) (ReplayFast.packedGroup 6 0x13c204ac0952122436c0018ff10026026c86b915b0d024904259840b20da083c79c409b812a436c001809b1e720e8c05880df0a1a11cc26484be81bf026c79c80b107460254001839908e61364328409b801e43541c7806500260254270909101d2000c7f88045083e050c72c8e5d107a35d433c920f0106269c2fd809b0a0e0e64836808701ea072c0cf869d03020fdc330911d08fa0b5429391a88137050c00790d5107a19fc3628065012a4244074809300063fc405d813301b60a9c04d906d0992194204dc0870396067c4154095a12203a400790d500063fc40a190dd03a2142402181f9033a067c1d1906d1e72100441e8679012a062486b4095801e04a486a4043801e435486d81430d864a5c41e8f3900861b7486b40438d7e004c0a1800f21aa1b0c94b883d1e72499486e909121b6000c4d3818302461ddc01fc1932065004e00790d507f20fec34090d6801f000c7f880131f56003c0004013a1b601ec70c400f834a4242000c0031fe20004079903301ea023a000d0db01c6000c7f8803f0286004c79c800121b24a3c73f400180263ce400780e300063fc401f8095028606e486b8adf000219e433d808323de046c84880031fe2003c1d781a101be4374283839918c604c48364013801e0ebc0018ff1028639740278411178642440ad90330086435c00990d9073e026c0e6844d0895026e04980e30a0e142486e8465073241b4237806100063fc401f81430176026c3c6817f054e2124869401380c2038c01f808508860e4c04d83090d121a1434f924900261c5c08c876b05ae10a424984990a52229a021c00f21222f0c0ad9033039a000c7f88143102243740dc850921b2110c225400f80063fc401f80950286396472e90d5181620c479c86890d0a1a7c9248717001e0fe41fd90d721b6010c340811b0232436422c848711ae034c2c1899702b64244819819709761daa007d0d510621a1438b86890d3e050c6058f39088e000c7f8803f012a397486d800f090e010c08c81d721ae102c069868114fe436422c837f18b227fc27181bd01fa43720ebc8310d121c749328685088e0214032838f134e06141e386610bf608b416b84f48087000c7f880f301ea0912007c8310d121a7c071803f0086003c08d41b988061a020d0c0031fe2069428480de83131ddc0c44183892e048c0eb4153a06603cc18f4123892e08ec86d40d3a1be048c4bf839d02a61a0486c817d0f5e45fc23380d90176433c0c180d307a6019c2b8899c81a7136c069884683070e7402a83d509b616fc166417d887e110c1ea80551f55054e20290de8267000c7f8814303ce078c819909120da067c34c4129828620f4078868321b21c24212843f1e99048e86d90d50a0e050c84881231e7203c486c80ff0d01048e001840b0d02048c819891102b6064a091d0d521b2110404580e90a0e000c7f8814300c207342258fab13ce067434c8a1d0d821b4c2cc88d681e320f496787d8811f39a48364003a1b6000c0be808f02a603c486a8059073a1ea449a84db0b1a211a078c0bb025203c479c408f800602ec09185a109b6448c0be808f070204cc340408f8306048c028817d073a100c46587af011e277a0c1c12324f6433a0bec0bb000604a479c850702a62b7c073817d087e11d4015873882fb03c486a80e70246000c28381430176364c49a8fab073e1a8486c868308861e720a9c003024604ce251812481e3048c0018507028603c441e92cf084904a60b087a48247000c2838143033a048c7d58051035e424483681cb0252435407481f90d864a5c41e8f3921b605840c1412982463eac84881af20da072c0ce80030a0e050c07481f90d864a5c094824d1e722b7c9534129817604a44be8f388253048c7d59091035e41b40e580030a0e050c0ce80e903f21b0c94b92a7073a048c7d59091035e41b40e580030a0e050c0ce80e903f21b140dc83f9126a1b3c11a4123800613740ce8507012a04a486a81331e72424406f83f902a62b7c31e839d108e24d206fc0df02861a84091867f21ba1b14472415389ba146c908881115bd04ce094824d21a904a6094819d0006141c05d90db026604d41fc821e826706740a18c0b1e7104a607090908007000c86d412381d2050c01b86a10cf619fc94386c5013639fc413843f03ed00b607481430f621ce2001c02d0006435c07fc40921bd03f6233839903c626dc86c4003805a000c03dc40f21bd00ae79c81430f61000e03d8157206642440b08f390006125c86e80e9005a0fe40a180bb1cb2397486a803d107a0e3c6ba86790cf64a5c91c9287043a3eac07e906d035e00ac1cc91230702168207ec003092612640e6805f01d2021c07b87970cca0b6c29387890dea099417d407b817607ec03d812481e302ec21f84470b423eaa03dc14300f643540379091005a0fe40ce8c0b1f5606bc8368087039603f203dd09101e201ec268903280f700b420190d708223ce407483f90286000c24b90dd00f613ec25981cd033a1ad43a5826b20d903c6016840321ae104479c8059212203a41fc80bb0246210407880ff01f241b44cf90330006125c86e84fb096604a435a818103423eac6c9844f1b2d04a679c814300f719fc917402da122436c03d812502ae40cc0e680bb026a3ce401690d5007a017c08581431cb239740ee883d14fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe19e864920e501c60388111022626fa04ac97b01fe25cc04a896b0c1a16e204ac0ff12e606e40cb896512be03fc4b985e30bd206944b884db0cb225ec31280950ed2258c1a3894712a20d74318409592f618940d289710cb217a44af80ff12e6178c04a82550da2258c8cf8317118a0baa0d2c1970a0e06940f6897b12ca03fc4b985e30f4e25820cbc1a512a207144bc81d112ba1d9c4b0896f12d618a40cb41d192be03fc4b9823112c214c437885e30c62189c4bb41c5834a099a0dcc3ab12f106964af80ff12e6069404a81c504aa258a0d2c0ff12e625dc29086270431068626e89ea81ff25b407f89790be621cc4bb40ff81fe25ea0cac46d00d903fe0d2896901fe15c40d040ff834216340ca88850a5a03fa0d2c1950c4a25b44b586ab00da0f0c0d0c59b12e906560ca89710b2a27840cdc47100d9065e503895e832b0b3c4b8419393a6296450b8aa482db137c0e0832112921c44734816c8293052430141898c5a0c2a0c1c4070ae5060603187d28207040c9a0417f8c5e3e8205dc5c3033218d431c86370c661d4411e829310da0784316930d048202ec48b417d82be3b7a0a1c4a505e104ee0b5806d08e22a82036ca3314fe01b4530813b02fe259a09dc17d150229fc519806d14c2179c0a1813b151206043b88a708303196c19d83010c7d05f6519817d12ce01b45308a7f02ff05ac53e417d8286144409d406d828604ec03689670a222a2453f817d15c217dc1db8a7c82fb01b44b38143066e04ec1a0864114e204ce180813280db29fc52585ff025e28cc16985e700da2a2453e811308f2498c2a8873f0d5a1bd43a68669029e05448af82ff093e03941a885550495054e19b862f062e02d45414143949628cc16989c500da0eca09dc22f150d04de2f386d105ce467c1d7879f05d504ce32d83848263179c1b3412988024022091c00f06bd04862c782a28237495c4978460823319cc2db8fba81ff0c3c96e40fd84ce20d207dc53f045503d61da8ec480ef15c403b40f389b61da2071c8bf070d037e8e092cd01b70ee453f40d389461b9205dc2910012117a058ca2f144608c452b40ad930a2b3204dc7911c810256287897281274b843f24025804a498a047c1e906d101ee058889e80e717ac4cc405180a203ec0d7812080ab136c784404582021a342bf84ce808710143d7403f807e0b1c1818e891f9900fe163823f0f220c0c860402ba05a3ccc0a5908a8027192c31e882d0c09003e2cd800b8b2e2b3a001c3270ea9000684880031fe2050c05d801303a2000407485091f56010c86a800b087e364c0ce81f90d86492400790d7008a054a007c04321aa002c015800f21b20e740be400b80023eac015800b00be2a5a005c0130a1203a400790d903a2022c0018ff1028601cc00581eb24d6287435f819d033e07fc836805521ae011456f9033007e4a2202ac0011f56010c86a80bb13620154056800f0026138472c8e5d073a436c6ca80d7219e45646ab824f052e17c2022c02b00023eac86b807b15be011492b407b801e43641c9929724ca03a40018ff102860f9401f86ed1e7101ce86782a700023eac02190d500aa02ec72d8e5f05660ab486990cd1d720a1c22a845306ea0b2a021c02b00023eac0098509001e43640a180f1152d00ae0098509001e43640a1804321ae00ac86a80f11e72102c86d404387f2010c86a802b8056436a021c00f21b20e4c009850901d2050c22080f108ea3ce439c803f033500ae1fc80011f56004c28480e903a2050c05d841100561b0c39c804303f100fe00980030306125c091803f21b501160ad90da808706749c08d928027436c86e8013008601140008adf12923eaa022c14300063fc486e80451e7200e407280730cf2004c86b808f2066073403d408fa1ba004c86b814300063fc40228f3900720394039867900f6072c047407b801e43641c9920f07ce0194045859d027d0116022804301762252000c00300023fc2022c00f21b2004c86b839300864354022867b00f60f9c032808b028620f40748f390b3a091a03dc043001e436400990d707261c8c022c0031fe2011400790d90dc6110409b404380f6010c03d90d5001e43640a1850701e23ce420a90de8087435400790d90286437c20a8f39107a19e438b849106fd004e07f80d308ce45fc1d3801d183a204400784a9002600b626984fa8027192486a80bb072e01f479c84010275003e0018ff12122003c7d58001834a0002007c0952122010c86e8509001e435c074843f21b6004c3408475081600b479c4043801e435c84890db00063fc4340891d07f2102c8368f39041e12cc8c3400f80063fc484880df20da067c0e580f5010e010c04d8095087e003c86a8093028602ec72c8e5d01c60a9c06d81e90566434a071c3fb071e01940748045027e49ac905869b0e32499408c83c7030a08b41cd40df8136010c0f184c90a09010e04a800f21aa0fec84880e9087e000c7f8814321ba010c0e8850903f211d40cf8739005a41b49328f390306269a04dc095001e43541fd909101d210fc0018ff10286119421890dd0086074428481f908ea06740cf873520da1ddc77d9032812b424400790d500063fc40a180bb01d2025406b846308ca435c86e804303a214240fc819d033e0e8c057906d1e72006441e8d75032a19e4259875d0b36) (ReplayFast.packedGroup 6 0x238c55083e1231e37d442183af072e24b2050c087010a212c2f4865b0016028405780bd147a1fb4253890f11c62a843e8817f06de135c40988f11b9246b444840bd815e0284005865b0bd202f43e8817f06de135c3e58805094e11ac40140bd8666196c3e8817f09ae02f42f380cd0fc6241c180863f11f503360058087010a04546e486b70e86123c8e080c3094e1f9a061c0db11d902f6005887112be129c235886e815f196c2f480af0fa20dbc05e80c3103a1fec40689870ff9030e043808503de04440d386b70e86470443c81ad113502f60438085147a22844038812815f2a8432d85e9010a21d444b87d1035a0dbc40440a18cb617a405088c70c4a22c44338087010a353c3e8836f0ffd028641180870112164a04ec4fb07be446a03dcdc31b8e193a024c44910ee33e2022c7830139004610a89a0801700440058301012a04dc0228049138226fc4e789c9130e2762024c045026e002c1808095002201c4092804900a2075c52a40518e4e03445504049812a075c51e404580160c0404a801100e2049409b865b0092014451789bf025e305c7ec84e1268201140a04051826e196c00583010022012404a92630e921bc4038916f0df2297a024c09500e204944e4871b1fb24d040a0868d008b033428a80190186136c05740118cb6004403b804900160c0404a813700a201145178a41146e04bc03d857720ba002c1809341028200bc06180d706b20a0203dc06d077203541f0912520a646349a0404580160c0409b80a1017a29940228a4f012a4b4c37386f30eea2aaa022c00b060204dc19d80a101c6196c0088049012a0534081835b09b2011403d87588207028400580bd14ca004409b8301012a1c6c19d810320ba15dc178813a8207024c34687c509ba15ac7ba40e3812a1c6c813857f0282024c34686db09ba42e454f84e3154102f600580bd021646940508a9f149e0b4c09b8301012a1c6c00880e3068211fc55540e38676002c180887b01c639a4081832c81c741743ac85770f3102f6005865b002201dc0508aa5026e0c0404a871b024601b42bb905d02aa405a050c13700160c0408c809480c317ec2ff8a5880a3196c00880770092002c1808095026e28d45268a9515160b4c2ff812f08f2044c2a881b90d5a1bd43a6814f02a20bfc24f80e5065d0046024833b00160c0404a813700c228d400888bf1cd2040c1968a6302d62a2a008c10f00160124030813700a20c048138a3505a62a4c41788330bfe02545458479022615447ec86ad0dea1d34789815122be0bfc24f83d901ca073c157904f24d60ef4008406180920cec0058301012a196c0308e6902aa4d040a080930d1a1f1407181bd005e063406b84dd062202f421a882502562b04050412b829a3f7c80a90070ff2404a030c051001601841bb903a80c30144030823f205e0bc423785ba80c321ec0289027033a002c180809504ee0b0c0e28061205e074451f81dd1e3a04ac072829905123e6481b8099040e08da0eec09514263f640898aa283a321ec161810f00a2002c1808095026e0744358828314263e648278503124e0efc2228a9f01f62a820e8c05100160c0443d82c3038a09dc813904b039e06741b58f1d01ca04ac14c8f9901321a2c362846f03f904ae0058301012a1dbc0288df900920cec32d85e902560dbc78983d90376413c7cc8421088a19c482c40618586002c18087bb00c1071601a921b1e3a00ec01b902f05263e62087ca5b0b2e297a030c9ef25ee1dba028c2f1001604dc1808095025e0124526846f0f6901262f4865b001607141808049111a043c11f84df067604ac09b8093012a07440f481dd03ce07ac097902f206e2894103902700160c0404a827920763e641bb8d0900a2115422888391e3a2b9480f904f0556039c01d806083d708fc52d8a49144602c412f90be83cf090c440887a83bb196c2f483171545074608587590d620c82087c00b0602137c19d813708f2179432d80490bd222340e28093012a07440f388dd03ba07a40898a2f148628fc51885ff021e0b6457b41e9847e3f647f6812f0161079e32d85e900160c040e281370676137c0498095062e1e2c51f8a5711861d6427082ee83bb042c44941d189be0cec18081cb8d62227a024c6350b96199c024861b082641dc90d41c58676002c180865b038904de00583010cb604dc0e5833b03a22ac40e2c0b5014e07120e8c00b0602025454e813703962acc51c811314a2196c2f4831714ce19349698aad0dce1d9c37d8a2705762ada0e5c13703a2136c00581cb15620c040928a39012a2a740898dd5044e08fc51382311fd907460058a390602025454e89cb024a07420e5c00b060204944e58a39012a2a740e581d183ba2aba0e5c00b060204944e581371472025454e811309b622140e54137801628e41808095153a294432d8a8d03a22ac409b8ab283bb044c0ebc1ef1fc904de08982d30c4e075c53f85770c36173409b41d782260ee480241d180162a3451c8301012a2a740898ab30a4212220e5c00b060201b42c6811b02fe3c341da84011411018e03186f6838b18dc484866683730514097812387c2035482992e12019002e005861f0245002e30f800b15a106962378aa0832f0e943a240f783e601b2030c1cb010e01841248f1c80c3072c0438061029603dc7b983912415)) (q (ReplayFast.packedGroup 6 0x284011401581420054011c59711a5005642584d70006040c19a85911e12165c40b893303e206a435d871306e100162f287a08007212c0508003000a005400f4005800a0054045808501120d840118031118e222c1a590ed1f8643dc15a9326806300540118087010a0224066885f11520d0c06183188047021c45688d911a2223c3b287050f7224544664005810e00142708023006222b44478765260e1d82018c015000a1384011803100b220a2018c0870112048c42a4023802a00c2002c015006202240028023019a22b41b0888b069643ba066c0230112021c06685f70d2604ea066c8cd002a008c0958059868e0332011c0150046016406a885d09d2216a06ac0150046016406a8a6909d222d206ac023019b021c044831b0e0206fc042827c817b162c2d4863080b3021c042808910be01644634023802a05fc42784e900450166061831a80630214044885f118e037c4444005806200542f4808525921a441b280bd0996088c30085ab1086001407d80591f5a156c7e040598caa236446383431151001600a827104e6089406283d10116022414780050a96038c6b7818c8063005402c8691010e09c41e88273018a036401882251106210c2d580cd11021a4404380d50ab641aa06ac273044a090c043808b010a02247ce9081051e001432a854b02810336838855b21110166043808920ea00540118087011214248304023810e021404488d1127a29a442e80c31bf500560c480d5030e0c8c042808b01123ecc01180591f862eac00a40598116061c04280d5019a008c02c81371f9d0626066802301aa061c191808b010a02247d980d901ae19aa0c3c18700460d8404280d5011201647da8023019a04dc7d84187804603340c38dd7017a016401180cd01aa021c0428fa3026e3e6a0c3c023019a3c0209bc65502fe24f4271892880b3033427d4023826e008c0c3883e804704dc41f813700460c9c21192068047008c0c580d5026e17a43c58a15091a016410140cd81aa0cf426c8f97019a009c0c48597031b021c04488c10b26290a0c4c08b011205064a28d6f129903360a080cd010e022449e8a69154218946fd85e5172905fe466891f068e22d20a9c8591111035606a80ab019905060438089115a04ee2c9886a826f0354066c46f0199035649985971279033647b859711e9000e0668003067a035207dcfaf0ab63f2a05ecf011e2a46ca001c08b010a0224317862d1032000c6ce80bd1b59000e40c87510c5a18bc05580fb000609d400680d90ca103ee40c91db011602246f28e810f02255474240cd8cb2022c04480cd10324b247408955242103360508779019a208a071c9450b2e24fa066c0e301aa19640428089066e03344c184e1025604dc45888af01f601dc45d83bd11c104de042808901bd04ae043808910ae216c42a88530bfe1a4c42f412390a617e434940fb866e22bc45a8087010a210c1b183e11f9206d484340e3894a0354066c337106e033442888670c5617943e340cd81c6044c06688c70b2e2302071c08501121f3c3eb80df90b2030e38080af837e09f2050c0a11096002c25084a5015e0cec26e89090116022406a862f0c5a20642d28663017b3c540c440af8142212c05e8823020602bc00584a1094a1974061833901f6037c07140c3810e02143fb87cf0186216a081c1991031037e2f487d1121a037c3e58f3b0fd1037e04380850226377c06f880f0e921af46e440fb89b6089a071c087010a20143ef88ed0187276c6e440bd8142212c00584a5010e021443a80c30fc502be00584a5010e021405788750fc602f4061c809100e225a05ec00b0942129413b80c2815f208c00584a5094202bc13b80bd01861f2a05ec00b094a12840578277010a0224089827f017a1d2437882dd0ffa030e19d84dd1212030c06ac7d1091502f600581131bbe12842f4865d01be470405e40c38112206496485a4817b242c489880d11da16341b740af815e1adc8cf8743017a04546aa40bd92be477443c40af810e02146e481ab0222257a050c0a1015e212c05e80c301aa1f8c06a808b11f603ec44b40db8956002a06ac0d512be022c43c80fb10c5035604580871b4a1d6c38287570e86377c32d85e905be045442c87d70f961e2c23787de8187030c48540cd8dfe2162061c0bd0fd221f447e92630e921bc416e889c817b1f4405e887d001623f425388df12160c0432d85e9010a022449484fb08d613a473b88ef0e061edc42c86a5116e0d041999041070627b4407811503b23fe205ec00b0fa2129c180865b0bd2021c0458085017a1d6c35e8705019a216406a80db11f639846e480c32082203206dc3010cb6002c25380bd0eb61c1442c80d50666021c06d89071c5e197a06dc4e308fa0c0432d800b094e02f43ad870510b2035419986bd0eae1d3c3a18087011602147308dc9075e036c42191bf11d616bc09940db8bd20e5c06d880302a611bc46d40dba09a224440a878b11e5033605e87570e9e1d0c43c886f10ea11f4271904d1d7e033443f40d5817a1d5c3a78743116222d4457847b09c6413475f88bb019b187442140bd810e022c6d2913311f502be0508087011624e4491890f08fa02bc51e87d1098205fc3ad8a690e0a2162057c93d1142243c2fc86490016021c045847d09d6130c18a87570fda1d0c3a784a70936) (q (ReplayFast.packedGroup 6 0xc6b38d9f1d1a041c035403f807e00f42a785eb0bd216041fc80110006359c71e8e5501ce352433c921d24b500fe01e80110b8a17042b4403d8bd217ac2bc802980063a7a008c0030bd617a400885791d3d00460018e9f0aca3a440088e3d0006359c01d8e9107fe01b4073854f002e103c74688bd0309005e0018e968023000c2f585e9002e0bdc008823f1d1a00d46cf82770089005e02d82f6800f2b2c55483bf1531000e01480030bd617a400b857d1b1603bc4a4867d00fa00741f980071dad005e00b8029000617142e085690ace362c077807d003a26a2014c003007e1a043228643007a00a4423403d802e000c01f868100de01b42f585e907a600f457181450952141c76e80f11d9900fe001886100de000c434806c807b000c2f484af1dc100a641d8456802f000c430400780da19142f586431b160fec76683d307ae1b24027845c8007000c00b80910052023460f80be8007000c01f80070bd600b606486de800f17ac32385e90c862aa45228acb156a2b4c04384790bfa09bc5158a990156001a001c003007e00f401685eb01c5000e01685c50b82034c001802d007e00f432285eb0c8e18ec2f4864300f6017c07682c302e22bfc23081a30135017e01e8003017201ec323803f0c760e14016854f00be34d41f68171028a17a457f8e231ada3a8c75280e91ae9017e2e285c106f605ba001c03f007a191450d803f06ee00f401681450006103420284091b0a3b2475e805f01ce20f494b809c800700b405881c9007e0ddc2a7803d028a03e407e814507f2191c31d841913da05740018d5b1c52219471640038fc2000c6be8dcd1be2399c75b82f30291000e07481170006398c6ba8d60822f35cc6ba8eb2800703a41578003024219e4395818507ce497c6bb40fd87f217a457f8d851c6639b475e8ed300be039c1578121022e1cac33c88ce81f300fc1bb803d028a00b40ac84151a1237dc7198e6d1d7a374c17980e9055e04e2058c02d0b8a170405880d3881a15ba058c5c50b8215bc01f803d005a051420483ed0efe02c205cc03f007a051401685eb0b8a170415b82c101c615bc1bd840d016101ee322863b0946034c28a403f80f60adc2f485eb0c8e190c01f8313000d027671981cf024501ee2f4802d0bd615e42e285c106f6232201ec6450c8e01ec0e585e9060e025404e803c80f7049432286470c7617a432180b9060e01ea05cc5e901f902766b68e230c8a191c31d8643025605340ef807b01f20272016ceb1005a17a4183403d9c46052c6b6402d807a00b42b38176807b00b401e836d0c8a286a01ec03d075e106c20b81651d6100f601e85eb075617bc30387930e821bf42e486470b8e0a3430b848f16d633c45ed8cdb02160454506826d0c121e544d78c1a807b17ac1d58aa2805b05141fc86450c8e18ec32185c71d623b84251840b0806058c0ae8e371b163b3405c8dfd007a20f40e6867f0d8a22cc1b589b9154e067c6b28e1708ce2474016412b825637a204dc5eb0bd208fc04d414b8c8a191c31d8643029a052c03d87a31bd105de2f483ea825735b40a58e22816317ac11f8eab1c9a39b46c280e706ee02c4056803b056204ac1a98ebc8223044433b40df8bce1cf2004c0090cba0d6c0d0866d00a6037a0adc33d07ae0f4c2668e44819b03340d84157952201b20a9c2930209050619d83bb0e5904fe4a7809482773b142de853880c7165c65e400989b6002403940038006018a09cc00311a904de0018a1c8257000c0ea412380060992090c0030f79045e001813e8207000c3c740fb910e29a2075c2bf056e05da071c579015e15ea06fc58f0012064206cc3270865035631286aa819b18640f940cb93e60f6a061c0d102d62e5a05ecc89177a26540688c7e815f129c00540a18aa21bbc356874d0e5e096a04ec0cb0249022e1fd806c81131ac419c8799098a1814152404b8672196c0448a1f208e09dc1b5838b214a0b0c0e6808b0d62486c7df8035009640040a385408117196c19c8089143e241404a408980160dac04481571cd2056c852900120fe1eac7af4089865618848f885d10b9e002c8fa865b067209dc1b59047071642941c281cd0142059c0458089013a1d9c13684c712b62772050c145129205847df8ea70a824002044c3390cb60e2c8fa87c106560222045ca2115ba04e2044c4ad0ef6131a043ca5d148a2b4c4eb8117155102163548a4480b32a842378c7e80630ce4090402389ba1974396825d01d500560558926800b192c22a87dd04d6071a001c003000a17d42f9889a800b000c3038793108a189c36b80038006207c0428089000a02bc35c4005817a021c04288371b92208a001c0150006021c0458085000a24a440e89071b4a1d6c35e8030800b00543f78015000a165c043808b124a130c48c40058ea6165c0028900802b005444480150142236405e8023127a06a435b89070e8604548e0891e8047008c00a88c7066a212c001810300b102f600187f48047000c31580230ff6179c5ca8858804700540438085120e008c38186bb00633724444402382a600562cb80a1002a000c04380850112205c46088d31bf61c0c35d87f114850056425800302060cd400a80230062165c499805989aa1f4478440318c4a016423780311009016623788f48063022c04481a90d721af438f80bc8047) (ReplayFast.packedGroup 6 0xcec31786350c6618b431b801700120054060829f00460e1c1c592a91b46280c32881c102be13fa011c0090c6a0cec00a82a50d620bd400ac009067600540118009000e02ac35882870b4a1ac402c866f0aae18b42a980252586476c25c8501028e13e2012c5530cde081c31680170c5e12c427f84b7042210ec34783ef0c460e340328509008e0ab40bd8a68804700243168017067606740a2801501560a1c01180250aa600cc2d28059096219bc25b868f07de019428482ad026d009619d8637004607040af81611d59008e19d8009002a02ac16085d30c6a001c011894906aa1d4431685d30b9618cc317923125760e140068165230e00a42b780e28047476c961862d00b2059c337830102a613f200ac6370c6a18bc4a087510385002631b833b00120bd400a86370c5a18bc19d8633070e0504145800707164adc02b80170b9618d4498815f038205cc3a886571132060c1f583790bb61e6a00ac01504a218dc31686330c5e0cec1c386b10281005617a86370676002614980bb0385001e26e800700e6163c00a802500de19741ad802324ae0bf40044015800e009c2c78041002a15cc03383ea802b001c26e8073004a0e84358829305e9001e01280070d6228a42d68926800f00dc0038041004a15b2003c015000e264c02cc62d097e0cfa003c03709ba016414c829500820054012877300d2249c51484cd012a00ac00388e880d3009401b8307008312840054037806e002c26e8025067624240368015008100de26e80250676242401b830709ba080412c829900b100de012801509ba0cec01b800b121201b4020c3d3005d00de00a80250676137432e8003020a0f4c0e1825d1452242404a858100d204f45784025828602c40528015006e00940344037814a02c400a83d30cba050c0a284dd0a0e09dc19d819d06d616048578ecf016e016436092870172249c7e380e10132010401b90c902fa3da205cc29921f50296058806d0cba13742c78073004e0d6c0378023014a25241d283d503b6194a058c4dd1435001e1148105000d02a62c884db00b10286886910b096e41e2017c659005e484425280a10c3204940388eae814319640179211094a02e2017c4a507f2143401780a913ba06c430986811822119c1d3843d0142032405c402f87f24d0c01780b08153186425283f90152033460883e3017d02a630886190a1a12941fc8659019a1a046088467074e096405482e301930cdc1198f1305c2070205cc12500e202e2061c15f244901c603888c4817f23fc04a40bd8b22046a05cc1291e2102c660880cc8007000c14e40a980061b2a050c0030fb500860018020813b000c1b7409b8006086a048c0030ab902360018ac6810f000c18b407b80061b6203ac0030f1501be001869680c7000c446405f8006350202dc00310d901660019180809f000c1d440458006193a01ec3c913ee044c4f1403984c22a8a016c4d7002d0096016836c800b000c00289e8802b000c26e865d0672164401e8015111a02ac41f80a90ea209044a04017808a29cc00b80250329005e0278a8f000600e400b8143004a196c0368abf00b20c5c3708b7517ca32e466d89ad0b120b4c7a48113025e02848b7405980b20cec0a184dd1212196c031817500be016a031c14309ba1644055815b08c1017e00184dd06ee4aa417a8373079e213202dc66d26ee084c282899280b30cec0a184dd1212196c05a802705ea05d41bb8213032d013e0278a8f0072005c00580250956196c19d8301026605b41a68175035e20fa027c003002e00e432d878b1922066c012cabf0c4a00e400b802500b6029c00580af0942013c02c8bd9195a239c5b34059809e01642cb8cfe80b3017c3a6874100b2498c28e405f89d2017c2cd8be7236232ea02fc5f700723b8c1ee89f100c5013e4d5846f1329009601c80250942002c02d40258006013c55f8039002e016c32d80af004a2d9c51e898d12be2d645838b27041a04bc23c8b33093a0c5c3a682a916990096001803900b602bc32d804f002e00945f18bd913122f340b58b97062e0e52012c03900b602bc0278abf155a17e416985e30c4a009417484ed0a3204bc931811308f2154439f86ad0dea19a40a7815122be0bfc291851f01ca0d4408140258bf2017c55089ab025e009202fca9f130e025202dc04514e5013e55f80450072310466d800b015e12844d68cfb19722dd44c38be4808b28ec52980df157d005e5298017157e037c51d403f877a01b200bc01714e500f600180f2802f005c01ccabd021a2afa00bc00b0072129400b806d157e189401e8045007e2a7c02780d10a6e26b2027c53717c901160058039094a2afc01e862517b232b447389a2807f002c01c84a5157e00f42f38625007e28145e6899b0dd645c201fc00300722afc00b806d01aa11e400584a5007a189432d80bd09b6163491380c31256255a01ec62513ca257c5ac845b16cd00e601c8017033500e651e8a1117c62a840658cd8802f002c25080af157e273400b8094806b00748c44029a3222b6a00bcaad1572044454f4003802e00a4001841510c100460b286b08007004400185eb0bd200f42a7803f1ace39d472a80e71e86487433c803507f2160474f4035800617ac6a48075245e38f401a8039028a1eec0938dbe807f00fc99a82171b02016c2f5823f04ee)))) (q (q (ReplayFast.packedGroup 6 0x2a8200cc0330006049433a8025047e09847f44017804a00fc18685b914dd003e01980090efa000c012800f13b22aac52f803f142d003e01980070c4a003c009c037155e224c550400f8066189400380090cea1df40018025024a0254007803f12a63ff429e89bd139e006c1e9400f8066025400181250666001c32d8a1f0e363f52004c033004a000c33a89d115460454566862511262ac2003c0110006206c012400581d6095a001c033000e0cec32d838b0006014c0028033067600dc4904005800600140ab4007806600140058019000e12ac019801f00320cec32d838b00120e140078287002606dc0dd816703ca246c19882e4801f00cc00f80050006006419d865b071600241c2802102160474007802b0512252c0d98017126e229200bc0330676196c1c580190512008c00f800500120e1415c800b01ee012c00b8611009e177403d402b806600140018019000e0cec32d83850682009415187dd02e6125407d400f80660cec32d83850032007c010811d000a000c004800f054600c43ee83d3014a0c9407b804b009e15ea007c0330032002c19d865b070a007c010811d001e05140028003071600240ce8289057a09a4015861100be023407b402b84ee15341e98421053500860e381bd02ce036407f401f80660cec32d838b00320b0c00283850016022409a894900fa00d40e3841d064e03fa00cc0330cb60cec1c2838b0572473400f8033000a000c00c83d30676196c1c58213070a479400580f7095645fc7898d78803f00cc002800300320f4c19d865b0716084c1c2803704c6108402440198066196c19d83850716000c00291e50032463401089431af2007c45c4021806600dc00f80330676196c0ba4019806619d4019833b0cb60e2c109800500c9005e07b80551c3a0112007c0330032196c19d8385023e283c0b340058066003c002833b015e3ea43be80410006196c1c2838b05720d040ce802506d64ddc10982c913860374076872d037a02740858f1313664ad46a380cf0ec61c940e986d5000202543a3802b0076256433c867f010606043628221013e408c73d9062801f00cc002833b0cb6002400780130e59003e01980af0676196c025857700161844004877d070a003c04a801703ca0082007c03300820274248800b015e0cec32d804b081e102413b8385033a4ad40dd805d012a00cc02084910016103c20a857706d61d1c474850901d2027c550898b0d8e0efc01e400580661df419d865b070a002c002862f014a0c94193800f009618442bb805901fe13cc023809a80b300cc005800f015e0cec32d838b009610241c281e11f521dfc0208005014a124431780030026071c2348f130155003e01980050082007a002c0330cb60cec1c293470715000e019865b06760e141c582b909be00bc00280af0efa029c8c5805903c20404109800313860254015800f01590166019833b0cb60e141c582b9005e1852002c03300b2001406d40598066196c19d802f07164ddc01b807505c9015660e80f6804700cc32d8022809308fc862909d025a443201ac9490b61001601984df067601640028054805f00cc32d800900c5006e019803709b600cc0928227017a019a00bc0330016196c47f8169012d0036019800b0c5e172c04c91f10602005c250849100920494006866f0e0e12e4017817903e9003601980490332172c8f883010c6e18d4092800b002e174c20886b10a8a11846da800d2456474c90b82850035003601980990c72196c0068387006a02aa024c0330b9647c418086370c72072c0198637002e18e42e591f10602024c04c800b0942124432d866f0a0201242a9814709723c4c02d800d257213fa02dc0990c7218dc31a8c150156035c23180b300b5005e01985cb23e20c0431c862f087a00cc32d801680cf01c425c406587ea03da02cc90904b1012602484e713690126275804880af16cc568404f8066180402780b10121012627289a4808f04240584045814202e436a403d8e1202fa019c0470b2e0192014cf0300da3ffa008c011006600dc0148066806f12940054033802201c2017c03d0129005e3cc83ad0101004632e84dd0a2e042c49380110cba03b410580c7018a137419d808f0381004608584dd06760704008804502e6001c76a873309c200cc017801704a6015a017c0470c4e0d041a4802f00b22e546024033808e00dc1a4803304be016201bc0470b0a161c39984e1002e01a4017804900de00da022c33b124e137432e85110082242402282590025011602084dd06760bc4288890903820404064401182160bc426e833b0382249c1a787210022011428880c98c3204fa022c33b021613740e080070cba0cec1c3821302e60114023802f00660c7402c404583c6350c0524013871601140768299002503060f78562817f0fe423a40bb87f20f9a036c3fd00d902e6200806c816f0f8403640b189661212055c4b30875005e27b8016814b063c00b409d89b2005a04cc62d002d021609288f880e704940388ffc80df0b4c240402980520212024c029009101a6014827a80cf00a44eb406580522b5a02cc02914d9015e0148aa8808f00a4569403780522ff42cb8c00806700a4213402f878200a64c08fcc804b0ec45234023813a005a002c00b00da192c324863502860014484802e802b0ee40364009800e) (ReplayFast.packedGroup 4 0x4403880050006009432d8075005e29940048254802300cc0028001149e0c0404a80031542009432d8edb14ca1c6c06089c900ea003e2378a8a800700cc0018041000a065454540038066004400580010c32001400680250cb6000c3d983330bc203d2001c0330016000430c800d0152000a004c0390049000e0198001047e00440028301004a02545128aa30462000a002c025000a00240898006801316dc2da91490049001e019800106020252002c03300020c04012800f02260252001c0330082002c00086191fde05540618af88003000c0038071000e000c09290010066001c00480050002000c092800b082a10242078f031ffe01cc1c7806b0cf2483c2ad80ba8013004c0038003024a0024012801720023c0c00c8fff005202dc0c940058012001200cc04301723ff2009c0131539005e497808100fe3ff4063801d01160fc47ff40138006001c0388085001f04ec0124007806602bc01b800703362aba003c033015e066c0198013006e0094003800e802700cc01b8a55006629440578009000600945278a5f14b2270403084e9016e1f246ff400f9fba2a82004c0330efa066c0198007001e2374009803300060094007877d000e00240ca8019007e005c29e89bd139e006c4e3401980661df40038003032a002454580190036)) (q (ReplayFast.packedGroup 3 0xc562800713b2137c00240078002001c0018ac5148e29e40f88ab7237a37fa003cab700062b14271802d000b11bc54d4003930200cc0018a9b000a2b3400383c315a201e45554007955600145668003153601345238ad50a42297c1698ab70bfe0c12002c033000a196403b8056800b00cc0018a9b13022aac55b84a1002a028a001ca4714be2aac0018033148e179c32c8005010e1b8456640058002297c53c880b14dd000e4ec811507b61bbc39791c1156d000601980050002002c30c800d000e002432d833b016a2a2c00181a4800f001c0028003004a293c4e480511539002600280031542003c01980010602) (q (ReplayFast.packedGroup 2 0x11e40018119012a26040198acd1da2415c01f8a9b094e0014523813114bd0016000823f015a0b1c8614003800200cc23c89d90006291c0028a9b0b1a009c1638119012a001c76883af072e015a003c62911ba3a2474c8337014a36f2002c9810066291c08c809508f23b441d78015094e15245ad8a5e8007) (ReplayFast.packedGroup 1 0x8780250006037c2cb800114ed000e5558ab7148e000c08a8fdd14bd000e55b89d9148e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34230 : (runProg 6 (evenMask 217) (s34230,get4 s34230 0) p34230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u104 := (R u40 Z2030 40)
  have u119 := (R u55 Z2825 55)
  have u54 := (R u56 (R u55 (R u40 Z2881 40) 55) 56)
  have u52 := (R u56 (R u55 (R u40 Z2884 40) 55) 56)
  have u24 := (R u56 (R u55 (R u40 Z2888 40) 55) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4070,(R (R Z7135 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z784,(R Z5008 u117 117),Z784,Z784⟩,⟨(R u40 Z1831 40),(R (R Z5508 u91 91) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z3046 121),Z6240,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4298 u90 90) u117 117),Z7363,(R Z192 u84 84)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5131 u20 20) u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5712 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z6472,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4575 u106 106) u117 117),(R (R (R Z7728 u24 24) u44 44) u52 52),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5276 u106 106) u127 127),Z1439,Z1439⟩,⟨(R Z2451 u127 127),Z5821,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3594,(R Z6737 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z621,(R Z4785 u90 90),Z621,Z621⟩,⟨(R Z1653 u80 80),(R Z5401 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6004,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,Z6888,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7189 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5053 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5561,Z1876,Z1876⟩,⟨Z3123,(R (R Z6308 u24 24) u80 80),Z3123,Z3123⟩⟩,⟨⟨Z287,(R Z4343 u91 91),(R (R (R Z7449 u28 28) u44 44) u80 80),Z287⟩,⟨Z1126,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1126,Z1126⟩,⟨Z2285,(R Z5742 u127 127),Z2285,Z2285⟩,⟨Z3422,(R Z6536 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z487 u90 90),Z4622,(R (R Z7792 u44 44) u52 52),(R Z487 u90 90)⟩,⟨Z1481,(R (R Z5315 u90 90) u91 91),Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z5852 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z6764 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z654,(R (R Z4867 u106 106) u127 127),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5431 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 Z2836 55),(R Z6060 u24 24),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨Z3873,(R Z6928 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4170 u20 20) u84 84),(R Z7250 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1925 40),Z5626,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3203 126),(R Z6362 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4407 u117 117),(R (R Z7512 u24 24) u28 28),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5172 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2320 u46 46),(R (R Z5767 u106 106) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3470,Z6592,Z3470,Z3470⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4686,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1553,(R Z5356 u90 90),Z1553,Z1553⟩,⟨Z2598,(R Z5910 u24 24),Z2598,Z2598⟩,⟨Z3708,(R Z6816 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1730,(R Z5458 u91 91),Z1730,Z1730⟩,⟨(R u121 Z2949 121),(R Z6128 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3931,Z7002,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4254 u90 90) u91 91),(R Z7295 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R (R Z5103 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1976 u104 104),(R Z5666 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3317,Z6416,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4486,Z7605,(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R Z5207 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z5794 u107 107),Z2401,Z2401⟩,⟨Z3530,(R (R Z6694 u44 44) u52 52),Z3530,Z3530⟩⟩,⟨⟨Z587,(R (R (R Z4753 u20 20) u84 84) u91 91),Z587,Z587⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2647,Z5978,Z2647,Z2647⟩,⟨Z3754,Z6849,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z745 71),(R Z4933 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6180,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4010 u106 106),(R (R Z7072 u28 28) u80 80),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4083 u106 106),(R Z7150 u52 52),(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R (R Z5020 u106 106) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1852,Z5519,Z1852,Z1852⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6256 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4311 u90 90) u127 127),Z7380,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5717 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3375,(R (R Z6495 u24 24) u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u107 107),(R Z7741 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5284 u107 107) u127 127),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u40 Z2463 40),(R Z5828 u117 117),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3610,Z6741,Z3610,Z3610⟩⟩,⟨⟨Z629,(R Z4805 u91 91),Z629,Z629⟩,⟨(R Z1657 u80 80),(R (R Z5411 u90 90) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2738,Z6020,Z2738,Z2738⟩,⟨Z3835,Z6892,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4135 u20 20) u84 84),(R Z7199 u80 80),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5066 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1894 u39 39),(R Z5577 u117 117),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6318 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z292,(R (R Z4367 u91 91) u127 127),(R (R Z7457 u44 44) u80 80),Z292⟩,⟨(R u7 Z1141 7),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5749 u117 117) u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3428,(R Z6548 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4647 u127 127),(R Z7801 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5320 u90 90) u91 91),Z1490,Z1490⟩,⟨(R u57 Z2525 57),(R Z5862 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3649,(R (R Z6783 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4875 u107 107) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5441 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2935 57),Z6074,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3877,(R (R Z6942 u44 44) u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u20 20) u84 84),Z7258,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5634 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3207 126),Z6376,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4430 u106 106),(R Z7544 u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2336,(R (R Z5775 u106 106) u117 117),Z2336,Z2336⟩,⟨Z3488,(R Z6614 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z548,(R Z4707 u127 127),Z548,Z548⟩,⟨Z1558,(R (R Z5363 u90 90) u106 106),Z1558,Z1558⟩,⟨Z2610,Z5942,Z2610,Z2610⟩,⟨Z3715,(R Z6831 u24 24),Z3715,Z3715⟩⟩,⟨⟨Z705,(R (R (R Z4911 u20 20) u84 84) u106 106),Z705,Z705⟩,⟨Z1741,(R (R Z5463 u91 91) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2953 121),Z6136,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3974,(R Z7018 u44 44),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4262 u90 90),Z7313,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5108 u20 20) u84 84),Z1054,Z1054⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5683 u117 117),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3321,Z6424,Z3321,Z3321⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4510 u127 127),(R Z7627 u44 44),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1312 u28 28),(R (R Z5221 u91 91) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2407,(R (R Z5798 u107 107) u117 117),Z2407,Z2407⟩,⟨Z3564,Z6715,Z3564,Z3564⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4757 u20 20) u84 84),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5383 u90 90) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2661 u119 119),(R Z5988 u24 24),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3760,(R Z6861 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4951 u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u39 39),(R (R Z5484 u91 91) u117 117),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6194 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4019,(R Z7085 u28 28),Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4094,(R Z7156 u52 52),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),Z5029,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1859,Z5534,Z1859,Z1859⟩,⟨Z3105,Z6268,Z3105,Z3105⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4321 u91 91),(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R (R Z5141 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2200,Z5725,Z2200,Z2200⟩,⟨Z3384,(R Z6506 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z453,(R Z4598 u107 107),(R Z7748 u28 28),Z453⟩,⟨Z1459,Z5293,Z1459,Z1459⟩,⟨(R Z2501 u104 104),(R Z5837 u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3617,(R Z6746 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z644,(R Z4845 u117 117),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5418 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2818 126),Z6032,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z6897 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4146 u20 20) u84 84),(R Z7213 u52 52),(R u65 Z33 65)⟩,⟨Z882,(R (R (R Z5074 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨Z1899,(R Z5597 u127 127),Z1899,Z1899⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6328 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z296,(R Z4383 u106 106),(R (R Z7470 u44 44) u80 80),Z296⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2293 u107 107),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3443,(R (R Z6562 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z512,(R Z4658 u117 117),Z512,Z512⟩,⟨Z1498,(R (R Z5330 u90 90) u106 106),Z1498,Z1498⟩,⟨(R u121 Z2548 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R (R Z6791 u52 52) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z684,(R Z4882 u127 127),Z684,Z684⟩,⟨Z1713,(R Z5446 u91 91),Z1713,Z1713⟩,⟨(R u57 Z2941 57),Z6092,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,Z6973,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),(R Z7270 u52 52),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1960,(R Z5648 u117 117),Z1960,Z1960⟩,⟨(R u55 Z3228 55),Z6392,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,(R Z7581 u24 24),(R u71 Z328 71)⟩,⟨Z1235,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1235,Z1235⟩,⟨Z2345,(R (R Z5782 u106 106) u127 127),Z2345,Z2345⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4733 u20 20) u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1571,(R Z5367 u90 90),Z1571,Z1571⟩,⟨(R u55 Z2625 55),Z5959,(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3722,(R (R Z6837 u24 24) u52 52),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4915 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5467 u91 91) u106 106),Z1757,Z1757⟩,⟨(R u121 Z2957 121),Z6148,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3986 u90 90),(R Z7031 u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4271 u90 90),Z7329,(R Z162 u20 20)⟩,⟨(R Z1073 u117 117),(R (R Z5115 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5696,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3331,Z6440,Z3331,Z3331⟩⟩,⟨⟨Z387,Z4527,Z7667,Z387⟩,⟨Z1355,(R Z5249 u107 107),Z1355,Z1355⟩,⟨(R Z2425 u39 39),(R (R Z5806 u107 107) u127 127),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3570,(R Z6721 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4761 u20 20) u84 84),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z5992 u28 28),Z2694,Z2694⟩,⟨Z3776,(R Z6867 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z774,(R (R Z4962 u91 91) u117 117),Z774,Z774⟩,⟨Z1814,(R Z5492 u91 91),Z1814,Z1814⟩,⟨(R u57 Z3020 57),Z6206,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4042,(R Z7097 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,Z7175,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5043 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u104 104),(R (R Z5550 u106 106) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3117,(R Z6288 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z268,(R (R Z4334 u91 91) u107 107),(R (R Z7437 u24 24) u80 80),Z268⟩,⟨Z1118,(R (R Z5146 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2209,(R Z5731 u127 127),Z2209,Z2209⟩,⟨Z3390,(R (R Z6519 u24 24) u44 44),Z3390,Z3390⟩⟩,⟨⟨Z461,(R (R Z4607 u107 107) u117 117),(R (R (R Z7764 u28 28) u44 44) u52 52),Z461⟩,⟨(R Z1470 u30 30),(R Z5302 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5843 u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3632,Z6756,Z3632,Z3632⟩⟩,⟨⟨Z650,(R Z4858 u127 127),Z650,Z650⟩,⟨(R u1 Z1677 1),(R Z5426 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u55 Z2829 55) 56),Z6048,(R u56 (R u55 Z2829 55) 56),(R u56 (R u55 Z2829 55) 56)⟩,⟨Z3863,(R Z6913 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7241 u24 24),(R u1 Z37 1)⟩,⟨Z897,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z897,Z897⟩,⟨(R Z1921 u117 117),(R (R Z5613 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3199 126),Z6352,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4394,(R (R Z7483 u44 44) u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5165 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,(R Z5762 u106 106),Z2313,Z2313⟩,⟨Z3455,Z6576,Z3455,Z3455⟩⟩,⟨⟨Z519,Z4667,Z519,Z519⟩,⟨(R u126 Z1541 126),(R Z5352 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5894 u80 80),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3691,(R Z6808 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z695,(R (R Z4900 u117 117) u127 127),Z695,Z695⟩,⟨Z1723,(R (R Z5453 u91 91) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2945 57),Z6116,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3886,(R Z6992 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4218 u107 107),(R Z7279 u44 44),(R u65 Z70 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1972 u104 104),Z5656,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3302 126),(R Z6409 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4467 u127 127),(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R Z5198 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),(R Z5789 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,(R Z6660 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z580,Z4749,Z580,Z580⟩,⟨Z1579,(R (R Z5374 u90 90) u106 106),Z1579,Z1579⟩,⟨(R u55 Z2631 55),Z5968,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3739,(R Z6842 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),(R (R Z5473 u91 91) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2961 121),(R Z6162 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3998,(R Z7049 u44 44),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4279 u90 90) u107 107),(R Z7354 u28 28),(R Z188 u84 84)⟩,⟨Z1082,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z6456 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4554 u106 106) u107 107),(R (R Z7701 u24 24) u44 44),(R u65 Z415 65)⟩,⟨Z1361,Z5266,Z1361,Z1361⟩,⟨Z2431,(R (R Z5816 u107 107) u127 127),Z2431,Z2431⟩,⟨Z3579,Z6732,Z3579,Z3579⟩⟩,⟨⟨Z609,(R (R Z4766 u20 20) u84 84),Z609,Z609⟩,⟨Z1639,(R Z5395 u90 90),Z1639,Z1639⟩,⟨(R (R Z2714 u84 84) u120 120),Z6000,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,Z6884,Z3783,Z3783⟩⟩,⟨⟨Z780,Z4971,Z780,Z780⟩,⟨Z1818,(R (R Z5499 u91 91) u117 117),Z1818,Z1818⟩,⟨(R u57 Z3031 57),(R Z6220 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4058 u90 90),Z7115,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4075,Z7138,(R u1 Z5 1)⟩,⟨Z811,(R Z5011 u127 127),Z811,Z811⟩,⟨Z1846,Z5509,Z1846,Z1846⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6244,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4300 u90 90) u117 117),Z7370,(R Z193 u84 84)⟩,⟨Z1103,(R (R Z5132 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5713 u106 106) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z6480 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R Z4582 u106 106),(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5277 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5822 u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3595,(R Z6738 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z623,(R (R Z4795 u90 90) u117 117),Z623,Z623⟩,⟨Z1654,(R (R Z5402 u90 90) u127 127),Z1654,Z1654⟩,⟨(R u55 Z2731 55),Z6008,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3824,Z6889,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7192 u28 28) u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5562 u117 117),Z1879,Z1879⟩,⟨Z3124,(R (R Z6310 u28 28) u80 80),Z3124,Z3124⟩⟩,⟨⟨Z288,(R (R Z4354 u91 91) u117 117),(R (R Z7450 u28 28) u80 80),Z288⟩,⟨Z1127,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1127,Z1127⟩,⟨Z2286,Z5745,Z2286,Z2286⟩,⟨Z3424,(R Z6538 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z488 u106 106),Z4623,Z7797,(R Z488 u106 106)⟩,⟨Z1484,(R (R Z5316 u90 90) u91 91),Z1484,Z1484⟩,⟨(R u57 Z2516 57),(R Z5856 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,(R Z6769 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z657,(R Z4868 u107 107),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5432 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2838 55),(R Z6064 u28 28),(R u55 Z2838 55),(R u55 Z2838 55)⟩,⟨Z3874,Z6929,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4171 u20 20) u84 84),(R (R Z7253 u28 28) u44 44),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1928 40),(R Z5628 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3204 126),(R Z6364 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4408 u117 117),(R (R Z7518 u24 24) u44 44),(R u71 Z320 71)⟩,⟨Z1222,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1222,Z1222⟩,⟨Z2321,(R (R Z5770 u106 106) u117 117),Z2321,Z2321⟩,⟨Z3471,(R Z6596 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4689 u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1554,(R (R Z5359 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2602,Z5918,Z2602,Z2602⟩,⟨Z3710,(R Z6819 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4908 u20 20) u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1732,(R Z5459 u91 91),Z1732,Z1732⟩,⟨(R u121 Z2950 121),(R Z6130 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3939 u107 107),Z7003,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4255 u90 90) u91 91),(R (R Z7297 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R Z5104 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z5668 u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z6418,Z3318,Z3318⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4487,(R Z7614 u44 44),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5210 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2402,(R (R Z5795 u107 107) u127 127),Z2402,Z2402⟩,⟨Z3531,(R Z6702 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z588,(R (R Z4754 u20 20) u84 84),Z588,Z588⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5380 u90 90) u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2648,Z5980,Z2648,Z2648⟩,⟨Z3756,(R Z6852 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),(R Z4938 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z5481 u91 91),Z1779,Z1779⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6184,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4011 u106 106),(R Z7075 u80 80),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4086 u107 107),Z7152,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5022 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z5520 u127 127),Z1853,Z1853⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6260,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4315 u91 91),(R (R Z7401 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5719 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3376,(R Z6500 u24 24),Z3376,Z3376⟩⟩,⟨⟨Z440,(R Z4591 u107 107),(R Z7742 u28 28),Z440⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5288 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5831 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z6742,Z3613,Z3613⟩⟩,⟨⟨Z631,(R (R Z4812 u91 91) u127 127),Z631,Z631⟩,⟨(R Z1658 u80 80),(R (R Z5413 u90 90) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2744 u54 54),(R Z6022 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3837,Z6893,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4138 u20 20) u84 84),(R (R Z7200 u52 52) u80 80),(R u65 Z30 65)⟩,⟨Z869,(R (R Z5071 u20 20) u84 84),Z869,Z869⟩,⟨(R Z1895 u39 39),(R Z5580 u127 127),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6320 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z293,Z4370,(R Z7461 u80 80),Z293⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5752 u127 127),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3430,(R (R Z6554 u28 28) u44 44),Z3430,Z3430⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4650,(R (R Z7813 u44 44) u52 52),(R (R Z492 u90 90) u106 106)⟩,⟨Z1495,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1495,Z1495⟩,⟨(R u121 Z2535 121),(R Z5864 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z6785 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4876,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5442 u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2938 57),Z6076,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,(R Z6961 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4183 u20 20) u84 84),(R Z7261 u44 44),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,(R Z5639 u117 117),Z1955,Z1955⟩,⟨(R u126 Z3208 126),Z6380,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),(R Z7561 u44 44),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z5181 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2339,(R Z5777 u106 106),Z2339,Z2339⟩,⟨Z3489,Z6620,Z3489,Z3489⟩⟩,⟨⟨Z551,(R (R Z4718 u117 117) u127 127),Z551,Z551⟩,⟨Z1560,(R (R Z5364 u90 90) u107 107),Z1560,Z1560⟩,⟨Z2611,Z5956,Z2611,Z2611⟩,⟨Z3716,(R Z6832 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1744,Z1744⟩,⟨(R u121 Z2954 121),Z6140,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3975,Z7019,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),(R Z7321 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1060,Z1060⟩,⟨(R u40 Z2041 40),Z5685,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3322,Z6428,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z4511 u127 127),(R Z7636 u24 24),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5231 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,(R Z5800 u107 107),Z2413,Z2413⟩,⟨Z3566,(R Z6716 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1606,(R (R Z5384 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2663,(R Z5989 u28 28),Z2663,Z2663⟩,⟨Z3762,Z6863,Z3762,Z3762⟩⟩,⟨⟨(R Z754 u80 80),(R Z4952 u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1791 u39 39),(R Z5486 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6196 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4022,Z7088,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4095,(R Z7159 u44 44),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z5031,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨Z3107,Z6272,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4323 u91 91),(R Z7416 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5142 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2204,Z5727,Z2204,Z2204⟩,⟨Z3385,(R Z6508 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z456,(R Z4599 u107 107),(R (R Z7750 u28 28) u44 44),Z456⟩,⟨Z1461,(R Z5294 u117 117),Z1461,Z1461⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5839 u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3618,(R Z6749 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z646,(R Z4849 u106 106),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5419 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6036,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3859,Z6898,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4147 u20 20) u84 84),(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨Z883,(R (R (R Z5076 u20 20) u84 84) u90 90),Z883,Z883⟩,⟨Z1902,(R Z5604 u117 117),Z1902,Z1902⟩,⟨(R u126 Z3195 126),(R (R Z6334 u44 44) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z297,(R Z4386 u107 107),(R Z7471 u80 80),Z297⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2295,(R (R Z5759 u106 106) u107 107),Z2295,Z2295⟩,⟨Z3445,Z6570,Z3445,Z3445⟩⟩,⟨⟨Z514,(R Z4659 u117 117),Z514,Z514⟩,⟨(R u126 Z1530 126),(R Z5332 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2556 u117 117),Z5878,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z6796 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z685,(R Z4885 u117 117),Z685,Z685⟩,⟨Z1714,(R Z5447 u91 91),Z1714,Z1714⟩,⟨(R u57 Z2942 57),Z6104,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,Z6976,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4195 u91 91),(R Z7274 u44 44),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R (R Z5649 u117 117) u127 127),Z1968,Z1968⟩,⟨(R u55 Z3229 55),Z6404,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4455 u117 117),(R Z7588 u28 28),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R (R Z5784 u106 106) u117 117),Z2346,Z2346⟩,⟨Z3501,(R Z6638 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z574,Z4734,Z574,Z574⟩,⟨Z1572,(R (R Z5369 u90 90) u117 117),Z1572,Z1572⟩,⟨(R u55 Z2626 55),Z5960,(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3733,(R Z6839 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4916 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u106 106),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2958 121),(R Z6154 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3990 u91 91),(R (R Z7032 u44 44) u52 52),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4274 u90 90) u106 106),Z7336,Z163⟩,⟨(R Z1074 u117 117),(R (R Z5119 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5698 u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3333,(R Z6444 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R (R Z7688 u24 24) u28 28),(R u1 Z389 1)⟩,⟨Z1358,(R Z5254 u117 117),Z1358,Z1358⟩,⟨(R Z2426 u39 39),(R (R Z5810 u107 107) u127 127),(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3572,Z6723,Z3572,Z3572⟩⟩,⟨⟨Z599,(R (R Z4762 u20 20) u84 84),Z599,Z599⟩,⟨Z1633,(R Z5390 u90 90),Z1633,Z1633⟩,⟨Z2695,Z5994,Z2695,Z2695⟩,⟨Z3778,(R Z6870 u44 44),Z3778,Z3778⟩⟩,⟨⟨Z775,(R (R Z4965 u91 91) u127 127),Z775,Z775⟩,⟨(R Z1815 u107 107),(R (R Z5493 u91 91) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3021 57),Z6208,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4046 u127 127),Z7100,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u127 127),(R Z7178 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5047 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u104 104),(R Z5553 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3118,(R Z6296 u80 80),Z3118,Z3118⟩⟩,⟨⟨Z269,(R (R Z4335 u91 91) u107 107),(R (R Z7444 u28 28) u80 80),Z269⟩,⟨Z1119,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1119,Z1119⟩,⟨(R Z2210 u44 44),(R Z5734 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3412,(R (R Z6520 u24 24) u44 44),Z3412,Z3412⟩⟩,⟨⟨Z462,(R Z4614 u107 107),(R (R Z7766 u28 28) u52 52),Z462⟩,⟨(R Z1471 u30 30),(R Z5308 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5846 u127 127),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3633,Z6757,Z3633,Z3633⟩⟩,⟨⟨Z651,(R Z4860 u106 106),Z651,Z651⟩,⟨(R u1 Z1678 1),(R (R Z5427 u91 91) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6052,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩,⟨Z3864,Z6923,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4158 u20 20) u84 84),(R (R Z7244 u24 24) u44 44),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5080 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R Z1922 u117 117),(R Z5615 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3200 126),Z6356,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R (R (R Z7484 u44 44) u52 52) u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2316 u46 46),(R Z5763 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3456,Z6580,Z3456,Z3456⟩⟩,⟨⟨(R Z540 u91 91),(R Z4670 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1542 126),(R (R Z5353 u90 90) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2585 u54 54),Z5898,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3692,Z6811,Z3692,Z3692⟩⟩,⟨⟨Z696,(R Z4903 u127 127),Z696,Z696⟩,⟨Z1724,(R (R Z5454 u91 91) u106 106),Z1724,Z1724⟩,⟨(R u57 Z2946 57),Z6120,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3895,(R Z6994 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4219 u107 107),(R Z7287 u44 44),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5661,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3303 126),(R Z6410 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4471,(R (R Z7593 u28 28) u44 44),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2388 126),(R Z5790 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z6664,Z3519,Z3519⟩⟩,⟨⟨Z581,(R Z4750 u127 127),Z581,Z581⟩,⟨Z1581,(R (R Z5375 u90 90) u106 106),Z1581,Z1581⟩,⟨(R u55 Z2632 55),(R Z5970 u80 80),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3741,(R (R Z6844 u28 28) u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z723 7),(R Z4921 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u106 106),(R (R Z5475 u91 91) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2962 121),(R Z6164 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4002,(R Z7051 u52 52),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z189,(R Z4282 u90 90),(R Z7355 u28 28),Z189⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5127 u20 20) u84 84),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5707 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6460,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4555 u106 106) u107 107),(R (R Z7710 u24 24) u52 52),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5267 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5817,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3589,(R Z6733 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z615,(R (R (R Z4767 u20 20) u84 84) u127 127),Z615,Z615⟩,⟨Z1641,(R (R Z5396 u90 90) u127 127),Z1641,Z1641⟩,⟨(R (R Z2715 u84 84) u120 120),Z6001,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3803,Z6885,Z3803,Z3803⟩⟩,⟨⟨Z781,(R Z4975 u117 117),Z781,Z781⟩,⟨(R u40 Z1819 40),(R (R Z5502 u91 91) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z3032 57),Z6224,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4059 u90 90),(R Z7121 u24 24),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,Z7145,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5013 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,Z5513,Z1847,Z1847⟩,⟨Z3071,Z6248,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4309 u90 90) u127 127),Z7377,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1104,Z1104⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5715 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4586 u106 106) u127 127),(R Z7738 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5281 u107 107) u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5824 u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,Z6739,Z3596,Z3596⟩⟩,⟨⟨Z625,(R Z4797 u90 90),Z625,Z625⟩,⟨(R Z1655 u80 80),(R (R Z5404 u90 90) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u55 Z2732 55),(R Z6014 u44 44),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3830,(R Z6890 u24 24),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7195 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5565 u127 127),Z1888,Z1888⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z290,(R Z4362 u91 91),(R (R (R Z7451 u28 28) u52 52) u80 80),Z290⟩,⟨Z1128,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1128,Z1128⟩,⟨Z2287,(R Z5746 u127 127),Z2287,Z2287⟩,⟨Z3425,(R Z6542 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4635 u117 117),(R Z7799 u44 44),(R (R Z489 u90 90) u106 106)⟩,⟨Z1485,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z5858 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z6772,Z3645,Z3645⟩⟩,⟨⟨Z663,(R Z4869 u107 107),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5435 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2840 55),Z6068,(R u55 Z2840 55),(R u55 Z2840 55)⟩,⟨Z3875,(R (R Z6936 u28 28) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7254 u28 28),(R u1 Z44 1)⟩,⟨Z917,(R (R (R Z5086 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨Z1931,Z5630,Z1931,Z1931⟩,⟨(R u126 Z3205 126),Z6368,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4418 u127 127),(R Z7523 u28 28),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2325,(R Z5772 u106 106),Z2325,Z2325⟩,⟨Z3472,Z6602,Z3472,Z3472⟩⟩,⟨⟨Z546,(R Z4691 u127 127),Z546,Z546⟩,⟨Z1555,(R Z5361 u90 90),Z1555,Z1555⟩,⟨Z2607,Z5926,Z2607,Z2607⟩,⟨Z3712,(R Z6825 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z703,(R (R Z4909 u20 20) u84 84),Z703,Z703⟩,⟨Z1734,(R (R Z5460 u91 91) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2951 121),(R Z6131 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3947,Z7009,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4258 u90 90),(R Z7300 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z5670 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z6420,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),Z4505,Z7615,(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5213 u91 91) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2404,(R Z5796 u107 107),Z2404,Z2404⟩,⟨Z3534,Z6713,Z3534,Z3534⟩⟩,⟨⟨Z592,(R (R Z4755 u20 20) u84 84),Z592,Z592⟩,⟨(R Z1603 u127 127),(R (R (R Z5381 u90 90) u106 106) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2649,Z5984,Z2649,Z2649⟩,⟨Z3757,Z6856,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z748 71),(R Z4944 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u39 39),(R Z5482 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6188,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4014 u107 107),(R (R Z7078 u44 44) u80 80),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u107 107),(R Z7154 u44 44),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5023 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6264,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4318 u91 91),(R Z7404 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1110,Z1110⟩,⟨(R Z2161 u46 46),(R Z5723 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3380,(R Z6502 u24 24),Z3380,Z3380⟩⟩,⟨⟨Z450,(R Z4594 u107 107),(R Z7745 u28 28),Z450⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨Z2481,(R Z5833 u117 117),Z2481,Z2481⟩,⟨Z3615,(R Z6744 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z632,(R Z4816 u106 106),Z632,Z632⟩,⟨Z1659,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2815 126),(R Z6024 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,Z6894,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4142 u20 20) u84 84),(R Z7205 u28 28),(R u65 Z31 65)⟩,⟨Z873,(R (R (R Z5072 u20 20) u84 84) u127 127),Z873,Z873⟩,⟨(R Z1897 u39 39),(R (R Z5583 u117 117) u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6322 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z294,Z4371,(R (R Z7464 u44 44) u80 80),Z294⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5753 u106 106) u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3433,(R (R Z6556 u28 28) u44 44),Z3433,Z3433⟩⟩,⟨⟨Z493,Z4651,(R Z7827 u44 44),Z493⟩,⟨Z1496,(R (R Z5325 u90 90) u91 91),Z1496,Z1496⟩,⟨(R u121 Z2541 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z6786 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4877,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5443 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6080,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,Z6962,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7265,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1956,(R Z5642 u127 127),Z1956,Z1956⟩,⟨(R u126 Z3209 126),(R Z6386 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4435 u107 107),(R Z7568 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2342,(R (R Z5778 u106 106) u127 127),Z2342,Z2342⟩,⟨Z3491,(R Z6622 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z557,(R (R Z4719 u117 117) u127 127),Z557,Z557⟩,⟨Z1566,(R Z5365 u90 90),Z1566,Z1566⟩,⟨Z2612,Z5957,Z2612,Z2612⟩,⟨Z3718,(R Z6833 u24 24),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4913 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R (R Z5465 u91 91) u106 106),Z1750,Z1750⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7020 u52 52),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4266 u90 90),(R Z7322 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5113 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5686 u127 127),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3326,(R Z6434 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R Z4519 u107 107),Z7654,(R u71 Z363 71)⟩,⟨Z1352,(R Z5234 u127 127),Z1352,Z1352⟩,⟨Z2420,(R (R Z5801 u107 107) u127 127),Z2420,Z2420⟩,⟨Z3568,Z6718,Z3568,Z3568⟩⟩,⟨⟨Z596,(R (R (R Z4759 u20 20) u84 84) u107 107),Z596,Z596⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u119 119),(R Z5990 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3763,(R Z6865 u44 44),Z3763,Z3763⟩⟩,⟨⟨Z770,(R Z4953 u91 91),Z770,Z770⟩,⟨Z1797,(R (R Z5487 u91 91) u127 127),Z1797,Z1797⟩,⟨Z3018,Z6200,Z3018,Z3018⟩,⟨Z4023,(R Z7091 u44 44),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R Z7167 u44 44),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5035 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1864,(R Z5538 u117 117),Z1864,Z1864⟩,⟨Z3114,Z6284,Z3114,Z3114⟩⟩,⟨⟨Z247,(R (R Z4330 u91 91) u106 106),(R Z7420 u80 80),Z247⟩,⟨Z1115,(R (R Z5143 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2206,(R Z5728 u117 117),Z2206,Z2206⟩,⟨Z3386,(R Z6512 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4603 u107 107),(R (R Z7752 u28 28) u52 52),Z459⟩,⟨Z1464,Z5296,Z1464,Z1464⟩,⟨(R Z2503 u80 80),Z5841,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3619,(R Z6753 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z647,Z4851,Z647,Z647⟩,⟨(R u1 Z1674 1),(R Z5420 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 (R u55 Z2826 55) 56),Z6040,(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩,⟨Z3860,(R Z6899 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4150 u20 20) u84 84) u106 106),Z7224,Z35⟩,⟨(R Z885 u20 20),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R Z5607 u127 127),Z1919,Z1919⟩,⟨(R u126 Z3197 126),(R Z6340 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z298,(R Z4387 u107 107),(R (R Z7472 u52 52) u80 80),Z298⟩,⟨(R u71 Z1158 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2308,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2308,Z2308⟩,⟨Z3446,Z6572,Z3446,Z3446⟩⟩,⟨⟨Z515,Z4665,Z515,Z515⟩,⟨(R u126 Z1535 126),(R Z5341 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z5886,Z2560,Z2560⟩,⟨Z3689,(R Z6804 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z686,(R Z4888 u127 127),Z686,Z686⟩,⟨Z1717,(R (R Z5450 u91 91) u117 117),Z1717,Z1717⟩,⟨(R u57 Z2943 57),Z6108,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3883,Z6979,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,Z7275,(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1969,(R Z5652 u127 127),Z1969,Z1969⟩,⟨(R u55 Z3231 55),(R Z6406 u24 24),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u71 Z330 71),Z4462,(R Z7589 u28 28),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z6644,Z3503,Z3503⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨Z1574,(R Z5371 u90 90),Z1574,Z1574⟩,⟨Z2629,Z5962,Z2629,Z2629⟩,⟨Z3735,(R Z6840 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u106 106),(R (R Z5471 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2959 121),(R Z6156 u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3994,(R Z7043 u28 28),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4275 u90 90) u106 106),Z7340,(R Z164 u20 20)⟩,⟨(R Z1075 u117 117),(R (R Z5120 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z5701 u127 127),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3339,(R Z6450 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R Z7698 u24 24),(R u1 Z392 1)⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨(R Z2427 u39 39),(R (R Z5812 u107 107) u117 117),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3574,Z6724,Z3574,Z3574⟩⟩,⟨⟨Z605,(R (R Z4763 u20 20) u84 84),Z605,Z605⟩,⟨Z1634,(R Z5391 u90 90),Z1634,Z1634⟩,⟨Z2700,Z5996,Z2700,Z2700⟩,⟨Z3780,(R Z6878 u44 44),Z3780,Z3780⟩⟩,⟨⟨Z777,Z4968,Z777,Z777⟩,⟨(R Z1816 u107 107),(R (R Z5495 u91 91) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3022 57),Z6212,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7104,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4119 u127 127),Z7181,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5050 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u104 104),(R (R Z5558 u107 107) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3119,(R Z6300 u80 80),Z3119,Z3119⟩⟩,⟨⟨Z270,(R Z4339 u91 91),(R (R Z7445 u28 28) u80 80),Z270⟩,⟨Z1121,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1121,Z1121⟩,⟨(R Z2212 u44 44),Z5736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3413,(R Z6524 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z467,(R (R Z4618 u107 107) u127 127),Z7769,Z467⟩,⟨(R Z1472 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,(R Z5848 u117 117),Z2507,Z2507⟩,⟨Z3635,(R Z6760 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z652,(R (R Z4864 u106 106) u117 117),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5429 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u55 Z2832 55) 56),Z6056,(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩,⟨Z3866,Z6925,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4162 u20 20) u84 84),(R Z7248 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z5621 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3201 126),(R Z6358 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4402,(R Z7491 u28 28),(R (R u7 Z317 7) u39 39)⟩,⟨(R u71 Z1169 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2318 u46 46),(R (R Z5764 u106 106) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3458,(R Z6586 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R Z541 u107 107),(R Z4671 u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5902,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3696,(R Z6814 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4904 u20 20) u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1726,(R Z5456 u91 91),Z1726,Z1726⟩,⟨(R u57 Z2947 57),Z6124,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3911 u90 90),(R (R Z6997 u28 28) u44 44),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4227,(R (R Z7288 u44 44) u52 52),Z88⟩,⟨Z1027,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1027,Z1027⟩,⟨(R Z1974 u104 104),(R Z5662 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3306 126),(R Z6411 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z334,(R Z4478 u107 107),(R Z7594 u28 28),Z334⟩,⟨(R u57 Z1251 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2390 126),(R Z5791 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z6666 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z582,(R (R Z4751 u20 20) u84 84),Z582,Z582⟩,⟨Z1582,(R (R Z5376 u90 90) u106 106),Z1582,Z1582⟩,⟨Z2642,(R Z5972 u80 80),Z2642,Z2642⟩,⟨Z3750,(R Z6845 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z725 7),(R Z4927 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z6172,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4006,Z7061,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4283 u90 90),(R Z7359 u28 28),(R Z190 u84 84)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R (R Z5708 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z6464,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R Z4559 u106 106),(R (R Z7714 u24 24) u44 44),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5273 u106 106) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2449 u107 107),Z5818,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3591,Z6734,Z3591,Z3591⟩⟩,⟨⟨Z618,(R Z4768 u90 90),Z618,Z618⟩,⟨Z1643,(R Z5398 u90 90),Z1643,Z1643⟩,⟨(R Z2716 u84 84),Z6002,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,(R Z6886 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z782,(R Z4978 u127 127),Z782,Z782⟩,⟨Z1822,(R (R Z5504 u91 91) u117 117),Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z6226 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4063 u91 91),(R Z7129 u28 28),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4082 u106 106),(R Z7148 u44 44),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5019 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,(R Z5517 u117 117),Z1848,Z1848⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6252 u24 24),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4310 u90 90) u127 127),(R Z7379 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5136 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2145,(R (R Z5716 u106 106) u127 127),Z2145,Z2145⟩,⟨Z3373,(R Z6488 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4587 u106 106) u127 127),(R (R Z7739 u28 28) u52 52),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5283 u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2454,(R Z5827 u127 127),Z2454,Z2454⟩,⟨Z3609,Z6740,Z3609,Z3609⟩⟩,⟨⟨Z628,(R (R Z4798 u90 90) u127 127),Z628,Z628⟩,⟨(R Z1656 u80 80),(R (R Z5407 u90 90) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u55 Z2735 55),(R Z6016 u44 44),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3833,(R Z6891 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7198 u44 44) u80 80),(R u65 Z28 65)⟩,⟨Z859,(R (R (R Z5064 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨(R Z1893 u39 39),(R Z5571 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6316 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z291,(R (R Z4366 u91 91) u127 127),(R Z7454 u80 80),Z291⟩,⟨Z1129,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1129,Z1129⟩,⟨Z2288,(R Z5748 u117 117),Z2288,Z2288⟩,⟨Z3427,(R Z6544 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4646 u127 127),Z7800,(R (R Z490 u90 90) u106 106)⟩,⟨Z1487,(R (R Z5319 u90 90) u91 91),Z1487,Z1487⟩,⟨(R u57 Z2522 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,(R (R Z6782 u24 24) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4872 u107 107) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u55 (R Z2851 u39 39) 55),Z6072,(R u55 (R Z2851 u39 39) 55),(R u55 (R Z2851 u39 39) 55)⟩,⟨Z3876,(R Z6939 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7255 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z935,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z935,Z935⟩,⟨(R u40 Z1937 40),(R Z5631 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3206 126),Z6372,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4419 u127 127),(R Z7524 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5178 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2334,(R (R Z5773 u106 106) u127 127),Z2334,Z2334⟩,⟨Z3475,Z6604,Z3475,Z3475⟩⟩,⟨⟨Z547,Z4701,Z547,Z547⟩,⟨Z1557,(R (R Z5362 u90 90) u127 127),Z1557,Z1557⟩,⟨Z2608,Z5930,Z2608,Z2608⟩,⟨Z3713,(R (R Z6829 u24 24) u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4910 u20 20) u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1735,(R Z5462 u91 91),Z1735,Z1735⟩,⟨(R u121 Z2952 121),(R Z6132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3967,(R Z7014 u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4259 u90 90),(R (R Z7303 u44 44) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,Z6422,Z3320,Z3320⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4507,(R Z7616 u52 52),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5218 u91 91) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2405,(R Z5797 u107 107),Z2405,Z2405⟩,⟨Z3563,Z6714,Z3563,Z3563⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4756 u20 20) u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5382 u90 90) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2660 u119 119),(R Z5986 u24 24),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3759,(R Z6859 u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z4950 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u39 39),(R Z5483 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6192 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4015 u107 107),(R (R Z7080 u52 52) u80 80),(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4091,Z7155,(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R (R Z5025 u107 107) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1858,(R Z5531 u127 127),Z1858,Z1858⟩,⟨Z3102,Z6266,Z3102,Z3102⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4319 u91 91),(R (R Z7409 u52 52) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R Z5140 u20 20) u84 84),Z1112,Z1112⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5724 u107 107) u127 127),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3382,(R Z6504 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z452,(R Z4595 u107 107),(R (R Z7746 u28 28) u52 52),Z452⟩,⟨Z1458,(R Z5291 u127 127),Z1458,Z1458⟩,⟨Z2486,(R (R Z5834 u117 117) u127 127),Z2486,Z2486⟩,⟨Z3616,Z6745,Z3616,Z3616⟩⟩,⟨⟨Z635,(R Z4825 u127 127),Z635,Z635⟩,⟨(R u1 Z1663 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),Z6030,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z6895,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4145 u20 20) u84 84),(R Z7211 u44 44),(R u65 Z32 65)⟩,⟨Z881,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z881,Z881⟩,⟨Z1898,(R Z5586 u127 127),Z1898,Z1898⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6324 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z295,Z4375,(R (R Z7466 u52 52) u80 80),Z295⟩,⟨(R u7 Z1146 7),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u106 106) u107 107),(R (R Z5754 u106 106) u107 107),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3441,(R Z6560 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z503,Z4654,(R (R Z7849 u44 44) u52 52),Z503⟩,⟨Z1497,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1497,Z1497⟩,⟨(R u121 Z2542 121),(R Z5868 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R (R Z6789 u44 44) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z4879 u117 117),Z683,Z683⟩,⟨Z1712,(R (R Z5444 u91 91) u106 106),Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z6086 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3880,Z6968,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7268 u44 44),(R u65 Z65 65)⟩,⟨Z943,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z943,Z943⟩,⟨Z1957,(R Z5643 u117 117),Z1957,Z1957⟩,⟨(R u126 Z3210 126),(R Z6387 u44 44),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4438,(R (R Z7578 u24 24) u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2344,(R (R Z5779 u106 106) u117 117),Z2344,Z2344⟩,⟨Z3498,(R Z6624 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4730 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1569,(R Z5366 u90 90),Z1569,Z1569⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3719,(R (R Z6835 u24 24) u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4914 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R (R Z5466 u91 91) u106 106),Z1754,Z1754⟩,⟨(R u121 Z2956 121),Z6144,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3983,Z7024,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z141,(R Z4267 u90 90),Z7325,Z141⟩,⟨(R Z1072 u117 117),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5691,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3328,(R Z6436 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),Z4523,Z7657,(R u71 Z366 71)⟩,⟨Z1353,(R Z5243 u117 117),Z1353,Z1353⟩,⟨(R Z2423 u39 39),(R (R Z5803 u107 107) u117 117),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3569,(R Z6720 u24 24),Z3569,Z3569⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4760 u20 20) u84 84),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u119 119),(R Z5991 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3775,Z6866,Z3775,Z3775⟩⟩,⟨⟨Z771,(R Z4955 u91 91),Z771,Z771⟩,⟨(R Z1813 u107 107),(R (R Z5490 u91 91) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3019 57),Z6204,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4030,(R Z7093 u52 52),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4107 u117 117),(R (R Z7168 u44 44) u52 52),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5038 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1865 u104 104),(R Z5541 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3116,(R Z6286 u52 52),Z3116,Z3116⟩⟩,⟨⟨Z267,(R (R Z4331 u91 91) u106 106),(R Z7427 u80 80),Z267⟩,⟨Z1116,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1116,Z1116⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z3388,(R (R Z6518 u24 24) u44 44),Z3388,Z3388⟩⟩,⟨⟨Z460,(R (R Z4606 u107 107) u117 117),(R (R Z7763 u28 28) u44 44),Z460⟩,⟨(R Z1469 u30 30),(R Z5297 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5842 u127 127),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3620,(R Z6754 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z649,Z4852,Z649,Z649⟩,⟨(R u1 Z1675 1),(R Z5423 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u55 Z2827 55) 56),(R Z6044 u80 80),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩,⟨Z3861,Z6910,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7234 u44 44),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1920 u117 117),(R (R Z5608 u106 106) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3198 126),(R (R Z6342 u52 52) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4391,(R (R Z7475 u44 44) u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R Z5761 u106 106),Z2310,Z2310⟩,⟨Z3454,Z6574,Z3454,Z3454⟩⟩,⟨⟨Z518,Z4666,Z518,Z518⟩,⟨(R u126 Z1536 126),(R (R Z5348 u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5890,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3690,(R Z6807 u24 24),Z3690,Z3690⟩⟩,⟨⟨Z687,(R Z4899 u117 117),Z687,Z687⟩,⟨Z1720,(R Z5452 u91 91),Z1720,Z1720⟩,⟨(R u57 Z2944 57),(R Z6112 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3885,(R Z6985 u24 24),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R Z7276 u52 52),(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1971 u104 104),(R Z5653 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3234 u64 64),(R Z6408 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4466 u127 127),(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),(R (R Z5788 u106 106) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z6646 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z576,Z4743,Z576,Z576⟩,⟨Z1577,(R (R Z5372 u90 90) u127 127),Z1577,Z1577⟩,⟨(R u55 Z2630 55),Z5964,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3737,(R Z6841 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4919 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),(R (R (R Z5472 u91 91) u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2960 121),Z6160,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3995,Z7046,Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4278 u90 90) u107 107),(R Z7346 u24 24),(R Z166 u20 20)⟩,⟨Z1076,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨Z2083,(R Z5703 u117 117),Z2083,Z2083⟩,⟨Z3341,(R Z6452 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4551 u127 127),(R Z7699 u24 24),(R u1 Z398 1)⟩,⟨Z1360,(R Z5257 u127 127),Z1360,Z1360⟩,⟨Z2429,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2429,Z2429⟩,⟨Z3575,Z6731,Z3575,Z3575⟩⟩,⟨⟨Z606,(R (R (R Z4764 u20 20) u84 84) u117 117),Z606,Z606⟩,⟨Z1637,(R (R Z5393 u90 90) u117 117),Z1637,Z1637⟩,⟨Z2706,Z5998,Z2706,Z2706⟩,⟨Z3782,(R (R Z6879 u44 44) u52 52),Z3782,Z3782⟩⟩,⟨⟨Z779,(R Z4969 u106 106),Z779,Z779⟩,⟨(R Z1817 u107 107),(R (R Z5498 u91 91) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3030 57),(R Z6218 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4055,Z7111,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4123 u20 20) u84 84),(R Z7184 u44 44),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5052 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨Z3120,(R Z6304 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z271,(R Z4342 u91 91),(R (R Z7446 u28 28) u80 80),Z271⟩,⟨Z1124,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1124,Z1124⟩,⟨(R Z2213 u44 44),Z5741,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3415,(R (R Z6526 u24 24) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z477,(R (R Z4619 u107 107) u127 127),Z7776,Z477⟩,⟨Z1476,(R Z5312 u127 127),Z1476,Z1476⟩,⟨(R u57 Z2509 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z6762 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z653,(R Z4866 u106 106),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5430 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u55 Z2834 55) 56),(R Z6058 u24 24),(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩,⟨Z3868,Z6926,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4166 u20 20) u84 84),(R Z7249 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5624 u107 107) u127 127),Z1924,Z1924⟩,⟨(R u126 Z3202 126),(R Z6360 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4405 u117 117),(R Z7508 u44 44),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2319 u46 46),(R Z5766 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3469,(R Z6588 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4679 u117 117),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1547 u90 90),(R Z5355 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2589,Z5906,Z2589,Z2589⟩,⟨Z3707,Z6815,Z3707,Z3707⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1729,(R Z5457 u91 91),Z1729,Z1729⟩,⟨(R u57 Z2948 57),(R Z6126 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3915 u91 91),(R (R Z6999 u28 28) u52 52),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4251 u127 127),(R Z7294 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z1032,Z1032⟩,⟨Z1975,(R Z5665 u106 106),Z1975,Z1975⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6412 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4483,(R (R Z7595 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5206 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),(R (R Z5792 u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R Z6668 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z586,(R (R (R Z4752 u20 20) u84 84) u90 90),Z586,Z586⟩,⟨(R Z1600 u91 91),(R (R Z5377 u90 90) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2643,Z5976,Z2643,Z2643⟩,⟨Z3753,(R (R Z6846 u28 28) u52 52),Z3753,Z3753⟩⟩,⟨⟨(R u71 Z742 71),Z4929,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,(R (R Z5479 u91 91) u107 107),Z1767,Z1767⟩,⟨(R u121 Z2964 121),(R Z6176 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4007,(R Z7064 u44 44),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4291 u90 90),(R (R Z7360 u28 28) u52 52),(R Z191 u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5709 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z6468,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4562 u106 106),(R (R Z7727 u24 24) u44 44),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5275 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5819 u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3593,Z6735,Z3593,Z3593⟩⟩,⟨⟨Z620,(R Z4774 u106 106),Z620,Z620⟩,⟨Z1650,(R (R Z5399 u90 90) u117 117),Z1650,Z1650⟩,⟨(R (R Z2717 u84 84) u120 120),Z6003,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,Z6887,Z3809,Z3809⟩⟩,⟨⟨Z783,Z4991,Z783,Z783⟩,⟨(R u40 Z1825 40),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3034 57),(R Z6236 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4067,(R Z7130 u28 28),Z4067,Z4067⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34230 ok34230)
